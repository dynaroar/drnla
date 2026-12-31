# DrNLA reproduction image.
#   - instr.exe, T2, and FuncTion are the prebuilt binaries from the v1.0.0 release (sha256).
#   - DIG and Ultimate are prepared cleanly from pinned refs (by commit hash / release + sha256).
#   - A single `make` builds this image and reproduces every paper table.
# syntax=docker/dockerfile:1

############################################################
# Stage 1: build DIG's OCaml/CIL instrumenter from the PINNED clone.
# OCaml 4.05 is required (it still bundles `num` in stdlib; DIG a6a4d04 links nums.cmxa).
############################################################
FROM ocaml/opam:ubuntu-20.04-ocaml-4.05 AS dig-build
ARG DIG_REPO=https://github.com/dynaroars/dig
ARG DIG_COMMIT=a6a4d045182d627d53c9970f8a77340f6f6b7afb
USER root
RUN apt-get update && apt-get install -y --no-install-recommends \
      git unzip ca-certificates m4 perl pkg-config && rm -rf /var/lib/apt/lists/*
USER opam
RUN opam install -y ocamlfind ocamlbuild
WORKDIR /home/opam
RUN git clone "$DIG_REPO" dig && cd dig && git checkout "$DIG_COMMIT" && git rev-parse HEAD
# CIL from the pinned develop.zip snapshot, then instr.exe
RUN cd dig/EXTERNAL_FILES && rm -rf cil && unzip -q develop.zip \
    && ( [ -d cil ] || mv "$(ls -d */ | grep -iE 'cil|develop' | head -1)" cil ) \
    && cd cil && eval $(opam env) && ./configure && make
RUN cd dig/src/ocaml && eval $(opam env) && make instr.exe && test -f instr.exe
USER root
RUN chown -R root:root /home/opam/dig

############################################################
# Stage 2: runtime image (Ubuntu 22.04 matches the paper host; mono 6.8.0.105
# and OpenJDK 11 are the exact pinned versions in jammy).
############################################################
FROM ubuntu:22.04 AS runtime
ENV DEBIAN_FRONTEND=noninteractive TZ=UTC
# OS + toolchain
RUN apt-get update && apt-get install -y --no-install-recommends \
      ca-certificates gnupg dirmngr wget curl unzip git software-properties-common \
      build-essential gcc \
      openjdk-11-jre-headless \
      mono-complete \
      libgmp10 libmpfr6 \
 && add-apt-repository -y ppa:deadsnakes/ppa && apt-get update \
 && apt-get install -y --no-install-recommends python3.12 python3.12-venv python3.12-dev \
 && rm -rf /var/lib/apt/lists/*

WORKDIR /opt/drnla

# 1) the DrNLA implementation, all benchmark suites, all scripts (drivers + harness), inputs
COPY src/ /opt/drnla/src/
COPY benchmarks/ /opt/drnla/benchmarks/
COPY scripts/ /opt/drnla/scripts/
COPY reach-ctx-inputs/ /opt/drnla/reach-ctx-inputs/
COPY MANIFEST.md LICENSE NOTICES.md /opt/drnla/

# 2) pinned prebuilt binaries from the v1.0.0 release of this repository (verified by sha256):
#    instr.exe (dyn_instr), T2, and FuncTion. The Apron libraries for FuncTion are in vendor/.
ARG RELEASE_URL=https://github.com/dynaroar/drnla/releases/download/v1.0.0
ARG INSTR_SHA256=113f7fb6f20a6df96db2491e2d967b8c62e2a4898bc6c4e204afdc1c84480f54
ARG VERIFIERS_SHA256=b21ba188d9914ca1153f5b816e9a5c9c97c8e678dabfe323584736b28ffa0edf
RUN wget -q "$RELEASE_URL/cTransformation-binary.zip" -O /tmp/instr.zip \
 && wget -q "$RELEASE_URL/verifiers-binaries.zip" -O /tmp/verifiers.zip \
 && echo "$INSTR_SHA256  /tmp/instr.zip" | sha256sum -c - \
 && echo "$VERIFIERS_SHA256  /tmp/verifiers.zip" | sha256sum -c - \
 && mkdir -p /opt/drnla/deps \
 && unzip -q /tmp/instr.zip 'dyn_instr/_build/default/src/instr.exe' -d /opt/drnla/deps \
 && unzip -q /tmp/verifiers.zip 'T2/LICENSE.txt' 'T2/src/bin/Debug/*' 'function/function' -d /opt/drnla/deps \
 && chmod +x /opt/drnla/deps/dyn_instr/_build/default/src/instr.exe /opt/drnla/deps/function/function \
 && rm /tmp/instr.zip /tmp/verifiers.zip
COPY vendor/function/aprondeps/ /opt/drnla/deps/function/aprondeps/

# 3) DIG (clean build from the pinned commit, produced in stage 1)
COPY --from=dig-build /home/opam/dig /opt/drnla/deps/dig

# 4) Ultimate Automizer 0.2.2: prepared cleanly from the pinned release (verified by sha256)
ARG ULTIMATE_URL=https://github.com/ultimate-pa/ultimate/releases/download/v0.2.2/UltimateAutomizer-linux.zip
ARG ULTIMATE_SHA256=d128e54883f4187db070c724c12dfd34a6aba594211887ade3eb24ba12ff210f
RUN wget -q "$ULTIMATE_URL" -O /tmp/ua.zip \
 && echo "$ULTIMATE_SHA256  /tmp/ua.zip" | sha256sum -c - \
 && mkdir -p /tmp/ua && unzip -q /tmp/ua.zip -d /tmp/ua \
 && mv "$(ls -d /tmp/ua/*/ | head -1)" /opt/drnla/deps/UAutomizer-linux-0.2.2 \
 && rm -rf /tmp/ua /tmp/ua.zip \
 && test -f "$(ls /opt/drnla/deps/UAutomizer-linux-0.2.2/plugins/org.eclipse.equinox.launcher_*.jar | head -1)"

# 5) Python venv for DIG + DrNLA (pinned; matches MANIFEST.md)
COPY requirements.txt /opt/drnla/.repro/requirements.txt
RUN python3.12 -m venv /opt/drnla/.venv-dig \
 && /opt/drnla/.venv-dig/bin/pip install --no-cache-dir -U pip \
 && /opt/drnla/.venv-dig/bin/pip install --no-cache-dir -r /opt/drnla/.repro/requirements.txt

# 6) reproduction driver (ships inside scripts/)
RUN chmod +x /opt/drnla/scripts/reproduce-all.sh

ENV APRON_LIB=/opt/drnla/deps/function/aprondeps
# Ultimate invokes its external SMT solvers (z3/cvc4) by bare name, so they must be on PATH;
# otherwise it falls back to SMTInterpol (no nonlinear) and returns "unknown" on P_check.
ENV PATH="/opt/drnla/deps/UAutomizer-linux-0.2.2:/usr/lib/jvm/java-11-openjdk-amd64/bin:${PATH}"
# DrNLA writes per-run scratch under ~/tmp (settings.tmpdir)
RUN mkdir -p /root/tmp
ENTRYPOINT ["/opt/drnla/scripts/reproduce-all.sh"]
CMD ["all"]
