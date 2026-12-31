# DrNLA reproduction: one command builds the image and reproduces the paper's result tables.
#
#   make             # build image + reproduce ALL result tables  -> ./results/   (~11-13 h on the reference machine)
#   make tables      # same as the default (all tables)
#   make rewrite     # paper Table 3 (tab:res1)    DrNLA NLA->LIA rewrite results (+ appendix)   ~9-11 h
#   make verifiers   # paper Table 4 (tab:res4)    T2 & FuncTion, original vs linearized         shares the rewrite run
#   make diverse     # paper Table 5 (tab:t2fndiv) T2 & FuncTion over 320 ctl-diverse            ~40-70 min
#   make context     # paper Table 6 (tab:ctx)     reachability with vs without context          ~10 min
#   make smoke       # ~few-minute sanity pass over all tables
#   make image       # just build the image
#   make save        # build + export the image to drnla-repro-image.tar.gz (for `docker load`)
#   make load        # import drnla-repro-image.tar.gz (no build needed)
#   make shell       # open a shell inside the image
#   make clean       # remove the image
#
# (Paper Tables 1 and 2 are descriptive (the refinement-cases summary and the suites
#  overview), so there is nothing to run for them.)
# Results are written to ./results/ on the host. Time estimates are for the reference
# machine (Intel i7-8550U, 4c/8t, 31 GB); they scale roughly with core count.

IMAGE   ?= drnla-repro
RESULTS ?= $(CURDIR)/results

# Resource cap (host-safety): ~80% of an 8-thread / 31 GB workstation. Override as needed.
CPUS    ?= 6.4
MEM     ?= 18g
RUN_OPTS ?= --cpus=$(CPUS) --memory=$(MEM) --memory-swap=$(MEM)

ULTIMATE_SHA256 ?=

DOCKER_RUN = docker run --rm $(RUN_OPTS) -e HOST_UID=$(shell id -u) -e HOST_GID=$(shell id -g) -v "$(RESULTS)":/work/out $(IMAGE)

IMAGE_TAR ?= drnla-repro-image.tar.gz

.PHONY: all tables rewrite context verifiers diverse smoke image ensure-image save load reproduce shell clean
all: tables

image:
	docker build $(if $(ULTIMATE_SHA256),--build-arg ULTIMATE_SHA256=$(ULTIMATE_SHA256),) -t $(IMAGE) .

# Export the built image so evaluators can `docker load` it without building (Option A).
save: image
	docker save $(IMAGE):latest | gzip > $(IMAGE_TAR)
	@echo "Wrote $(IMAGE_TAR) ($$(du -h $(IMAGE_TAR) | cut -f1)). Evaluators run: make load   (or: docker load -i $(IMAGE_TAR))"

# Import the prebuilt image tarball (no network, no build).
load:
	gunzip -c $(IMAGE_TAR) | docker load

# Ensure an image exists WITHOUT forcing a rebuild: if `make load` (or `docker load`)
# already imported drnla-repro:latest, run targets reuse it (no build, no network).
# `make image` still force-builds from the Dockerfile.
ensure-image:
	@docker image inspect $(IMAGE):latest >/dev/null 2>&1 \
	  || { echo "No $(IMAGE):latest image found, building from the Dockerfile (use 'make load' to import the prebuilt tarball instead)."; $(MAKE) image; }

tables reproduce: ensure-image
	mkdir -p $(RESULTS)
	$(DOCKER_RUN) all
	@echo "All tables written to $(RESULTS)"

rewrite context verifiers diverse smoke: ensure-image
	mkdir -p $(RESULTS)
	$(DOCKER_RUN) $@

shell: ensure-image
	docker run --rm -it $(RUN_OPTS) -v "$(RESULTS)":/work/out --entrypoint /bin/bash $(IMAGE)

clean:
	-docker rmi $(IMAGE)
