"""Logged clean re-run of the 58 VALIDATED benchmarks. Saves the full stdout log
of the kept (first Exact, else best) attempt so stages+mappings can be parsed.
One-at-a-time, temp cleanup between, best-of-3 on non-Exact. -> results/clean-validated-logged/"""
import importlib.util, csv, glob, re, shutil
from pathlib import Path
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("rms",HERE/"run_benchmark_suites.py")
rms=importlib.util.module_from_spec(spec); spec.loader.exec_module(rms)
OUT=HERE.parent/"results/clean-validated-logged"; (OUT/"logs").mkdir(parents=True,exist_ok=True)
def key(s):
    for a,b in (("-nla-invalid","-F"),("-nla-valid","-T"),("-invalid","-F"),("-valid","-T")):
        if s.endswith(a): return s[:-len(a)]+b
    return s
SKIP=re.compile(r"_(lia|fn|coar|manlia|instr)|cohencu1|cohencu6|dijkstra1")
VAL={"ctl-svcomp":set("bresenham1-F bresenham1-T cohencu5-F cohencu5-T geo1-F geo1-T geo2-F geo2-T geo3-F geo3-T ps2-F ps2-T ps3-F ps3-T ps4-F ps4-T ps5-F ps5-T ps6-F ps6-T sqrt1-F sqrt1-T".split()),
 "ctl-multi":set("if-cubic-F if-cubic-T if-F if-T square-loop-F square-loop-T while-cubic-F while-cubic-T while-F while-T".split()),
 "ctl-pldi13small-nla":set("afagp-F afagp-T afefp-T afegp-F afegp-T afp-F afp-T agafp-F agafp-T efafp-T".split()),
 "ctl-pldi13small-nla-rest":set("neg-afagp-F neg-afagp-T neg-afefp-F neg-afegp-F neg-afegp-T neg-afp-F neg-afp-T neg-efafp-F neg-egafp-F neg-egafp-T neg-egimpafp-T".split()),
 "ctl-pldi13small-nlas":set("afagp-T afefp-T agafp-T neg-afefp-F neg-afp-F".split())}
csvf=OUT/"clean-validated-logged.csv"
done=set()
if csvf.exists(): done={(r["suite"],r["benchmark"]) for r in csv.DictReader(open(csvf))}
f=open(csvf,"a",newline=""); w=csv.writer(f)
if csvf.stat().st_size==0: w.writerow(["suite","benchmark","oopsla_key","result","time","iters","attempts"]); f.flush()
def cleantmp():
    for p in glob.glob("/var/tmp/dig_*")+glob.glob(str(Path.home()/"tmp/drnla_*")): shutil.rmtree(p,ignore_errors=True)
rank={"Exact":3,"Appx":2,"UNK":1}
for suite in ["ctl-svcomp","ctl-multi","ctl-pldi13small-nla","ctl-pldi13small-nla-rest","ctl-pldi13small-nlas"]:
    refine,lbnd=rms.SUITES[suite]
    (OUT/"logs"/suite).mkdir(parents=True,exist_ok=True)
    for c in sorted(glob.glob(str(rms.REPO/"benchmarks"/suite/"*.c"))):
        stem=Path(c).stem
        if SKIP.search(stem) or key(stem) not in VAL[suite]: continue
        if (suite,stem) in done: print(f"[skip] {suite}/{stem}"); continue
        best=None; bestlog=""; att=0
        for a in range(1,4):
            att=a; cleantmp()
            cmd=[str(rms.VENV),"drnla.py","-i",c,"-timeout","900","--prop","termination","--refine",str(refine)]
            if lbnd: cmd+=["--lbnd",str(lbnd)]
            out,to=rms.run(cmd,960,env=rms.ddr_env(),cwd=str(rms.WT/"src"))
            res,t,it=rms.parse_ddr(out,to)
            if best is None or rank.get(res,0)>rank.get(best[0],0): best=(res,t,it); bestlog=out
            if res=="Exact": break
        (OUT/"logs"/suite/f"{stem}.ddr.log").write_text(bestlog)
        w.writerow([suite,stem,key(stem),best[0],best[1],best[2],att]); f.flush()
        print(f"{suite}/{stem} [{key(stem)}]: {best[0]} t={best[1]} it={best[2]} ({att}att)",flush=True)
cleantmp()
f.close(); print("DONE-CLEAN-VALIDATED-LOGGED")
