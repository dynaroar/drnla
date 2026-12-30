#!/usr/bin/env python3
"""Emit reproduced result tables as .tex in the repo's exact format.

Faithful Python port of benchmarks/harvest + Parsers.pm:
  * ddr table  : parsed from results/logs/<suite>/<stem>.ddr.log, same as
    Parsers.pm's ddr parser -> harvest ddr block. Columns:
        \\ttt{name} & result & time & iters & stages & summary
    with printf "%-15s & %-8s & %-8s & %-2d & %s & %s \\\\".
  * improvements table: T2/FuncTion verdicts+times from results/t2fn-times.csv
    (produced by rerun_t2fn.py), formatted via harvest's checkResult/checkImprove
    (\\unsound{}, \\hlg) and printf "& %-8s & %-8s & %-8s & %-8s ".
Run gen_tex.py after rerun_t2fn.py (the latter captures the T2/FuncTion times
that the original ddr run did not record).
"""
import csv, os, re
from pathlib import Path
from collections import defaultdict

HERE = Path(__file__).resolve().parent
# Defaults to this artifact root (bundled benchmarks/Parsers.pm); override with env.
REPO = Path(os.environ.get("DRNLA_REPO", Path(__file__).resolve().parents[1]))
PARSERS = REPO/"benchmarks/Parsers.pm"
CSV  = HERE.parent/"results/benchmark-results.csv"
TFCSV= HERE.parent/"results/t2fn-times.csv"           # optional (from rerun_t2fn.py)
LOGS = HERE.parent/"results/logs"
OUT  = HERE.parent/"results/tex"; OUT.mkdir(parents=True, exist_ok=True)
SUITES = ["ctl-svcomp","ctl-multi","ctl-pldi13small-nla",
          "ctl-pldi13small-nla-rest","ctl-pldi13small-nlas","real-world"]

# ---- toTexPoly lookup table, parsed directly from Parsers.pm ----
def load_poly_table():
    tbl={}
    pat=re.compile(r"return\s+'(.*)'\s+if\s+\$t\s+eq\s+'(.*)';")
    for line in PARSERS.read_text().splitlines():
        m=pat.search(line)
        if m:
            tex=m.group(1).replace("\\'","'")
            raw=m.group(2).replace("\\'","'")
            if raw!='YYY': tbl[raw]=tex
    return tbl
POLY=load_poly_table()

def toTex(t):                              # Parsers.pm::toTex
    t=re.sub(r'\*\*(\d)', r'^{\1} ', t)
    t=t.replace('-1*','-')
    t=t.replace('*',' ')
    t=t.replace('%','\\%')
    t=t.replace('&','\\&')
    return t

def toTexPoly(t):                          # Parsers.pm::toTexPoly
    return POLY.get(t, toTex(t))

def tm2str(t):                             # Parsers.pm::tm2str
    if t==-1: return r'\rUNK'
    if t>=900: return r'\rTO'
    return f"{t:.1f}"

def touchup(stem):                         # harvest::touchupName (operates on "<stem>.c")
    o="\\ttt{%s.c}" % stem
    o=o.replace("-nla-","-").replace("-valid","-T").replace("-invalid","-F")
    return o

# ---- parse one ddr log exactly like Parsers.pm's ddr parser ----
MAP=re.compile(r"MAP:(\d+);([a-z]+);(.*);(.*);(.*) ?$")
def parse_ddr_log(path):
    time, result, iters = -1.0, r'\rUNK', 0
    stages, summary = [], []
    if path.exists():
        for line in path.read_text().splitlines():
            m=MAP.search(line)
            if m:
                loc,prec,nla,pos,neg=m.groups()
                summary.append("$\\ell_{%s}:%s$ $\\mapsto$ $%s,%s$ "
                               % (loc,toTexPoly(nla),toTexPoly(pos),toTexPoly(neg)))
            if "RESULT:unknown" in line: result=r'\rUNK'
            mt=re.search(r"TIME-TOTAL:(\d+\.\d+)s", line)
            if mt: time=float(mt.group(1))
            if re.search(r"MAP:.*exact", line): result=r'\rExact'
            if re.search(r"FINAL-OU:MAP:.*exact", line): result=r'\rExact'
            if re.search(r"MAP:.*approx", line): result=r'\rAppx'
            if "run Ultimate static" in line: stages.append("v")
            if "strengthen ELSE" in line: stages.append("tn")
            if "strengthen IF"  in line: stages.append("tp")
            if "widen ELSE"     in line: stages.append("en")
            if "widen IF"       in line: stages.append("ep")
            if "th refinement result" in line: iters+=1
    if time>900: result=r'\rAppx'
    return dict(result=result, time=tm2str(time), iters=iters,
                stages=",".join(stages), summary=" ".join(summary))

# ---- improvements helpers (harvest::checkResult/checkImprove) ----
def checkResult(res, exp):
    if res is None: return None
    if exp==r'\rFALSE' and res==r'\rTRUE':  return r'\unsound{\rTRUE}'
    if exp==r'\rTRUE'  and res==r'\rFALSE': return r'\unsound{\rFALSE}'
    return res
def checkImprove(lia, nla, exp):
    if lia is None: return None
    if lia==r'\rTRUE'  and exp==r'\rTRUE'  and nla!=r'\rTRUE':  return r'\hlg '+lia
    if lia==r'\rFALSE' and exp==r'\rFALSE' and nla!=r'\rFALSE': return r'\hlg '+lia
    return lia

VERD={"TRUE":r'\rTRUE',"FALSE":r'\rFALSE',"UNK":r'\rUNK',"CRASH":r'\rCRASH',
      "PARSE":"PARSE","NA":None,"":None}

def stem_of(suite, rows): return {r["benchmark"]:r for r in rows}

# Appendix page-layout splits: suite -> (table1 name, table2 name, #rows in table1)
SPLIT = {"ctl-svcomp": ("ctl-svcomp","ctl-svcomp2",34),
         "ctl-multi":  ("ctl-multi","ctl-multi2",6)}

def _ddr_row(suite, r):
    d=parse_ddr_log(LOGS/suite/f"{r['benchmark']}.ddr.log")
    if suite == "real-world":               # appendix uses plain base names (projectile.c)
        name = r"\ttt{%s.c}" % r["benchmark"].replace("-valid","").replace("-invalid","")
    else:
        name = touchup(r["benchmark"])
    return "%-15s & %-8s & %-8s & %-2d & %s & %s \\\\" % (
        name, d["result"], d["time"], d["iters"], d["stages"], d["summary"])

def gen_ddr(suite, recs):
    recs=sorted(recs, key=lambda r:touchup(r["benchmark"]))
    if suite in SPLIT:
        n1,n2,k=SPLIT[suite]
        for name,chunk in ((n1,recs[:k]),(n2,recs[k:])):
            lines=[_ddr_row(suite,r) for r in chunk]+[r"\bottomrule"]
            (OUT/f"ddr-{name}.tex").write_text("\n".join(lines)+"\n")
    else:
        lines=[_ddr_row(suite,r) for r in recs]+[r"\bottomrule"]
        (OUT/f"ddr-{suite}.tex").write_text("\n".join(lines)+"\n")

def gen_impr(suite, recs, tf):
    """tf: {stem: {t2_nla_res,t2_nla_t,t2_lia_res,t2_lia_t,fn_...}} or None."""
    lines=["%RESULTS:",
           "% Benchmark & t2 Res & t2 Time & t2 Summary & function Res & function Time & function Summary\\\\"]
    bydict={r["benchmark"]:r for r in recs}
    # precompute lia hlg for the valid<-invalid propagation
    cells={}
    for r in recs:
        stem=r["benchmark"]; exp=r'\rFALSE' if "invalid" in stem else r'\rTRUE'
        row={}
        for tool,(nk,lk) in {"t2":("t2_orig","t2_lia"),"function":("fn_orig","fn_lia")}.items():
            nla=VERD.get(r[nk]); lia=VERD.get(r[lk])
            def _ft(v):
                if v in (None,"","None"): return None
                try: return float(v)
                except (ValueError,TypeError): return None
            if tf and stem in tf:
                nt=_ft(tf[stem].get(f"{tool}_orig_t")); lt=_ft(tf[stem].get(f"{tool}_lia_t"))
            else:
                nt=lt=None
            lia=checkResult(lia,exp); nla=checkResult(nla,exp)
            lia=checkImprove(lia,nla,exp)
            row[tool]=dict(nla=nla,lia=lia,nt=nt,lt=lt)
        cells[stem]=(exp,row)
    # valid-from-invalid hlg propagation
    for stem,(exp,row) in cells.items():
        if "-valid" in stem:
            inv=stem.replace("-valid","-invalid")
            if inv in cells:
                for tool in ("t2","function"):
                    li=cells[inv][1][tool]["lia"]; lv=row[tool]["lia"]
                    if li and "hlg" in li and lv and "rTRUE" in lv:
                        row[tool]["lia"]=r'\hlg '+lv
    for r in sorted(recs, key=lambda r:touchup(r["benchmark"])):
        stem=r["benchmark"]; exp,row=cells[stem]
        s="%-15s " % touchup(stem)
        for tool in ("t2","function"):
            c=row[tool]
            nla="-" if c["nla"] is None else c["nla"]
            lia="-" if c["lia"] is None else c["lia"]
            nt="-" if c["nt"] is None else tm2str(c["nt"])
            lt="-" if c["lt"] is None else tm2str(c["lt"])
            s+="& %-8s & %-8s & %-8s & %-8s " % (nla,nt,lia,lt)
        lines.append(s+r" \\")
    lines.append(r"\bottomrule")
    (OUT/f"improvements-{suite}-t2-function.tex").write_text("\n".join(lines)+"\n")

def main():
    rows=list(csv.DictReader(open(CSV)))
    by=defaultdict(list)
    # Parsers.pm::find_benchmarks skips these exploratory programs
    SKIP=re.compile(r"cohencu1|cohencu6|dijkstra1")
    for r in rows:
        if SKIP.search(r["benchmark"]): continue
        by[r["suite"]].append(r)
    tf=None
    if TFCSV.exists():
        tf=defaultdict(dict)
        for r in csv.DictReader(open(TFCSV)):
            tf[r["benchmark"]]=r
    for s in SUITES:
        gen_ddr(s, by[s])
        if s == "real-world":               # appendix real-world table is DrNLA-only
            print(f"{s}: ddr-{s}.tex ({len(by[s])} rows)")
            continue
        gen_impr(s, by[s], tf)
        print(f"{s}: ddr-{s}.tex + improvements-{s}-t2-function.tex "
              f"({len(by[s])} rows){'' if tf else '  [no T2/FuncTion times -> blanks]'}")
    print(f"\n--> {OUT}")

if __name__=="__main__":
    main()
