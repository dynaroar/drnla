#!/usr/bin/env python3
"""Generate the ctl-diverse benchmark suite.

16 NLA programs × 10 CTL properties × 2 versions (valid/invalid)
= 320 C files + 320 T2 files + 10 .prop files = 650 total files.
"""

import os
import sys

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(BASE, 'benchmarks', 'ctl-diverse')
PROP_DIR = os.path.join(OUT, 'properties')

###############################################################################
# CTL Properties (10)
###############################################################################
PROPS = [
    # All properties use Pattern B (nd tail) except agefp, so T2 must reason
    # about loop termination. This creates NLA/LIA differences across properties.
    {
        'id': 'afp',
        't2': '[AF](p>0)',
        'func': 'AF{p>0}',
        'c_pat': 'B',
        't2_end': 'nd',
        'valid':   dict(p_init=0,  p_tail1=1, p_tail2=2),
        'invalid': dict(p_init=0,  p_tail1=-1, p_tail2=-2),
    },
    {
        'id': 'agp',
        't2': '[AG](p>=0)',
        'func': 'AG{p>=0}',
        'c_pat': 'B',
        't2_end': 'nd',
        'valid':   dict(p_init=0,  p_tail1=0, p_tail2=1),
        'invalid': dict(p_init=0,  p_tail1=-1, p_tail2=0),
    },
    {
        'id': 'egp',
        't2': '[EG](p==0)',
        'func': 'EG{p==0}',
        'c_pat': 'B',
        't2_end': 'nd',
        'valid':   dict(p_init=0,  p_tail1=0, p_tail2=0),
        'invalid': dict(p_init=0,  p_tail1=1, p_tail2=2),
    },
    {
        'id': 'afagp',
        't2': '[AF]([AG](p>0))',
        'func': 'AF{AG{p>0}}',
        'c_pat': 'B',
        't2_end': 'nd',
        'valid':   dict(p_init=0,  p_tail1=1, p_tail2=2),
        'invalid': dict(p_init=0,  p_tail1=1, p_tail2=0),
    },
    {
        'id': 'efegp',
        't2': '[EF]([EG](p==0))',
        'func': 'EF{EG{p==0}}',
        'c_pat': 'B',
        't2_end': 'nd',
        'valid':   dict(p_init=0,  p_tail1=0, p_tail2=0),
        'invalid': dict(p_init=0,  p_tail1=1, p_tail2=2),
    },
    {
        'id': 'agefp',
        't2': '[AG]([EF](p==1))',
        'func': 'AG{EF{p==1}}',
        'c_pat': 'A',       # T2 limitation: can't prove AG{EF} with nd tail
        't2_end': 'self',
        'valid':   dict(p_init=1,  p_loop=1,  p_exit=1),
        'invalid': dict(p_init=0,  p_loop=0,  p_exit=0),
    },
    {
        'id': 'agafp',
        't2': '[AG]([AF](p>0))',
        'func': 'AG{AF{p>0}}',
        'c_pat': 'B',
        't2_end': 'nd',
        'valid':   dict(p_init=0,  p_tail1=1, p_tail2=2),
        'invalid': dict(p_init=0,  p_tail1=1, p_tail2=0),
    },
    {
        'id': 'afegp',
        't2': '[AF]([EG](p>0))',
        'func': 'AF{EG{p>0}}',
        'c_pat': 'B',
        't2_end': 'nd',
        'valid':   dict(p_init=0,  p_tail1=1, p_tail2=2),
        'invalid': dict(p_init=0,  p_tail1=0, p_tail2=0),
    },
    {
        'id': 'andefagp',
        't2': '([EF](p==1)) && ([AG](p>=0))',
        'func': 'AND{EF{p==1}}{AG{p>=0}}',
        'c_pat': 'B',
        't2_end': 'nd',
        'valid':   dict(p_init=0,  p_tail1=1, p_tail2=2),
        'invalid': dict(p_init=0,  p_tail1=-1, p_tail2=2),
    },
    {
        'id': 'oragefp',
        't2': '([AG](p>0)) || ([EF](p==0))',
        'func': 'OR{AG{p>0}}{EF{p==0}}',
        'c_pat': 'B',
        't2_end': 'nd',
        'valid':   dict(p_init=2,  p_tail1=0, p_tail2=1),
        'invalid': dict(p_init=2,  p_tail1=-1, p_tail2=3),
    },
]

###############################################################################
# NLA Programs (16)
###############################################################################
PROGRAMS = [
    # ---- SVCOMP standard loop programs (10) ----
    {
        'name': 'cohencu5', 'type': 'svcomp',
        'c_vars':  'int a, n, x, y, z;\n    int c, k;',
        'c_init':  'a = __VERIFIER_nondet_int();\n    n = 0;\n    x = 0;\n    y = 1;\n    z = 6;\n    c = 0;\n    k = __VERIFIER_nondet_int();',
        'c_cond':  '(z*z) - 12*y - 6*z + 12 + c <= k',
        'c_body':  '        n = n + 1;\n        x = x + y;\n        y = y + z;\n        z = z + 6;\n        c = c + 1;',
        't2_init': '      a := nondet();\n      k := nondet();\n      n := 0;\n      x := 0;\n      y := 1;\n      z := 6;\n      c := 0;',
        't2_cond': '(z*z) - 12*y - 6*z + 12 + c <= k',
        't2_neg':  '(z*z) - 12*y - 6*z + 12 + c > k',
        't2_body': '       n := n + 1;\n       x := x + y;\n       y := y + z;\n       z := z + 6;\n       c := c + 1;',
        'lia_cond': 'c <= k', 'lia_neg': 'c > k', 'lia_c_cond': 'c <= k',
        'fn_precond': 'c == 0 && c <= k',
    },
    {
        'name': 'geo1', 'type': 'svcomp',
        'c_vars':  'int z, k;\n    int x, y, c;',
        'c_init':  'z = __VERIFIER_nondet_int();\n    k = __VERIFIER_nondet_int();\n    x = 1;\n    y = z;\n    c = 1;',
        'c_cond':  'x*z - x - y + 1 + c < k',
        'c_body':  '        c = c + 1;\n        x = x * z + 1;\n        y = y * z;',
        't2_init': '      z := nondet();\n      k := nondet();\n      x := 1;\n      y := z;\n      c := 1;',
        't2_cond': 'x*z - x - y + 1 + c < k',
        't2_neg':  'x*z - x - y + 1 + c >= k',
        't2_body': '       c := c + 1;\n       x := x*z + 1;\n       y := y*z;',
        'lia_cond': 'c < k', 'lia_neg': 'c >= k', 'lia_c_cond': 'c < k',
        'fn_precond': 'c == 1 && c < k',
    },
    {
        'name': 'geo2', 'type': 'svcomp',
        'c_vars':  'int z, k;\n    int x, y, c;',
        'c_init':  'z = __VERIFIER_nondet_int();\n    k = __VERIFIER_nondet_int();\n    x = 1;\n    y = 1;\n    c = 0;',
        'c_cond':  '1 + x*z - x - z*y + c < k',
        'c_body':  '        c = c + 1;\n        x = x * z + 1;\n        y = y * z;',
        't2_init': '      z := nondet();\n      k := nondet();\n      x := 1;\n      y := 1;\n      c := 0;',
        't2_cond': '1 + x*z - x - z*y + c < k',
        't2_neg':  '1 + x*z - x - z*y + c >= k',
        't2_body': '       c := c + 1;\n       x := x*z + 1;\n       y := y*z;',
        'lia_cond': 'c < k', 'lia_neg': 'c >= k', 'lia_c_cond': 'c < k',
        'fn_precond': 'c == 0 && c < k',
    },
    {
        'name': 'geo3', 'type': 'svcomp',
        'c_vars':  'int z, a, k;\n    int x, y, c;',
        'c_init':  'z = __VERIFIER_nondet_int();\n    a = __VERIFIER_nondet_int();\n    k = __VERIFIER_nondet_int();\n    x = a;\n    y = 1;\n    c = 1;',
        'c_cond':  'z*x - x + a - a*z*y + c < k',
        'c_body':  '        c = c + 1;\n        x = x * z + a;\n        y = y * z;',
        't2_init': '      z := nondet();\n      a := nondet();\n      k := nondet();\n      x := a;\n      y := 1;\n      c := 1;',
        't2_cond': 'z*x - x + a - a*z*y + c < k',
        't2_neg':  'z*x - x + a - a*z*y + c >= k',
        't2_body': '       c := c + 1;\n       x := x*z + a;\n       y := y*z;',
        'lia_cond': 'c < k', 'lia_neg': 'c >= k', 'lia_c_cond': 'c < k',
        'fn_precond': 'c == 1 && c < k',
    },
    {
        'name': 'ps2', 'type': 'svcomp',
        'c_vars':  'int k, y, x, c;',
        'c_init':  'k = __VERIFIER_nondet_int();\n    y = 0;\n    x = 0;\n    c = 0;',
        'c_cond':  'c + (y * y) - 2 * x + y < k',
        'c_body':  '        c = c + 1;\n        y = y + 1;\n        x = y + x;',
        't2_init': '      k := nondet();\n      x := 0;\n      y := 0;\n      c := 0;',
        't2_cond': 'c + (y * y) - 2 * x + y < k',
        't2_neg':  'c + (y * y) - 2 * x + y >= k',
        't2_body': '       c := c + 1;\n       y := y + 1;\n       x := y + x;',
        'lia_cond': 'c < k', 'lia_neg': 'c >= k', 'lia_c_cond': 'c < k',
        'fn_precond': 'c == 0 && c < k',
    },
    {
        'name': 'ps3', 'type': 'svcomp',
        'c_vars':  'int k, y, x, c;',
        'c_init':  'k = __VERIFIER_nondet_int();\n    y = 0;\n    x = 0;\n    c = 0;',
        'c_cond':  'c + 6*x - 2*y*y*y - 3*y*y - y < k',
        'c_body':  '        c = c + 1;\n        y = y + 1;\n        x = y * y + x;',
        't2_init': '      k := nondet();\n      x := 0;\n      y := 0;\n      c := 0;',
        't2_cond': 'c + 6*x - 2*y*y*y - 3*y*y - y < k',
        't2_neg':  'c + 6*x - 2*y*y*y - 3*y*y - y >= k',
        't2_body': '       c := c + 1;\n       y := y + 1;\n       x := y*y + x;',
        'lia_cond': 'c < k', 'lia_neg': 'c >= k', 'lia_c_cond': 'c < k',
        'fn_precond': 'c == 0 && c < k',
    },
    {
        'name': 'ps4', 'type': 'svcomp',
        'c_vars':  'int k, y, x, c;',
        'c_init':  'k = __VERIFIER_nondet_int();\n    y = 0;\n    x = 0;\n    c = 0;',
        'c_cond':  'c + 4*x - y*y*y*y - 2*y*y*y - y*y < k',
        'c_body':  '        c = c + 1;\n        y = y + 1;\n        x = y * y * y + x;',
        't2_init': '      k := nondet();\n      x := 0;\n      y := 0;\n      c := 0;',
        't2_cond': 'c + 4*x - y*y*y*y - 2*y*y*y - y*y < k',
        't2_neg':  'c + 4*x - y*y*y*y - 2*y*y*y - y*y >= k',
        't2_body': '       c := c + 1;\n       y := y + 1;\n       x := y*y*y + x;',
        'lia_cond': 'c < k', 'lia_neg': 'c >= k', 'lia_c_cond': 'c < k',
        'fn_precond': 'c == 0 && c < k',
    },
    {
        'name': 'ps5', 'type': 'svcomp',
        'c_vars':  'int k, y, x, c;',
        'c_init':  'k = __VERIFIER_nondet_int();\n    y = 0;\n    x = 0;\n    c = 0;',
        'c_cond':  'c + 6*y*y*y*y*y + 15*y*y*y*y + 10*y*y*y - 30*x - y < k',
        'c_body':  '        c = c + 1;\n        y = y + 1;\n        x = y * y * y * y + x;',
        't2_init': '      k := nondet();\n      x := 0;\n      y := 0;\n      c := 0;',
        't2_cond': 'c + 6*y*y*y*y*y + 15*y*y*y*y + 10*y*y*y - 30*x - y < k',
        't2_neg':  'c + 6*y*y*y*y*y + 15*y*y*y*y + 10*y*y*y - 30*x - y >= k',
        't2_body': '       c := c + 1;\n       y := y + 1;\n       x := y*y*y*y + x;',
        'lia_cond': 'c < k', 'lia_neg': 'c >= k', 'lia_c_cond': 'c < k',
        'fn_precond': 'c == 0 && c < k',
    },
    {
        'name': 'ps6', 'type': 'svcomp',
        'c_vars':  'int k, y, x, c;',
        'c_init':  'k = __VERIFIER_nondet_int();\n    y = 0;\n    x = 0;\n    c = 0;',
        'c_cond':  'c + -2*y*y*y*y*y*y - 6*y*y*y*y*y - 5*y*y*y*y + y*y + 12*x < k',
        'c_body':  '        c = c + 1;\n        y = y + 1;\n        x = y * y * y * y * y + x;',
        't2_init': '      k := nondet();\n      x := 0;\n      y := 0;\n      c := 0;',
        't2_cond': 'c + -2*y*y*y*y*y*y - 6 * y*y*y*y*y - 5 * y*y*y*y + y*y + 12*x < k',
        't2_neg':  'c + -2*y*y*y*y*y*y - 6 * y*y*y*y*y - 5 * y*y*y*y + y*y + 12*x >= k',
        't2_body': '       c := c + 1;\n       y := y + 1;\n       x := y*y*y*y*y + x;',
        'lia_cond': 'c < k', 'lia_neg': 'c >= k', 'lia_c_cond': 'c < k',
        'fn_precond': 'c == 0 && c < k',
    },
    {
        'name': 'sqrt1', 'type': 'svcomp',
        'c_vars':  'int n, a, s, t, k, c;',
        'c_init':  'n = __VERIFIER_nondet_int();\n    k = __VERIFIER_nondet_int();\n    a = 0;\n    s = 1;\n    t = 1;\n    c = 0;',
        'c_cond':  't*t - 4*s + 2*t + 1 + c <= k',
        'c_body':  '        a = a + 1;\n        t = t + 2;\n        s = s + t;\n        c = c + 1;',
        't2_init': '      n := nondet();\n      k := nondet();\n      a := 0;\n      s := 1;\n      t := 1;\n      c := 0;',
        't2_cond': 't*t - 4*s + 2*t + 1 + c <= k',
        't2_neg':  't*t - 4*s + 2*t + 1 + c > k',
        't2_body': '       a := a + 1;\n       t := t + 2;\n       s := s + t;\n       c := c + 1;',
        'lia_cond': 'a <= k', 'lia_neg': 'a > k', 'lia_c_cond': 'a <= k',
        'fn_precond': 'c == 0 && c <= k',
    },
    # ---- Bresenham (loop with if/else in body) ----
    {
        'name': 'bresenham1', 'type': 'bresenham',
        'c_vars':  'int X, Y;\n    int v, x, y;\n    int c, k;',
        'c_init':  'X = __VERIFIER_nondet_int();\n    Y = __VERIFIER_nondet_int();\n    v = 2 * Y - X;\n    y = 0;\n    x = 0;\n    c = 0;\n    k = __VERIFIER_nondet_int();',
        'c_cond':  '2*Y*x - 2*X*y - X + 2*Y - v + c <= k',
        'c_body':  '        if (v < 0) {\n            v = v + 2 * Y;\n        } else {\n            v = v + 2 * (Y - X);\n            y++;\n        }\n        x++;\n        c++;',
        't2_init': '      s := nondet();\n      t := nondet();\n      v := 2*t - s;\n      y := 0;\n      x := 0;\n      c := 0;\n      k := nondet();',
        't2_cond': '2*t*x - 2*s*y - s + 2*t - v + c <= k',
        't2_neg':  '2*t*x - 2*s*y - s + 2*t - v + c > k',
        't2_br_cond':  'v < 0',
        't2_br_neg':   'v >= 0',
        't2_br_true':  '      v := v + 2*t;',
        't2_br_false': '      v := v + 2*(t - s);\n      y := y + 1;',
        't2_br_after': '      x := x + 1;\n      c := c + 1;',
        'lia_cond': 'x <= k', 'lia_neg': 'x > k', 'lia_c_cond': '0 >= c - k',
        'fn_precond': 'c == 0 && c <= k',
    },
    # ---- Multi loop programs (loop with if in body, no initial assume) ----
    {
        'name': 'square-loop', 'type': 'multi',
        'c_vars':  'int x, y;',
        'c_init':  'x = __VERIFIER_nondet_int();\n    y = __VERIFIER_nondet_int();',
        'c_cond':  'y > 0',
        'c_body':  '        if (x*x > 49) y = y - 5;\n        y--;',
        't2_init': '      x := nondet();\n      y := nondet();',
        't2_cond': 'y > 0',
        't2_neg':  'y <= 0',
        't2_in_cond': 'x*x > 49',
        't2_in_neg':  'x*x <= 49',
        't2_in_body': '      y := y - 5;',
        't2_after':   '      y := y - 1;',
        # LIA: inner condition linearized; outer loop cond stays the same
        'lia_in_cond': '(x >= 7) || (x <= -7)',
        'lia_in_neg':  '(x < 7) && (x > -7)',
        'lia_c_cond': 'y > 0',
    },
    {
        'name': 'while', 'type': 'multi',
        'c_vars':  'int x, y;',
        'c_init':  'x = __VERIFIER_nondet_int();\n    y = __VERIFIER_nondet_int();',
        'c_cond':  'y > 0',
        'c_body':  '        if (x*x - 2*x >= 63) y = y - 2;\n        y--;',
        't2_init': '      x := nondet();\n      y := nondet();',
        't2_cond': 'y > 0',
        't2_neg':  'y <= 0',
        't2_in_cond': 'x*x - 2*x >= 63',
        't2_in_neg':  'x*x - 2*x < 63',
        't2_in_body': '      y := y - 2;',
        't2_after':   '      y := y - 1;',
        'lia_in_cond': '(x>=9) || (x<=-7)',
        'lia_in_neg':  '(x<9) && (x>7)',
        'lia_c_cond': 'y > 0',
    },
    # ---- Simple loop (no if in body, no initial assume) ----
    {
        'name': 'while-cubic', 'type': 'simple',
        'c_vars':  'int y;',
        'c_init':  'y = __VERIFIER_nondet_int();',
        'c_cond':  'y*y*y <= 64 && y*y >= 1',
        'c_body':  '        y++;',
        't2_init': '      y := nondet();',
        't2_cond': 'y*y*y<=64 && y*y >= 1',
        't2_neg':  'y*y*y>64 || y*y < 1',
        't2_body': '       y := y + 1;',
        'lia_cond': 'y <= 4 && (y>=1 || y<=-1)',
        'lia_neg':  'y>4 || (y<1 && y > -1)',
        'lia_c_cond': 'y <= 4 && (y >= 1 || y <= -1)',
    },
    # ---- If-only programs (no loop) ----
    {
        'name': 'if', 'type': 'if_only',
        'c_vars':  'int x;',
        'c_init':  'x = __VERIFIER_nondet_int();',
        'c_cond':  'x*x == 36',
        't2_init': '      x := nondet();',
        't2_cond': 'x*x == 36',
        't2_neg':  'x*x != 36',
        'lia_cond': '(x<= 6 && x>=6) || (x<= -6 && x>=-6)',
        'lia_neg':  'x < -6 || (-6<x && x<6) || x>6',
        'lia_c_cond': '(x <= 6 && x >= 6) || (x <= -6 && x >= -6)',
    },
    {
        'name': 'if-cubic', 'type': 'if_only',
        'c_vars':  'int x;',
        'c_init':  'x = __VERIFIER_nondet_int();',
        'c_cond':  'x*x*x == 8',
        't2_init': '      x := nondet();',
        't2_cond': 'x*x*x == 8',
        't2_neg':  'x*x*x != 8',
        'lia_cond': 'x<=2 && x>= 2',
        'lia_neg':  'x>2 || x<2',
        'lia_c_cond': 'x <= 2 && x >= 2',
    },
]


###############################################################################
# C Code Generation
###############################################################################

def gen_c(prog, prop, version):
    """Generate C file content."""
    pv = prop[version]
    ctl = prop['t2']
    cpat = prop['c_pat']
    ptype = prog['type']

    lines = []
    lines.append('extern int __VERIFIER_nondet_int(void);')
    lines.append('')
    lines.append(f'//CTL {ctl}')
    lines.append('')
    lines.append('int main() {{')

    # Variable declarations
    lines.append(f'    {prog["c_vars"]}')
    lines.append(f'    {prog["c_init"]}')

    if cpat == 'B':
        lines.append('    int nd;')

    lines.append('')
    lines.append('    int p;')
    lines.append(f'    p = {pv["p_init"]};')
    lines.append('')

    if ptype == 'if_only':
        # If-only programs
        if cpat == 'B':
            # No p in branches, nd tail after
            lines.append(f'    if ({prog["c_cond"]}) {{')
            lines.append(f'    }} else {{')
            lines.append(f'    }}')
            lines.append('')
            lines.append('    while(1) {{')
            lines.append('        nd = __VERIFIER_nondet_int();')
            lines.append(f'        if (nd > 0)')
            lines.append(f'            p = {pv["p_tail1"]};')
            lines.append(f'        else')
            lines.append(f'            p = {pv["p_tail2"]};')
            lines.append('    }}')
        else:
            # Pattern A or C: p in branches + exit
            lines.append(f'    if ({prog["c_cond"]}) {{')
            lines.append(f'        p = {pv["p_loop"]};')
            lines.append(f'    }} else {{')
            lines.append(f'        p = {pv["p_loop"]};')
            lines.append(f'    }}')
            lines.append(f'    p = {pv["p_exit"]};')
            if cpat == 'C':
                lines.append(f'    while(1) {{ p = {pv["p_exit"]}; }}')
    else:
        # Loop programs
        if cpat == 'B':
            # No p in loop body, nd tail after
            lines.append(f'    while ({prog["c_cond"]}) {{')
            lines.append(prog['c_body'])
            lines.append('    }}')
            lines.append('')
            lines.append('    while(1) {{')
            lines.append('        nd = __VERIFIER_nondet_int();')
            lines.append(f'        if (nd > 0)')
            lines.append(f'            p = {pv["p_tail1"]};')
            lines.append(f'        else')
            lines.append(f'            p = {pv["p_tail2"]};')
            lines.append('    }}')
        else:
            # Pattern A or C: p in loop body + exit
            lines.append(f'    while ({prog["c_cond"]}) {{')
            lines.append(prog['c_body'])
            lines.append(f'        p = {pv["p_loop"]};')
            lines.append('    }}')
            lines.append(f'    p = {pv["p_exit"]};')
            if cpat == 'C':
                lines.append(f'    while(1) {{ p = {pv["p_exit"]}; }}')

    lines.append('    return 0;')
    lines.append('}}')
    lines.append('')

    # Un-escape the double braces (we used {{ and }} for literal braces in format strings,
    # but here we're building lines directly, not using .format())
    # Actually we DON'T need format - just join and return
    return '\n'.join(lines).replace('{{', '{').replace('}}', '}')


###############################################################################
# FuncTion C Code Generation (_fn.c)
###############################################################################

def gen_fn_c(prog, prop, version):
    """Generate FuncTion-format C file content."""
    pv = prop[version]
    func_prop = prop['func']
    cpat = prop['c_pat']
    ptype = prog['type']

    LB, RB = '{', '}'
    lines = []
    lines.append('// extern int __VERIFIER_nondet_int(void);')
    lines.append('')
    lines.append(f'//CTL {func_prop}')
    lines.append('')

    fn_precond = prog.get('fn_precond')
    if fn_precond:
        lines.append(f'// ARGS: -precondition "{fn_precond}" -domain polyhedra')
    else:
        lines.append('// ARGS: -domain polyhedra')
    lines.append('')
    lines.append(f'int main() {LB}')

    c_vars = prog['c_vars']
    c_init = prog['c_init'].replace('__VERIFIER_nondet_int()', '?')
    lines.append(f'    {c_vars}')
    lines.append(f'    {c_init}')

    if cpat == 'B':
        lines.append('    int nd;')

    lines.append('')
    lines.append('    int p;')
    lines.append(f'    p = {pv["p_init"]};')
    lines.append('')

    if ptype == 'if_only':
        if cpat == 'B':
            lines.append(f'    if ({prog["c_cond"]}) {LB}')
            lines.append(f'    {RB} else {LB}')
            lines.append(f'    {RB}')
            lines.append('')
            lines.append(f'    while(1) {LB}')
            lines.append('        nd = ?;')
            lines.append(f'        if (nd > 0)')
            lines.append(f'            p = {pv["p_tail1"]};')
            lines.append(f'        else')
            lines.append(f'            p = {pv["p_tail2"]};')
            lines.append(f'    {RB}')
        else:
            lines.append(f'    if ({prog["c_cond"]}) {LB}')
            lines.append(f'        p = {pv["p_loop"]};')
            lines.append(f'    {RB} else {LB}')
            lines.append(f'        p = {pv["p_loop"]};')
            lines.append(f'    {RB}')
            lines.append(f'    p = {pv["p_exit"]};')
            if cpat == 'C':
                lines.append(f'    while(1) {LB} p = {pv["p_exit"]}; {RB}')
    else:
        fn_body = prog['c_body'].replace('__VERIFIER_nondet_int()', '?')
        if cpat == 'B':
            lines.append(f'    while ({prog["c_cond"]}) {LB}')
            lines.append(fn_body)
            lines.append(f'    {RB}')
            lines.append('')
            lines.append(f'    while(1) {LB}')
            lines.append('        nd = ?;')
            lines.append(f'        if (nd > 0)')
            lines.append(f'            p = {pv["p_tail1"]};')
            lines.append(f'        else')
            lines.append(f'            p = {pv["p_tail2"]};')
            lines.append(f'    {RB}')
        else:
            lines.append(f'    while ({prog["c_cond"]}) {LB}')
            lines.append(fn_body)
            lines.append(f'        p = {pv["p_loop"]};')
            lines.append(f'    {RB}')
            lines.append(f'    p = {pv["p_exit"]};')
            if cpat == 'C':
                lines.append(f'    while(1) {LB} p = {pv["p_exit"]}; {RB}')

    lines.append('    return 0;')
    lines.append(RB)
    lines.append('')

    return '\n'.join(lines)


###############################################################################
# T2 Code Generation
###############################################################################

def gen_t2_svcomp(prog, prop, version):
    """T2 for svcomp standard loop programs (initial assume, 3-state loop)."""
    pv = prop[version]
    end = prop['t2_end']
    is_nd = (end == 'nd')

    s = f'START: 1;\n\n'
    s += f'FROM: 1;\n'
    s += prog['t2_init'] + '\n'
    s += f'      p := {pv["p_init"]};\n'
    s += f'      assume({prog["t2_cond"]});\n'
    s += f'TO: 2;\n\n'

    if is_nd:
        # Pattern B: no p in loop
        s += f'FROM: 2;\n'
        s += f'      assume({prog["t2_cond"]});\n'
        s += f'TO: 3;\n\n'
        s += f'FROM: 3;\n'
        s += prog['t2_body'] + '\n'
        s += f'TO: 2;\n\n'
        s += f'FROM: 2;\n'
        s += f'      assume({prog["t2_neg"]});\n'
        s += f'TO: 4;\n\n'
        # ND tail
        s += f'FROM: 4;\n'
        s += f'      nd := nondet();\n'
        s += f'TO: 5;\n\n'
        s += f'FROM: 5;\n'
        s += f'      assume(nd > 0);\n'
        s += f'TO: 6;\n\n'
        s += f'FROM: 6;\n'
        s += f'      p := {pv["p_tail1"]};\n'
        s += f'TO: 4;\n\n'
        s += f'FROM: 5;\n'
        s += f'      assume(nd <= 0);\n'
        s += f'TO: 7;\n\n'
        s += f'FROM: 7;\n'
        s += f'      p := {pv["p_tail2"]};\n'
        s += f'TO: 4;\n'
    else:
        # Pattern A/C: p in loop
        s += f'FROM: 2;\n'
        s += f'      assume({prog["t2_cond"]});\n'
        s += f'      p := {pv["p_loop"]};\n'
        s += f'TO: 3;\n\n'
        s += f'FROM: 3;\n'
        s += prog['t2_body'] + '\n'
        s += f'TO: 2;\n\n'
        s += f'FROM: 2;\n'
        s += f'      assume({prog["t2_neg"]});\n'
        s += f'TO: 4;\n\n'
        s += f'FROM: 4;\n'
        s += f'      p := {pv["p_exit"]};\n'
        s += f'TO: 5;\n'

        if end in ('self',):
            s += f'\nFROM: 5;\n'
            s += f'      assume(0 <= 0);\n'
            s += f'TO: 5;\n'

    return s


def gen_t2_bresenham(prog, prop, version):
    """T2 for bresenham (loop with if/else branch, initial assume)."""
    pv = prop[version]
    end = prop['t2_end']
    is_nd = (end == 'nd')

    s = f'START: 1;\n\n'
    s += f'FROM: 1;\n'
    s += prog['t2_init'] + '\n'
    s += f'      p := {pv["p_init"]};\n'
    s += f'      assume({prog["t2_cond"]});\n'
    s += f'TO: 2;\n\n'

    if is_nd:
        # Pattern B: no p in loop
        s += f'FROM: 2;\n'
        s += f'      assume({prog["t2_cond"]});\n'
        s += f'TO: 3;\n\n'
    else:
        s += f'FROM: 2;\n'
        s += f'      assume({prog["t2_cond"]});\n'
        s += f'      p := {pv["p_loop"]};\n'
        s += f'TO: 3;\n\n'

    # If/else branch in loop body
    s += f'FROM: 3;\n'
    s += f'      assume({prog["t2_br_cond"]});\n'
    s += prog['t2_br_true'] + '\n'
    s += f'TO: 4;\n\n'

    s += f'FROM: 3;\n'
    s += f'      assume({prog["t2_br_neg"]});\n'
    s += prog['t2_br_false'] + '\n'
    s += f'TO: 4;\n\n'

    s += f'FROM: 4;\n'
    s += prog['t2_br_after'] + '\n'
    s += f'TO: 2;\n\n'

    # Exit
    s += f'FROM: 2;\n'
    s += f'      assume({prog["t2_neg"]});\n'

    if is_nd:
        s += f'TO: 5;\n\n'
        # ND tail
        s += f'FROM: 5;\n'
        s += f'      nd := nondet();\n'
        s += f'TO: 6;\n\n'
        s += f'FROM: 6;\n'
        s += f'      assume(nd > 0);\n'
        s += f'TO: 7;\n\n'
        s += f'FROM: 7;\n'
        s += f'      p := {pv["p_tail1"]};\n'
        s += f'TO: 5;\n\n'
        s += f'FROM: 6;\n'
        s += f'      assume(nd <= 0);\n'
        s += f'TO: 8;\n\n'
        s += f'FROM: 8;\n'
        s += f'      p := {pv["p_tail2"]};\n'
        s += f'TO: 5;\n'
    else:
        s += f'TO: 5;\n\n'
        s += f'FROM: 5;\n'
        s += f'      p := {pv["p_exit"]};\n'
        s += f'TO: 6;\n'

        if end in ('self',):
            s += f'\nFROM: 6;\n'
            s += f'      assume(0 <= 0);\n'
            s += f'TO: 6;\n'

    return s


def gen_t2_multi(prog, prop, version):
    """T2 for multi loop programs (y>0, if in body, no initial assume)."""
    pv = prop[version]
    end = prop['t2_end']
    is_nd = (end == 'nd')

    s = f'START: 1;\n\n'
    s += f'FROM: 1;\n'
    s += prog['t2_init'] + '\n'
    s += f'      p := {pv["p_init"]};\n'
    s += f'TO: 2;\n\n'

    # Loop head
    s += f'FROM: 2;\n'
    s += f'      assume({prog["t2_cond"]});\n'
    s += f'TO: 3;\n\n'

    # If/else in loop body
    s += f'FROM: 3;\n'
    s += f'      assume({prog["t2_in_cond"]});\n'
    s += prog['t2_in_body'] + '\n'
    s += f'TO: 4;\n\n'

    s += f'FROM: 3;\n'
    s += f'      assume({prog["t2_in_neg"]});\n'
    s += f'TO: 4;\n\n'

    if is_nd:
        # Pattern B: no p in loop body
        s += f'FROM: 4;\n'
        s += prog['t2_after'] + '\n'
        s += f'TO: 2;\n\n'
        # Loop exit
        s += f'FROM: 2;\n'
        s += f'      assume({prog["t2_neg"]});\n'
        s += f'TO: 5;\n\n'
        # ND tail
        s += f'FROM: 5;\n'
        s += f'      nd := nondet();\n'
        s += f'TO: 6;\n\n'
        s += f'FROM: 6;\n'
        s += f'      assume(nd > 0);\n'
        s += f'TO: 7;\n\n'
        s += f'FROM: 7;\n'
        s += f'      p := {pv["p_tail1"]};\n'
        s += f'TO: 5;\n\n'
        s += f'FROM: 6;\n'
        s += f'      assume(nd <= 0);\n'
        s += f'TO: 8;\n\n'
        s += f'FROM: 8;\n'
        s += f'      p := {pv["p_tail2"]};\n'
        s += f'TO: 5;\n'
    else:
        # Pattern A/C: p in loop body
        s += f'FROM: 4;\n'
        s += prog['t2_after'] + '\n'
        s += f'      p := {pv["p_loop"]};\n'
        s += f'TO: 2;\n\n'
        # Loop exit
        s += f'FROM: 2;\n'
        s += f'      assume({prog["t2_neg"]});\n'
        s += f'TO: 5;\n\n'
        s += f'FROM: 5;\n'
        s += f'      p := {pv["p_exit"]};\n'
        s += f'TO: 6;\n'

        if end in ('self',):
            s += f'\nFROM: 6;\n'
            s += f'      assume(0 <= 0);\n'
            s += f'TO: 6;\n'

    return s


def gen_t2_simple(prog, prop, version):
    """T2 for simple loop programs (no if in body, no initial assume)."""
    pv = prop[version]
    end = prop['t2_end']
    is_nd = (end == 'nd')

    s = f'START: 1;\n\n'
    s += f'FROM: 1;\n'
    s += prog['t2_init'] + '\n'
    s += f'      p := {pv["p_init"]};\n'
    s += f'TO: 2;\n\n'

    if is_nd:
        s += f'FROM: 2;\n'
        s += f'      assume({prog["t2_cond"]});\n'
        s += f'TO: 3;\n\n'
        s += f'FROM: 3;\n'
        s += prog['t2_body'] + '\n'
        s += f'TO: 2;\n\n'
        # Loop exit
        s += f'FROM: 2;\n'
        s += f'      assume({prog["t2_neg"]});\n'
        s += f'TO: 4;\n\n'
        # ND tail
        s += f'FROM: 4;\n'
        s += f'      nd := nondet();\n'
        s += f'TO: 5;\n\n'
        s += f'FROM: 5;\n'
        s += f'      assume(nd > 0);\n'
        s += f'TO: 6;\n\n'
        s += f'FROM: 6;\n'
        s += f'      p := {pv["p_tail1"]};\n'
        s += f'TO: 4;\n\n'
        s += f'FROM: 5;\n'
        s += f'      assume(nd <= 0);\n'
        s += f'TO: 7;\n\n'
        s += f'FROM: 7;\n'
        s += f'      p := {pv["p_tail2"]};\n'
        s += f'TO: 4;\n'
    else:
        s += f'FROM: 2;\n'
        s += f'      assume({prog["t2_cond"]});\n'
        s += f'TO: 3;\n\n'
        s += f'FROM: 3;\n'
        s += prog['t2_body'] + '\n'
        s += f'      p := {pv["p_loop"]};\n'
        s += f'TO: 2;\n\n'
        # Loop exit
        s += f'FROM: 2;\n'
        s += f'      assume({prog["t2_neg"]});\n'
        s += f'TO: 4;\n\n'
        s += f'FROM: 4;\n'
        s += f'      p := {pv["p_exit"]};\n'
        s += f'TO: 5;\n'

        if end in ('self',):
            s += f'\nFROM: 5;\n'
            s += f'      assume(0 <= 0);\n'
            s += f'TO: 5;\n'

    return s


def gen_t2_if_only(prog, prop, version):
    """T2 for if-only programs (no loop, just if/else condition)."""
    pv = prop[version]
    end = prop['t2_end']
    is_nd = (end == 'nd')

    s = f'START: 1;\n\n'
    s += f'FROM: 1;\n'
    s += prog['t2_init'] + '\n'
    s += f'      p := {pv["p_init"]};\n'
    s += f'TO: 2;\n\n'

    if is_nd:
        # Both branches go to state 3, then nd tail
        s += f'FROM: 2;\n'
        s += f'      assume({prog["t2_cond"]});\n'
        s += f'TO: 3;\n\n'
        s += f'FROM: 2;\n'
        s += f'      assume({prog["t2_neg"]});\n'
        s += f'TO: 3;\n\n'
        # ND tail
        s += f'FROM: 3;\n'
        s += f'      nd := nondet();\n'
        s += f'TO: 4;\n\n'
        s += f'FROM: 4;\n'
        s += f'      assume(nd > 0);\n'
        s += f'TO: 5;\n\n'
        s += f'FROM: 5;\n'
        s += f'      p := {pv["p_tail1"]};\n'
        s += f'TO: 3;\n\n'
        s += f'FROM: 4;\n'
        s += f'      assume(nd <= 0);\n'
        s += f'TO: 6;\n\n'
        s += f'FROM: 6;\n'
        s += f'      p := {pv["p_tail2"]};\n'
        s += f'TO: 3;\n'
    else:
        # Both branches set p_loop, then exit with p_exit
        s += f'FROM: 2;\n'
        s += f'      assume({prog["t2_cond"]});\n'
        s += f'      p := {pv["p_loop"]};\n'
        s += f'TO: 3;\n\n'
        s += f'FROM: 2;\n'
        s += f'      assume({prog["t2_neg"]});\n'
        s += f'      p := {pv["p_loop"]};\n'
        s += f'TO: 3;\n\n'
        s += f'FROM: 3;\n'
        s += f'      p := {pv["p_exit"]};\n'
        s += f'TO: 4;\n'

        if end in ('self',):
            s += f'\nFROM: 4;\n'
            s += f'      assume(0 <= 0);\n'
            s += f'TO: 4;\n'

    return s


def gen_t2(prog, prop, version):
    """Dispatch to appropriate T2 generator based on program type."""
    ptype = prog['type']
    if ptype == 'svcomp':
        return gen_t2_svcomp(prog, prop, version)
    elif ptype == 'bresenham':
        return gen_t2_bresenham(prog, prop, version)
    elif ptype == 'multi':
        return gen_t2_multi(prog, prop, version)
    elif ptype == 'simple':
        return gen_t2_simple(prog, prop, version)
    elif ptype == 'if_only':
        return gen_t2_if_only(prog, prop, version)
    else:
        raise ValueError(f"Unknown program type: {ptype}")


def make_lia_prog(prog):
    """Create a LIA version of a program by replacing NLA conditions with linear ones."""
    import copy
    lia = copy.deepcopy(prog)
    ptype = prog['type']

    if ptype in ('svcomp', 'bresenham'):
        # Replace loop condition with LIA version
        lia['t2_cond'] = prog['lia_cond']
        lia['t2_neg'] = prog['lia_neg']
        lia['c_cond'] = prog['lia_c_cond']
    elif ptype == 'multi':
        # Replace inner if condition with LIA version; outer loop stays
        lia['t2_in_cond'] = prog['lia_in_cond']
        lia['t2_in_neg'] = prog['lia_in_neg']
        # C body: replace the NLA inner condition
        if prog['name'] == 'square-loop':
            lia['c_body'] = '        if ((x >= 7) || (x <= -7)) y = y - 5;\n        y--;'
            lia['c_cond'] = prog['lia_c_cond']
        elif prog['name'] == 'while':
            lia['c_body'] = '        if ((x >= 9) || (x <= -7)) y = y - 2;\n        y--;'
            lia['c_cond'] = prog['lia_c_cond']
    elif ptype == 'simple':
        lia['t2_cond'] = prog['lia_cond']
        lia['t2_neg'] = prog['lia_neg']
        lia['c_cond'] = prog['lia_c_cond']
    elif ptype == 'if_only':
        lia['t2_cond'] = prog['lia_cond']
        lia['t2_neg'] = prog['lia_neg']
        lia['c_cond'] = prog['lia_c_cond']

    return lia


###############################################################################
# Property file generation
###############################################################################

def gen_prop(prop):
    return f"t2: {prop['t2']}\nfunction: {prop['func']}\ncoar: \n"


###############################################################################
# Main
###############################################################################

def main():
    os.makedirs(OUT, exist_ok=True)
    os.makedirs(PROP_DIR, exist_ok=True)

    c_count = 0
    t2_count = 0
    lia_c_count = 0
    lia_t2_count = 0
    fn_count = 0
    lia_fn_count = 0

    # Write .prop files
    for prop in PROPS:
        fn = os.path.join(PROP_DIR, f"{prop['id']}-nla.prop")
        with open(fn, 'w') as f:
            f.write(gen_prop(prop))

    # Generate all benchmark files
    for prog in PROGRAMS:
        # Create LIA version of program
        lia_prog = make_lia_prog(prog)

        for prop in PROPS:
            for version in ('valid', 'invalid'):
                basename = f"{prop['id']}-nla-{prog['name']}-{version}"

                # NLA C file
                c_fn = os.path.join(OUT, f"{basename}.c")
                with open(c_fn, 'w') as f:
                    f.write(gen_c(prog, prop, version))
                c_count += 1

                # NLA T2 file
                t2_fn = os.path.join(OUT, f"{basename}.t2")
                with open(t2_fn, 'w') as f:
                    f.write(gen_t2(prog, prop, version))
                t2_count += 1

                # LIA C file (linearized conditions)
                lia_c_fn = os.path.join(OUT, f"{basename}_lia.c")
                with open(lia_c_fn, 'w') as f:
                    f.write(gen_c(lia_prog, prop, version))
                lia_c_count += 1

                # LIA T2 file (linearized conditions)
                lia_t2_fn = os.path.join(OUT, f"{basename}_lia.t2")
                with open(lia_t2_fn, 'w') as f:
                    f.write(gen_t2(lia_prog, prop, version))
                lia_t2_count += 1

                # NLA FuncTion C file
                fn_c_fn = os.path.join(OUT, f"{basename}_fn.c")
                with open(fn_c_fn, 'w') as f:
                    f.write(gen_fn_c(prog, prop, version))
                fn_count += 1

                # LIA FuncTion C file
                lia_fn_c_fn = os.path.join(OUT, f"{basename}_lia_fn.c")
                with open(lia_fn_c_fn, 'w') as f:
                    f.write(gen_fn_c(lia_prog, prop, version))
                lia_fn_count += 1

    total = c_count + t2_count + lia_c_count + lia_t2_count + fn_count + lia_fn_count + len(PROPS)
    print(f"Generated {c_count} NLA C, {t2_count} NLA T2, "
          f"{lia_c_count} LIA C, {lia_t2_count} LIA T2, "
          f"{fn_count} NLA FN, {lia_fn_count} LIA FN, {len(PROPS)} prop files")
    print(f"Total: {total} files in {OUT}")


if __name__ == '__main__':
    main()
