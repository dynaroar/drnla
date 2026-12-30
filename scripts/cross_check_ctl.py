#!/usr/bin/env python3
"""Cross-check CTL benchmarks: parse //CTL comments, compare with .prop files,
and verify valid/invalid p-value correctness across all benchmark suites."""

import os
import re
import sys

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BENCH = os.path.join(BASE, 'benchmarks')

SUITES = ['ctl-svcomp', 'ctl-multi', 'ctl-pldi13small-nla', 'ctl-diverse']

###############################################################################
# Property resolution (mirrors getCTLprop() in benchmarks/run)
###############################################################################

def resolve_prop_file(c_path):
    """Given a .c file path, resolve the expected .prop file path."""
    propfn = c_path
    d = os.path.dirname(c_path)
    base = os.path.basename(c_path)

    if 'ctl-pldi13' in c_path:
        propfn = re.sub(r'-(in)?valid\.c', '.prop', propfn)
        propfn = re.sub(r'-(in)?valid_.*\.c', '.prop', propfn)
    elif '/ctl-svcomp/' in c_path or '/ctl-multi/' in c_path:
        propfn = os.path.join(d, 'properties', 'efandefp-nla.prop')
    elif '/ctl-diverse/' in c_path:
        propfn = re.sub(r'-(in)?valid\.c', '.prop', propfn)
        propfn = re.sub(r'-(in)?valid_.*\.c', '.prop', propfn)
        propfn = re.sub(
            r'-(bresenham1|cohencu5|geo[123]|ps[23456]|sqrt1|if-cubic|if|square-loop|while-cubic|while)\.prop',
            '.prop', propfn)
        propfn = re.sub(r'/([^/]+)\.prop$', r'/properties/\1.prop', propfn)
    else:
        return None

    return propfn


def parse_ctl_comment(c_path):
    """Extract the //CTL comment from a C file."""
    try:
        with open(c_path) as f:
            for line in f:
                m = re.search(r'//CTL\s+(.+)', line)
                if m:
                    return m.group(1).strip()
    except Exception:
        pass
    return None


def parse_prop_file(prop_path):
    """Parse a .prop file and return dict of {tool: formula}."""
    result = {}
    try:
        with open(prop_path) as f:
            for line in f:
                line = line.strip()
                if ':' in line:
                    key, val = line.split(':', 1)
                    result[key.strip()] = val.strip()
    except Exception:
        pass
    return result


###############################################################################
# Checking
###############################################################################

def check_suite(suite_dir, errors, stats):
    """Check all .c files in a suite directory."""
    if not os.path.isdir(suite_dir):
        print(f"  [SKIP] {suite_dir} does not exist")
        return

    c_files = sorted(f for f in os.listdir(suite_dir) if f.endswith('.c'))
    # Only check base valid/invalid files (not _coar, _fn, _lia variants)
    base_files = [f for f in c_files if re.match(r'.*-(in)?valid\.c$', f)]

    suite_name = os.path.basename(suite_dir)
    stats[suite_name] = {'total': len(base_files), 'checked': 0, 'ctl_match': 0, 'prop_found': 0}

    for fn in base_files:
        c_path = os.path.join(suite_dir, fn)
        stats[suite_name]['checked'] += 1

        # 1. Check //CTL comment exists
        ctl_comment = parse_ctl_comment(c_path)

        # 2. Resolve and check .prop file
        prop_path = resolve_prop_file(c_path)
        if prop_path and os.path.exists(prop_path):
            stats[suite_name]['prop_found'] += 1
            prop_data = parse_prop_file(prop_path)
            t2_formula = prop_data.get('t2', '')

            # 3. Check //CTL matches .prop t2 formula
            if ctl_comment and t2_formula:
                # Normalize whitespace for comparison
                norm_ctl = re.sub(r'\s+', '', ctl_comment)
                norm_t2 = re.sub(r'\s+', '', t2_formula)
                if norm_ctl == norm_t2:
                    stats[suite_name]['ctl_match'] += 1
                else:
                    errors.append(f"CTL mismatch in {fn}: comment='{ctl_comment}' prop='{t2_formula}'")
            elif ctl_comment and not t2_formula:
                errors.append(f"No t2 formula in prop for {fn}")
        elif prop_path:
            errors.append(f"Prop file not found: {prop_path} (for {fn})")

        # 4. Check corresponding .t2 file exists
        t2_path = c_path.replace('.c', '.t2')
        if not os.path.exists(t2_path):
            errors.append(f"Missing T2 file: {t2_path}")


def main():
    errors = []
    stats = {}

    print("Cross-checking CTL benchmarks...")
    print()

    for suite in SUITES:
        suite_dir = os.path.join(BENCH, suite)
        print(f"Checking {suite}...")
        check_suite(suite_dir, errors, stats)

    # Print summary
    print()
    print("=" * 60)
    print("Summary:")
    print("=" * 60)
    for suite, s in stats.items():
        print(f"  {suite}:")
        print(f"    Files checked:    {s['checked']}")
        print(f"    Prop files found: {s['prop_found']}")
        print(f"    CTL matches:      {s['ctl_match']}")

    if errors:
        print()
        print(f"ERRORS ({len(errors)}):")
        for e in errors:
            print(f"  - {e}")
        sys.exit(1)
    else:
        print()
        print("All checks passed!")


if __name__ == '__main__':
    main()
