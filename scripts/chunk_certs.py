#!/usr/bin/env python3
"""
Chunk pure-kernel `by decide +kernel` certificate trees into small independent
sub-theorems (<= MAX_CHUNK_PTS grid points each, ~6-10s & < 60 MB RAM per kernel call)
combined in O(1) via DualSmale.TreeCombine, and shard large Stage 3 modules into
balanced parallel Lean files (<= MAX_FILE_PTS grid points each) for 10-core Lake builds.

Preserves all public theorem & def names (`stage1cTree`, `stage1c_cert`, `stage2Tree`,
`stage2_cert`, `stage3Tree0..15`, `stage3_cert_0..15`) identically!
"""

import os, re, sys

LEAN_DIR = "/Users/ivanbesevic/Documents/work/dual-smale-n8-v2/lean/DualSmale"
GRID_PTS = {0: 16, 1: 32, 2: 64, 3: 128, 4: 256}
MAX_CHUNK_PTS = 1200   # ~15-25 leaves per `by decide +kernel` -> ~8s & tiny RAM!
MAX_FILE_PTS  = 34000  # ~4 min per shard on 1 core -> balanced 10-core build!

# ---------------------------------------------------------------------------
# Generic S-expression parser for Stage1cTree and TwoVarTree
# ---------------------------------------------------------------------------
TOKEN_RE = re.compile(r'\(|\)|⟨[^⟩]*⟩|\.[A-Za-z0-9_]+|-?\d+')

def tokenize(s: str):
    return TOKEN_RE.findall(s)

def parse_expr(toks, i):
    if toks[i] == '(':
        i += 1
        head = toks[i]
        i += 1
        args = []
        while toks[i] != ')':
            node, i = parse_expr(toks, i)
            args.append(node)
        return (head, args), i + 1
    else:
        return (toks[i], []), i + 1

def expr_to_str(node):
    head, args = node
    if not args:
        return head
    return "(" + head + " " + " ".join(expr_to_str(a) for a in args) + ")"

def expr_pts(node):
    head, args = node
    if head == '.leaf':
        g = int(args[-1][0])
        return GRID_PTS[g]
    return sum(expr_pts(a) for a in args)

def expr_leaves(node):
    head, args = node
    if head == '.leaf':
        return 1
    return sum(expr_leaves(a) for a in args)

# ---------------------------------------------------------------------------
# Stage 1c chunker
# ---------------------------------------------------------------------------
def chunk_s1c_tree(node, x, y, hx, hy, prefix, lines, counter):
    """Returns (def_expr_str, thm_expr_str) where def_expr_str has type Stage1cTree
       and thm_expr_str proves `checkStage1cTree x y hx hy <def_expr> = true`."""
    pts = expr_pts(node)
    head, args = node
    if pts <= MAX_CHUNK_PTS or head not in ('.splitX', '.splitY'):
        k = counter[0]; counter[0] += 1
        dname = f"{prefix}_t{k}"
        tname = f"{prefix}_c{k}"
        lines.append(f"private def {dname} : Stage1cTree := {expr_to_str(node)}")
        lines.append(f"private theorem {tname} : checkStage1cTree ({x}) ({y}) ({hx}) ({hy}) {dname} = true := by decide +kernel")
        return dname, tname
    if head == '.splitX':
        nh = hx // 2
        ld, lt = chunk_s1c_tree(args[0], x - nh, y, nh, hy, prefix, lines, counter)
        rd, rt = chunk_s1c_tree(args[1], x + nh, y, nh, hy, prefix, lines, counter)
        k = counter[0]; counter[0] += 1
        dname = f"{prefix}_t{k}"
        tname = f"{prefix}_c{k}"
        lines.append(f"private def {dname} : Stage1cTree := .splitX {ld} {rd}")
        lines.append(f"private theorem {tname} : checkStage1cTree ({x}) ({y}) ({hx}) ({hy}) {dname} = true := combine_s1c_splitX (by decide) {lt} {rt}")
        return dname, tname
    else:
        nh = hy // 2
        ld, lt = chunk_s1c_tree(args[0], x, y - nh, hx, nh, prefix, lines, counter)
        rd, rt = chunk_s1c_tree(args[1], x, y + nh, hx, nh, prefix, lines, counter)
        k = counter[0]; counter[0] += 1
        dname = f"{prefix}_t{k}"
        tname = f"{prefix}_c{k}"
        lines.append(f"private def {dname} : Stage1cTree := .splitY {ld} {rd}")
        lines.append(f"private theorem {tname} : checkStage1cTree ({x}) ({y}) ({hx}) ({hy}) {dname} = true := combine_s1c_splitY (by decide) {lt} {rt}")
        return dname, tname

# ---------------------------------------------------------------------------
# TwoVarTree chunker (supports optional multi-file splitting!)
# ---------------------------------------------------------------------------
SPLIT_META = {
    '.splitX2': ('combine_splitX2', lambda b: ((b[0]-b[2]//2, b[1], b[2]//2, b[3], b[4], b[5], b[6], b[7]),
                                               (b[0]+b[2]//2, b[1], b[2]//2, b[3], b[4], b[5], b[6], b[7]))),
    '.splitY2': ('combine_splitY2', lambda b: ((b[0], b[1]-b[3]//2, b[2], b[3]//2, b[4], b[5], b[6], b[7]),
                                               (b[0], b[1]+b[3]//2, b[2], b[3]//2, b[4], b[5], b[6], b[7]))),
    '.splitX3': ('combine_splitX3', lambda b: ((b[0], b[1], b[2], b[3], b[4]-b[6]//2, b[5], b[6]//2, b[7]),
                                               (b[0], b[1], b[2], b[3], b[4]+b[6]//2, b[5], b[6]//2, b[7]))),
    '.splitY3': ('combine_splitY3', lambda b: ((b[0], b[1], b[2], b[3], b[4], b[5]-b[7]//2, b[6], b[7]//2),
                                               (b[0], b[1], b[2], b[3], b[4], b[5]+b[7]//2, b[6], b[7]//2))),
}

def box_str(b, neg_y3):
    return " ".join(f"({v})" for v in b) + (" true" if neg_y3 else " false")

def chunk_twovar_in_file(node, box, neg_y3, prefix, lines, counter, max_pts=MAX_CHUNK_PTS):
    pts = expr_pts(node)
    head, args = node
    if pts <= max_pts or head not in SPLIT_META:
        k = counter[0]; counter[0] += 1
        dname = f"{prefix}_t{k}"
        tname = f"{prefix}_c{k}"
        lines.append(f"private def {dname} : TwoVarTree := {expr_to_str(node)}")
        lines.append(f"private theorem {tname} : checkTwoVarTree {box_str(box, neg_y3)} {dname} = true := by decide +kernel")
        return dname, tname
    comb, split_fn = SPLIT_META[head]
    bl, br = split_fn(box)
    ld, lt = chunk_twovar_in_file(args[0], bl, neg_y3, prefix, lines, counter, max_pts)
    rd, rt = chunk_twovar_in_file(args[1], br, neg_y3, prefix, lines, counter, max_pts)
    k = counter[0]; counter[0] += 1
    dname = f"{prefix}_t{k}"
    tname = f"{prefix}_c{k}"
    lines.append(f"private def {dname} : TwoVarTree := {head} {ld} {rd}")
    lines.append(f"private theorem {tname} : checkTwoVarTree {box_str(box, neg_y3)} {dname} = true := {comb} (by decide) {lt} {rt}")
    return dname, tname

def emit_twovar_module(mod_name, pub_tree_name, pub_cert_name, node, box, neg_y3, extra_files):
    """Emits `mod_name.lean` (and child modules into `extra_files` if pts > MAX_FILE_PTS)."""
    pts = expr_pts(node)
    if pts <= MAX_FILE_PTS:
        lines = [
            "import DualSmale.PureKernel",
            "",
            "set_option maxHeartbeats 0",
            "set_option maxRecDepth 65536",
            "",
            "namespace DualSmale",
            "",
        ]
        counter = [0]
        dname, tname = chunk_twovar_in_file(node, box, neg_y3, pub_tree_name, lines, counter)
        lines += [
            f"def {pub_tree_name} : TwoVarTree := {dname}",
            f"theorem {pub_cert_name} : checkTwoVarTree {box_str(box, neg_y3)} {pub_tree_name} = true := {tname}",
            "",
            "end DualSmale",
            "",
        ]
        path = os.path.join(LEAN_DIR, f"{mod_name}.lean")
        with open(path, "w") as f:
            f.write("\n".join(lines))
        return [mod_name]

    # Split into child modules so every leaf file has <= MAX_FILE_PTS!
    sub_mods = []
    sub_idx = [0]
    glue_lines = []
    glue_ctr = [0]

    def split_files(nd, bx):
        p = expr_pts(nd)
        hd, ag = nd
        if p <= MAX_FILE_PTS or hd not in SPLIT_META:
            si = sub_idx[0]; sub_idx[0] += 1
            cname = f"{mod_name}_{si}"
            ctree = f"{pub_tree_name}_{si}"
            ccert = f"{pub_cert_name}_{si}"
            emit_twovar_module(cname, ctree, ccert, nd, bx, neg_y3, extra_files)
            sub_mods.append(cname)
            extra_files.append(cname)
            return ctree, ccert
        comb, split_fn = SPLIT_META[hd]
        bl, br = split_fn(bx)
        ld, lt = split_files(ag[0], bl)
        rd, rt = split_files(ag[1], br)
        k = glue_ctr[0]; glue_ctr[0] += 1
        dname = f"{pub_tree_name}_g{k}"
        tname = f"{pub_cert_name}_g{k}"
        glue_lines.append(f"private def {dname} : TwoVarTree := {hd} {ld} {rd}")
        glue_lines.append(f"private theorem {tname} : checkTwoVarTree {box_str(bx, neg_y3)} {dname} = true := {comb} (by decide) {lt} {rt}")
        return dname, tname

    root_d, root_t = split_files(node, box)
    lines = ["import DualSmale.PureKernel"] + [f"import DualSmale.{m}" for m in sub_mods] + [
        "",
        "namespace DualSmale",
        "",
    ] + glue_lines + [
        f"def {pub_tree_name} : TwoVarTree := {root_d}",
        f"theorem {pub_cert_name} : checkTwoVarTree {box_str(box, neg_y3)} {pub_tree_name} = true := {root_t}",
        "",
        "end DualSmale",
        "",
    ]
    path = os.path.join(LEAN_DIR, f"{mod_name}.lean")
    with open(path, "w") as f:
        f.write("\n".join(lines))
    return sub_mods

def process_stage1():
    p = os.path.join(LEAN_DIR, "Stage1Certs.lean")
    txt = open(p).read()
    m_dc = re.search(r'def doubleCritTree : Box2DTree := (.+)', txt)
    m_s1c = re.search(r'def stage1cTree : Stage1cTree := (.+)', txt)
    assert m_dc and m_s1c, "Already chunked or missing Stage1cTree!"
    dc_str = m_dc.group(1).strip()
    s1c_node, _ = parse_expr(tokenize(m_s1c.group(1)), 0)
    print(f"Stage1c: {expr_leaves(s1c_node)} leaves, {expr_pts(s1c_node)} pts")
    lines = [
        "import DualSmale.PureKernel",
        "",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 65536",
        "",
        "namespace DualSmale",
        "",
        "theorem stage0Box_cert : checkStage0Box = true := by decide +kernel",
        "theorem stage0A1_cert : checkStage0A1 = true := by decide +kernel",
        "theorem stage1b_cert : checkStage1b = true := by decide +kernel",
        "",
        f"def doubleCritTree : Box2DTree := {dc_str}",
        "theorem doubleCrit_cert : checkDoubleCritTree 16384 745472 917504 303104 doubleCritTree = true := by decide +kernel",
        "",
    ]
    counter = [0]
    dname, tname = chunk_s1c_tree(s1c_node, 0, 524288, 1048576, 524288, "s1c", lines, counter)
    lines += [
        f"def stage1cTree : Stage1cTree := {dname}",
        f"theorem stage1c_cert : checkStage1cTree 0 524288 1048576 524288 stage1cTree = true := {tname}",
        "",
        "end DualSmale",
        "",
    ]
    with open(p, "w") as f:
        f.write("\n".join(lines))
    print(f"  -> Wrote chunked {p} ({counter[0]} nodes)")

def process_stage2():
    p = os.path.join(LEAN_DIR, "Stage2Cert.lean")
    txt = open(p).read()
    m = re.search(r'def stage2Tree : TwoVarTree := (.+)', txt)
    assert m
    node, _ = parse_expr(tokenize(m.group(1)), 0)
    print(f"Stage2: {expr_leaves(node)} leaves, {expr_pts(node)} pts")
    extra = []
    emit_twovar_module("Stage2Cert", "stage2Tree", "stage2_cert",
                       node, (16384, 745472, 917504, 303104, 16384, -745472, 917504, 303104), True, extra)
    print(f"  -> Wrote chunked Stage2Cert.lean (extra={extra})")

def process_stage3():
    all_extra = []
    for i in range(16):
        p = os.path.join(LEAN_DIR, f"Stage3Cert{i}.lean")
        txt = open(p).read()
        mt = re.search(rf'def stage3Tree{i} : TwoVarTree := (.+)', txt)
        mc = re.search(rf'checkTwoVarTree \(([^)]+)\) \(([^)]+)\) \(([^)]+)\) \(([^)]+)\) \(([^)]+)\) \(([^)]+)\) \(([^)]+)\) \(([^)]+)\) false', txt)
        assert mt and mc, f"Parse failed for Stage3Cert{i}"
        box = tuple(int(mc.group(k)) for k in range(1, 9))
        node, _ = parse_expr(tokenize(mt.group(1)), 0)
        pts = expr_pts(node)
        extra = []
        mods = emit_twovar_module(f"Stage3Cert{i}", f"stage3Tree{i}", f"stage3_cert_{i}", node, box, False, extra)
        all_extra.extend(extra)
        print(f"Stage3Cert{i:2d}: {expr_leaves(node):4d} leaves, {pts:6d} pts -> {len(mods)} leaf file(s) {extra if extra else ''}")
    print(f"Total extra parallel sub-modules created: {len(all_extra)}")

if __name__ == "__main__":
    process_stage1()
    process_stage2()
    process_stage3()
