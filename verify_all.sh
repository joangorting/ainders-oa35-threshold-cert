#!/usr/bin/env bash
set -euo pipefail

# Concurrency settings: LEAN_NUM_THREADS=1 + sequential per-module lake builds
# (single-threaded Python and C++17). Note: Lean 4.33.1's internal elaborator may
# still transiently utilize up to ~3 CPU cores during OA35.Seeds despite LEAN_NUM_THREADS=1.
export LEAN_NUM_THREADS=1
export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1

ROOT="$(cd "$(dirname "$0")" && pwd)"
TMPDIR_WORK="$(mktemp -d)"
trap 'rm -rf "$TMPDIR_WORK"' EXIT

echo "============================================================"
echo "OA(3, 5, v) Existence Lower Bound — Standalone Verification (v1.0.8)"
echo "============================================================"

# ------------------------------------------------------------------
# Pre-run immutability snapshot of entire unpacked tree
# ------------------------------------------------------------------
python3 -I -O -B - "$ROOT" "$TMPDIR_WORK/tree_before.sha256" <<'PYEOF'
import hashlib, os, sys

root, out_path = sys.argv[1], sys.argv[2]
rows = []
for dp, dirnames, filenames in os.walk(root):
    dirnames.sort()
    for fn in sorted(filenames):
        full = os.path.join(dp, fn)
        rel = os.path.relpath(full, root).replace(os.sep, "/")
        h = hashlib.sha256()
        with open(full, "rb") as fp:
            for chunk in iter(lambda: fp.read(65536), b""):
                h.update(chunk)
        rows.append(f"{h.hexdigest()}  {rel}\n")
with open(out_path, "w", encoding="utf-8") as fp:
    fp.writelines(sorted(rows))
PYEOF

# ------------------------------------------------------------------
# [1/9] Exact SHA256SUMS bijection + zero stray files + zero .olean
# ------------------------------------------------------------------
echo "[1/9] Checking SHA256SUMS bijection, zero stray files, and zero pre-existing .olean..."
if [ ! -f "$ROOT/SHA256SUMS" ]; then
    echo "  [FAIL] Missing $ROOT/SHA256SUMS"
    exit 1
fi

python3 -I -O -B - "$ROOT" <<'PYEOF'
import hashlib, os, sys

root = sys.argv[1]
sums_path = os.path.join(root, "SHA256SUMS")

expected = {}
with open(sums_path, "r", encoding="utf-8") as f:
    for lineno, raw in enumerate(f, 1):
        line = raw.rstrip("\r\n")
        if not line:
            continue
        parts = line.split("  ", 1)
        if len(parts) != 2:
            raise SystemExit(f"SHA256SUMS:{lineno}: malformed line: {line!r}")
        digest, rel = parts
        if len(digest) != 64 or any(c not in "0123456789abcdef" for c in digest):
            raise SystemExit(f"SHA256SUMS:{lineno}: invalid sha256 digest: {digest!r}")
        if rel.startswith("./"):
            rel = rel[2:]
        if rel in expected:
            raise SystemExit(f"SHA256SUMS:{lineno}: duplicate entry: {rel}")
        expected[rel] = digest

actual_files = set()
for dp, dirnames, filenames in os.walk(root):
    dirnames.sort()
    for d in dirnames:
        full_d = os.path.join(dp, d)
        if os.path.islink(full_d):
            raise SystemExit(f"Symlink directory forbidden: {full_d}")
        if d == ".lake":
            raise SystemExit(f"Pre-existing .lake directory forbidden: {full_d}")
    for fn in sorted(filenames):
        full = os.path.join(dp, fn)
        if os.path.islink(full):
            raise SystemExit(f"Symlink file forbidden: {full}")
        if fn.endswith(".olean") or fn.endswith(".ilean") or (fn.endswith(".c") and ".lake" in full):
            raise SystemExit(f"Pre-existing compiled artifact forbidden: {full}")
        rel = os.path.relpath(full, root).replace(os.sep, "/")
        if rel == "SHA256SUMS":
            continue
        actual_files.add(rel)

missing = sorted(set(expected.keys()) - actual_files)
stray = sorted(actual_files - set(expected.keys()))
if missing:
    raise SystemExit(f"Files listed in SHA256SUMS but missing on disk: {missing}")
if stray:
    raise SystemExit(f"Stray files not listed in SHA256SUMS: {stray}")

for rel, exp_hash in sorted(expected.items()):
    h = hashlib.sha256()
    with open(os.path.join(root, rel), "rb") as fp:
        for chunk in iter(lambda: fp.read(65536), b""):
            h.update(chunk)
    got = h.hexdigest()
    if got != exp_hash:
        raise SystemExit(f"SHA-256 mismatch for {rel}: expected {exp_hash}, got {got}")

print(f"  [PASS] Exact SHA256SUMS bijection verified ({len(expected)} files, 0 stray, 0 .olean)")
PYEOF

# ------------------------------------------------------------------
# [2/9] Exact Lean 4.33.1 version check (anchored)
# ------------------------------------------------------------------
echo "[2/9] Verifying exact Lean 4.33.1 toolchain..."
set +e
LEAN_VER_OUT="$(cd "$ROOT/lean" && lean --version 2>&1)"
LEAN_VER_RC=$?
set -e
if [ "$LEAN_VER_RC" -ne 0 ]; then
    echo "  [FAIL] lean --version exited with status $LEAN_VER_RC:" >&2
    printf '%s\n' "$LEAN_VER_OUT" >&2
    exit 1
fi
echo "  $LEAN_VER_OUT"
python3 -I -O -B - "$LEAN_VER_OUT" <<'PYEOF'
import re, sys
ver = sys.argv[1].strip()
if not re.match(r"^Lean \(version 4\.33\.1,", ver):
    raise SystemExit(f"FAIL: Expected exact Lean 4.33.1, got: {ver!r}")
print("  [PASS] Anchored exact Lean 4.33.1 match confirmed")
PYEOF

# ------------------------------------------------------------------
# [3/9] Hardened comment-aware Lean hygiene + Unicode scan
#       (zero string/char-literal desync surface; reused in Stage 6)
# ------------------------------------------------------------------
echo "[3/9] Running hardened comment-aware Lean hygiene & invisible-Unicode scan..."
cat > "$TMPDIR_WORK/scan_lean.py" <<'PYEOF'
import os, re, sys, unicodedata

INVIS_EXTRA = {0x034F, 0x115F, 0x1160, 0x180E, 0x3164, 0xFFA0}

def check_unicode(path, text):
    for idx, ch in enumerate(text):
        cp = ord(ch)
        cat = unicodedata.category(ch)
        if cat == "Cf":
            raise SystemExit(f"FAIL: Format/invisible Unicode (Cf) U+{cp:04X} in {path} at offset {idx}")
        if cat == "Cc" and ch not in ("\n", "\r", "\t"):
            raise SystemExit(f"FAIL: Control Unicode (Cc) U+{cp:04X} in {path} at offset {idx}")
        if cat in ("Cs", "Co", "Zl", "Zp"):
            raise SystemExit(f"FAIL: Forbidden Unicode ({cat}) U+{cp:04X} in {path} at offset {idx}")
        if (0xFE00 <= cp <= 0xFE0F) or (0xE0100 <= cp <= 0xE01EF):
            raise SystemExit(f"FAIL: Variation selector U+{cp:04X} in {path} at offset {idx}")
        if cp in INVIS_EXTRA:
            raise SystemExit(f"FAIL: Invisible/filler Unicode U+{cp:04X} in {path} at offset {idx}")

def strip_lean_comments_only(src: str) -> str:
    """
    Strip ONLY -- line comments and nested /- ... -/ block comments.
    Does NOT strip string or char literals (double quotes and char literals are
    unconditionally forbidden in Lean proof sources to eliminate lexer desync).
    """
    out = []
    i = 0
    n = len(src)
    while i < n:
        ch = src[i]
        # Line comment --
        if ch == '-' and i + 1 < n and src[i + 1] == '-':
            i += 2
            while i < n and src[i] != '\n':
                i += 1
            out.append(' ')
            continue
        # Nested block comment /- ... -/
        if ch == '/' and i + 1 < n and src[i + 1] == '-':
            depth = 1
            i += 2
            while i < n and depth > 0:
                if src[i] == '/' and i + 1 < n and src[i + 1] == '-':
                    depth += 1
                    i += 2
                elif src[i] == '-' and i + 1 < n and src[i + 1] == '/':
                    depth -= 1
                    i += 2
                else:
                    if src[i] == '\n':
                        out.append('\n')
                    i += 1
            if depth != 0:
                raise SystemExit("FAIL: Unterminated block comment in Lean source")
            out.append(' ')
            continue
        out.append(ch)
        i += 1
    return "".join(out)

FORBIDDEN_WORD_PAT = re.compile(
    r"\b("
    r"sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|opaque|"
    r"run_cmd|run_meta|run_elab|run_tac|by_elab|macro|macro_rules|elab|elab_rules|syntax|"
    r"declare_syntax_cat|simproc|dsimproc|initialize|builtin_initialize|"
    r"notation|prefix|infix|infixl|infixr|postfix|binder_predicate|"
    r"declare_simp_like_tactic|unif_hint|default_instance|variable|export|"
    r"dbg_trace|scoped|local|elab_as_elim|register_simp_attr|"
    r"instance|attribute|csimp|"
    r"stop|addDecl|addDeclCore|addDeclWithoutChecking|addAndCompile|modifyEnv|partial|"
    r"skipKernelTC|set_option"
    r")\b"
)
FORBIDDEN_EXTRA_PAT = re.compile(
    r"(#eval\b|#reduce\b|#exit\b|debug\.|«|»|"
    r"\bdecide\s*(?:[+-][A-Za-z0-9_]+\s*)*\+\s*native\b|"
    r"\+\s*native\b|"
    r"\bdecide\s*\(\s*config\b|"
    r"\bnative\s*:=\s*true\b|"
    r"\bimport\s+(?:private\s+|public\s+)?(?!OA35(?:\.[A-Za-z0-9_]+)*\b|Init(?:\.[A-Za-z0-9_]+)*\b)[A-Za-z_][A-Za-z0-9_.]*|"
    r"\bopen\s+(?:scoped\s+)?(?:[A-Za-z0-9_.]+\s+)*Lean\b)"
)
# Ban standalone char literals '...' while allowing identifier primes (e.g. h1')
# and Lean getElem proof ticks (e.g. xs[j]'h).
FORBIDDEN_STANDALONE_APOS_PAT = re.compile(r"(?<![A-Za-z0-9_'\]])'")
FORBIDDEN_CHAR_LIT_PAT = re.compile(r"'(?:\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|.)|[^'\\\n])'")

def scan_lean_file(lf: str):
    with open(lf, "r", encoding="utf-8") as fp:
        raw = fp.read()
    check_unicode(lf, raw)
    stripped = strip_lean_comments_only(raw)
    dq_pos = stripped.find('"')
    if dq_pos != -1:
        lineno = stripped[:dq_pos].count('\n') + 1
        raise SystemExit(f"FAIL: Forbidden double-quote '\"' (string literal) in {lf}:{lineno}")
    mc = FORBIDDEN_CHAR_LIT_PAT.search(stripped)
    if mc:
        lineno = stripped[:mc.start()].count('\n') + 1
        raise SystemExit(f"FAIL: Forbidden char literal {mc.group(0)!r} in {lf}:{lineno}")
    ma = FORBIDDEN_STANDALONE_APOS_PAT.search(stripped)
    if ma:
        lineno = stripped[:ma.start()].count('\n') + 1
        raise SystemExit(f"FAIL: Forbidden standalone apostrophe in {lf}:{lineno}")
    m = FORBIDDEN_WORD_PAT.search(stripped)
    if m:
        lineno = stripped[:m.start()].count('\n') + 1
        raise SystemExit(f"FAIL: Forbidden Lean token {m.group(0)!r} in {lf}:{lineno}")
    m2 = FORBIDDEN_EXTRA_PAT.search(stripped)
    if m2:
        lineno = stripped[:m2.start()].count('\n') + 1
        raise SystemExit(f"FAIL: Forbidden Lean construct {m2.group(0)!r} in {lf}:{lineno}")

if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "--file":
        scan_lean_file(sys.argv[2])
    elif mode == "--tree":
        root = sys.argv[2]
        lean_root = os.path.join(root, "lean")
        lean_files = []
        for dp, _, fns in os.walk(lean_root):
            for fn in sorted(fns):
                if fn.endswith(".lean"):
                    lean_files.append(os.path.join(dp, fn))
        if len(lean_files) != 6:
            raise SystemExit(f"FAIL: Expected exactly 6 Lean source files, found {len(lean_files)}: {lean_files}")
        for lf in lean_files:
            scan_lean_file(lf)
        for dp, _, fns in os.walk(root):
            for fn in sorted(fns):
                if fn.endswith((".py", ".cpp", ".sh", ".md", ".tex", ".cff", ".toml", ".json")):
                    p = os.path.join(dp, fn)
                    with open(p, "r", encoding="utf-8") as fp:
                        check_unicode(p, fp.read())
        print(f"  [PASS] All {len(lean_files)} Lean files & text files passed hardened hygiene and Unicode scan")
    else:
        raise SystemExit(f"Unknown mode: {mode}")
PYEOF

python3 -I -O -B "$TMPDIR_WORK/scan_lean.py" --tree "$ROOT"

# ------------------------------------------------------------------
# [4/9] Cold 0-.olean sequential build in ephemeral mktemp -d staging copy
#       (keeps unpacked package tree 100% immutable!)
# ------------------------------------------------------------------
echo "[4/9] Cold-building all 6 pure-Init Lean 4.33.1 modules sequentially in ephemeral staging dir..."
LEAN_STAGE="$TMPDIR_WORK/lean_stage"
cp -R "$ROOT/lean" "$LEAN_STAGE"
for MOD in OA35.Arith OA35.Batch OA35.CyclicSeed OA35.HalfHole OA35.Seeds OA35; do
    (cd "$LEAN_STAGE" && LEAN_NUM_THREADS=1 lake build "$MOD")
done
echo "  [PASS] Cold sequential Lean build succeeded with 0 errors and 0 warnings (-DwarningAsError=true)"

# ------------------------------------------------------------------
# [5/9] Compiled .olean environment check:
#       - standalone Lean.readModuleData .olean extension & import audit
#         (imports ONLY Lean, runs BEFORE CheckEnv.lean!)
#       - full-environment collectAxioms check
#       - statement-fidelity typecheck on 21 selected principal theorem statements
#         + full core-definition and seed-helper pinning
#       - compiled OA35.Seeds === scripts/seeds_data.json cross-check (incl. golden root)
#       - exact-set #print axioms + leanchecker --fresh on all 6 modules
# ------------------------------------------------------------------
echo "[5/9] Running compiled .olean extension audit, CheckEnv (axioms + 21 principal theorem statements + Lean<->JSON seeds), #print axioms, and leanchecker --fresh..."
cat > "$TMPDIR_WORK/CheckOleanExtensions.lean" <<'EOF'
import Lean

open Lean

-- Strict deny list of metaprogramming / parser / syntax / elaboration / coercions / export extensions.
def deniedExtensions : List String := [
  "Lean.Elab.macroAttribute",
  "Lean.Parser.parserExtension",
  "Lean.Meta.unificationHintExtension",
  "Lean.Meta.defaultInstanceExtension",
  "Lean.Elab.Term.termElabAttribute",
  "Lean.Elab.Tactic.tacticElabAttribute",
  "Lean.Elab.Command.commandElabAttribute",
  "Lean.Meta.coeExtension",
  "Lean.exportAttr",
  "Lean.ScopedEnvExtension"
]

-- Strict allowlist of benign Lean 4.33.1 kernel/compiler/doc extensions observed on the 6 untouched OA35 modules.
def commonAllowedExtensions : List String := [
  "Lean.auxRecExt",
  "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt",
  "Lean.noConfusionExt",
  "Lean.declRangeExt",
  "Lean.protectedExt",
  "_private.Lean.Namespace.0.Lean.namespacesExt",
  "Lean.docStringExt",
  "_private.Lean.DocString.Extension.0.Lean.moduleDocExt",
  "reducibilityCore",
  "recExt",
  "Lean.Compiler.inlineAttrs",
  "Lean.projectionFnInfoExt",
  "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt",
  "_private.Lean.Structure.0.Lean.structureExt",
  "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt",
  "Lean.Meta.Match.Extension.extension",
  "Lean.IR.declMapExt",
  "_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.trivialStructureInfoExt",
  "Lean.Compiler.LCNF.monoTypeExt",
  "_private.Lean.ExtraModUses.0.Lean.extraModUses",
  "Lean.Compiler.LCNF.baseExt",
  "Lean.Compiler.LCNF.monoExt",
  "Lean.Compiler.LCNF.impureSigExt",
  "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTypeExt",
  "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTrivialStructureInfoExt",
  "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.ctorLayoutExt",
  "Lean.Compiler.LCNF.specExtension",
  "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt",
  "Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt",
  "Lean.deprecatedModuleExt",
  "Lean.backwardDefeqAttr",
  "Lean.Meta.congrKindsExt",
  "Lean.Meta.completionBlackListExt",
  "Lean.Elab.Structural.eqnInfoExt",
  "Lean.Meta.Grind.grindExt",
  "symbolFrequency",
  "sineQueNon"
]

-- Auto-generated deriving/inductive/structure extensions permitted ONLY in OA35/CyclicSeed.olean
-- at their exact pinned entry counts (all custom instances are additionally audited in CheckEnv.lean).
def cyclicSeedPinnedCounts : List (String × Nat) := [
  ("Lean.Meta.instanceExtension", 3),
  ("Lean.Meta.simpExtension", 8),
  ("Lean.Elab.Term.elabAsElim", 3)
]

def isCyclicSeedPath (p : String) : Bool :=
  p.endsWith "/OA35/CyclicSeed.olean" || p == "OA35/CyclicSeed.olean"

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "FAIL: CheckOleanExtensions.lean requires at least one .olean path"
    return 1
  let mut checked : Nat := 0
  let mut failed : Bool := false
  for p in args do
    let (d, _) ← Lean.readModuleData p
    checked := checked + 1
    for imp in d.imports do
      let root := imp.module.getRoot
      if root != `Init && root != `OA35 then
        IO.eprintln s!"FAIL: Disallowed direct import {imp.module} in {p}"
        failed := true
    for (extName, arr) in d.entries do
      if arr.size > 0 then
        let extStr := extName.toString
        if deniedExtensions.contains extStr then
          IO.eprintln s!"FAIL: Denied persistent extension {extStr} (entries={arr.size}) in {p}"
          failed := true
        else if commonAllowedExtensions.contains extStr then
          pure ()
        else if isCyclicSeedPath p then
          match cyclicSeedPinnedCounts.find? (fun (nm, _) => nm == extStr) with
          | some (_, expectedCnt) =>
            if arr.size != expectedCnt then
              IO.eprintln s!"FAIL: Extension {extStr} in {p} has entries={arr.size}, expected pinned count {expectedCnt}"
              failed := true
          | none =>
            IO.eprintln s!"FAIL: Non-allowlisted persistent extension {extStr} (entries={arr.size}) in {p}"
            failed := true
        else
          IO.eprintln s!"FAIL: Non-allowlisted persistent extension {extStr} (entries={arr.size}) in {p}"
          failed := true
  if failed then
    return 1
  IO.println s!"  [PASS] OleanExtensionAudit: {checked} .olean files verified (Init/OA35 imports only, strict extension allowlist, 0 parser/macro/elab extensions)"
  return 0
EOF

set +e
OLEAN_AUDIT_OUT="$(cd "$LEAN_STAGE" && LEAN_NUM_THREADS=1 lake env lean --run "$TMPDIR_WORK/CheckOleanExtensions.lean" \
    "$LEAN_STAGE/.lake/build/lib/lean/OA35/Arith.olean" \
    "$LEAN_STAGE/.lake/build/lib/lean/OA35/Batch.olean" \
    "$LEAN_STAGE/.lake/build/lib/lean/OA35/CyclicSeed.olean" \
    "$LEAN_STAGE/.lake/build/lib/lean/OA35/HalfHole.olean" \
    "$LEAN_STAGE/.lake/build/lib/lean/OA35/Seeds.olean" \
    "$LEAN_STAGE/.lake/build/lib/lean/OA35.olean" 2>&1)"
OLEAN_AUDIT_RC=$?
set -e
if [ "$OLEAN_AUDIT_RC" -ne 0 ]; then
    echo "  [FAIL] CheckOleanExtensions.lean exited with status $OLEAN_AUDIT_RC:" >&2
    printf '%s\n' "$OLEAN_AUDIT_OUT" >&2
    exit 1
fi
printf '%s\n' "$OLEAN_AUDIT_OUT"

cat > "$TMPDIR_WORK/CheckEnv.lean" <<'EOF'
import Lean
import OA35

open Lean

-- Exact compiled definition & theorem-statement fidelity checks (all core definitions,
-- seed-decoding helpers, structure/inductive constructors & projections, non-vacuity,
-- and 21 selected principal theorem statements).
-- Any weakening (e.g., appending `∨ True` to `ITDStar5.unique_cover`) or replacement of a
-- definition/theorem fails typechecking immediately!
section StatementFidelity
  open OA35.Arith OA35.Batch OA35.CyclicSeed OA35.HalfHole OA35.Seeds

  -- Verbatim local reference definitions pinned via `rfl`
  private def ref_ExistsUnique {α : Type} (P : α → Prop) : Prop :=
    ∃ x, P x ∧ ∀ y, P y → y = x

  private def ref_holeCount3 (q : Nat) (a b c : Nat) : Nat :=
    (if a ≥ q then 1 else 0) + (if b ≥ q then 1 else 0) + (if c ≥ q then 1 else 0)

  private def ref_inE (n : Nat) : Bool :=
    (n ≥ 5) && (n % 2 == 1) && ((n % 3 != 0) || (n % 9 == 0))

  private def ref_ceilSqrtDiv (M q : Nat) : Nat :=
    let r := (M + q - 1) / q
    let s := Nat.sqrt r
    if s * s < r then s + 1 else s

  private def ref_modQ (q : Nat) (x : Int) : Nat :=
    (x % (q : Int)).toNat

  private def ref_Xint (c : Int) : Fin 5 → Int
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => -1
    | ⟨3, _⟩ => -c
    | ⟨4, _⟩ => c

  private def ref_Zint (c : Int) : Fin 5 → Int
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => c
    | ⟨3, _⟩ => -c
    | ⟨4, _⟩ => -1

  private def ref_Pval (q c : Nat) (a b : Fin q) (col : Fin 5) : Nat :=
    ref_modQ q ((a.val : Int) * ref_Xint (c : Int) col + (b.val : Int) * ref_Zint (c : Int) col)

  private def ref_subCol (col s : Fin 5) : Fin 5 :=
    ⟨(col.val + 5 - s.val) % 5, Nat.mod_lt _ (by decide)⟩

  private def ref_L1 (q c inv1 : Nat) (u0 u1 u2 : Nat) : Nat :=
    ref_modQ q ((((u0 : Int) - (c : Int) * (u1 : Int) + (u2 : Int)) * (inv1 : Int)))

  private def ref_L2 (q c inv2 : Nat) (u0 u1 u3 : Nat) : Nat :=
    ref_modQ q ((((c : Int) * (u0 : Int) + (c : Int) * (u1 : Int) + (u3 : Int)) * (inv2 : Int)))

  private def ref_isBijList (q : Nat) (l : List Nat) : Bool :=
    (l.length == q) && ((List.range q).all (fun v => l.count v == 1))

  private def ref_listL1 (q c inv1 : Nat)
      (holeRows : List (Fin 4 → Nat))
      (orbRows : List (Fin 5 → Nat))
      (constRows : List Nat) : List Nat :=
    (holeRows.map (fun w => ref_L1 q c inv1 (w ⟨1, by decide⟩ % q) (w ⟨2, by decide⟩ % q) (w ⟨3, by decide⟩ % q))) ++
    (holeRows.map (fun w => ref_L1 q c inv1 (w ⟨0, by decide⟩ % q) (w ⟨1, by decide⟩ % q) (w ⟨2, by decide⟩ % q))) ++
    (orbRows.flatMap (fun r =>
      (List.finRange 5).map (fun s =>
        ref_L1 q c inv1 (r (ref_subCol ⟨0, by decide⟩ s) % q)
                        (r (ref_subCol ⟨1, by decide⟩ s) % q)
                        (r (ref_subCol ⟨2, by decide⟩ s) % q)))) ++
    (constRows.map (fun t => ref_L1 q c inv1 (t % q) (t % q) (t % q)))

  private def ref_listL2 (q c inv2 : Nat)
      (holeRows : List (Fin 4 → Nat))
      (orbRows : List (Fin 5 → Nat))
      (constRows : List Nat) : List Nat :=
    (holeRows.map (fun w => ref_L2 q c inv2 (w ⟨2, by decide⟩ % q) (w ⟨3, by decide⟩ % q) (w ⟨0, by decide⟩ % q))) ++
    (holeRows.map (fun w => ref_L2 q c inv2 (w ⟨0, by decide⟩ % q) (w ⟨1, by decide⟩ % q) (w ⟨3, by decide⟩ % q))) ++
    (orbRows.flatMap (fun r =>
      (List.finRange 5).map (fun s =>
        ref_L2 q c inv2 (r (ref_subCol ⟨0, by decide⟩ s) % q)
                        (r (ref_subCol ⟨1, by decide⟩ s) % q)
                        (r (ref_subCol ⟨3, by decide⟩ s) % q)))) ++
    (constRows.map (fun t => ref_L2 q c inv2 (t % q) (t % q) (t % q)))

  private def ref_mkHole4 (w0 w1 w2 w3 : Nat) : Fin 4 → Nat
    | ⟨0, _⟩ => w0
    | ⟨1, _⟩ => w1
    | ⟨2, _⟩ => w2
    | ⟨3, _⟩ => w3

  private def ref_mkRow5 (r0 r1 r2 r3 r4 : Nat) : Fin 5 → Nat
    | ⟨0, _⟩ => r0
    | ⟨1, _⟩ => r1
    | ⟨2, _⟩ => r2
    | ⟨3, _⟩ => r3
    | ⟨4, _⟩ => r4

  private def ref_negRow5 (q : Nat) (r : Fin 5 → Nat) : Fin 5 → Nat :=
    fun i => (q - r i % q) % q

  private def ref_expandPM (q : Nat) (rs : List (Fin 5 → Nat)) : List (Fin 5 → Nat) :=
    rs.flatMap (fun r => [r, ref_negRow5 q r])

  private def ref_complementC (q : Nat) (used : List Nat) : List Nat :=
    (List.range q).filter (fun t => !(used.contains t))

  private def ref_f1ConstRows (q c inv1 : Nat) (h4 : Fin 4 → Nat) (rs : List (Fin 5 → Nat)) : List Nat :=
    ref_complementC q (ref_listL1 q c inv1 [h4] (ref_expandPM q rs) [])

  private def ref_zeroRHoleRows (q c : Nat) (pairs : List (Nat × Nat)) : List (Fin 4 → Nat) :=
    let m := (q + 2 - c) % q
    pairs.map (fun ab => ref_mkHole4 ((m * ab.1) % q) 0 0 ((m * ab.2) % q))

  private def ref_zeroRConstRows (q : Nat) (pairs : List (Nat × Nat)) : List Nat :=
    ref_complementC q (pairs.flatMap (fun ab => [ab.1 % q, ab.2 % q]))

  private def ref_halfHolePairs (q : Nat) : List (Nat × Nat) :=
    (List.range ((q - 1) / 2)).map (fun i => (i + 1, q - (i + 1)))

  -- Definitional equality (`rfl`) pinning of core functions and seed-decoding helpers
  theorem pin_ExistsUnique : @ExistsUnique = @ref_ExistsUnique := rfl
  theorem pin_holeCount3 : @holeCount3 = @ref_holeCount3 := rfl
  theorem pin_ExistsITDStar5 : @ExistsITDStar5 = fun q f => Nonempty (ITDStar5 q f) := rfl
  theorem pin_inE : @inE = @ref_inE := rfl
  theorem pin_ceilSqrtDiv : @ceilSqrtDiv = @ref_ceilSqrtDiv := rfl
  theorem pin_Pval : @Pval = @ref_Pval := rfl
  theorem pin_isBijList : @isBijList = @ref_isBijList := rfl
  theorem pin_listL1 : @listL1 = @ref_listL1 := rfl
  theorem pin_listL2 : @listL2 = @ref_listL2 := rfl
  theorem pin_mkHole4 : @mkHole4 = @ref_mkHole4 := rfl
  theorem pin_mkRow5 : @mkRow5 = @ref_mkRow5 := rfl
  theorem pin_negRow5 : @negRow5 = @ref_negRow5 := rfl
  theorem pin_expandPM : @expandPM = @ref_expandPM := rfl
  theorem pin_complementC : @complementC = @ref_complementC := rfl
  theorem pin_f1ConstRows : @f1ConstRows = @ref_f1ConstRows := rfl
  theorem pin_zeroRHoleRows : @zeroRHoleRows = @ref_zeroRHoleRows := rfl
  theorem pin_zeroRConstRows : @zeroRConstRows = @ref_zeroRConstRows := rfl
  theorem pin_halfHolePairs : @halfHolePairs = @ref_halfHolePairs := rfl

  -- Exact compiled type pinning of structure/inductive constructors and projections
  -- (explicitly pinning core `instLTFin` / `instLENat` instances to prevent typeclass hijacking)
  def pin_ITDStar5_mk :
      ∀ {q f : Nat} (Idx : Type) (block : Idx → Fin 5 → Fin (q + f)),
      (∀ (i j k : Fin 5), @LT.lt (Fin 5) instLTFin i j → @LT.lt (Fin 5) instLTFin j k →
        ∀ (a b c : Fin (q + f)), @LE.le Nat instLENat (ref_holeCount3 q a.val b.val c.val) 1 →
          ref_ExistsUnique (fun idx : Idx =>
            block idx i = a ∧ block idx j = b ∧ block idx k = c)) →
      (∀ (idx : Idx) (i j : Fin 5), i ≠ j →
        ¬ (@GE.ge Nat instLENat (block idx i).val q ∧ @GE.ge Nat instLENat (block idx j).val q)) →
      ITDStar5 q f :=
    @ITDStar5.mk

  theorem pin_ITDStar5_unique_cover :
      ∀ {q f : Nat} (self : ITDStar5 q f)
      (i j k : Fin 5), @LT.lt (Fin 5) instLTFin i j → @LT.lt (Fin 5) instLTFin j k →
      ∀ (a b c : Fin (q + f)), @LE.le Nat instLENat (ref_holeCount3 q a.val b.val c.val) 1 →
        ref_ExistsUnique (fun idx : self.Idx =>
          self.block idx i = a ∧ self.block idx j = b ∧ self.block idx k = c) :=
    @ITDStar5.unique_cover

  theorem pin_ITDStar5_no_two_holes :
      ∀ {q f : Nat} (self : ITDStar5 q f) (idx : self.Idx) (i j : Fin 5), i ≠ j →
        ¬ (@GE.ge Nat instLENat (self.block idx i).val q ∧ @GE.ge Nat instLENat (self.block idx j).val q) :=
    @ITDStar5.no_two_holes

  theorem pin_GoldenParams_mk :
      ∀ {q c inv1 inv2 : Nat},
      q ≥ 5 → c < q → (c * c + c) % q = 1 →
      ((q + 2 - c) * inv1) % q = 1 → ((2 * c + 1) * inv2) % q = 1 →
      GoldenParams q c inv1 inv2 :=
    @GoldenParams.mk

  theorem pin_BatchParams_mk :
      ∀ {q : Nat} {S : List Nat} {v x g : Nat},
      ref_inE x = true → ref_inE g = true →
      v ≥ q * x * g + 1 → v - q * x * g ≤ g →
      (v - q * x * g) % 2 = 1 → v - q * x * g ≠ 3 →
      (let d := v - q * x * g
       let a := min d (g / d)
       let p := (d + a - 1) / a
       a ≥ 1 ∧ a * d ≤ g ∧ d ≤ p * a ∧ p ≤ d ∧
       ∃ k : Nat, Decomp S (d - p) k ∧ p + k ≤ x) →
      BatchParams q S v x g :=
    @BatchParams.mk

  theorem pin_Decomp_zero : ∀ {S : List Nat}, Decomp S 0 0 := @Decomp.zero

  theorem pin_Decomp_step :
      ∀ {S : List Nat} (b : Nat) {s k : Nat}, b ∈ S → Decomp S s k → Decomp S (s + b) (k + 1) :=
    @Decomp.step

  theorem pin_Decomp_rec :
      ∀ {S : List Nat} {motive : (a a_1 : Nat) → Decomp S a a_1 → Prop},
      motive 0 0 Decomp.zero →
      (∀ (b : Nat) {s k : Nat} (a : b ∈ S) (a_1 : Decomp S s k),
        motive s k a_1 → motive (s + b) (k + 1) (Decomp.step b a a_1)) →
      ∀ {a a_1 : Nat} (t : Decomp S a a_1), motive a a_1 t :=
    @Decomp.rec

  -- Compiled non-vacuity check: `ITDStar5 1 1` is provably uninhabited!
  theorem nonvac_ITDStar5_1_1 : ¬ OA35.CyclicSeed.ExistsITDStar5 1 1 := by
    rintro ⟨d⟩
    let c0 : Fin 5 := ⟨0, by decide⟩
    let c1 : Fin 5 := ⟨1, by decide⟩
    let c2 : Fin 5 := ⟨2, by decide⟩
    let c3 : Fin 5 := ⟨3, by decide⟩
    let c4 : Fin 5 := ⟨4, by decide⟩
    let s0 : Fin (1 + 1) := ⟨0, by decide⟩
    let s1 : Fin (1 + 1) := ⟨1, by decide⟩
    have h0 := d.unique_cover c0 c1 c2 (by decide) (by decide) s1 s0 s0 (by decide)
    rcases h0 with ⟨idx0, ⟨h0_0, h0_1, h0_2⟩, _⟩
    have h0_3 : d.block idx0 c3 = s0 := by
      apply Fin.ext
      have hnh := d.no_two_holes idx0 c0 c3 (by decide)
      have h0v : (d.block idx0 c0).val = 1 := congrArg Fin.val h0_0
      have hlt : (d.block idx0 c3).val < 2 := (d.block idx0 c3).isLt
      change (d.block idx0 c3).val = 0
      by_cases hge : (d.block idx0 c3).val ≥ 1
      · exact False.elim (hnh ⟨by omega, hge⟩)
      · omega
    have h4 := d.unique_cover c1 c2 c4 (by decide) (by decide) s0 s0 s1 (by decide)
    rcases h4 with ⟨idx4, ⟨h4_1, h4_2, h4_4⟩, _⟩
    have h4_3 : d.block idx4 c3 = s0 := by
      apply Fin.ext
      have hnh := d.no_two_holes idx4 c4 c3 (by decide)
      have h4v : (d.block idx4 c4).val = 1 := congrArg Fin.val h4_4
      have hlt : (d.block idx4 c3).val < 2 := (d.block idx4 c3).isLt
      change (d.block idx4 c3).val = 0
      by_cases hge : (d.block idx4 c3).val ≥ 1
      · exact False.elim (hnh ⟨by omega, hge⟩)
      · omega
    have h4_0 : d.block idx4 c0 = s0 := by
      apply Fin.ext
      have hnh := d.no_two_holes idx4 c4 c0 (by decide)
      have h4v : (d.block idx4 c4).val = 1 := congrArg Fin.val h4_4
      have hlt : (d.block idx4 c0).val < 2 := (d.block idx4 c0).isLt
      change (d.block idx4 c0).val = 0
      by_cases hge : (d.block idx4 c0).val ≥ 1
      · exact False.elim (hnh ⟨by omega, hge⟩)
      · omega
    have h123 := d.unique_cover c1 c2 c3 (by decide) (by decide) s0 s0 s0 (by decide)
    rcases h123 with ⟨_, _, huniq⟩
    have heq0 : idx0 = idx4 := (huniq idx0 ⟨h0_1, h0_2, h0_3⟩).trans (huniq idx4 ⟨h4_1, h4_2, h4_3⟩).symm
    have hcontra : (d.block idx0 c0).val = (d.block idx4 c0).val :=
      congrArg (fun idx => (d.block idx c0).val) heq0
    rw [h0_0, h4_0] at hcontra
    exact absurd hcontra (by decide)

  theorem spec01 : ∀ (q d0 Y : Nat),
      q % 2 = 1 → d0 ≥ 1 → Y ≥ 1 →
      Y ≥ d0 + 6 + 36 * q →
      2 * (Y - (d0 + 6 + 36 * q)) ≥ 2 * ((12 * q + 1) * (12 * q + 1)) →
      (Y - (d0 + 6 + 36 * q)) * (Y - (d0 + 6 + 36 * q)) ≥
        2 * ((12 * q + 1) * (12 * q + 1)) * Y →
      ∀ (v : Nat), v % 2 = 0 → v ≥ q * (Y * Y) + d0 →
      ∃ x g d : Nat, v = q * x * g + d ∧ d0 ≤ d ∧ d ≤ x ∧ x ≤ g ∧
        d % 2 = 1 ∧ Nat.gcd (x * g) 6 = 1 :=
    OA35.Arith.lemma_arith_general

  theorem spec02 : ∀ (q d0 Y0 : Nat),
      q % 2 = 1 → d0 ≥ 1 → Y0 ≥ 1 →
      Y0 ≥ d0 + 4 + 16 * q →
      2 * (Y0 - (d0 + 4 + 16 * q)) ≥ 2 * ((8 * q + 1) * (8 * q + 1)) →
      (Y0 - (d0 + 4 + 16 * q)) * (Y0 - (d0 + 4 + 16 * q)) ≥
        2 * ((8 * q + 1) * (8 * q + 1)) * Y0 →
      ∀ (v : Nat), v % 2 = 0 → v ≥ q * (Y0 * Y0) + d0 →
      ceilSqrtDiv (v - d0) q % 3 = 0 →
      ∃ x g d : Nat, v = q * x * g + d ∧ d0 ≤ d ∧ d ≤ x ∧ x ≤ g ∧
        d % 2 = 1 ∧ Nat.gcd (x * g) 6 = 1 :=
    OA35.Arith.lemma_arith_div3

  theorem spec03 : ∀ (v : Nat), v % 4 = 2 → v ≥ 60141573204659 →
      ∃ x g d : Nat, v = 59 * x * g + d ∧ 5 ≤ d ∧ d ≤ x ∧ x ≤ g ∧
        d % 2 = 1 ∧ Nat.gcd (x * g) 6 = 1 :=
    OA35.Arith.main_arith_q59_tight

  theorem spec04 : ∀ (v : Nat), v % 4 = 2 → v ≥ 60185900000003 →
      ∃ x g d : Nat, v = 59 * x * g + d ∧ 5 ≤ d ∧ d ≤ x ∧ x ≤ g ∧
        d % 2 = 1 ∧ Nat.gcd (x * g) 6 = 1 :=
    OA35.Arith.main_arith_oa3k_audit

  theorem spec05 : ∀ (v : Nat), v % 4 = 2 → v ≥ 11913646215599 →
      ceilSqrtDiv (v - 5) 59 % 3 = 0 →
      ∃ x g d : Nat, v = 59 * x * g + d ∧ 5 ≤ d ∧ d ≤ x ∧ x ≤ g ∧
        d % 2 = 1 ∧ Nat.gcd (x * g) 6 = 1 :=
    OA35.Arith.main_arith_q59_div3

  theorem spec06 : ∀ (v : Nat), v % 4 = 2 → v ≥ 151415755958387 →
      ∃ x g d : Nat, v = 71 * x * g + d ∧ 5 ≤ d ∧ d ≤ x ∧ x ≤ g ∧
        d % 2 = 1 ∧ Nat.gcd (x * g) 6 = 1 :=
    OA35.Arith.main_arith_q71

  theorem spec07 : ∀ (v : Nat), v % 4 = 2 → v ≥ 257928405116659 →
      ∃ x g d : Nat, v = 79 * x * g + d ∧ 5 ≤ d ∧ d ≤ x ∧ x ≤ g ∧
        d % 2 = 1 ∧ Nat.gcd (x * g) 6 = 1 :=
    OA35.Arith.main_arith_q79

  theorem spec08 : ∀ {q : Nat} {S : List Nat} {v x g : Nat},
      q % 2 = 1 → 1 ∈ S → inE x = true → inE g = true → x ≤ g → v % 4 = 2 →
      (v = q * x * g + 1 ∨ (q * x * g + 5 ≤ v ∧ v ≤ q * x * g + x)) →
      BatchParams q S v x g :=
    @OA35.Batch.basic_interval_satisfies_batch

  theorem spec09 : ∀ {q : Nat} {S : List Nat} {v x g : Nat},
      BatchParams q S v x g → (v - q * x * g) * (v - q * x * g) ≤ x * g :=
    @OA35.Batch.batch_implies_d_sq_le_xg

  theorem spec10 : BatchParams 59 [1, 13, 28, 29] 161110982 13 210053 :=
    OA35.Batch.oa3k_appendix_example

  theorem spec11 : ∀ {q c inv1 inv2 : Nat}, GoldenParams q c inv1 inv2 →
      ∀ (i j : Fin 5), i ≠ j → ∀ (u v : Nat), u < q → v < q →
      ExistsUnique (fun ab : Fin q × Fin q => Pval q c ab.1 ab.2 i = u ∧ Pval q c ab.1 ab.2 j = v) :=
    @OA35.CyclicSeed.P_pair_unique

  theorem spec12 : ∀ {q c inv1 inv2 : Nat}, GoldenParams q c inv1 inv2 →
      ∀ (holeRows : List (Fin 4 → Nat)) (orbRows : List (Fin 5 → Nat)) (constRows : List Nat),
      isBijList q (listL1 q c inv1 holeRows orbRows constRows) = true →
      isBijList q (listL2 q c inv2 holeRows orbRows constRows) = true →
      ExistsITDStar5 q holeRows.length :=
    @OA35.CyclicSeed.cyclicSeed_exists_ITDStar5

  theorem spec13 : ∀ {q c inv1 inv2 : Nat}, GoldenParams q c inv1 inv2 →
      q % 2 = 1 → ExistsITDStar5 q ((q - 1) / 2) :=
    @OA35.HalfHole.cyclic_halfHole_exists_ITDStar5

  theorem spec14 : ExistsITDStar5 59 1 := OA35.Seeds.audit_oa3k_q59_f1
  theorem spec15 : ExistsITDStar5 59 1 := OA35.Seeds.seed_q59_f1
  theorem spec16 : ExistsITDStar5 71 1 := OA35.Seeds.seed_q71_f1
  theorem spec17 : ExistsITDStar5 79 1 := OA35.Seeds.seed_q79_f1

  theorem spec18 : ∀ f ∈ [1, 5, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29],
      ExistsITDStar5 59 f := OA35.Seeds.certified_S59

  theorem spec19 : ∀ f ∈ [1, 5, 7, 8, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35],
      ExistsITDStar5 71 f := OA35.Seeds.certified_S71

  theorem spec20 : ∀ f ∈ [1, 5, 6, 8, 10, 13, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39],
      ExistsITDStar5 79 f := OA35.Seeds.certified_S79

  theorem spec21 : ∀ {n : Nat}, n ≥ 5 → Nat.gcd n 6 = 1 → inE n = true :=
    @OA35.Batch.inE_of_gcd_six
end StatementFidelity

-- Decode Nat / List / Pair / mkHole4 / mkRow5 literals from compiled OA35.Seeds expressions
partial def decodeNat? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | Expr.lit (Literal.natVal n) => some n
  | Expr.const ``Nat.zero _ => some 0
  | Expr.app (Expr.const ``Nat.succ _) a => (decodeNat? a).map (· + 1)
  | e =>
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    if fn.constName? == some ``OfNat.ofNat && args.size >= 2 then
      decodeNat? args[1]!
    else
      none

partial def decodeList? {α : Type} (dec : Expr → Option α) (e : Expr) : Option (List α) :=
  match e.consumeMData with
  | Expr.letE _ _ val body _ => decodeList? dec (body.instantiate1 val)
  | e' =>
    let fn := e'.getAppFn.consumeMData
    let args := e'.getAppArgs
    if fn.constName? == some ``List.nil then
      some []
    else if fn.constName? == some ``List.cons && args.size == 3 then
      match dec args[1]!, decodeList? dec args[2]! with
      | some h, some t => some (h :: t)
      | _, _ => none
    else
      none

def decodePairNat? (e : Expr) : Option (Nat × Nat) :=
  let e' := e.consumeMData
  let fn := e'.getAppFn.consumeMData
  let args := e'.getAppArgs
  if fn.constName? == some ``Prod.mk && args.size == 4 then
    match decodeNat? args[2]!, decodeNat? args[3]! with
    | some a, some b => some (a, b)
    | _, _ => none
  else
    none

def decodeHole4? (e : Expr) : Option (List Nat) :=
  let e' := e.consumeMData
  let fn := e'.getAppFn.consumeMData
  let args := e'.getAppArgs
  if fn.constName? == some ``OA35.CyclicSeed.mkHole4 && args.size == 4 then
    match decodeNat? args[0]!, decodeNat? args[1]!, decodeNat? args[2]!, decodeNat? args[3]! with
    | some w0, some w1, some w2, some w3 => some [w0, w1, w2, w3]
    | _, _, _, _ => none
  else
    none

def decodeRow5? (e : Expr) : Option (List Nat) :=
  let e' := e.consumeMData
  let fn := e'.getAppFn.consumeMData
  let args := e'.getAppArgs
  if fn.constName? == some ``OA35.CyclicSeed.mkRow5 && args.size == 5 then
    match decodeNat? args[0]!, decodeNat? args[1]!, decodeNat? args[2]!, decodeNat? args[3]!, decodeNat? args[4]! with
    | some r0, some r1, some r2, some r3, some r4 => some [r0, r1, r2, r3, r4]
    | _, _, _, _, _ => none
  else
    none

def decodeF1Proof? (e : Expr) : Option (Nat × Nat × List Nat × List (List Nat)) :=
  let e' := e.consumeMData
  let fn := e'.getAppFn.consumeMData
  let args := e'.getAppArgs
  if fn.constName? == some ``OA35.CyclicSeed.f1Seed_exists_ITDStar5 && args.size == 9 then
    match decodeNat? args[0]!, decodeNat? args[1]!, decodeHole4? args[5]!, decodeList? decodeRow5? args[6]! with
    | some q, some c, some h4, some rs => some (q, c, h4, rs)
    | _, _, _, _ => none
  else
    none

def decodeZeroRProof? (e : Expr) : Option (Nat × Nat × Nat × List (Nat × Nat)) :=
  let e' := e.consumeMData
  let fn := e'.getAppFn.consumeMData
  let args := e'.getAppArgs
  if fn.constName? == some ``OA35.CyclicSeed.zeroR_pairs_exists_ITDStar5 && args.size == 10 then
    match decodeNat? args[0]!, decodeNat? args[1]!, decodeNat? args[4]!, decodeList? decodePairNat? args[6]! with
    | some q, some c, some f, some pairs => some (q, c, f, pairs)
    | _, _, _, _ => none
  else
    none

def natListJson (xs : List Nat) : String :=
  "[" ++ String.intercalate "," (xs.map toString) ++ "]"

def pairListJson (xs : List (Nat × Nat)) : String :=
  "[" ++ String.intercalate "," (xs.map fun (a, b) => s!"[{a},{b}]") ++ "]"

def f1Json (q c : Nat) (h4 : List Nat) (rs : List (List Nat)) : String :=
  let hJson := "[null," ++ String.intercalate "," (h4.map toString) ++ "]"
  let rsJson := "[" ++ String.intercalate "," (rs.map natListJson) ++ "]"
  s!"\{\"q\":{q},\"c\":{c},\"f\":1,\"H\":{hJson},\"Rs\":{rsJson}}"

def checkEnvMain : CoreM Unit := do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let projectModules : List Name :=
    [`OA35, `OA35.Arith, `OA35.Batch, `OA35.CyclicSeed, `OA35.HalfHole, `OA35.Seeds]
  let mut checkedCount : Nat := 0
  let mut declaredAxioms : List Name := []
  let mut badAxioms : List (Name × List Name) := []

  for modName in projectModules do
    let some modIdx := env.getModuleIdx? modName
      | throwError s!"Missing compiled module in environment: {modName}"
    let modData := env.header.moduleData[modIdx.toNat]!
    for cname in modData.constNames do
      match env.find? cname with
      | some (ConstantInfo.axiomInfo _) =>
        declaredAxioms := cname :: declaredAxioms
      | some _ =>
        checkedCount := checkedCount + 1
        let axs ← Lean.collectAxioms cname
        let extra := axs.toList.filter (fun ax => !allowed.contains ax)
        if !extra.isEmpty then
          badAxioms := (cname, extra) :: badAxioms
      | none =>
        throwError s!"Constant {cname} missing from environment"

  if !declaredAxioms.isEmpty then
    throwError s!"FAIL: Project modules declare axioms: {declaredAxioms}"
  if !badAxioms.isEmpty then
    throwError s!"FAIL: Disallowed axiom dependencies: {badAxioms}"

  -- Compiled typeclass-instance audit:
  -- 1) Verify OA35.* registers ZERO typeclass instances other than auto-generated
  --    DecidableEq / SizeOf instances on project inductive/structure types.
  -- 2) Verify ITDStar5.mk's compiled type uses core instLTFin / instLENat and zero OA35.* instances.
  let allowedProjectInstances : List Name := [
    `OA35.CyclicSeed.instDecidableEqBaseIdx,
    `OA35.CyclicSeed.BaseIdx._sizeOf_inst,
    `OA35.CyclicSeed.ITDStar5._sizeOf_inst
  ]
  let mut badInstances : List Name := []
  for modName in projectModules do
    let some modIdx := env.getModuleIdx? modName
      | throwError s!"Missing compiled module in environment: {modName}"
    let modData := env.header.moduleData[modIdx.toNat]!
    for cname in modData.constNames do
      if (← Lean.Meta.isInstance cname) then
        if !allowedProjectInstances.contains cname then
          badInstances := cname :: badInstances
  if !badInstances.isEmpty then
    throwError s!"FAIL: Unexpected typeclass instance(s) in OA35.*: {badInstances}"

  let some mkInfo := env.find? `OA35.CyclicSeed.ITDStar5.mk
    | throwError "Missing OA35.CyclicSeed.ITDStar5.mk in compiled environment"
  let mkConsts := mkInfo.type.getUsedConstants.toList
  if !mkConsts.contains `instLTFin || !mkConsts.contains `instLENat then
    throwError s!"FAIL: ITDStar5.mk compiled type missing core instLTFin/instLENat: {mkConsts}"
  for cname in mkConsts do
    if cname.getRoot == `OA35 && (← Lean.Meta.isInstance cname) then
      throwError s!"FAIL: ITDStar5.mk compiled type references OA35.* instance: {cname}"
  IO.println "  [PASS] Instance audit verified: 0 custom OA35.* instances; ITDStar5.mk uses core instLTFin/instLENat"

  -- Kernel-level transitive import-closure check starting from projectModules
  -- (walks env.header.moduleData[idx].imports directly, excluding CheckEnv's own `import Lean`)
  let mut visited : NameSet := {}
  let mut queue : List Name := projectModules
  let mut badImports : List Name := []
  while !queue.isEmpty do
    match queue with
    | [] => break
    | m :: rest =>
      queue := rest
      if visited.contains m then
        continue
      visited := visited.insert m
      let root := m.getRoot
      if root != `Init && root != `OA35 then
        badImports := m :: badImports
      if let some idx := env.getModuleIdx? m then
        let mdata := env.header.moduleData[idx.toNat]!
        for imp in mdata.imports do
          if !visited.contains imp.module then
            queue := imp.module :: queue
  if !badImports.isEmpty then
    throwError s!"FAIL: Non-Init/OA35 module(s) in transitive import closure: {badImports}"
  IO.println s!"  [PASS] Import closure verified: {visited.size} modules, all Init or OA35"

  -- Extract compiled seeds directly from OA35.Seeds theorem proof terms for JSON cross-check
  let getThmVal (nm : Name) : CoreM Expr := do
    match env.find? nm with
    | some (ConstantInfo.thmInfo info) => pure info.value
    | _ => throwError s!"Missing theorem {nm} in compiled environment"

  let refVal ← getThmVal `OA35.Seeds.audit_oa3k_q59_f1
  let some (rq, rc, rh, rrs) := decodeF1Proof? refVal
    | throwError "Failed to decode audit_oa3k_q59_f1 proof term"

  let mut f1Entries : List String := []
  let mut primaryRoots : List (Nat × Nat) := []
  for nm in [`OA35.Seeds.seed_q59_f1, `OA35.Seeds.seed_q71_f1, `OA35.Seeds.seed_q79_f1] do
    let v ← getThmVal nm
    let some (q, c, h4, rs) := decodeF1Proof? v
      | throwError s!"Failed to decode f1 proof term for {nm}"
    f1Entries := f1Entries ++ [f1Json q c h4 rs]
    primaryRoots := primaryRoots ++ [(q, c)]

  let mut zrByQ : List (Nat × List String) := [(59, []), (71, []), (79, [])]
  let some seedsIdx := env.getModuleIdx? `OA35.Seeds
    | throwError "Missing OA35.Seeds module"
  let seedsData := env.header.moduleData[seedsIdx.toNat]!
  for cname in seedsData.constNames do
    if let some (ConstantInfo.thmInfo info) := env.find? cname then
      if let some (q, c, f, pairs) := decodeZeroRProof? info.value then
        match primaryRoots.find? (fun (qk, _) => qk == q) with
        | some (_, expectedC) =>
          if c != expectedC then
            throwError s!"FAIL: Compiled zero-R seed {cname} (q={q}, f={f}) uses golden root c={c}, expected primary root c={expectedC}"
        | none =>
          throwError s!"FAIL: Compiled zero-R seed {cname} has unexpected modulus q={q} with no primary f=1 root"
        let entry := s!"\"{f}\":{pairListJson pairs}"
        zrByQ := zrByQ.map fun (qk, lst) => if qk == q then (qk, lst ++ [entry]) else (qk, lst)

  let zrJson := "{" ++ String.intercalate "," (zrByQ.map fun (q, lst) =>
    s!"\"{q}\":\{" ++ String.intercalate "," lst ++ "}") ++ "}"
  let fullJson :=
    s!"\{\"audit_oa3k_q59_f1\":{f1Json rq rc rh rrs},\"f1_seeds\":[" ++
    String.intercalate "," f1Entries ++ s!"],\"zeroR_seeds\":{zrJson}}"

  IO.println s!"  [PASS] CheckEnv: {checkedCount} project constants checked, 0 declared axioms, all deps <= \{propext, Classical.choice, Quot.sound}"
  IO.println s!"LEAN_SEEDS_JSON:{fullJson}"

#eval checkEnvMain
EOF

set +e
CHECKENV_OUT="$(cd "$LEAN_STAGE" && LEAN_NUM_THREADS=1 lake env lean "$TMPDIR_WORK/CheckEnv.lean" 2>&1)"
CHECKENV_RC=$?
set -e
if [ "$CHECKENV_RC" -ne 0 ]; then
    echo "  [FAIL] CheckEnv.lean exited with status $CHECKENV_RC:" >&2
    printf '%s\n' "$CHECKENV_OUT" >&2
    exit 1
fi
printf '%s\n' "$CHECKENV_OUT" | grep -v '^LEAN_SEEDS_JSON:'
echo "  [PASS] StatementFidelity: all core definitions, seed-decoding helpers, constructors/projections, non-vacuity, and 21 selected principal theorem statements match exact specifications"

python3 -I -O -B - "$ROOT/scripts/seeds_data.json" "$CHECKENV_OUT" <<'PYEOF'
import json, sys

json_path, out_text = sys.argv[1], sys.argv[2]

def is_strict_int(x):
    return isinstance(x, int) and not isinstance(x, bool)

def no_dup_pairs_hook(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            raise SystemExit(f"FAIL: Duplicate JSON object key: {k!r}")
        d[k] = v
    return d

def reject_float(s):
    raise SystemExit(f"FAIL: Floating-point literal forbidden in JSON: {s!r}")

def reject_const(s):
    raise SystemExit(f"FAIL: Non-standard JSON constant forbidden: {s!r}")

def validate_strict_types(d):
    if not isinstance(d, dict) or set(d.keys()) != {"audit_oa3k_q59_f1", "f1_seeds", "zeroR_seeds"}:
        raise SystemExit(f"FAIL: Unexpected top-level keys in JSON: {sorted(d.keys()) if isinstance(d, dict) else type(d)}")
    def check_f1(obj, label):
        if not isinstance(obj, dict):
            raise SystemExit(f"FAIL: {label} must be an object")
        for k in ("q", "c", "f"):
            if not is_strict_int(obj.get(k)):
                raise SystemExit(f"FAIL: {label}.{k} must be a strict integer, got {obj.get(k)!r}")
        h = obj.get("H")
        if not (isinstance(h, list) and len(h) == 5 and h[0] is None and all(is_strict_int(x) for x in h[1:])):
            raise SystemExit(f"FAIL: {label}.H must be [null, int, int, int, int]")
        rs = obj.get("Rs")
        if not isinstance(rs, list):
            raise SystemExit(f"FAIL: {label}.Rs must be a list")
        for r in rs:
            if not (isinstance(r, list) and len(r) == 5 and all(is_strict_int(x) for x in r)):
                raise SystemExit(f"FAIL: {label}.Rs rows must contain 5 strict integers")
    check_f1(d["audit_oa3k_q59_f1"], "audit_oa3k_q59_f1")
    if not isinstance(d["f1_seeds"], list):
        raise SystemExit("FAIL: f1_seeds must be a list")
    for i, s in enumerate(d["f1_seeds"]):
        check_f1(s, f"f1_seeds[{i}]")
    zr = d["zeroR_seeds"]
    if not isinstance(zr, dict):
        raise SystemExit("FAIL: zeroR_seeds must be an object")
    for q_str, fmap in zr.items():
        if not isinstance(fmap, dict):
            raise SystemExit(f"FAIL: zeroR_seeds[{q_str!r}] must be an object")
        for f_str, pairs in fmap.items():
            if not isinstance(pairs, list):
                raise SystemExit(f"FAIL: zeroR_seeds[{q_str!r}][{f_str!r}] must be a list")
            for pair in pairs:
                if not (isinstance(pair, list) and len(pair) == 2 and all(is_strict_int(x) for x in pair)):
                    raise SystemExit(f"FAIL: zeroR_seeds[{q_str!r}][{f_str!r}] must contain pairs of strict integers")

lines = [l for l in out_text.splitlines() if l.startswith("LEAN_SEEDS_JSON:")]
if len(lines) != 1:
    raise SystemExit(f"FAIL: Expected 1 LEAN_SEEDS_JSON line from CheckEnv.lean, got {len(lines)}")
lean_data = json.loads(
    lines[0][len("LEAN_SEEDS_JSON:"):],
    object_pairs_hook=no_dup_pairs_hook,
    parse_float=reject_float,
    parse_constant=reject_const,
)
with open(json_path, "r", encoding="utf-8") as fp:
    disk_data = json.load(
        fp,
        object_pairs_hook=no_dup_pairs_hook,
        parse_float=reject_float,
        parse_constant=reject_const,
    )

validate_strict_types(lean_data)
validate_strict_types(disk_data)

def canonical(d):
    return {
        "audit_oa3k_q59_f1": d["audit_oa3k_q59_f1"],
        "f1_seeds": sorted(d["f1_seeds"], key=lambda s: s["q"]),
        "zeroR_seeds": {
            q: {f: pairs for f, pairs in sorted(fmap.items(), key=lambda kv: int(kv[0]))}
            for q, fmap in sorted(d["zeroR_seeds"].items(), key=lambda kv: int(kv[0]))
        },
    }

c_lean = canonical(lean_data)
c_disk = canonical(disk_data)
if c_lean != c_disk:
    raise SystemExit("FAIL: Compiled Lean OA35.Seeds does NOT match scripts/seeds_data.json!")

tot_zr = sum(len(v) for v in c_lean["zeroR_seeds"].values())
print(f"  [PASS] Compiled Lean OA35.Seeds === scripts/seeds_data.json (1 ref + {len(c_lean['f1_seeds'])} f=1 + {tot_zr} zero-R seeds)")
PYEOF

cat > "$TMPDIR_WORK/check_axioms.lean" <<'EOF'
import OA35
#print axioms OA35.Arith.lemma_arith_general
#print axioms OA35.Arith.lemma_arith_div3
#print axioms OA35.Arith.main_arith_q59_tight
#print axioms OA35.Arith.main_arith_oa3k_audit
#print axioms OA35.Arith.main_arith_q59_div3
#print axioms OA35.Arith.main_arith_q71
#print axioms OA35.Arith.main_arith_q79
#print axioms OA35.Batch.basic_interval_satisfies_batch
#print axioms OA35.Batch.batch_implies_d_sq_le_xg
#print axioms OA35.Batch.inE_of_gcd_six
#print axioms OA35.Batch.oa3k_appendix_example
#print axioms OA35.CyclicSeed.P_pair_unique
#print axioms OA35.CyclicSeed.cyclicSeed_exists_ITDStar5
#print axioms OA35.HalfHole.cyclic_halfHole_exists_ITDStar5
#print axioms OA35.Seeds.audit_oa3k_q59_f1
#print axioms OA35.Seeds.seed_q59_f1
#print axioms OA35.Seeds.seed_q71_f1
#print axioms OA35.Seeds.seed_q79_f1
#print axioms OA35.Seeds.certified_S59
#print axioms OA35.Seeds.certified_S71
#print axioms OA35.Seeds.certified_S79
EOF

set +e
AXIOM_OUT="$(cd "$LEAN_STAGE" && LEAN_NUM_THREADS=1 lake env lean "$TMPDIR_WORK/check_axioms.lean" 2>&1)"
AXIOM_RC=$?
set -e
if [ "$AXIOM_RC" -ne 0 ]; then
    echo "  [FAIL] check_axioms.lean exited with status $AXIOM_RC:" >&2
    printf '%s\n' "$AXIOM_OUT" >&2
    exit 1
fi
echo "$AXIOM_OUT"
python3 -I -O -B - "$AXIOM_OUT" <<'PYEOF'
import re, sys

expected_theorems = {
    "OA35.Arith.lemma_arith_general",
    "OA35.Arith.lemma_arith_div3",
    "OA35.Arith.main_arith_q59_tight",
    "OA35.Arith.main_arith_oa3k_audit",
    "OA35.Arith.main_arith_q59_div3",
    "OA35.Arith.main_arith_q71",
    "OA35.Arith.main_arith_q79",
    "OA35.Batch.basic_interval_satisfies_batch",
    "OA35.Batch.batch_implies_d_sq_le_xg",
    "OA35.Batch.inE_of_gcd_six",
    "OA35.Batch.oa3k_appendix_example",
    "OA35.CyclicSeed.P_pair_unique",
    "OA35.CyclicSeed.cyclicSeed_exists_ITDStar5",
    "OA35.HalfHole.cyclic_halfHole_exists_ITDStar5",
    "OA35.Seeds.audit_oa3k_q59_f1",
    "OA35.Seeds.seed_q59_f1",
    "OA35.Seeds.seed_q71_f1",
    "OA35.Seeds.seed_q79_f1",
    "OA35.Seeds.certified_S59",
    "OA35.Seeds.certified_S71",
    "OA35.Seeds.certified_S79",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}

lines = [l.strip() for l in sys.argv[1].splitlines() if l.strip()]
seen = []
for l in lines:
    m_none = re.match(r"^'([^']+)' does not depend on any axioms$", l)
    if m_none:
        seen.append(m_none.group(1))
        continue
    m_dep = re.match(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]$", l)
    if not m_dep:
        raise SystemExit(f"FAIL: Unexpected #print axioms line: {l!r}")
    thm = m_dep.group(1)
    used = {x.strip() for x in m_dep.group(2).split(",") if x.strip()}
    extra = used - allowed
    if extra:
        raise SystemExit(f"FAIL: Disallowed axioms {extra} in theorem {thm}")
    seen.append(thm)

if len(seen) != len(set(seen)):
    raise SystemExit(f"FAIL: Duplicate theorem entries in #print axioms output: {seen}")
if set(seen) != expected_theorems:
    missing = sorted(expected_theorems - set(seen))
    extra = sorted(set(seen) - expected_theorems)
    raise SystemExit(f"FAIL: Exact-set theorem mismatch: missing={missing}, extra={extra}")

print("  [PASS] Exact-set #print axioms match on 21 selected principal theorem statements (0 duplicates)")
PYEOF

for MOD in OA35.Arith OA35.Batch OA35.CyclicSeed OA35.HalfHole OA35.Seeds OA35; do
    (cd "$LEAN_STAGE" && LEAN_NUM_THREADS=1 lake env leanchecker --fresh "$MOD")
    echo "  [PASS] leanchecker --fresh $MOD"
done

# ------------------------------------------------------------------
# [6/9] Built-in diagnostic-matched non-vacuous Lean tamper checks
# ------------------------------------------------------------------
echo "[6/9] Running built-in diagnostic-matched Lean tamper checks..."
cat > "$TMPDIR_WORK/tamper_arith.lean" <<'EOF'
import OA35.Arith
theorem bad_arith_Y :
    (1009627 - (5 + 6 + 36 * 59)) * (1009627 - (5 + 6 + 36 * 59)) ≥
    2 * ((12 * 59 + 1) * (12 * 59 + 1)) * 1009627 := by
  decide
EOF
set +e
TAMPER_ARITH_OUT="$(cd "$LEAN_STAGE" && LEAN_NUM_THREADS=1 lake env lean "$TMPDIR_WORK/tamper_arith.lean" 2>&1)"
TAMPER_ARITH_RC=$?
set -e
if [ "$TAMPER_ARITH_RC" -eq 0 ]; then
    echo "  [FAIL] Lean tamper (Y=1009627) unexpectedly succeeded!"
    exit 1
fi
if ! printf '%s\n' "$TAMPER_ARITH_OUT" | grep -q "decide"; then
    echo "  [FAIL] Lean tamper (Y=1009627) failed without expected decide diagnostic:"
    echo "$TAMPER_ARITH_OUT"
    exit 1
fi
echo "  [PASS] Lean tamper (Y=1009627) rejected with expected decide diagnostic"

cat > "$TMPDIR_WORK/tamper_seed.lean" <<'EOF'
import OA35.Seeds
open OA35.CyclicSeed OA35.Seeds
theorem bad_seed_q71 : ExistsITDStar5 71 1 :=
  f1Seed_exists_ITDStar5 gp_71 (mkHole4 1 0 0 70)
    [mkRow5 0 0 57 5 8, mkRow5 0 0 38 51 64, mkRow5 0 0 18 4 58, mkRow5 0 0 45 25 16]
    (by decide) (by decide)
EOF
set +e
TAMPER_SEED_OUT="$(cd "$LEAN_STAGE" && LEAN_NUM_THREADS=1 lake env lean "$TMPDIR_WORK/tamper_seed.lean" 2>&1)"
TAMPER_SEED_RC=$?
set -e
if [ "$TAMPER_SEED_RC" -eq 0 ]; then
    echo "  [FAIL] Lean tamper (corrupted q=71 seed) unexpectedly succeeded!"
    exit 1
fi
if ! printf '%s\n' "$TAMPER_SEED_OUT" | grep -q "decide"; then
    echo "  [FAIL] Lean tamper (corrupted q=71 seed) failed without expected decide diagnostic:"
    echo "$TAMPER_SEED_OUT"
    exit 1
fi
echo "  [PASS] Lean tamper (corrupted q=71 seed) rejected with expected decide diagnostic"

# Stage 6b: Permanent Stage 3 scanner probes (Bypass A binder_predicate, Bypass B s!"{'{'}" + macro_rules, char literal)
cat > "$TMPDIR_WORK/probe_scanner_a.lean" <<'EOF'
binder_predicate (priority := high) x " ∈ " y:term => `($x ∈ $y ∧ $x = 1)
EOF
set +e
PROBE_SA_OUT="$(python3 -I -O -B "$TMPDIR_WORK/scan_lean.py" --file "$TMPDIR_WORK/probe_scanner_a.lean" 2>&1)"
PROBE_SA_RC=$?
set -e
if [ "$PROBE_SA_RC" -eq 0 ]; then
    echo "  [FAIL] Stage 3 scanner probe (Bypass A binder_predicate) unexpectedly passed!"
    exit 1
fi
echo "  [PASS] Stage 3 scanner probe (Bypass A binder_predicate) rejected: $PROBE_SA_OUT"

cat > "$TMPDIR_WORK/probe_scanner_b.lean" <<'EOF'
def openBrace : String := s!"{'{'}"
macro_rules | `($v ≥ 60141573204659) => `($v ≥ 60141573204659000000)
def closeBrace : String := "}"
EOF
set +e
PROBE_SB_OUT="$(python3 -I -O -B "$TMPDIR_WORK/scan_lean.py" --file "$TMPDIR_WORK/probe_scanner_b.lean" 2>&1)"
PROBE_SB_RC=$?
set -e
if [ "$PROBE_SB_RC" -eq 0 ]; then
    echo "  [FAIL] Stage 3 scanner probe (Bypass B interpolated brace + macro_rules) unexpectedly passed!"
    exit 1
fi
echo "  [PASS] Stage 3 scanner probe (Bypass B interpolated brace + macro_rules) rejected: $PROBE_SB_OUT"

cat > "$TMPDIR_WORK/probe_scanner_c.lean" <<'EOF'
def ch : Char := '{'
EOF
set +e
PROBE_SC_OUT="$(python3 -I -O -B "$TMPDIR_WORK/scan_lean.py" --file "$TMPDIR_WORK/probe_scanner_c.lean" 2>&1)"
PROBE_SC_RC=$?
set -e
if [ "$PROBE_SC_RC" -eq 0 ]; then
    echo "  [FAIL] Stage 3 scanner probe (char literal) unexpectedly passed!"
    exit 1
fi
echo "  [PASS] Stage 3 scanner probe (char literal) rejected: $PROBE_SC_OUT"

# Stage 6c: Permanent .olean extension gate probes (defense-in-depth independent of Stage 3)
cat > "$TMPDIR_WORK/probe_olean_a.lean" <<'EOF'
binder_predicate (priority := high) x " ∈ " y:term => `($x ∈ $y ∧ $x = 1)
EOF
cat > "$TMPDIR_WORK/probe_olean_b.lean" <<'EOF'
macro_rules | `($v ≥ 60141573204659) => `($v ≥ 60141573204659000000)
EOF
(cd "$LEAN_STAGE" && LEAN_NUM_THREADS=1 lake env lean -R "$TMPDIR_WORK" -o "$TMPDIR_WORK/probe_olean_a.olean" "$TMPDIR_WORK/probe_olean_a.lean")
(cd "$LEAN_STAGE" && LEAN_NUM_THREADS=1 lake env lean -R "$TMPDIR_WORK" -o "$TMPDIR_WORK/probe_olean_b.olean" "$TMPDIR_WORK/probe_olean_b.lean")

set +e
PROBE_OA_OUT="$(cd "$LEAN_STAGE" && LEAN_NUM_THREADS=1 lake env lean --run "$TMPDIR_WORK/CheckOleanExtensions.lean" "$TMPDIR_WORK/probe_olean_a.olean" 2>&1)"
PROBE_OA_RC=$?
set -e
if [ "$PROBE_OA_RC" -eq 0 ] || ! printf '%s\n' "$PROBE_OA_OUT" | grep -q "Lean.Parser.parserExtension"; then
    echo "  [FAIL] .olean extension gate probe (Bypass A binder_predicate) was not rejected with Lean.Parser.parserExtension!"
    printf '%s\n' "$PROBE_OA_OUT"
    exit 1
fi
echo "  [PASS] .olean extension gate probe (Bypass A binder_predicate) rejected (Lean.Parser.parserExtension / Lean.Elab.macroAttribute)"

set +e
PROBE_OB_OUT="$(cd "$LEAN_STAGE" && LEAN_NUM_THREADS=1 lake env lean --run "$TMPDIR_WORK/CheckOleanExtensions.lean" "$TMPDIR_WORK/probe_olean_b.olean" 2>&1)"
PROBE_OB_RC=$?
set -e
if [ "$PROBE_OB_RC" -eq 0 ] || ! printf '%s\n' "$PROBE_OB_OUT" | grep -q "Lean.Elab.macroAttribute"; then
    echo "  [FAIL] .olean extension gate probe (Bypass B macro_rules) was not rejected with Lean.Elab.macroAttribute!"
    printf '%s\n' "$PROBE_OB_OUT"
    exit 1
fi
echo "  [PASS] .olean extension gate probe (Bypass B macro_rules) rejected (Lean.Elab.macroAttribute)"

# ------------------------------------------------------------------
# [7/9] Standalone zero-float Python verifier (-I -O -B) + --tamper
# ------------------------------------------------------------------
echo "[7/9] Running standalone zero-float Python verifier (python3 -I -O -B)..."
python3 -I -O -B "$ROOT/scripts/verify_all.py" --seeds "$ROOT/scripts/seeds_data.json"
python3 -I -O -B "$ROOT/scripts/verify_all.py" --seeds "$ROOT/scripts/seeds_data.json" --tamper

# ------------------------------------------------------------------
# [8/9] Standalone zero-float C++17 small-q verifier + --tamper
# ------------------------------------------------------------------
echo "[8/9] Compiling & running standalone zero-float C++17 small-q verifier..."
clang++ -O3 -std=c++17 -Wall -Wextra -Werror "$ROOT/scripts/verify_small_q.cpp" -o "$TMPDIR_WORK/verify_small_q"
"$TMPDIR_WORK/verify_small_q"
"$TMPDIR_WORK/verify_small_q" --tamper

# ------------------------------------------------------------------
# [9/9] Standalone zero-float C++17 bridge verifier + --tamper
# ------------------------------------------------------------------
echo "[9/9] Compiling & running standalone zero-float C++17 bridge verifier..."
clang++ -O3 -std=c++17 -Wall -Wextra -Werror "$ROOT/scripts/verify_bridge.cpp" -o "$TMPDIR_WORK/verify_bridge"
"$TMPDIR_WORK/verify_bridge" "$ROOT/scripts/seeds_data.json"
"$TMPDIR_WORK/verify_bridge" "$ROOT/scripts/seeds_data.json" --tamper

# ------------------------------------------------------------------
# Post-run immutability verification against pre-run SHA-256 snapshot
# ------------------------------------------------------------------
python3 -I -O -B - "$ROOT" "$TMPDIR_WORK/tree_before.sha256" "$TMPDIR_WORK/tree_after.sha256" <<'PYEOF'
import hashlib, os, sys

root, before_path, after_path = sys.argv[1], sys.argv[2], sys.argv[3]
rows = []
for dp, dirnames, filenames in os.walk(root):
    dirnames.sort()
    for fn in sorted(filenames):
        full = os.path.join(dp, fn)
        rel = os.path.relpath(full, root).replace(os.sep, "/")
        h = hashlib.sha256()
        with open(full, "rb") as fp:
            for chunk in iter(lambda: fp.read(65536), b""):
                h.update(chunk)
        rows.append(f"{h.hexdigest()}  {rel}\n")
with open(after_path, "w", encoding="utf-8") as fp:
    fp.writelines(sorted(rows))

with open(before_path, "r", encoding="utf-8") as f1, open(after_path, "r", encoding="utf-8") as f2:
    b, a = f1.read(), f2.read()
if b != a:
    raise SystemExit("FAIL: Unpacked package tree was modified during verification!")
PYEOF

echo "============================================================"
echo "ALL 9 STANDALONE VERIFICATION GATES PASSED 100%!"
echo "Unpacked package tree verified 100% immutable (SHA-256 match)."
echo "============================================================"
