# Existence Lower Bound for Orthogonal Arrays $\mathrm{OA}(3, 5, v)$

**Author:** Anders Houlberg, Ainders Math Lab, Copenhagen (ORCID: 0009-0001-5943-3957)  
**Version:** 1.0.8  
**License:** MIT (see `LICENSE`)

## Overview

This self-contained package accompanies the paper `paper/main.pdf` (*Sharpening the Existence Lower Bound for Orthogonal Arrays $\mathrm{OA}(3, 5, v)$*). Building on the recursive inflation framework of Zhang and Cao (`arXiv:2612.40199v1`) together with Ji and Yin (2010), MacNeish (1922), and Bush (1952), we prove that an orthogonal array $\mathrm{OA}(3, 5, v)$ exists for every integer
$$v \ge 29{,}189{,}563$$
using **75 self-contained, Lean-verified explicit coordinate** $\mathrm{ITD}^*(3, 5; q+f, f)$ seeds across $q \in \{59, 71, 79\}$, a pure-`Init` Lean 4.33.1 formalization of the combinatorial seed constructions, Universal Cyclic-Golden Half-Hole Theorem ($f = (q-1)/2$, extending prior odd-prime-power existence of Li & Cao 2024, 2026 to a Lean-verified explicit cyclic-golden realization valid for odd composite moduli admitting `GoldenParams`), batch-splitting parameter arithmetic, and pure-`Nat` arithmetic covering lemmas ($v \ge 60{,}141{,}573{,}204{,}659$ in general and $v \ge 11{,}913{,}646{,}215{,}599$ when $3 \mid \lceil\sqrt{(v-5)/59}\rceil$), and a zero-float exact-integer C++17 bridge covering all $15{,}046{,}467{,}702{,}610$ targets $v \equiv 2 \pmod 4$ in $[29{,}189{,}566, 60{,}185{,}900{,}000{,}002]$ with **zero external `weights.py` certificates** and **zero sporadic $v \equiv 2 \pmod 4$ families**.

## Epistemic Scope

- **`[PROVED-LEAN]`** (pure `Init`-only Lean 4.33.1, zero Mathlib, checked with compiled statement-fidelity checks on 21 selected principal theorem statements including `inE_of_gcd_six`, full core-definition and seed-helper pinning, kernel import-closure verification, non-vacuity check, and `leanchecker --fresh`): all 75 self-contained, Lean-verified explicit coordinate `ITDStar5` seeds across $q \in \{59, 71, 79\}$ (`seed_q59_f1`, the canonicalized $41\times$ + column-reflection normalization of Zhang & Cao's Lemma 4.1 seed; 2 new $f=1$ seeds `seed_q71_f1`, `seed_q79_f1`; and 72 explicit zero-$R$ multi-$f$ seeds supplied with explicit coordinates and Lean witnesses here, covering 7 previously established multi-$f$ parameter pairs—the 5 hole sizes $f \in \{7, 12, 13, 28, 29\}$ at $q=59$ announced without coordinates in Zhang & Cao Section 5, where Appendix A uses only $\{1, 13, 28, 29\}$, and the odd-prime-power half-hole parameters $(59, 29)$, $(71, 35)$, $(79, 39)$ established by Li & Cao 2024, 2026—together with 65 additional multi-$f$ parameter pairs across $q \in \{59, 71, 79\}$) plus independent verification of Zhang & Cao's verbatim printed $q=59, f=1$ reference seed (`audit_oa3k_q59_f1`) (`OA35.Seeds`), Universal Cyclic-Golden Half-Hole Theorem (`OA35.HalfHole`), pure-`Nat` arithmetic covering lemmas (`OA35.Arith`, minimal-$Y$ bound $v \ge 60{,}141{,}573{,}204{,}659$ and mod-3 gap-4 bound $v \ge 11{,}913{,}646{,}215{,}599$), and Lemma A.2 parameter arithmetic and pruning bound (`OA35.Batch`). Note: the Lean formalization does **not** formalize the definitions of $\mathrm{OA}$/$\mathrm{TD}$ or the recursive inflation theorems of Zhang & Cao (`arXiv:2612.40199v1`).
- **`[PROVED-EXACT]`** (zero-float pure-stdlib Python & C++17): exhaustive full-array triple verification on all primary $f=1$ seeds, representative multi-$f$ seeds, and Universal Regulus Half-Hole instances ($q \in \{5, 7, 11, 13, 17, 19, 25, 35\}$, including composite prime power $q = 25$ and non-prime-power composite $q = 35$) (`scripts/verify_all.py`); exhaustive unrestricted small-$q$ obstructions ($q \in \{3, 4\}$), exhaustive $q = 7$ linear-coset obstruction, and general cyclic-golden $f=1$ nonexistence for $q \in \{4, 9, 11, 16, 19, 29, 31, 41\}$ (`scripts/verify_small_q.cpp`); exact 64/128-bit integer bridge over all $15{,}046{,}467{,}702{,}610$ orders $v \equiv 2 \pmod 4$ in $[29{,}189{,}566, 60{,}185{,}900{,}000{,}002]$ loading and self-certifying its seeds directly from `scripts/seeds_data.json` (`scripts/verify_bridge.cpp`).
- **`[PROVED-ANALYTIC]`**: recursive design glue from Zhang & Cao (`arXiv:2612.40199v1`: Theorem 1.1, Theorem 2.1, Lemmas 2.2, 3.1, 3.2, Construction 3.3, Theorem 4.2, Lemma A.2), classical direct product (MacNeish 1922, Bush 1952), unrestricted $\mathrm{ITD}^*(3, 5; q+1, 1)$ nonexistence for $q \in \{5, 6\}$ via derived $\mathrm{TD}(2, 4, q)$ / $\mathrm{TD}(2, 4, q+1)$ designs and Tarry's theorem ($N(6) = 1 < 2$), and the self-contained proof of the Universal Regulus Half-Hole Theorem (Proposition 4.2, extending prior odd-prime-power half-hole existence of Li & Cao 2024, 2026 to composite odd integers with $\gcd(q, 6) = 1$).
- **`[OPEN]`**: remaining orders $v \equiv 2 \pmod 4$ with $v \le 29{,}189{,}562$ not covered by our minimal-dependency bridge ($132{,}327$ orders excluding the known nonexistent orders $v = 2, 6$; a subset of these is already settled by known partial families omitted from our bridge, such as Yin--Wang--Ji--Li 2011, Li--Cao 2024, and their direct products), unrestricted $f=1$ seeds $\mathrm{ITD}^*(3, 5; q+1, 1)$ for $7 \le q \le 58$, and self-contained seeds for $k = 6, 7$.

## Directory Layout

- `paper/main.tex`, `paper/main.pdf` — Complete manuscript and deterministically compiled PDF.
- `lean/` — Pure `Init`-only Lean 4.33.1 project (`OA35.lean`, `OA35/{Arith,Batch,CyclicSeed,HalfHole,Seeds}.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`).
- `scripts/seeds_data.json` — Machine-readable table of all 76 certified seeds (1 verbatim Zhang & Cao reference + 3 primary $f=1$ + 72 explicit zero-$R$ multi-$f$), cross-checked programmatically against compiled `OA35.Seeds`.
- `scripts/verify_all.py` — Zero-float pure-stdlib Python verifier (explicit `check()` guards, zero bare `assert`s, safe under `python3 -I -O -B`).
- `scripts/verify_small_q.cpp` — Zero-float exact C++17 verifier for exhaustive unrestricted small-$q$ obstructions ($q \in \{3, 4\}$), exhaustive $q = 7$ linear-coset obstruction, and cyclic-golden $f=1$ prime minimality ($q < 59$).
- `scripts/verify_bridge.cpp` — Zero-float exact 64/128-bit C++17 bridge verifier loading and self-certifying seeds directly from `scripts/seeds_data.json` (`clang++ -O3 -std=c++17 -Wall -Wextra -Werror`).
- `verify_all.sh` — Single-command end-to-end verification gate (keeps the unpacked tree 100% immutable by building in an ephemeral `mktemp -d` directory and verifying pre/post SHA-256 tree snapshots).
- `SHA256SUMS` — Exact SHA-256 manifest of all package files.

## Requirements & Quick Verification

Requirements: Lean `4.33.1` (`elan`/`lake`/`leanchecker`), Python `3.10+`, and a C++17 compiler (`clang++`).

```bash
shasum -a 256 -c SHA256SUMS
./verify_all.sh
```

`verify_all.sh` runs 9 verification stages:
1. Exact `SHA256SUMS` bijection, zero stray files, and zero pre-existing `.olean` files;
2. Anchored exact Lean `4.33.1` version check;
3. Hardened comment-aware multiline Lean hygiene and invisible-Unicode scan (stripping only `--` and nested `/- ... -/` comments, outright banning double quotes `"` and standalone char literals `'...'` in Lean proof sources to eliminate lexer desync, and banning meta/compiler/syntax loopholes including `binder_predicate`, `macro_rules`, `unif_hint`, `default_instance`, `instance`, `attribute`, `csimp`, `scoped`, `local`, `export`, `variable`, `dbg_trace`, `elab_as_elim`, `builtin_initialize`, `register_simp_attr`, `declare_simp_like_tactic`, and `+native` flags);
4. Cold 0-`.olean` sequential per-module build (`-DwarningAsError=true`, `LEAN_NUM_THREADS=1`) in an ephemeral staging directory (note: while modules are built sequentially with `LEAN_NUM_THREADS=1`, Lean 4.33.1's internal elaborator may transiently utilize up to ~3 CPU cores during `OA35.Seeds`);
5. Standalone `Lean.readModuleData` `.olean` persistent-extension and import audit (`CheckOleanExtensions.lean`, importing **only** `Lean` prior to `CheckEnv.lean`, verifying `Init`/`OA35` direct imports only and enforcing a strict allowlist of benign Lean 4.33.1 extensions with zero parser/macro/elaborator/unification-hint/default-instance/coercion/export extensions), followed by compiled `.olean` full-environment axiom check (`Lean.collectAxioms`), kernel-level transitive import-closure check (verifying every imported module is `Init` or `OA35`), compiled typeclass-instance audit (verifying `OA35.*` declares zero custom instances and `ITDStar5.mk` uses only core `instLTFin`/`instLENat`), statement-fidelity typecheck on 21 selected principal theorem statements (including `OA35.Batch.inE_of_gcd_six`) with explicit core-definition, seed-helper, and core-instance pinning (with `[PASS] StatementFidelity` emitted only after `CheckEnv.lean` exits with status 0), strict-JSON programmatic `OA35.Seeds` $\equiv$ `scripts/seeds_data.json` cross-check (including golden-root verification), exact-set `#print axioms` on all 21 selected principal theorem statements, and `leanchecker --fresh` on all 6 modules;
6. Diagnostic-matched Lean tamper checks (`Y=1009627` and corrupted `q=71` seed), plus permanent Stage 3 scanner probes (`binder_predicate`, interpolated brace + `macro_rules`, and char literal) and standalone `.olean` extension gate probes (compiling ephemeral `binder_predicate` and `macro_rules` `.olean` files and verifying `CheckOleanExtensions.lean` rejects `Lean.Parser.parserExtension` and `Lean.Elab.macroAttribute`);
7. Zero-float Python verification (`python3 -I -O -B scripts/verify_all.py` + `--tamper`);
8. Zero-float C++17 small-$q$ obstruction & minimality verification (`scripts/verify_small_q.cpp` + `--tamper`, with pinned exact search-size and completion-node assertions across all searches—including `1,156,236` calls / `1,156,380` nodes at $q = 4$ and `3,528,120` calls / `3,634,406` nodes at $q = 7$, plus fail-closed uncovered-count invariants on both completion solvers—and paired positive and negative controls for all three search engines: $q = 5, f = 2$ exact-cover completion & full $(5^*)$ triple check, $q = 7, f = 3$ Regulus linear-coset hole control plus direct Vandermonde `completeLinearCosetsQ7` mask control, and $q = 59, f = 1$ real `generateCyclicGoldenOrbits` generator control producing all `13,036` distinct admissible projection-mask pairs + explicit/paired controls and $q = 11$ injected-orbit control);
9. Zero-float C++17 bridge verification (`scripts/verify_bridge.cpp scripts/seeds_data.json` + `--tamper`, including a strict JSON parser with a `MAX_JSON_DEPTH = 64` recursion-depth guard, a non-vacuous positive+negative control pair at $V_{\mathrm{end}} = 59 \cdot 2826^2 - 2 = 471{,}190{,}282$, fail-closed certified basic-interval endpoint guards, and an upper-sweep over-coverage sentinel check at $v = 29{,}189{,}562$), followed by SHA-256 tree-immutability verification.

## Deterministic PDF Build

`paper/main.pdf` was compiled deterministically with Tectonic `0.17.0` (`Tectonic 0.17.0+20260731`). To reproduce the exact PDF bytes without modifying the unpacked release tree, copy `paper/` to a temporary directory and run:

```bash
cp -R paper /tmp/oa35_pdf_check && cd /tmp/oa35_pdf_check
SOURCE_DATE_EPOCH=0 FORCE_SOURCE_DATE=1 OMP_NUM_THREADS=1 \
  tectonic --only-cached -Z deterministic-mode --keep-logs main.tex
shasum -a 256 main.pdf
```

(Omit `--only-cached` on a first run if the TeX bundle is not yet cached locally.) Expected `paper/main.pdf` SHA-256: `de57d9a8353c4b4c9a57346d6fe52b18d9f8fa833d4527ff745478e220bf5b60`.
