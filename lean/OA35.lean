import OA35.Arith
import OA35.Batch
import OA35.CyclicSeed
import OA35.HalfHole
import OA35.Seeds

/-!
# OA35 — Root Module for Formalized `OA(3, 5, v)` Existence Lower Bound Improvements

Pure `Init`-only Lean 4.33.1 formalization (zero Mathlib, zero proof-holes or extra
trust assumptions, compiled with `-DwarningAsError=true`).

Modules:
  - `OA35.Arith`: Pure-`Nat` general & tightened Lemma 4.3 (`Y = 1_009_628`,
    `v ≥ 60_141_573_204_659`), Zhang & Cao Theorem 1.6 check (`60_185_900_000_003`), mod-3
    sharpening (`Y₀ = 449_362`), and multi-seed bounds (`q = 71, 79`).
  - `OA35.Batch`: Formal parameter arithmetic for Lemma A.2, set `E`,
    basic-interval soundness, and pruning bound `d^2 ≤ x * g`.
  - `OA35.CyclicSeed`: Full `(5*)` combinatorial definition `ITDStar5 q f`, MDS
    pair-independence proof for `P = ⟨X, Z⟩`, cyclic-shift equivariance, and
    master reduction theorem `cyclicSeed_exists_ITDStar5`.
  - `OA35.HalfHole`: Infinite Universal Cyclic-Golden Half-Hole Theorem
    `cyclic_halfHole_exists_ITDStar5` (`ITD*(3, 5; q + (q-1)/2, (q-1)/2)` for every
    odd `GoldenParams q c inv1 inv2`).
  - `OA35.Seeds`: Kernel-verified `ExistsITDStar5 q f` proofs for all 76 seeds
    (Zhang & Cao's `q = 59` reference seed + 3 primary `f = 1` seeds for `q ∈ {59, 71, 79}`
    + all 72 zero-`R` multi-`f` seeds comprising `S_59`, `S_71`, `S_79`).

Author: Anders Houlberg, Ainders Math Lab, Copenhagen (ORCID: 0009-0001-5943-3957)
-/
