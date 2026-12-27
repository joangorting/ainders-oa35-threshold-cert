/-!
# OA35.CyclicSeed — General Ring `ℤ/qℤ` MDS Submodule & Full `(5*)` ITD* Reduction Theorem

Pure `Init`-only Lean 4.33.1 (zero Mathlib, fully kernel-verified).
Defines the genuine combinatorial design `ITDStar5 q f` (exact `(5*)` unique-coverage
property across all `10` three-column projections and all `(q + f)^3` triples) and proves:

1. `P_pair_unique`: For any `GoldenParams q c inv1 inv2` (`c^2 + c ≡ 1 (mod q)`),
   the free rank-2 MDS submodule `P = ⟨X, Z⟩ ⊆ (ℤ/qℤ)^5` has every pair of
   distinct columns determining a unique `(a, b) ∈ Fin q × Fin q`.
2. `cyclicSeed_exists_ITDStar5`: Any cyclic-shift seed `(holeRows, orbRows, constRows)` whose
   `L1` and `L2` projection lists are exact bijections onto `Fin q` produces a genuine
   `ITDStar5 q holeRows.length` satisfying the full `(5*)` condition on every triple.
3. `zeroR_pairs_exists_ITDStar5`: Specialized zero-`R` general hole-pair theorem for any
   list of pairs `(a_k, b_k)` whose `L1` and `L2` images partition the same subset of `Fin q`.

Author: Anders Houlberg, Ainders Math Lab, Copenhagen (ORCID: 0009-0001-5943-3957)
-/

namespace OA35.CyclicSeed

/-- Pure-`Init` unique existence predicate. -/
def ExistsUnique {α : Type} (P : α → Prop) : Prop :=
  ∃ x, P x ∧ ∀ y, P y → y = x

/-- Helper: count how many of three symbols in `Fin (q + f)` are hole points (`≥ q`). -/
def holeCount3 (q : Nat) (a b c : Nat) : Nat :=
  (if a ≥ q then 1 else 0) + (if b ≥ q then 1 else 0) + (if c ≥ q then 1 else 0)

/--
Genuine combinatorial definition of an `ITD*(3, 5; q + f, f)` design.
Points in each of the 5 groups are indexed by `Fin (q + f)`, where `0 .. q - 1`
are ordinary points and `q .. q + f - 1` are the `f` hole points.
Condition `(5*)`:
  - Every triple from 3 distinct groups (`i < j < k`) with `≤ 1` hole point
    occurs in a UNIQUE block of the design;
  - No block contains `≥ 2` hole points (hence every triple with `≥ 2` hole
    points occurs in `0` blocks).
-/
structure ITDStar5 (q f : Nat) where
  Idx : Type
  block : Idx → Fin 5 → Fin (q + f)
  unique_cover :
    ∀ (i j k : Fin 5), i < j → j < k →
    ∀ (a b c : Fin (q + f)), holeCount3 q a.val b.val c.val ≤ 1 →
      ExistsUnique (fun idx : Idx =>
        block idx i = a ∧ block idx j = b ∧ block idx k = c)
  no_two_holes :
    ∀ (idx : Idx) (i j : Fin 5), i ≠ j →
      ¬ ((block idx i).val ≥ q ∧ (block idx j).val ≥ q)

/-- Propositional existence wrapper for `ITDStar5 q f`. -/
def ExistsITDStar5 (q f : Nat) : Prop := Nonempty (ITDStar5 q f)

/-- Transport `ExistsITDStar5` along an equality `f1 = f2`. -/
theorem existsITDStar5_cast {q f1 f2 : Nat} (h : f1 = f2) (d : ExistsITDStar5 q f1) :
    ExistsITDStar5 q f2 := by
  subst h; exact d

/-- Algebraic parameters for a cyclic-golden free rank-2 MDS submodule over `ℤ/qℤ`. -/
structure GoldenParams (q c inv1 inv2 : Nat) : Prop where
  hq : q ≥ 5
  hc : c < q
  hgold : (c * c + c) % q = 1
  hinv1 : ((q + 2 - c) * inv1) % q = 1
  hinv2 : ((2 * c + 1) * inv2) % q = 1

/-! ### Signed Modular Arithmetic Helpers over `Int` -/

def modQ (q : Nat) (x : Int) : Nat :=
  (x % (q : Int)).toNat

private theorem modQ_lt {q : Nat} (hq : q ≥ 1) (x : Int) : modQ q x < q := by
  dsimp only [modQ]
  have hqpos : (0 : Int) < (q : Int) := by omega
  have h1 : 0 ≤ x % (q : Int) := Int.emod_nonneg x (by omega)
  have h2 : x % (q : Int) < (q : Int) := Int.emod_lt_of_pos x hqpos
  omega

private theorem modQ_coe {q : Nat} (x : Int) (hq : q ≥ 1) :
    ((modQ q x : Nat) : Int) = x % (q : Int) := by
  dsimp only [modQ]
  have h1 : 0 ≤ x % (q : Int) := Int.emod_nonneg x (by omega)
  exact Int.toNat_of_nonneg h1

private theorem modQ_eq_iff {q : Nat} (hq : q ≥ 1) (x y : Int) :
    modQ q x = modQ q y ↔ x % (q : Int) = y % (q : Int) := by
  constructor
  · intro h
    have hx := modQ_coe x hq
    have hy := modQ_coe y hq
    omega
  · intro h
    dsimp only [modQ]
    rw [h]

private theorem modQ_of_nat_lt {q : Nat} (u : Nat) (hu : u < q) :
    modQ q (u : Int) = u := by
  dsimp only [modQ]
  have h : (u : Int) % (q : Int) = (u : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h]
  omega

private theorem modQ_eq_nat {q : Nat} (hq : q ≥ 1) (x : Int) (u : Nat) (hu : u < q)
    (h : x % (q : Int) = (u : Int) % (q : Int)) : modQ q x = u := by
  have h1 := modQ_of_nat_lt u hu
  rw [← h1, modQ_eq_iff hq]
  exact h

private theorem emod_congr_eq {q : Nat} {x y : Int} (h : (x - y) % (q : Int) = 0) :
    x % (q : Int) = y % (q : Int) := by
  have h1 : x = (x - y) + y := by omega
  conv => lhs; rw [h1]
  rw [Int.add_emod, h, Int.zero_add, Int.emod_emod]

private theorem emod_sub_zero_of_eq {q : Nat} {x y : Int} (h : x % (q : Int) = y % (q : Int)) :
    (x - y) % (q : Int) = 0 := by
  rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod]

private theorem emod_neg_zero {q : Nat} {x : Int} (h : x % (q : Int) = 0) :
    (-x) % (q : Int) = 0 := by
  have h1 : -x = 0 - x := by omega
  rw [h1, Int.sub_emod, Int.zero_emod, h, Int.sub_self, Int.zero_emod]

private theorem emod_add_mul_repl {q : Nat} (a b c d : Int)
    (h : b % (q : Int) = c % (q : Int)) :
    (a + b * d) % (q : Int) = (a + c * d) % (q : Int) := by
  rw [Int.add_emod a (b * d), Int.mul_emod b d, h, ← Int.mul_emod c d, ← Int.add_emod]

private theorem emod_add_right_repl {q : Nat} (a b c : Int)
    (h : b % (q : Int) = c % (q : Int)) :
    (a + b) % (q : Int) = (a + c) % (q : Int) := by
  rw [Int.add_emod a b, h, ← Int.add_emod]

private theorem emod_sub_right_repl {q : Nat} (a b c : Int)
    (h : b % (q : Int) = c % (q : Int)) :
    (a - b) % (q : Int) = (a - c) % (q : Int) := by
  rw [Int.sub_emod a b, h, ← Int.sub_emod]

/-! ### MDS Subspace `P = ⟨X, Z⟩` -/

/-- Generator `X = (1, 0, -1, -c, c)` over `Int`. -/
def Xint (c : Int) : Fin 5 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => -c
  | ⟨4, _⟩ => c

/-- Generator `Z = (0, 1, c, -c, -1)` over `Int`. -/
def Zint (c : Int) : Fin 5 → Int
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => -c
  | ⟨4, _⟩ => -1

/-- Subspace element `P(a, b)_col = (a * X_col + b * Z_col) mod q`. -/
def Pval (q c : Nat) (a b : Fin q) (col : Fin 5) : Nat :=
  modQ q ((a.val : Int) * Xint (c : Int) col + (b.val : Int) * Zint (c : Int) col)

private theorem Pval_lt {q c : Nat} (hq : q ≥ 1) (a b : Fin q) (col : Fin 5) :
    Pval q c a b col < q := modQ_lt hq _

/-- Cyclic column shift: `col ↦ (col + s) % 5`. -/
def addCol (col s : Fin 5) : Fin 5 :=
  ⟨(col.val + s.val) % 5, Nat.mod_lt _ (by decide)⟩

/-- Inverse cyclic column shift: `col ↦ (col + 5 - s) % 5`. -/
def subCol (col s : Fin 5) : Fin 5 :=
  ⟨(col.val + 5 - s.val) % 5, Nat.mod_lt _ (by decide)⟩

private theorem addCol_subCol (col s : Fin 5) : subCol (addCol col s) s = col := by
  apply Fin.ext; dsimp only [addCol, subCol]; omega

private theorem subCol_addCol (col s : Fin 5) : addCol (subCol col s) s = col := by
  apply Fin.ext; dsimp only [addCol, subCol]; omega

private theorem gold_int {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2) :
    ((c : Int) * (c : Int) + (c : Int) - 1) % (q : Int) = 0 := by
  have h1 : (((c * c + c) % q : Nat) : Int) = (1 : Int) := by rw [gp.hgold]; rfl
  have h2 : (((c * c + c : Nat) : Int)) % (q : Int) = (1 : Int) := by
    rw [← Int.natCast_emod]; exact h1
  have h3 : ((c : Int) * (c : Int) + (c : Int)) % (q : Int) = (1 : Int) % (q : Int) := by
    have hq1 : (1 : Int) % (q : Int) = 1 := Int.emod_eq_of_lt (by omega) (by have := gp.hq; omega)
    rw [hq1]
    have hcast : ((c * c + c : Nat) : Int) = (c : Int) * (c : Int) + (c : Int) := by
      simp [Int.natCast_add, Int.natCast_mul]
    rw [← hcast]; exact h2
  exact emod_sub_zero_of_eq h3

/-- One-step shift on `P` coordinates: `(a, b) ↦ (b, (c*b - a) mod q)`. -/
def shiftP1 (q c : Nat) (hq : q ≥ 1) (ab : Fin q × Fin q) : Fin q × Fin q :=
  (ab.2, ⟨modQ q ((c : Int) * ab.2.val - ab.1.val), modQ_lt hq _⟩)

/-- Inverse one-step shift on `P` coordinates: `(a', b') ↦ ((c*a' - b') mod q, a')`. -/
def unshiftP1 (q c : Nat) (hq : q ≥ 1) (ab : Fin q × Fin q) : Fin q × Fin q :=
  (⟨modQ q ((c : Int) * ab.1.val - ab.2.val), modQ_lt hq _⟩, ab.1)

private theorem unshiftP1_shiftP1 {q c : Nat} (hq : q ≥ 1) (ab : Fin q × Fin q) :
    unshiftP1 q c hq (shiftP1 q c hq ab) = ab := by
  rcases ab with ⟨a, b⟩
  dsimp only [shiftP1, unshiftP1]
  apply Prod.ext
  · apply Fin.ext; dsimp only
    apply modQ_eq_nat hq _ a.val a.isLt
    have hcoe : ((modQ q ((c : Int) * b.val - a.val) : Nat) : Int) % (q : Int) =
        ((c : Int) * b.val - a.val) % (q : Int) := by
      rw [modQ_coe _ hq, Int.emod_emod]
    rw [emod_sub_right_repl ((c : Int) * b.val) _ _ hcoe]
    have ha : (c : Int) * b.val - ((c : Int) * b.val - a.val) = (a.val : Int) := by omega
    rw [ha]
  · rfl

private theorem shiftP1_unshiftP1 {q c : Nat} (hq : q ≥ 1) (ab : Fin q × Fin q) :
    shiftP1 q c hq (unshiftP1 q c hq ab) = ab := by
  rcases ab with ⟨a, b⟩
  dsimp only [shiftP1, unshiftP1]
  apply Prod.ext
  · rfl
  · apply Fin.ext; dsimp only
    apply modQ_eq_nat hq _ b.val b.isLt
    have hcoe : ((modQ q ((c : Int) * a.val - b.val) : Nat) : Int) % (q : Int) =
        ((c : Int) * a.val - b.val) % (q : Int) := by
      rw [modQ_coe _ hq, Int.emod_emod]
    rw [emod_sub_right_repl ((c : Int) * a.val) _ _ hcoe]
    have hb : (c : Int) * a.val - ((c : Int) * a.val - b.val) = (b.val : Int) := by omega
    rw [hb]

/-- Core shift identity: `P(a, b)(col + 1) = P(shiftP1 (a, b))(col)`. -/
private theorem Pval_shift1 {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2)
    (ab : Fin q × Fin q) (col : Fin 5) :
    Pval q c ab.1 ab.2 (addCol col ⟨1, by decide⟩) =
    Pval q c (shiftP1 q c (by have := gp.hq; omega) ab).1
             (shiftP1 q c (by have := gp.hq; omega) ab).2 col := by
  have hq1 : q ≥ 1 := by have := gp.hq; omega
  have hg := gold_int gp
  rcases ab with ⟨a, b⟩
  dsimp only [Pval, shiftP1]
  rw [modQ_eq_iff hq1]
  have hcoe : ((modQ q ((c : Int) * b.val - a.val) : Nat) : Int) % (q : Int) =
      ((c : Int) * b.val - a.val) % (q : Int) := by
    rw [modQ_coe _ hq1, Int.emod_emod]
  have hrhs : ∀ (x z : Int),
      ((b.val : Int) * x + (modQ q ((c : Int) * b.val - a.val) : Int) * z) % (q : Int) =
      ((b.val : Int) * x + ((c : Int) * b.val - a.val) * z) % (q : Int) :=
    fun x z => emod_add_mul_repl ((b.val : Int) * x) _ _ z hcoe
  rcases col with ⟨colv, hcol⟩
  have hcases : colv = 0 ∨ colv = 1 ∨ colv = 2 ∨ colv = 3 ∨ colv = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · dsimp only [addCol, Xint, Zint]
    rw [hrhs]
    apply emod_congr_eq
    have : (a.val : Int) * 0 + (b.val : Int) * 1 - ((b.val : Int) * 1 + ((c : Int) * b.val - a.val) * 0) = 0 := by omega
    rw [this, Int.zero_emod]
  · dsimp only [addCol, Xint, Zint]
    rw [hrhs]
    apply emod_congr_eq
    have hbc : (b.val : Int) * (c : Int) = (c : Int) * (b.val : Int) := Int.mul_comm _ _
    have : (a.val : Int) * (-1) + (b.val : Int) * c - ((b.val : Int) * 0 + ((c : Int) * b.val - a.val) * 1) = 0 := by omega
    rw [this, Int.zero_emod]
  · dsimp only [addCol, Xint, Zint]
    rw [hrhs]
    apply emod_congr_eq
    have hdiff : (a.val : Int) * (-(c : Int)) + (b.val : Int) * (-(c : Int)) -
        ((b.val : Int) * (-1) + ((c : Int) * b.val - a.val) * (c : Int)) =
        -((b.val : Int) * ((c : Int) * (c : Int) + (c : Int) - 1)) := by
      have h1 : ((c : Int) * (b.val : Int) - (a.val : Int)) * (c : Int) =
          (b.val : Int) * ((c : Int) * (c : Int)) - (a.val : Int) * (c : Int) := by
        rw [Int.sub_mul]
        congr 1
        calc (c : Int) * (b.val : Int) * (c : Int)
            = (b.val : Int) * (c : Int) * (c : Int) := by rw [Int.mul_comm (c : Int) (b.val : Int)]
          _ = (b.val : Int) * ((c : Int) * (c : Int)) := Int.mul_assoc _ _ _
      have h2 : (b.val : Int) * ((c : Int) * (c : Int) + (c : Int) - 1) =
          (b.val : Int) * ((c : Int) * (c : Int)) + (b.val : Int) * (c : Int) - (b.val : Int) := by
        rw [Int.mul_sub, Int.mul_add, Int.mul_one]
      have h3 : (a.val : Int) * (-(c : Int)) = -((a.val : Int) * (c : Int)) := Int.mul_neg _ _
      have h4 : (b.val : Int) * (-(c : Int)) = -((b.val : Int) * (c : Int)) := Int.mul_neg _ _
      omega
    rw [hdiff]
    exact emod_neg_zero (by rw [Int.mul_emod, hg, Int.mul_zero, Int.zero_emod])
  · dsimp only [addCol, Xint, Zint]
    rw [hrhs]
    apply emod_congr_eq
    have hdiff : (a.val : Int) * (c : Int) + (b.val : Int) * (-1) -
        ((b.val : Int) * (-(c : Int)) + ((c : Int) * b.val - a.val) * (-(c : Int))) =
        (b.val : Int) * ((c : Int) * (c : Int) + (c : Int) - 1) := by
      have h1 : ((c : Int) * (b.val : Int) - (a.val : Int)) * (-(c : Int)) =
          -((b.val : Int) * ((c : Int) * (c : Int))) + (a.val : Int) * (c : Int) := by
        rw [Int.mul_neg, Int.sub_mul]
        have h1a : (c : Int) * (b.val : Int) * (c : Int) = (b.val : Int) * ((c : Int) * (c : Int)) := by
          rw [Int.mul_comm (c : Int) (b.val : Int), Int.mul_assoc]
        omega
      have h2 : (b.val : Int) * ((c : Int) * (c : Int) + (c : Int) - 1) =
          (b.val : Int) * ((c : Int) * (c : Int)) + (b.val : Int) * (c : Int) - (b.val : Int) := by
        rw [Int.mul_sub, Int.mul_add, Int.mul_one]
      have h4 : (b.val : Int) * (-(c : Int)) = -((b.val : Int) * (c : Int)) := Int.mul_neg _ _
      omega
    rw [hdiff, Int.mul_emod, hg, Int.mul_zero, Int.zero_emod]
  · dsimp only [addCol, Xint, Zint]
    rw [hrhs]
    apply emod_congr_eq
    have h1 : (b.val : Int) * (c : Int) = (c : Int) * (b.val : Int) := Int.mul_comm _ _
    have hdiff : (a.val : Int) * 1 + (b.val : Int) * 0 -
        ((b.val : Int) * (c : Int) + ((c : Int) * b.val - a.val) * (-1)) = 0 := by omega
    rw [hdiff, Int.zero_emod]

/-- Iterated `k`-step shift on `P` coordinates (`k : Nat`). -/
def shiftPN (q c : Nat) (hq : q ≥ 1) : Nat → Fin q × Fin q → Fin q × Fin q
  | 0, ab => ab
  | k + 1, ab => shiftP1 q c hq (shiftPN q c hq k ab)

def unshiftPN (q c : Nat) (hq : q ≥ 1) : Nat → Fin q × Fin q → Fin q × Fin q
  | 0, ab => ab
  | k + 1, ab => unshiftPN q c hq k (unshiftP1 q c hq ab)

private theorem unshiftPN_shiftPN {q c : Nat} (hq : q ≥ 1) (k : Nat) (ab : Fin q × Fin q) :
    unshiftPN q c hq k (shiftPN q c hq k ab) = ab := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [shiftPN, unshiftPN]
    rw [unshiftP1_shiftP1, ih]

private theorem shiftPN_unshiftPN {q c : Nat} (hq : q ≥ 1) (k : Nat) (ab : Fin q × Fin q) :
    shiftPN q c hq k (unshiftPN q c hq k ab) = ab := by
  induction k generalizing ab with
  | zero => rfl
  | succ k ih =>
    dsimp only [shiftPN, unshiftPN]
    rw [ih, shiftP1_unshiftP1]

private theorem Pval_shiftN {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2)
    (k : Nat) (ab : Fin q × Fin q) (col : Fin 5) :
    Pval q c ab.1 ab.2 ⟨(col.val + k) % 5, Nat.mod_lt _ (by decide)⟩ =
    Pval q c (shiftPN q c (by have := gp.hq; omega) k ab).1
             (shiftPN q c (by have := gp.hq; omega) k ab).2 col := by
  induction k generalizing col with
  | zero =>
    have heq : (⟨(col.val + 0) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = col := by
      apply Fin.ext; dsimp only; omega
    rw [heq]; rfl
  | succ k ih =>
    have hcol_eq : (⟨(col.val + (k + 1)) % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) =
        ⟨((addCol col ⟨1, by decide⟩).val + k) % 5, Nat.mod_lt _ (by decide)⟩ := by
      apply Fin.ext; dsimp only [addCol]; omega
    rw [hcol_eq, ih (addCol col ⟨1, by decide⟩)]
    exact Pval_shift1 gp _ col

private theorem Pval_addCol {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2)
    (s : Fin 5) (ab : Fin q × Fin q) (col : Fin 5) :
    Pval q c ab.1 ab.2 (addCol col s) =
    Pval q c (shiftPN q c (by have := gp.hq; omega) s.val ab).1
             (shiftPN q c (by have := gp.hq; omega) s.val ab).2 col :=
  Pval_shiftN gp s.val ab col

/-! ### Pair Independence of `P` (MDS Property) -/

private theorem Pval_col0 {q c : Nat} (a b : Fin q) :
    Pval q c a b ⟨0, by decide⟩ = a.val := by
  dsimp only [Pval, Xint, Zint]
  have h : (a.val : Int) * 1 + (b.val : Int) * 0 = (a.val : Int) := by omega
  rw [h]; exact modQ_of_nat_lt a.val a.isLt

private theorem Pval_col1 {q c : Nat} (a b : Fin q) :
    Pval q c a b ⟨1, by decide⟩ = b.val := by
  dsimp only [Pval, Xint, Zint]
  have h : (a.val : Int) * 0 + (b.val : Int) * 1 = (b.val : Int) := by omega
  rw [h]; exact modQ_of_nat_lt b.val b.isLt

private theorem Pval_col01_unique {q c : Nat} (u v : Nat) (hu : u < q) (hv : v < q) :
    ExistsUnique (fun ab : Fin q × Fin q =>
      Pval q c ab.1 ab.2 ⟨0, by decide⟩ = u ∧ Pval q c ab.1 ab.2 ⟨1, by decide⟩ = v) := by
  refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨Pval_col0 _ _, Pval_col1 _ _⟩, ?_⟩
  intro ⟨a, b⟩ ⟨h0, h1⟩
  rw [Pval_col0] at h0
  rw [Pval_col1] at h1
  apply Prod.ext <;> apply Fin.ext <;> assumption

private theorem Pval_col02_unique {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2)
    (u v : Nat) (hu : u < q) (hv : v < q) :
    ExistsUnique (fun ab : Fin q × Fin q =>
      Pval q c ab.1 ab.2 ⟨0, by decide⟩ = u ∧ Pval q c ab.1 ab.2 ⟨2, by decide⟩ = v) := by
  have hq1 : q ≥ 1 := by have := gp.hq; omega
  have hg := gold_int gp
  let b0 : Fin q := ⟨modQ q (((c : Int) + 1) * ((v : Int) + (u : Int))), modQ_lt hq1 _⟩
  refine ⟨(⟨u, hu⟩, b0), ⟨Pval_col0 _ _, ?_⟩, ?_⟩
  · dsimp only [Pval, Xint, Zint, b0]
    apply modQ_eq_nat hq1 _ v hv
    have hcoe : ((modQ q (((c : Int) + 1) * ((v : Int) + (u : Int))) : Nat) : Int) % (q : Int) =
        (((c : Int) + 1) * ((v : Int) + (u : Int))) % (q : Int) := by
      rw [modQ_coe _ hq1, Int.emod_emod]
    rw [emod_add_mul_repl ((u : Int) * (-1)) _ _ (c : Int) hcoe]
    apply emod_congr_eq
    have hdiff : (u : Int) * (-1) + ((c : Int) + 1) * ((v : Int) + (u : Int)) * (c : Int) - (v : Int) =
        ((v : Int) + (u : Int)) * ((c : Int) * (c : Int) + (c : Int) - 1) := by
      have h1 : ((c : Int) + 1) * ((v : Int) + (u : Int)) * (c : Int) =
          ((v : Int) + (u : Int)) * ((c : Int) * (c : Int) + (c : Int)) := by
        calc ((c : Int) + 1) * ((v : Int) + (u : Int)) * (c : Int)
            = ((v : Int) + (u : Int)) * ((c : Int) + 1) * (c : Int) := by rw [Int.mul_comm ((c : Int) + 1)]
          _ = ((v : Int) + (u : Int)) * (((c : Int) + 1) * (c : Int)) := Int.mul_assoc _ _ _
          _ = ((v : Int) + (u : Int)) * ((c : Int) * (c : Int) + (c : Int)) := by
              rw [Int.add_mul (c : Int) 1 (c : Int), Int.one_mul]
      have h2 : ((v : Int) + (u : Int)) * ((c : Int) * (c : Int) + (c : Int) - 1) =
          ((v : Int) + (u : Int)) * ((c : Int) * (c : Int) + (c : Int)) - ((v : Int) + (u : Int)) := by
        rw [Int.mul_sub, Int.mul_one]
      omega
    rw [hdiff, Int.mul_emod, hg, Int.mul_zero, Int.zero_emod]
  · intro ⟨a, b⟩ ⟨h0, h2⟩
    rw [Pval_col0] at h0
    apply Prod.ext
    · exact Fin.ext h0
    · apply Fin.ext
      dsimp only [b0]
      symm
      apply modQ_eq_nat hq1 _ b.val b.isLt
      dsimp only [Pval, Xint, Zint] at h2
      rw [h0] at h2
      have h2mod : ((u : Int) * (-1) + (b.val : Int) * (c : Int)) % (q : Int) = (v : Int) % (q : Int) := by
        have hv1 := modQ_of_nat_lt v hv
        rw [← hv1, modQ_eq_iff hq1] at h2
        exact h2
      have h2z : ((u : Int) * (-1) + (b.val : Int) * (c : Int) - (v : Int)) % (q : Int) = 0 :=
        emod_sub_zero_of_eq h2mod
      symm
      apply emod_congr_eq
      have hdiff : (b.val : Int) - ((c : Int) + 1) * ((v : Int) + (u : Int)) =
          ((c : Int) + 1) * ((u : Int) * (-1) + (b.val : Int) * (c : Int) - (v : Int)) -
          (b.val : Int) * ((c : Int) * (c : Int) + (c : Int) - 1) := by
        have h1 : ((c : Int) + 1) * ((u : Int) * (-1) + (b.val : Int) * (c : Int) - (v : Int)) =
            (b.val : Int) * ((c : Int) * (c : Int) + (c : Int)) - ((c : Int) + 1) * ((v : Int) + (u : Int)) := by
          have ha : (u : Int) * (-1) + (b.val : Int) * (c : Int) - (v : Int) =
              (b.val : Int) * (c : Int) - ((v : Int) + (u : Int)) := by omega
          rw [ha, Int.mul_sub]
          congr 1
          calc ((c : Int) + 1) * ((b.val : Int) * (c : Int))
              = (b.val : Int) * (((c : Int) + 1) * (c : Int)) := by
                rw [← Int.mul_assoc, Int.mul_comm ((c : Int) + 1) (b.val : Int), Int.mul_assoc]
            _ = (b.val : Int) * ((c : Int) * (c : Int) + (c : Int)) := by rw [Int.add_mul, Int.one_mul]
        have h2' : (b.val : Int) * ((c : Int) * (c : Int) + (c : Int) - 1) =
            (b.val : Int) * ((c : Int) * (c : Int) + (c : Int)) - (b.val : Int) := by
          rw [Int.mul_sub, Int.mul_one]
        omega
      rw [hdiff, Int.sub_emod, Int.mul_emod _ (_ - _), h2z, Int.mul_zero, Int.zero_emod,
          Int.mul_emod (b.val : Int), hg, Int.mul_zero, Int.zero_emod, Int.sub_self, Int.zero_emod]

private theorem Pval_pair_shift {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2)
    (s i j : Fin 5) (u v : Nat)
    (h : ExistsUnique (fun ab : Fin q × Fin q =>
      Pval q c ab.1 ab.2 i = u ∧ Pval q c ab.1 ab.2 j = v)) :
    ExistsUnique (fun ab : Fin q × Fin q =>
      Pval q c ab.1 ab.2 (addCol i s) = u ∧ Pval q c ab.1 ab.2 (addCol j s) = v) := by
  have hq1 : q ≥ 1 := by have := gp.hq; omega
  rcases h with ⟨ab0, ⟨h0i, h0j⟩, huniq⟩
  refine ⟨unshiftPN q c hq1 s.val ab0, ?_, ?_⟩
  · constructor
    · rw [Pval_addCol gp s, shiftPN_unshiftPN]; exact h0i
    · rw [Pval_addCol gp s, shiftPN_unshiftPN]; exact h0j
  · intro ab ⟨hi, hj⟩
    rw [Pval_addCol gp s] at hi hj
    have heq := huniq (shiftPN q c hq1 s.val ab) ⟨hi, hj⟩
    have := congrArg (unshiftPN q c hq1 s.val) heq
    rw [unshiftPN_shiftPN] at this
    exact this

/-- **MDS Pair Independence**: For ANY two distinct columns `i ≠ j` in `Fin 5` and
any `u, v < q`, there exists a UNIQUE `(a, b) ∈ Fin q × Fin q` with `P(a, b)_i = u`
and `P(a, b)_j = v`. -/
theorem P_pair_unique {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2)
    (i j : Fin 5) (hne : i ≠ j) (u v : Nat) (hu : u < q) (hv : v < q) :
    ExistsUnique (fun ab : Fin q × Fin q =>
      Pval q c ab.1 ab.2 i = u ∧ Pval q c ab.1 ab.2 j = v) := by
  have swap : ∀ (i' j' : Fin 5) (u' v' : Nat),
      ExistsUnique (fun ab : Fin q × Fin q => Pval q c ab.1 ab.2 j' = v' ∧ Pval q c ab.1 ab.2 i' = u') →
      ExistsUnique (fun ab : Fin q × Fin q => Pval q c ab.1 ab.2 i' = u' ∧ Pval q c ab.1 ab.2 j' = v') := by
    intro i' j' u' v' ⟨ab0, ⟨h1, h2⟩, hu'⟩
    exact ⟨ab0, ⟨h2, h1⟩, fun ab ⟨ha, hb⟩ => hu' ab ⟨hb, ha⟩⟩
  let d := (j.val + 5 - i.val) % 5
  have hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by
    have : i.val ≠ j.val := fun h => hne (Fin.ext h)
    dsimp only [d]; omega
  rcases hd with h1 | h2 | h3 | h4
  · have hi : i = addCol ⟨0, by decide⟩ i := by apply Fin.ext; dsimp only [addCol]; omega
    have hj : j = addCol ⟨1, by decide⟩ i := by apply Fin.ext; dsimp only [addCol, d] at *; omega
    rw [hi, hj]
    exact Pval_pair_shift gp i ⟨0, by decide⟩ ⟨1, by decide⟩ u v (Pval_col01_unique u v hu hv)
  · have hi : i = addCol ⟨0, by decide⟩ i := by apply Fin.ext; dsimp only [addCol]; omega
    have hj : j = addCol ⟨2, by decide⟩ i := by apply Fin.ext; dsimp only [addCol, d] at *; omega
    rw [hi, hj]
    exact Pval_pair_shift gp i ⟨0, by decide⟩ ⟨2, by decide⟩ u v (Pval_col02_unique gp u v hu hv)
  · apply swap
    have hj : j = addCol ⟨0, by decide⟩ j := by apply Fin.ext; dsimp only [addCol]; omega
    have hi : i = addCol ⟨2, by decide⟩ j := by apply Fin.ext; dsimp only [addCol, d] at *; omega
    rw [hj, hi]
    exact Pval_pair_shift gp j ⟨0, by decide⟩ ⟨2, by decide⟩ v u (Pval_col02_unique gp v u hv hu)
  · apply swap
    have hj : j = addCol ⟨0, by decide⟩ j := by apply Fin.ext; dsimp only [addCol]; omega
    have hi : i = addCol ⟨1, by decide⟩ j := by apply Fin.ext; dsimp only [addCol, d] at *; omega
    rw [hj, hi]
    exact Pval_pair_shift gp j ⟨0, by decide⟩ ⟨1, by decide⟩ v u (Pval_col01_unique v u hv hu)

private theorem P_add_pair_unique {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2)
    (i j : Fin 5) (hne : i ≠ j) (ri rj u v : Nat) (hu : u < q) (hv : v < q) :
    ExistsUnique (fun ab : Fin q × Fin q =>
      (ri + Pval q c ab.1 ab.2 i) % q = u ∧ (rj + Pval q c ab.1 ab.2 j) % q = v) := by
  have hq1 : q ≥ 1 := by have := gp.hq; omega
  let u' := modQ q ((u : Int) - (ri : Int))
  let v' := modQ q ((v : Int) - (rj : Int))
  have hu' : u' < q := modQ_lt hq1 _
  have hv' : v' < q := modQ_lt hq1 _
  have hequiv : ∀ (r t w : Nat), t < q → w < q →
      ((r + t) % q = w ↔ t = modQ q ((w : Int) - (r : Int))) := by
    intro r t w ht hw
    constructor
    · intro h
      symm
      apply modQ_eq_nat hq1 _ t ht
      have h1 : (((r + t : Nat) : Int)) % (q : Int) = (w : Int) := by
        rw [← Int.natCast_emod, h]
      symm
      apply emod_congr_eq
      have h2 : ((r : Int) + (t : Int) - (w : Int)) % (q : Int) = 0 := by
        apply emod_sub_zero_of_eq
        have hcast : ((r + t : Nat) : Int) = (r : Int) + (t : Int) := Int.natCast_add r t
        rw [← hcast, h1, Int.emod_eq_of_lt (by omega) (by omega)]
      have h3 : (t : Int) - ((w : Int) - (r : Int)) = (r : Int) + (t : Int) - (w : Int) := by omega
      rw [h3]; exact h2
    · intro h
      have hcoe := modQ_coe ((w : Int) - (r : Int)) hq1
      have ht_int : (t : Int) % (q : Int) = ((w : Int) - (r : Int)) % (q : Int) := by
        rw [h, hcoe, Int.emod_emod]
      have hmod : (((r + t : Nat) : Int)) % (q : Int) = (w : Int) % (q : Int) := by
        rw [Int.natCast_add, emod_add_right_repl (r : Int) (t : Int) _ ht_int]
        have : (r : Int) + ((w : Int) - (r : Int)) = (w : Int) := by omega
        rw [this]
      rw [← Int.natCast_emod, Int.emod_eq_of_lt (by omega) (by omega)] at hmod
      omega
  rcases P_pair_unique gp i j hne u' v' hu' hv' with ⟨ab0, ⟨h0i, h0j⟩, huniq⟩
  refine ⟨ab0, ?_, ?_⟩
  · exact ⟨(hequiv ri _ u (Pval_lt hq1 _ _ _) hu).mpr h0i,
           (hequiv rj _ v (Pval_lt hq1 _ _ _) hv).mpr h0j⟩
  · intro ab ⟨hi, hj⟩
    exact huniq ab ⟨(hequiv ri _ u (Pval_lt hq1 _ _ _) hu).mp hi,
                    (hequiv rj _ v (Pval_lt hq1 _ _ _) hv).mp hj⟩

/-! ### Linear Forms `L1` and `L2` on `(0, 1, 2)` and `(0, 1, 3)` -/

/-- Projection linear form on columns `(0, 1, 2)`: `L1(u0, u1, u2) = (u0 - c*u1 + u2) * inv1 mod q`. -/
def L1 (q c inv1 : Nat) (u0 u1 u2 : Nat) : Nat :=
  modQ q ((((u0 : Int) - (c : Int) * (u1 : Int) + (u2 : Int)) * (inv1 : Int)))

/-- Projection linear form on columns `(0, 1, 3)`: `L2(u0, u1, u3) = (c*u0 + c*u1 + u3) * inv2 mod q`. -/
def L2 (q c inv2 : Nat) (u0 u1 u3 : Nat) : Nat :=
  modQ q ((((c : Int) * (u0 : Int) + (c : Int) * (u1 : Int) + (u3 : Int)) * (inv2 : Int)))

private theorem inv1_int {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2) :
    (((2 : Int) - (c : Int)) * (inv1 : Int) - 1) % (q : Int) = 0 := by
  have h1 : (((q + 2 - c) * inv1 : Nat) : Int) % (q : Int) = 1 := by
    rw [← Int.natCast_emod, gp.hinv1]; rfl
  have hcast : (((q + 2 - c) * inv1 : Nat) : Int) =
      ((q : Int) + ((2 : Int) - (c : Int))) * (inv1 : Int) := by
    rw [Int.natCast_mul]
    congr 1; have := gp.hc; omega
  rw [hcast, Int.add_mul, Int.add_emod, Int.mul_emod_right, Int.zero_add, Int.emod_emod] at h1
  apply emod_sub_zero_of_eq
  rw [h1, Int.emod_eq_of_lt (by omega) (by have := gp.hq; omega)]

private theorem inv2_int {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2) :
    ((2 * (c : Int) + 1) * (inv2 : Int) - 1) % (q : Int) = 0 := by
  have h1 : (((2 * c + 1) * inv2 : Nat) : Int) % (q : Int) = 1 := by
    rw [← Int.natCast_emod, gp.hinv2]; rfl
  have hcast : (((2 * c + 1) * inv2 : Nat) : Int) = (2 * (c : Int) + 1) * (inv2 : Int) := by
    simp [Int.natCast_mul, Int.natCast_add]
  rw [hcast] at h1
  apply emod_sub_zero_of_eq
  rw [h1, Int.emod_eq_of_lt (by omega) (by have := gp.hq; omega)]

private theorem cancel_unit_mod {q : Nat} (u inv x y : Int)
    (hinv : (u * inv - 1) % (q : Int) = 0) :
    (x * inv) % (q : Int) = (y * inv) % (q : Int) ↔ x % (q : Int) = y % (q : Int) := by
  constructor
  · intro h
    have h1 : ((x - y) * inv) % (q : Int) = 0 := by
      rw [Int.sub_mul]; exact emod_sub_zero_of_eq h
    apply emod_congr_eq
    have h2 : (x - y) = u * ((x - y) * inv) - (x - y) * (u * inv - 1) := by
      have ha : u * ((x - y) * inv) = (x - y) * (u * inv) := by
        calc u * ((x - y) * inv) = (u * (x - y)) * inv := (Int.mul_assoc _ _ _).symm
          _ = ((x - y) * u) * inv := by rw [Int.mul_comm u (x - y)]
          _ = (x - y) * (u * inv) := Int.mul_assoc _ _ _
      have hb : (x - y) * (u * inv - 1) = (x - y) * (u * inv) - (x - y) := by
        rw [Int.mul_sub, Int.mul_one]
      omega
    rw [h2, Int.sub_emod, Int.mul_emod u, h1, Int.mul_zero, Int.zero_emod,
        Int.mul_emod (x - y), hinv, Int.mul_zero, Int.zero_emod, Int.sub_self, Int.zero_emod]
  · intro h
    rw [Int.mul_emod, h, ← Int.mul_emod]

private theorem coset_hit_012 {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2)
    (r0 r1 r2 u0 u1 u2 : Nat) (hu0 : u0 < q) (hu1 : u1 < q) (hu2 : u2 < q) :
    ((∃ ab : Fin q × Fin q,
        (r0 + Pval q c ab.1 ab.2 ⟨0, by decide⟩) % q = u0 ∧
        (r1 + Pval q c ab.1 ab.2 ⟨1, by decide⟩) % q = u1 ∧
        (r2 + Pval q c ab.1 ab.2 ⟨2, by decide⟩) % q = u2) ↔
      L1 q c inv1 r0 r1 r2 = L1 q c inv1 u0 u1 u2) ∧
    (L1 q c inv1 r0 r1 r2 = L1 q c inv1 u0 u1 u2 →
      ExistsUnique (fun ab : Fin q × Fin q =>
        (r0 + Pval q c ab.1 ab.2 ⟨0, by decide⟩) % q = u0 ∧
        (r1 + Pval q c ab.1 ab.2 ⟨1, by decide⟩) % q = u1 ∧
        (r2 + Pval q c ab.1 ab.2 ⟨2, by decide⟩) % q = u2)) := by
  have hq1 : q ≥ 1 := by have := gp.hq; omega
  have hL1_iff : L1 q c inv1 r0 r1 r2 = L1 q c inv1 u0 u1 u2 ↔
      ((r0 : Int) - (c : Int) * r1 + r2) % (q : Int) =
      ((u0 : Int) - (c : Int) * u1 + u2) % (q : Int) := by
    dsimp only [L1]
    rw [modQ_eq_iff hq1]
    exact cancel_unit_mod ((2 : Int) - c) inv1 _ _ (inv1_int gp)
  have hcol2 : ∀ (ab : Fin q × Fin q),
      (r0 + Pval q c ab.1 ab.2 ⟨0, by decide⟩) % q = u0 →
      (r1 + Pval q c ab.1 ab.2 ⟨1, by decide⟩) % q = u1 →
      ((r2 + Pval q c ab.1 ab.2 ⟨2, by decide⟩) % q = u2 ↔
        ((r0 : Int) - (c : Int) * r1 + r2) % (q : Int) =
        ((u0 : Int) - (c : Int) * u1 + u2) % (q : Int)) := by
    intro ⟨a, b⟩ h0 h1
    rw [Pval_col0] at h0; rw [Pval_col1] at h1
    have ha : ((r0 : Int) + a.val - u0) % (q : Int) = 0 := by
      apply emod_sub_zero_of_eq
      rw [← Int.natCast_add, ← Int.natCast_emod, h0, Int.emod_eq_of_lt (by omega) (by omega)]
    have hb : ((r1 : Int) + b.val - u1) % (q : Int) = 0 := by
      apply emod_sub_zero_of_eq
      rw [← Int.natCast_add, ← Int.natCast_emod, h1, Int.emod_eq_of_lt (by omega) (by omega)]
    have hp2 : ((Pval q c a b ⟨2, by decide⟩ : Nat) : Int) % (q : Int) =
        ((a.val : Int) * (-1) + (b.val : Int) * (c : Int)) % (q : Int) := by
      dsimp only [Pval, Xint, Zint]; rw [modQ_coe _ hq1, Int.emod_emod]
    have hcomb : (r2 : Int) + ((a.val : Int) * (-1) + (b.val : Int) * (c : Int)) =
        (r2 : Int) - a.val + (c : Int) * b.val := by
      have := Int.mul_comm (c : Int) (b.val : Int); omega
    have hsum_mod : (((r2 + Pval q c a b ⟨2, by decide⟩ : Nat) : Int)) % (q : Int) =
        ((r2 : Int) - a.val + (c : Int) * b.val) % (q : Int) := by
      rw [Int.natCast_add, emod_add_right_repl (r2 : Int) _ _ hp2, hcomb]
    have hiff2 : (r2 + Pval q c a b ⟨2, by decide⟩) % q = u2 ↔
        ((r2 : Int) - a.val + (c : Int) * b.val - u2) % (q : Int) = 0 := by
      constructor
      · intro h2
        apply emod_sub_zero_of_eq
        rw [← hsum_mod, ← Int.natCast_emod, h2, Int.emod_eq_of_lt (by omega) (by omega)]
      · intro hz
        have heq := emod_congr_eq hz
        have h2i : (((r2 + Pval q c a b ⟨2, by decide⟩ : Nat) : Int)) % (q : Int) = (u2 : Int) := by
          rw [hsum_mod, heq, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [← Int.natCast_emod] at h2i
        omega
    rw [hiff2]
    have hid : ((r0 : Int) - (c : Int) * r1 + r2) - ((u0 : Int) - (c : Int) * u1 + u2) =
        ((r2 : Int) - a.val + (c : Int) * b.val - u2) +
        ((r0 : Int) + a.val - u0) - (c : Int) * ((r1 : Int) + b.val - u1) := by
      have : (c : Int) * ((r1 : Int) + b.val - u1) =
          (c : Int) * r1 + (c : Int) * b.val - (c : Int) * u1 := by
        rw [Int.mul_sub, Int.mul_add]
      omega
    constructor
    · intro hz
      apply emod_congr_eq
      rw [hid, Int.sub_emod, Int.add_emod, hz, ha, Int.add_zero, Int.zero_emod,
          Int.mul_emod (c : Int), hb, Int.mul_zero, Int.zero_emod, Int.sub_self, Int.zero_emod]
    · intro heq
      have h0z := emod_sub_zero_of_eq heq
      let S := ((r0 : Int) - (c : Int) * r1 + r2) - ((u0 : Int) - (c : Int) * u1 + u2)
      have hSz : S % (q : Int) = 0 := h0z
      have hrew : ((r2 : Int) - a.val + (c : Int) * b.val - u2) =
          S - ((r0 : Int) + a.val - u0) + (c : Int) * ((r1 : Int) + b.val - u1) := by
        dsimp only [S]; omega
      rw [hrew, Int.add_emod, Int.sub_emod, hSz, ha, Int.sub_self, Int.zero_emod,
          Int.mul_emod (c : Int), hb, Int.mul_zero, Int.zero_emod, Int.add_zero, Int.zero_emod]
  rcases P_add_pair_unique gp ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) r0 r1 u0 u1 hu0 hu1
    with ⟨ab0, ⟨h0, h1⟩, huniq01⟩
  constructor
  · constructor
    · rintro ⟨ab, ha0, ha1, ha2⟩
      exact hL1_iff.mpr ((hcol2 ab ha0 ha1).mp ha2)
    · intro hL
      exact ⟨ab0, h0, h1, (hcol2 ab0 h0 h1).mpr (hL1_iff.mp hL)⟩
  · intro hL
    refine ⟨ab0, ⟨h0, h1, (hcol2 ab0 h0 h1).mpr (hL1_iff.mp hL)⟩, ?_⟩
    intro ab ⟨ha0, ha1, _⟩
    exact huniq01 ab ⟨ha0, ha1⟩

private theorem coset_hit_013 {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2)
    (r0 r1 r3 u0 u1 u3 : Nat) (hu0 : u0 < q) (hu1 : u1 < q) (hu3 : u3 < q) :
    ((∃ ab : Fin q × Fin q,
        (r0 + Pval q c ab.1 ab.2 ⟨0, by decide⟩) % q = u0 ∧
        (r1 + Pval q c ab.1 ab.2 ⟨1, by decide⟩) % q = u1 ∧
        (r3 + Pval q c ab.1 ab.2 ⟨3, by decide⟩) % q = u3) ↔
      L2 q c inv2 r0 r1 r3 = L2 q c inv2 u0 u1 u3) ∧
    (L2 q c inv2 r0 r1 r3 = L2 q c inv2 u0 u1 u3 →
      ExistsUnique (fun ab : Fin q × Fin q =>
        (r0 + Pval q c ab.1 ab.2 ⟨0, by decide⟩) % q = u0 ∧
        (r1 + Pval q c ab.1 ab.2 ⟨1, by decide⟩) % q = u1 ∧
        (r3 + Pval q c ab.1 ab.2 ⟨3, by decide⟩) % q = u3)) := by
  have hq1 : q ≥ 1 := by have := gp.hq; omega
  have hL2_iff : L2 q c inv2 r0 r1 r3 = L2 q c inv2 u0 u1 u3 ↔
      ((c : Int) * r0 + (c : Int) * r1 + r3) % (q : Int) =
      ((c : Int) * u0 + (c : Int) * u1 + u3) % (q : Int) := by
    dsimp only [L2]
    rw [modQ_eq_iff hq1]
    exact cancel_unit_mod (2 * (c : Int) + 1) inv2 _ _ (inv2_int gp)
  have hcol3 : ∀ (ab : Fin q × Fin q),
      (r0 + Pval q c ab.1 ab.2 ⟨0, by decide⟩) % q = u0 →
      (r1 + Pval q c ab.1 ab.2 ⟨1, by decide⟩) % q = u1 →
      ((r3 + Pval q c ab.1 ab.2 ⟨3, by decide⟩) % q = u3 ↔
        ((c : Int) * r0 + (c : Int) * r1 + r3) % (q : Int) =
        ((c : Int) * u0 + (c : Int) * u1 + u3) % (q : Int)) := by
    intro ⟨a, b⟩ h0 h1
    rw [Pval_col0] at h0; rw [Pval_col1] at h1
    have ha : ((r0 : Int) + a.val - u0) % (q : Int) = 0 := by
      apply emod_sub_zero_of_eq
      rw [← Int.natCast_add, ← Int.natCast_emod, h0, Int.emod_eq_of_lt (by omega) (by omega)]
    have hb : ((r1 : Int) + b.val - u1) % (q : Int) = 0 := by
      apply emod_sub_zero_of_eq
      rw [← Int.natCast_add, ← Int.natCast_emod, h1, Int.emod_eq_of_lt (by omega) (by omega)]
    have hp3 : ((Pval q c a b ⟨3, by decide⟩ : Nat) : Int) % (q : Int) =
        ((a.val : Int) * (-(c : Int)) + (b.val : Int) * (-(c : Int))) % (q : Int) := by
      dsimp only [Pval, Xint, Zint]; rw [modQ_coe _ hq1, Int.emod_emod]
    have hcomb : (r3 : Int) + ((a.val : Int) * (-(c : Int)) + (b.val : Int) * (-(c : Int))) =
        (r3 : Int) - (c : Int) * a.val - (c : Int) * b.val := by
      have h1' : (a.val : Int) * (-(c : Int)) = -((c : Int) * a.val) := by
        rw [Int.mul_neg, Int.mul_comm]
      have h2' : (b.val : Int) * (-(c : Int)) = -((c : Int) * b.val) := by
        rw [Int.mul_neg, Int.mul_comm]
      omega
    have hsum_mod : (((r3 + Pval q c a b ⟨3, by decide⟩ : Nat) : Int)) % (q : Int) =
        ((r3 : Int) - (c : Int) * a.val - (c : Int) * b.val) % (q : Int) := by
      rw [Int.natCast_add, emod_add_right_repl (r3 : Int) _ _ hp3, hcomb]
    have hiff3 : (r3 + Pval q c a b ⟨3, by decide⟩) % q = u3 ↔
        ((r3 : Int) - (c : Int) * a.val - (c : Int) * b.val - u3) % (q : Int) = 0 := by
      constructor
      · intro h3
        apply emod_sub_zero_of_eq
        rw [← hsum_mod, ← Int.natCast_emod, h3, Int.emod_eq_of_lt (by omega) (by omega)]
      · intro hz
        have heq := emod_congr_eq hz
        have h3i : (((r3 + Pval q c a b ⟨3, by decide⟩ : Nat) : Int)) % (q : Int) = (u3 : Int) := by
          rw [hsum_mod, heq, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [← Int.natCast_emod] at h3i
        omega
    rw [hiff3]
    have hid : ((c : Int) * r0 + (c : Int) * r1 + r3) - ((c : Int) * u0 + (c : Int) * u1 + u3) =
        ((r3 : Int) - (c : Int) * a.val - (c : Int) * b.val - u3) +
        (c : Int) * ((r0 : Int) + a.val - u0) + (c : Int) * ((r1 : Int) + b.val - u1) := by
      have ha' : (c : Int) * ((r0 : Int) + a.val - u0) =
          (c : Int) * r0 + (c : Int) * a.val - (c : Int) * u0 := by rw [Int.mul_sub, Int.mul_add]
      have hb' : (c : Int) * ((r1 : Int) + b.val - u1) =
          (c : Int) * r1 + (c : Int) * b.val - (c : Int) * u1 := by rw [Int.mul_sub, Int.mul_add]
      omega
    constructor
    · intro hz
      apply emod_congr_eq
      rw [hid, Int.add_emod, Int.add_emod ((r3 : Int) - _ - _ - _), hz,
          Int.mul_emod (c : Int), ha, Int.mul_zero, Int.zero_emod,
          Int.add_zero, Int.zero_emod,
          Int.mul_emod (c : Int), hb, Int.mul_zero, Int.zero_emod, Int.add_zero, Int.zero_emod]
    · intro heq
      have h0z := emod_sub_zero_of_eq heq
      let S := ((c : Int) * r0 + (c : Int) * r1 + r3) - ((c : Int) * u0 + (c : Int) * u1 + u3)
      have hSz : S % (q : Int) = 0 := h0z
      have hrew : ((r3 : Int) - (c : Int) * a.val - (c : Int) * b.val - u3) =
          S - (c : Int) * ((r0 : Int) + a.val - u0) - (c : Int) * ((r1 : Int) + b.val - u1) := by
        dsimp only [S]; omega
      rw [hrew, Int.sub_emod, Int.sub_emod S, hSz,
          Int.mul_emod (c : Int), ha, Int.mul_zero, Int.zero_emod,
          Int.sub_self, Int.zero_emod,
          Int.mul_emod (c : Int), hb, Int.mul_zero, Int.zero_emod, Int.sub_self, Int.zero_emod]
  rcases P_add_pair_unique gp ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) r0 r1 u0 u1 hu0 hu1
    with ⟨ab0, ⟨h0, h1⟩, huniq01⟩
  constructor
  · constructor
    · rintro ⟨ab, ha0, ha1, ha3⟩
      exact hL2_iff.mpr ((hcol3 ab ha0 ha1).mp ha3)
    · intro hL
      exact ⟨ab0, h0, h1, (hcol3 ab0 h0 h1).mpr (hL2_iff.mp hL)⟩
  · intro hL
    refine ⟨ab0, ⟨h0, h1, (hcol3 ab0 h0 h1).mpr (hL2_iff.mp hL)⟩, ?_⟩
    intro ab ⟨ha0, ha1, _⟩
    exact huniq01 ab ⟨ha0, ha1⟩

/-! ### Exact-Cover Finite List Bijection Checker -/

def isBijList (q : Nat) (l : List Nat) : Bool :=
  (l.length == q) && ((List.range q).all (fun v => l.count v == 1))

private theorem count_eq_one_iff_unique {α : Type} [BEq α] [LawfulBEq α]
    (l : List α) (v : α) (h : l.count v = 1) :
    ExistsUnique (fun idx : Fin l.length => l[idx.val] = v) := by
  induction l with
  | nil => simp at h
  | cons hd tl ih =>
    by_cases heq : hd = v
    · subst heq
      have htl : tl.count hd = 0 := by simp at h; omega
      refine ⟨⟨0, Nat.zero_lt_succ _⟩, rfl, ?_⟩
      intro ⟨i, hi⟩ hget
      cases i with
      | zero => rfl
      | succ j =>
        have hmem : hd ∈ tl := by
          have : tl[j]'(Nat.lt_of_succ_lt_succ hi) = hd := hget
          rw [← this]; exact List.getElem_mem _
        have hpos : 0 < tl.count hd := List.count_pos_iff.mpr hmem
        omega
    · have htl : tl.count v = 1 := by
        have hne : (hd == v) = false := beq_false_of_ne heq
        simp [List.count_cons, hne] at h; exact h
      rcases ih htl with ⟨⟨j, hj⟩, hget, huniq⟩
      refine ⟨⟨j + 1, Nat.succ_lt_succ hj⟩, hget, ?_⟩
      intro ⟨i, hi⟩ hi_get
      cases i with
      | zero => exact absurd hi_get heq
      | succ j' =>
        have heq_fin := huniq ⟨j', Nat.lt_of_succ_lt_succ hi⟩ hi_get
        apply Fin.ext; dsimp only; exact congrArg (fun x : Fin tl.length => x.val + 1) heq_fin

theorem isBijList_unique {q : Nat} {l : List Nat} (hb : isBijList q l = true)
    (v : Nat) (hv : v < q) :
    ExistsUnique (fun idx : Fin l.length => l[idx.val] = v) := by
  dsimp only [isBijList] at hb
  have hall : ((List.range q).all (fun x => l.count x == 1)) = true := by
    cases h1 : (l.length == q)
    · rw [h1] at hb; simp at hb
    · rw [h1] at hb; exact hb
  have hv_mem : v ∈ List.range q := List.mem_range.mpr hv
  have hcnt : (l.count v == 1) = true := (List.all_eq_true.mp hall) v hv_mem
  exact count_eq_one_iff_unique l v (beq_iff_eq.mp hcnt)

/-! ### Cyclic-Shift Base Row Family & Full `ITDStar5` Construction -/

inductive BaseIdx (f nOrb nConst : Nat) : Type
  | hole : Fin f → Fin 5 → BaseIdx f nOrb nConst
  | orb  : Fin nOrb → Fin 5 → BaseIdx f nOrb nConst
  | const : Fin nConst → BaseIdx f nOrb nConst
  deriving DecidableEq

def shiftBase {f nOrb nConst : Nat} (k : Fin 5) :
    BaseIdx f nOrb nConst → BaseIdx f nOrb nConst
  | .hole h s => .hole h (subCol s k)
  | .orb r s  => .orb r (subCol s k)
  | .const t  => .const t

def unshiftBase {f nOrb nConst : Nat} (k : Fin 5) :
    BaseIdx f nOrb nConst → BaseIdx f nOrb nConst
  | .hole h s => .hole h (addCol s k)
  | .orb r s  => .orb r (addCol s k)
  | .const t  => .const t

private theorem unshiftBase_shiftBase {f nOrb nConst : Nat} (k : Fin 5) (b : BaseIdx f nOrb nConst) :
    unshiftBase k (shiftBase k b) = b := by
  cases b with
  | hole h s => simp only [shiftBase, unshiftBase, subCol_addCol]
  | orb r s  => simp only [shiftBase, unshiftBase, subCol_addCol]
  | const t  => rfl

private theorem shiftBase_unshiftBase {f nOrb nConst : Nat} (k : Fin 5) (b : BaseIdx f nOrb nConst) :
    shiftBase k (unshiftBase k b) = b := by
  cases b with
  | hole h s => simp only [shiftBase, unshiftBase, addCol_subCol]
  | orb r s  => simp only [shiftBase, unshiftBase, addCol_subCol]
  | const t  => rfl

private def holeOrdLookup (q : Nat) (w : Fin 4 → Nat) (dval : Nat) : Nat :=
  match dval with
  | 1 => w ⟨0, by decide⟩ % q
  | 2 => w ⟨1, by decide⟩ % q
  | 3 => w ⟨2, by decide⟩ % q
  | _ => w ⟨3, by decide⟩ % q

def evalBlock (q c : Nat) (hq : q ≥ 1)
    (holeRows : List (Fin 4 → Nat))
    (orbRows : List (Fin 5 → Nat))
    (constRows : List Nat)
    (idx : BaseIdx holeRows.length orbRows.length constRows.length × (Fin q × Fin q))
    (col : Fin 5) : Fin (q + holeRows.length) :=
  let (bi, ab) := idx
  match bi with
  | .hole h s =>
    let d := subCol col s
    if hd : d.val = 0 then
      ⟨q + h.val, Nat.add_lt_add_left h.isLt q⟩
    else
      let r := holeOrdLookup q holeRows[h.val] d.val
      ⟨(r + Pval q c ab.1 ab.2 col) % q,
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.le_add_right q _)⟩
  | .orb r s =>
    let d := subCol col s
    let rv := orbRows[r.val] d % q
    ⟨(rv + Pval q c ab.1 ab.2 col) % q,
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.le_add_right q _)⟩
  | .const t =>
    let tv := constRows[t.val] % q
    ⟨(tv + Pval q c ab.1 ab.2 col) % q,
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.le_add_right q _)⟩

private theorem evalBlock_addCol {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2)
    (holeRows : List (Fin 4 → Nat))
    (orbRows : List (Fin 5 → Nat))
    (constRows : List Nat)
    (k : Fin 5)
    (bi : BaseIdx holeRows.length orbRows.length constRows.length)
    (ab : Fin q × Fin q) (col : Fin 5) :
    evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows (bi, ab) (addCol col k) =
    evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows
      (shiftBase k bi, shiftPN q c (by have := gp.hq; omega) k.val ab) col := by
  have hsub : ∀ s : Fin 5, subCol (addCol col k) s = subCol col (subCol s k) := by
    intro s; apply Fin.ext; dsimp only [addCol, subCol]; omega
  apply Fin.ext
  cases bi with
  | hole h s =>
    dsimp only [evalBlock, shiftBase]
    have hsubv : (subCol (addCol col k) s).val = (subCol col (subCol s k)).val :=
      congrArg Fin.val (hsub s)
    by_cases hd : (subCol col (subCol s k)).val = 0
    · have hd' : (subCol (addCol col k) s).val = 0 := by omega
      simp only [hd, hd', ↓reduceDIte]
    · have hd' : (subCol (addCol col k) s).val ≠ 0 := by omega
      simp only [hd, hd', ↓reduceDIte]
      rw [hsubv, Pval_addCol gp k ab col]
  | orb r s =>
    dsimp only [evalBlock, shiftBase]
    rw [hsub s, Pval_addCol gp k ab col]
  | const t =>
    dsimp only [evalBlock, shiftBase]
    rw [Pval_addCol gp k ab col]

def listL1 (q c inv1 : Nat)
    (holeRows : List (Fin 4 → Nat))
    (orbRows : List (Fin 5 → Nat))
    (constRows : List Nat) : List Nat :=
  (holeRows.map (fun w => L1 q c inv1 (w ⟨1, by decide⟩ % q) (w ⟨2, by decide⟩ % q) (w ⟨3, by decide⟩ % q))) ++
  (holeRows.map (fun w => L1 q c inv1 (w ⟨0, by decide⟩ % q) (w ⟨1, by decide⟩ % q) (w ⟨2, by decide⟩ % q))) ++
  (orbRows.flatMap (fun r =>
    (List.finRange 5).map (fun s =>
      L1 q c inv1 (r (subCol ⟨0, by decide⟩ s) % q)
                  (r (subCol ⟨1, by decide⟩ s) % q)
                  (r (subCol ⟨2, by decide⟩ s) % q)))) ++
  (constRows.map (fun t => L1 q c inv1 (t % q) (t % q) (t % q)))

def listL2 (q c inv2 : Nat)
    (holeRows : List (Fin 4 → Nat))
    (orbRows : List (Fin 5 → Nat))
    (constRows : List Nat) : List Nat :=
  (holeRows.map (fun w => L2 q c inv2 (w ⟨2, by decide⟩ % q) (w ⟨3, by decide⟩ % q) (w ⟨0, by decide⟩ % q))) ++
  (holeRows.map (fun w => L2 q c inv2 (w ⟨0, by decide⟩ % q) (w ⟨1, by decide⟩ % q) (w ⟨3, by decide⟩ % q))) ++
  (orbRows.flatMap (fun r =>
    (List.finRange 5).map (fun s =>
      L2 q c inv2 (r (subCol ⟨0, by decide⟩ s) % q)
                  (r (subCol ⟨1, by decide⟩ s) % q)
                  (r (subCol ⟨3, by decide⟩ s) % q)))) ++
  (constRows.map (fun t => L2 q c inv2 (t % q) (t % q) (t % q)))

private def ord012 {f nO nC : Nat} : BaseIdx f nO nC → Prop
  | .hole _ s => s.val = 3 ∨ s.val = 4
  | .orb _ _  => True
  | .const _  => True

private def ord013 {f nO nC : Nat} : BaseIdx f nO nC → Prop
  | .hole _ s => s.val = 2 ∨ s.val = 4
  | .orb _ _  => True
  | .const _  => True

private def baseOrdVal (q : Nat)
    (holeRows : List (Fin 4 → Nat))
    (orbRows : List (Fin 5 → Nat))
    (constRows : List Nat)
    (bi : BaseIdx holeRows.length orbRows.length constRows.length) (col : Fin 5) : Nat :=
  match bi with
  | .hole h s => holeOrdLookup q holeRows[h.val] (subCol col s).val
  | .orb r s  => orbRows[r.val] (subCol col s) % q
  | .const t  => constRows[t.val] % q

private def enumOrd012 (f nO nC : Nat) : List (BaseIdx f nO nC) :=
  ((List.finRange f).map (fun h => BaseIdx.hole h ⟨3, by decide⟩)) ++
  ((List.finRange f).map (fun h => BaseIdx.hole h ⟨4, by decide⟩)) ++
  ((List.finRange nO).flatMap (fun r => (List.finRange 5).map (fun s => BaseIdx.orb r s))) ++
  ((List.finRange nC).map (fun t => BaseIdx.const t))

private def enumOrd013 (f nO nC : Nat) : List (BaseIdx f nO nC) :=
  ((List.finRange f).map (fun h => BaseIdx.hole h ⟨2, by decide⟩)) ++
  ((List.finRange f).map (fun h => BaseIdx.hole h ⟨4, by decide⟩)) ++
  ((List.finRange nO).flatMap (fun r => (List.finRange 5).map (fun s => BaseIdx.orb r s))) ++
  ((List.finRange nC).map (fun t => BaseIdx.const t))

private theorem list_map_finRange {α β : Type} (l : List α) (g : α → β) :
    (List.finRange l.length).map (fun i => g l[i.val]) = l.map g := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

private theorem flatMap_finRange {α β : Type} (l : List α) (g : α → List β) :
    (List.finRange l.length).flatMap (fun i => g l[i.val]) = l.flatMap g := by
  have hid : (List.finRange l.length).map (fun i => l[i.val]) = l := by
    have := list_map_finRange l id
    simpa using this
  rw [← List.flatMap_map, hid]

private theorem listL1_eq_map (q c inv1 : Nat)
    (holeRows : List (Fin 4 → Nat))
    (orbRows : List (Fin 5 → Nat))
    (constRows : List Nat) :
    listL1 q c inv1 holeRows orbRows constRows =
    (enumOrd012 holeRows.length orbRows.length constRows.length).map (fun bi =>
      L1 q c inv1
        (baseOrdVal q holeRows orbRows constRows bi ⟨0, by decide⟩)
        (baseOrdVal q holeRows orbRows constRows bi ⟨1, by decide⟩)
        (baseOrdVal q holeRows orbRows constRows bi ⟨2, by decide⟩)) := by
  dsimp only [listL1, enumOrd012]
  simp only [List.map_append, List.map_map, List.map_flatMap]
  congr 1
  · congr 1
    · congr 1
      · rw [← list_map_finRange holeRows]; rfl
      · rw [← list_map_finRange holeRows]; rfl
    · rw [← flatMap_finRange orbRows]; rfl
  · rw [← list_map_finRange constRows]; rfl

private theorem listL2_eq_map (q c inv2 : Nat)
    (holeRows : List (Fin 4 → Nat))
    (orbRows : List (Fin 5 → Nat))
    (constRows : List Nat) :
    listL2 q c inv2 holeRows orbRows constRows =
    (enumOrd013 holeRows.length orbRows.length constRows.length).map (fun bi =>
      L2 q c inv2
        (baseOrdVal q holeRows orbRows constRows bi ⟨0, by decide⟩)
        (baseOrdVal q holeRows orbRows constRows bi ⟨1, by decide⟩)
        (baseOrdVal q holeRows orbRows constRows bi ⟨3, by decide⟩)) := by
  dsimp only [listL2, enumOrd013]
  simp only [List.map_append, List.map_map, List.map_flatMap]
  congr 1
  · congr 1
    · congr 1
      · rw [← list_map_finRange holeRows]; rfl
      · rw [← list_map_finRange holeRows]; rfl
    · rw [← flatMap_finRange orbRows]; rfl
  · rw [← list_map_finRange constRows]; rfl

private theorem mem_enumOrd012 {f nO nC : Nat} (bi : BaseIdx f nO nC) (h : ord012 bi) :
    bi ∈ enumOrd012 f nO nC := by
  dsimp only [enumOrd012]
  cases bi with
  | hole hh s =>
    dsimp only [ord012] at h
    rcases h with hs3 | hs4
    · have hs : s = ⟨3, by decide⟩ := Fin.ext hs3; subst hs
      simp [List.mem_append, List.mem_map, List.mem_finRange]
    · have hs : s = ⟨4, by decide⟩ := Fin.ext hs4; subst hs
      simp [List.mem_append, List.mem_map, List.mem_finRange]
  | orb r s =>
    simp [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange]
  | const t =>
    simp [List.mem_append, List.mem_map, List.mem_finRange]

private theorem mem_enumOrd013 {f nO nC : Nat} (bi : BaseIdx f nO nC) (h : ord013 bi) :
    bi ∈ enumOrd013 f nO nC := by
  dsimp only [enumOrd013]
  cases bi with
  | hole hh s =>
    dsimp only [ord013] at h
    rcases h with hs2 | hs4
    · have hs : s = ⟨2, by decide⟩ := Fin.ext hs2; subst hs
      simp [List.mem_append, List.mem_map, List.mem_finRange]
    · have hs : s = ⟨4, by decide⟩ := Fin.ext hs4; subst hs
      simp [List.mem_append, List.mem_map, List.mem_finRange]
  | orb r s =>
    simp [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange]
  | const t =>
    simp [List.mem_append, List.mem_map, List.mem_finRange]

private theorem unique_from_bij_map {α : Type} {q : Nat}
    (enum : List α) (P : α → Prop) (F : α → Nat)
    (hP_enum : ∀ x ∈ enum, P x)
    (hmem : ∀ x, P x → x ∈ enum)
    (hb : isBijList q (enum.map F) = true)
    (v : Nat) (hv : v < q) :
    ExistsUnique (fun x : α => P x ∧ F x = v) := by
  rcases isBijList_unique hb v hv with ⟨⟨idx, hidx⟩, hget, huniq⟩
  have hlen : (enum.map F).length = enum.length := List.length_map _
  have hidx' : idx < enum.length := hlen ▸ hidx
  have hget' : F enum[idx] = v := by rw [List.getElem_map] at hget; exact hget
  refine ⟨enum[idx], ⟨hP_enum _ (List.getElem_mem hidx'), hget'⟩, ?_⟩
  intro y ⟨hPy, hFy⟩
  have hymem : y ∈ enum := hmem y hPy
  rcases List.getElem_of_mem hymem with ⟨j, hj, rfl⟩
  have hj' : j < (enum.map F).length := hlen.symm ▸ hj
  have hgetj : (enum.map F)[j]'hj' = v := by rw [List.getElem_map]; exact hFy
  have heq : (⟨j, hj'⟩ : Fin (enum.map F).length) = ⟨idx, hidx⟩ := huniq ⟨j, hj'⟩ hgetj
  have hji : j = idx := congrArg Fin.val heq
  subst hji; rfl

private theorem ord012_of_mem_enum {f nO nC : Nat} (bi : BaseIdx f nO nC)
    (h : bi ∈ enumOrd012 f nO nC) : ord012 bi := by
  dsimp only [enumOrd012] at h
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at h
  rcases h with (((⟨hh, rfl⟩ | ⟨hh, rfl⟩) | ⟨r, s, rfl⟩) | ⟨t, rfl⟩)
  · left; rfl
  · right; rfl
  · trivial
  · trivial

private theorem ord013_of_mem_enum {f nO nC : Nat} (bi : BaseIdx f nO nC)
    (h : bi ∈ enumOrd013 f nO nC) : ord013 bi := by
  dsimp only [enumOrd013] at h
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at h
  rcases h with (((⟨hh, rfl⟩ | ⟨hh, rfl⟩) | ⟨r, s, rfl⟩) | ⟨t, rfl⟩)
  · left; rfl
  · right; rfl
  · trivial
  · trivial

private theorem evalBlock_ord {q c : Nat} (hq : q ≥ 1)
    (holeRows : List (Fin 4 → Nat))
    (orbRows : List (Fin 5 → Nat))
    (constRows : List Nat)
    (bi : BaseIdx holeRows.length orbRows.length constRows.length)
    (ab : Fin q × Fin q) (col : Fin 5)
    (hnohole : ∀ h s, bi = .hole h s → s ≠ col) :
    (evalBlock q c hq holeRows orbRows constRows (bi, ab) col).val =
    (baseOrdVal q holeRows orbRows constRows bi col + Pval q c ab.1 ab.2 col) % q := by
  cases bi with
  | hole h s =>
    have hne : s ≠ col := hnohole h s rfl
    have hd : (subCol col s).val ≠ 0 := by
      dsimp only [subCol]
      intro h0
      apply hne; apply Fin.ext; omega
    dsimp only [evalBlock, baseOrdVal]
    simp only [hd, ↓reduceDIte]
  | orb r s => rfl
  | const t => rfl

private theorem nohole_of_ord012 {f nO nC : Nat} (bi : BaseIdx f nO nC) (hord : ord012 bi) :
    (∀ h s, bi = .hole h s → s ≠ ⟨0, by decide⟩) ∧
    (∀ h s, bi = .hole h s → s ≠ ⟨1, by decide⟩) ∧
    (∀ h s, bi = .hole h s → s ≠ ⟨2, by decide⟩) := by
  cases bi with
  | hole h0 s0 =>
    dsimp only [ord012] at hord
    refine ⟨?_, ?_, ?_⟩
    · intro h s heq; cases heq; intro hc; have := congrArg Fin.val hc; dsimp only at this; omega
    · intro h s heq; cases heq; intro hc; have := congrArg Fin.val hc; dsimp only at this; omega
    · intro h s heq; cases heq; intro hc; have := congrArg Fin.val hc; dsimp only at this; omega
  | orb _ _ =>
    exact ⟨(fun _ _ heq => by cases heq), (fun _ _ heq => by cases heq), (fun _ _ heq => by cases heq)⟩
  | const _ =>
    exact ⟨(fun _ _ heq => by cases heq), (fun _ _ heq => by cases heq), (fun _ _ heq => by cases heq)⟩

private theorem nohole_of_ord013 {f nO nC : Nat} (bi : BaseIdx f nO nC) (hord : ord013 bi) :
    (∀ h s, bi = .hole h s → s ≠ ⟨0, by decide⟩) ∧
    (∀ h s, bi = .hole h s → s ≠ ⟨1, by decide⟩) ∧
    (∀ h s, bi = .hole h s → s ≠ ⟨3, by decide⟩) := by
  cases bi with
  | hole h0 s0 =>
    dsimp only [ord013] at hord
    refine ⟨?_, ?_, ?_⟩
    · intro h s heq; cases heq; intro hc; have := congrArg Fin.val hc; dsimp only at this; omega
    · intro h s heq; cases heq; intro hc; have := congrArg Fin.val hc; dsimp only at this; omega
    · intro h s heq; cases heq; intro hc; have := congrArg Fin.val hc; dsimp only at this; omega
  | orb _ _ =>
    exact ⟨(fun _ _ heq => by cases heq), (fun _ _ heq => by cases heq), (fun _ _ heq => by cases heq)⟩
  | const _ =>
    exact ⟨(fun _ _ heq => by cases heq), (fun _ _ heq => by cases heq), (fun _ _ heq => by cases heq)⟩

private theorem hole_ne_col_of_lt {q c : Nat} (hq : q ≥ 1)
    (holeRows : List (Fin 4 → Nat))
    (orbRows : List (Fin 5 → Nat))
    (constRows : List Nat)
    (h : Fin holeRows.length) (s col : Fin 5) (ab : Fin q × Fin q)
    (hlt : (evalBlock q c hq holeRows orbRows constRows (.hole h s, ab) col).val < q) :
    s.val ≠ col.val := by
  intro heq
  have hd0 : (subCol col s).val = 0 := by dsimp only [subCol]; omega
  dsimp only [evalBlock] at hlt
  simp only [hd0, ↓reduceDIte] at hlt
  omega

private theorem cover_ord_012 {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2)
    (holeRows : List (Fin 4 → Nat))
    (orbRows : List (Fin 5 → Nat))
    (constRows : List Nat)
    (hL1 : isBijList q (listL1 q c inv1 holeRows orbRows constRows) = true)
    (u0 u1 u2 : Fin (q + holeRows.length))
    (hu0 : u0.val < q) (hu1 : u1.val < q) (hu2 : u2.val < q) :
    ExistsUnique (fun idx : BaseIdx holeRows.length orbRows.length constRows.length × (Fin q × Fin q) =>
      evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows idx ⟨0, by decide⟩ = u0 ∧
      evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows idx ⟨1, by decide⟩ = u1 ∧
      evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows idx ⟨2, by decide⟩ = u2) := by
  have hq1 : q ≥ 1 := by have := gp.hq; omega
  rw [listL1_eq_map] at hL1
  let target := L1 q c inv1 u0.val u1.val u2.val
  have htarget_lt : target < q := modQ_lt hq1 _
  rcases unique_from_bij_map
    (enumOrd012 holeRows.length orbRows.length constRows.length) ord012
    (fun bi => L1 q c inv1
      (baseOrdVal q holeRows orbRows constRows bi ⟨0, by decide⟩)
      (baseOrdVal q holeRows orbRows constRows bi ⟨1, by decide⟩)
      (baseOrdVal q holeRows orbRows constRows bi ⟨2, by decide⟩))
    (fun x hx => ord012_of_mem_enum x hx)
    (fun x hx => mem_enumOrd012 x hx)
    hL1 target htarget_lt
    with ⟨bi0, ⟨hord0, hL1_0⟩, hbi_uniq⟩
  have hcoset := coset_hit_012 gp
    (baseOrdVal q holeRows orbRows constRows bi0 ⟨0, by decide⟩)
    (baseOrdVal q holeRows orbRows constRows bi0 ⟨1, by decide⟩)
    (baseOrdVal q holeRows orbRows constRows bi0 ⟨2, by decide⟩)
    u0.val u1.val u2.val hu0 hu1 hu2
  rcases hcoset.2 hL1_0 with ⟨ab0, ⟨h0, h1, h2⟩, hab_uniq⟩
  have ⟨hn0, hn1, hn2⟩ := nohole_of_ord012 bi0 hord0
  refine ⟨(bi0, ab0), ?_, ?_⟩
  · refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
    · rw [evalBlock_ord hq1 _ _ _ bi0 ab0 _ hn0]; exact h0
    · rw [evalBlock_ord hq1 _ _ _ bi0 ab0 _ hn1]; exact h1
    · rw [evalBlock_ord hq1 _ _ _ bi0 ab0 _ hn2]; exact h2
  · intro ⟨bi, ab⟩ ⟨he0, he1, he2⟩
    have hord : ord012 bi := by
      cases bi with
      | hole h s =>
        dsimp only [ord012]
        have hs0 : s.val ≠ 0 := hole_ne_col_of_lt hq1 _ _ _ h s ⟨0, by decide⟩ ab (by rw [he0]; exact hu0)
        have hs1 : s.val ≠ 1 := hole_ne_col_of_lt hq1 _ _ _ h s ⟨1, by decide⟩ ab (by rw [he1]; exact hu1)
        have hs2 : s.val ≠ 2 := hole_ne_col_of_lt hq1 _ _ _ h s ⟨2, by decide⟩ ab (by rw [he2]; exact hu2)
        have hlt5 := s.isLt
        omega
      | orb _ _ => trivial
      | const _ => trivial
    have ⟨hbi0, hbi1, hbi2⟩ := nohole_of_ord012 bi hord
    have hv0 : (baseOrdVal q holeRows orbRows constRows bi ⟨0, by decide⟩ + Pval q c ab.1 ab.2 ⟨0, by decide⟩) % q = u0.val := by
      rw [← evalBlock_ord hq1 _ _ _ bi ab _ hbi0, he0]
    have hv1 : (baseOrdVal q holeRows orbRows constRows bi ⟨1, by decide⟩ + Pval q c ab.1 ab.2 ⟨1, by decide⟩) % q = u1.val := by
      rw [← evalBlock_ord hq1 _ _ _ bi ab _ hbi1, he1]
    have hv2 : (baseOrdVal q holeRows orbRows constRows bi ⟨2, by decide⟩ + Pval q c ab.1 ab.2 ⟨2, by decide⟩) % q = u2.val := by
      rw [← evalBlock_ord hq1 _ _ _ bi ab _ hbi2, he2]
    have hLbi : L1 q c inv1
        (baseOrdVal q holeRows orbRows constRows bi ⟨0, by decide⟩)
        (baseOrdVal q holeRows orbRows constRows bi ⟨1, by decide⟩)
        (baseOrdVal q holeRows orbRows constRows bi ⟨2, by decide⟩) = target :=
      (coset_hit_012 gp _ _ _ u0.val u1.val u2.val hu0 hu1 hu2).1.mp ⟨ab, hv0, hv1, hv2⟩
    have hbi_eq : bi = bi0 := hbi_uniq bi ⟨hord, hLbi⟩
    subst hbi_eq
    have hab_eq : ab = ab0 := hab_uniq ab ⟨hv0, hv1, hv2⟩
    subst hab_eq
    rfl

private theorem cover_ord_013 {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2)
    (holeRows : List (Fin 4 → Nat))
    (orbRows : List (Fin 5 → Nat))
    (constRows : List Nat)
    (hL2 : isBijList q (listL2 q c inv2 holeRows orbRows constRows) = true)
    (u0 u1 u3 : Fin (q + holeRows.length))
    (hu0 : u0.val < q) (hu1 : u1.val < q) (hu3 : u3.val < q) :
    ExistsUnique (fun idx : BaseIdx holeRows.length orbRows.length constRows.length × (Fin q × Fin q) =>
      evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows idx ⟨0, by decide⟩ = u0 ∧
      evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows idx ⟨1, by decide⟩ = u1 ∧
      evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows idx ⟨3, by decide⟩ = u3) := by
  have hq1 : q ≥ 1 := by have := gp.hq; omega
  rw [listL2_eq_map] at hL2
  let target := L2 q c inv2 u0.val u1.val u3.val
  have htarget_lt : target < q := modQ_lt hq1 _
  rcases unique_from_bij_map
    (enumOrd013 holeRows.length orbRows.length constRows.length) ord013
    (fun bi => L2 q c inv2
      (baseOrdVal q holeRows orbRows constRows bi ⟨0, by decide⟩)
      (baseOrdVal q holeRows orbRows constRows bi ⟨1, by decide⟩)
      (baseOrdVal q holeRows orbRows constRows bi ⟨3, by decide⟩))
    (fun x hx => ord013_of_mem_enum x hx)
    (fun x hx => mem_enumOrd013 x hx)
    hL2 target htarget_lt
    with ⟨bi0, ⟨hord0, hL2_0⟩, hbi_uniq⟩
  have hcoset := coset_hit_013 gp
    (baseOrdVal q holeRows orbRows constRows bi0 ⟨0, by decide⟩)
    (baseOrdVal q holeRows orbRows constRows bi0 ⟨1, by decide⟩)
    (baseOrdVal q holeRows orbRows constRows bi0 ⟨3, by decide⟩)
    u0.val u1.val u3.val hu0 hu1 hu3
  rcases hcoset.2 hL2_0 with ⟨ab0, ⟨h0, h1, h3⟩, hab_uniq⟩
  have ⟨hn0, hn1, hn3⟩ := nohole_of_ord013 bi0 hord0
  refine ⟨(bi0, ab0), ?_, ?_⟩
  · refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
    · rw [evalBlock_ord hq1 _ _ _ bi0 ab0 _ hn0]; exact h0
    · rw [evalBlock_ord hq1 _ _ _ bi0 ab0 _ hn1]; exact h1
    · rw [evalBlock_ord hq1 _ _ _ bi0 ab0 _ hn3]; exact h3
  · intro ⟨bi, ab⟩ ⟨he0, he1, he3⟩
    have hord : ord013 bi := by
      cases bi with
      | hole h s =>
        dsimp only [ord013]
        have hs0 : s.val ≠ 0 := hole_ne_col_of_lt hq1 _ _ _ h s ⟨0, by decide⟩ ab (by rw [he0]; exact hu0)
        have hs1 : s.val ≠ 1 := hole_ne_col_of_lt hq1 _ _ _ h s ⟨1, by decide⟩ ab (by rw [he1]; exact hu1)
        have hs3 : s.val ≠ 3 := hole_ne_col_of_lt hq1 _ _ _ h s ⟨3, by decide⟩ ab (by rw [he3]; exact hu3)
        have hlt5 := s.isLt
        omega
      | orb _ _ => trivial
      | const _ => trivial
    have ⟨hbi0, hbi1, hbi3⟩ := nohole_of_ord013 bi hord
    have hv0 : (baseOrdVal q holeRows orbRows constRows bi ⟨0, by decide⟩ + Pval q c ab.1 ab.2 ⟨0, by decide⟩) % q = u0.val := by
      rw [← evalBlock_ord hq1 _ _ _ bi ab _ hbi0, he0]
    have hv1 : (baseOrdVal q holeRows orbRows constRows bi ⟨1, by decide⟩ + Pval q c ab.1 ab.2 ⟨1, by decide⟩) % q = u1.val := by
      rw [← evalBlock_ord hq1 _ _ _ bi ab _ hbi1, he1]
    have hv3 : (baseOrdVal q holeRows orbRows constRows bi ⟨3, by decide⟩ + Pval q c ab.1 ab.2 ⟨3, by decide⟩) % q = u3.val := by
      rw [← evalBlock_ord hq1 _ _ _ bi ab _ hbi3, he3]
    have hLbi : L2 q c inv2
        (baseOrdVal q holeRows orbRows constRows bi ⟨0, by decide⟩)
        (baseOrdVal q holeRows orbRows constRows bi ⟨1, by decide⟩)
        (baseOrdVal q holeRows orbRows constRows bi ⟨3, by decide⟩) = target :=
      (coset_hit_013 gp _ _ _ u0.val u1.val u3.val hu0 hu1 hu3).1.mp ⟨ab, hv0, hv1, hv3⟩
    have hbi_eq : bi = bi0 := hbi_uniq bi ⟨hord, hLbi⟩
    subst hbi_eq
    have hab_eq : ab = ab0 := hab_uniq ab ⟨hv0, hv1, hv3⟩
    subst hab_eq
    rfl

private theorem cover_shift {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2)
    (holeRows : List (Fin 4 → Nat))
    (orbRows : List (Fin 5 → Nat))
    (constRows : List Nat)
    (k c0 c1 c2 : Fin 5) (a b d : Fin (q + holeRows.length))
    (h : ExistsUnique (fun idx : BaseIdx holeRows.length orbRows.length constRows.length × (Fin q × Fin q) =>
      evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows idx c0 = a ∧
      evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows idx c1 = b ∧
      evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows idx c2 = d)) :
    ExistsUnique (fun idx : BaseIdx holeRows.length orbRows.length constRows.length × (Fin q × Fin q) =>
      evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows idx (addCol c0 k) = a ∧
      evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows idx (addCol c1 k) = b ∧
      evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows idx (addCol c2 k) = d) := by
  have hq1 : q ≥ 1 := by have := gp.hq; omega
  rcases h with ⟨⟨bi0, ab0⟩, ⟨h0, h1, h2⟩, huniq⟩
  refine ⟨(unshiftBase k bi0, unshiftPN q c hq1 k.val ab0), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [evalBlock_addCol gp _ _ _ k, shiftBase_unshiftBase, shiftPN_unshiftPN]; exact h0
    · rw [evalBlock_addCol gp _ _ _ k, shiftBase_unshiftBase, shiftPN_unshiftPN]; exact h1
    · rw [evalBlock_addCol gp _ _ _ k, shiftBase_unshiftBase, shiftPN_unshiftPN]; exact h2
  · intro ⟨bi, ab⟩ ⟨ha, hb, hd⟩
    rw [evalBlock_addCol gp _ _ _ k] at ha hb hd
    have heq := huniq (shiftBase k bi, shiftPN q c hq1 k.val ab) ⟨ha, hb, hd⟩
    have h1' := congrArg (fun p => unshiftBase k p.1) heq
    have h2' := congrArg (fun p => unshiftPN q c hq1 k.val p.2) heq
    dsimp only at h1' h2'
    rw [unshiftBase_shiftBase] at h1'
    rw [unshiftPN_shiftPN] at h2'
    exact Prod.ext h1' h2'

private theorem cover_shift_cols {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2)
    (holeRows : List (Fin 4 → Nat))
    (orbRows : List (Fin 5 → Nat))
    (constRows : List Nat)
    (k c0 c1 c2 d0 d1 d2 : Fin 5) (a b d : Fin (q + holeRows.length))
    (h0 : addCol c0 k = d0) (h1 : addCol c1 k = d1) (h2 : addCol c2 k = d2)
    (h : ExistsUnique (fun idx : BaseIdx holeRows.length orbRows.length constRows.length × (Fin q × Fin q) =>
      evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows idx c0 = a ∧
      evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows idx c1 = b ∧
      evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows idx c2 = d)) :
    ExistsUnique (fun idx : BaseIdx holeRows.length orbRows.length constRows.length × (Fin q × Fin q) =>
      evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows idx d0 = a ∧
      evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows idx d1 = b ∧
      evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows idx d2 = d) := by
  subst h0; subst h1; subst h2
  exact cover_shift gp holeRows orbRows constRows k c0 c1 c2 a b d h

private theorem cover_one_hole {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2)
    (holeRows : List (Fin 4 → Nat))
    (orbRows : List (Fin 5 → Nat))
    (constRows : List Nat)
    (cH c1 c2 : Fin 5) (hH1 : cH ≠ c1) (hH2 : cH ≠ c2) (h12 : c1 ≠ c2)
    (aH u1 u2 : Fin (q + holeRows.length))
    (haH : aH.val ≥ q) (hu1 : u1.val < q) (hu2 : u2.val < q) :
    ExistsUnique (fun idx : BaseIdx holeRows.length orbRows.length constRows.length × (Fin q × Fin q) =>
      evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows idx cH = aH ∧
      evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows idx c1 = u1 ∧
      evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows idx c2 = u2) := by
  have hq1 : q ≥ 1 := by have := gp.hq; omega
  let h : Fin holeRows.length := ⟨aH.val - q, by have := aH.isLt; omega⟩
  let r1 := baseOrdVal q holeRows orbRows constRows (.hole h cH) c1
  let r2 := baseOrdVal q holeRows orbRows constRows (.hole h cH) c2
  rcases P_add_pair_unique gp c1 c2 h12 r1 r2 u1.val u2.val hu1 hu2
    with ⟨ab0, ⟨hp1, hp2⟩, hab_uniq⟩
  have hhole_at : ∀ ab, evalBlock q c hq1 holeRows orbRows constRows (.hole h cH, ab) cH = aH := by
    intro ab
    apply Fin.ext
    dsimp only [evalBlock]
    have hd0 : (subCol cH cH).val = 0 := by dsimp only [subCol]; omega
    simp only [hd0, ↓reduceDIte, h]; omega
  refine ⟨(.hole h cH, ab0), ⟨hhole_at ab0, Fin.ext ?_, Fin.ext ?_⟩, ?_⟩
  · rw [evalBlock_ord hq1 _ _ _ (.hole h cH) ab0 c1 (fun _ _ heq => by cases heq; exact hH1)]; exact hp1
  · rw [evalBlock_ord hq1 _ _ _ (.hole h cH) ab0 c2 (fun _ _ heq => by cases heq; exact hH2)]; exact hp2
  · intro ⟨bi, ab⟩ ⟨hH, h1, h2⟩
    have hbi_eq : bi = .hole h cH := by
      cases bi with
      | hole h' s' =>
        dsimp only [evalBlock] at hH
        by_cases hd0 : (subCol cH s').val = 0
        · simp only [hd0, ↓reduceDIte] at hH
          have hv := congrArg Fin.val hH
          dsimp only at hv
          have hs : s' = cH := by apply Fin.ext; dsimp only [subCol] at hd0; omega
          have hh' : h' = h := by apply Fin.ext; dsimp only [h]; omega
          rw [hh', hs]
        · simp only [hd0, ↓reduceDIte] at hH
          have hv := congrArg Fin.val hH
          dsimp only at hv
          have hlt : (holeOrdLookup q holeRows[h'.val] (subCol cH s').val + Pval q c ab.1 ab.2 cH) % q < q :=
            Nat.mod_lt _ (by omega)
          omega
      | orb r s =>
        dsimp only [evalBlock] at hH
        have hv := congrArg Fin.val hH; dsimp only at hv
        have hlt := Nat.mod_lt (orbRows[r.val] (subCol cH s) % q + Pval q c ab.1 ab.2 cH) (by omega : q > 0)
        omega
      | const t =>
        dsimp only [evalBlock] at hH
        have hv := congrArg Fin.val hH; dsimp only at hv
        have hlt := Nat.mod_lt (constRows[t.val] % q + Pval q c ab.1 ab.2 cH) (by omega : q > 0)
        omega
    subst hbi_eq
    have hv1 : (r1 + Pval q c ab.1 ab.2 c1) % q = u1.val := by
      rw [← evalBlock_ord hq1 _ _ _ (.hole h cH) ab c1 (fun _ _ heq => by cases heq; exact hH1), h1]
    have hv2 : (r2 + Pval q c ab.1 ab.2 c2) % q = u2.val := by
      rw [← evalBlock_ord hq1 _ _ _ (.hole h cH) ab c2 (fun _ _ heq => by cases heq; exact hH2), h2]
    exact Prod.ext rfl (hab_uniq ab ⟨hv1, hv2⟩)

/-- Ordinary triple unique coverage for all 10 triples `i < j < k` in `Fin 5`. -/
private theorem cover_ord_all {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2)
    (holeRows : List (Fin 4 → Nat))
    (orbRows : List (Fin 5 → Nat))
    (constRows : List Nat)
    (hL1 : isBijList q (listL1 q c inv1 holeRows orbRows constRows) = true)
    (hL2 : isBijList q (listL2 q c inv2 holeRows orbRows constRows) = true)
    (i j k : Fin 5) (hij : i < j) (hjk : j < k)
    (a b d : Fin (q + holeRows.length))
    (ha' : a.val < q) (hb' : b.val < q) (hd' : d.val < q) :
    ExistsUnique (fun idx : BaseIdx holeRows.length orbRows.length constRows.length × (Fin q × Fin q) =>
      evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows idx i = a ∧
      evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows idx j = b ∧
      evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows idx k = d) := by
  have perm_201 : ∀ {P0 P1 P2 : BaseIdx holeRows.length orbRows.length constRows.length × (Fin q × Fin q) → Prop},
      ExistsUnique (fun idx => P2 idx ∧ P0 idx ∧ P1 idx) →
      ExistsUnique (fun idx => P0 idx ∧ P1 idx ∧ P2 idx) := by
    intro _ _ _ ⟨x, ⟨h2, h0, h1⟩, hu⟩
    exact ⟨x, ⟨h0, h1, h2⟩, fun y ⟨a0, a1, a2⟩ => hu y ⟨a2, a0, a1⟩⟩
  have perm_120 : ∀ {P0 P1 P2 : BaseIdx holeRows.length orbRows.length constRows.length × (Fin q × Fin q) → Prop},
      ExistsUnique (fun idx => P1 idx ∧ P2 idx ∧ P0 idx) →
      ExistsUnique (fun idx => P0 idx ∧ P1 idx ∧ P2 idx) := by
    intro _ _ _ ⟨x, ⟨h1, h2, h0⟩, hu⟩
    exact ⟨x, ⟨h0, h1, h2⟩, fun y ⟨a0, a1, a2⟩ => hu y ⟨a1, a2, a0⟩⟩
  rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩; rcases k with ⟨kv, hk⟩
  have hij' : iv < jv := hij
  have hjk' : jv < kv := hjk
  cases iv with
  | zero =>
    cases jv with
    | zero => omega
    | succ j1 =>
      cases j1 with
      | zero =>
        cases kv with
        | zero => omega
        | succ k1 =>
          cases k1 with
          | zero => omega
          | succ k2 =>
            cases k2 with
            | zero => exact cover_ord_012 gp holeRows orbRows constRows hL1 a b d ha' hb' hd'
            | succ k3 =>
              cases k3 with
              | zero => exact cover_ord_013 gp holeRows orbRows constRows hL2 a b d ha' hb' hd'
              | succ k4 =>
                cases k4 with
                | zero =>
                  exact perm_201 (cover_shift_cols gp holeRows orbRows constRows ⟨4, by decide⟩
                    ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ _ _ _ d a b rfl rfl rfl
                    (cover_ord_012 gp holeRows orbRows constRows hL1 d a b hd' ha' hb'))
                | succ _ => omega
      | succ j2 =>
        cases j2 with
        | zero =>
          cases kv with
          | zero => omega
          | succ k1 =>
            cases k1 with
            | zero => omega
            | succ k2 =>
              cases k2 with
              | zero => omega
              | succ k3 =>
                cases k3 with
                | zero =>
                  exact perm_120 (cover_shift_cols gp holeRows orbRows constRows ⟨2, by decide⟩
                    ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ _ _ _ b d a rfl rfl rfl
                    (cover_ord_013 gp holeRows orbRows constRows hL2 b d a hb' hd' ha'))
                | succ k4 =>
                  cases k4 with
                  | zero =>
                    exact perm_201 (cover_shift_cols gp holeRows orbRows constRows ⟨4, by decide⟩
                      ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ _ _ _ d a b rfl rfl rfl
                      (cover_ord_013 gp holeRows orbRows constRows hL2 d a b hd' ha' hb'))
                  | succ _ => omega
        | succ j3 =>
          cases j3 with
          | zero =>
            cases kv with
            | zero => omega
            | succ k1 =>
              cases k1 with
              | zero => omega
              | succ k2 =>
                cases k2 with
                | zero => omega
                | succ k3 =>
                  cases k3 with
                  | zero => omega
                  | succ k4 =>
                    cases k4 with
                    | zero =>
                      exact perm_120 (cover_shift_cols gp holeRows orbRows constRows ⟨3, by decide⟩
                        ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ _ _ _ b d a rfl rfl rfl
                        (cover_ord_012 gp holeRows orbRows constRows hL1 b d a hb' hd' ha'))
                    | succ _ => omega
          | succ _ => omega
  | succ i1 =>
    cases i1 with
    | zero =>
      cases jv with
      | zero => omega
      | succ j1 =>
        cases j1 with
        | zero => omega
        | succ j2 =>
          cases j2 with
          | zero =>
            cases kv with
            | zero => omega
            | succ k1 =>
              cases k1 with
              | zero => omega
              | succ k2 =>
                cases k2 with
                | zero => omega
                | succ k3 =>
                  cases k3 with
                  | zero =>
                    exact cover_shift_cols gp holeRows orbRows constRows ⟨1, by decide⟩
                      ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ _ _ _ a b d rfl rfl rfl
                      (cover_ord_012 gp holeRows orbRows constRows hL1 a b d ha' hb' hd')
                  | succ k4 =>
                    cases k4 with
                    | zero =>
                      exact cover_shift_cols gp holeRows orbRows constRows ⟨1, by decide⟩
                        ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ _ _ _ a b d rfl rfl rfl
                        (cover_ord_013 gp holeRows orbRows constRows hL2 a b d ha' hb' hd')
                    | succ _ => omega
          | succ j3 =>
            cases j3 with
            | zero =>
              cases kv with
              | zero => omega
              | succ k1 =>
                cases k1 with
                | zero => omega
                | succ k2 =>
                  cases k2 with
                  | zero => omega
                  | succ k3 =>
                    cases k3 with
                    | zero => omega
                    | succ k4 =>
                      cases k4 with
                      | zero =>
                        exact perm_120 (cover_shift_cols gp holeRows orbRows constRows ⟨3, by decide⟩
                          ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ _ _ _ b d a rfl rfl rfl
                          (cover_ord_013 gp holeRows orbRows constRows hL2 b d a hb' hd' ha'))
                      | succ _ => omega
            | succ _ => omega
    | succ i2 =>
      cases i2 with
      | zero =>
        cases jv with
        | zero => omega
        | succ j1 =>
          cases j1 with
          | zero => omega
          | succ j2 =>
            cases j2 with
            | zero => omega
            | succ j3 =>
              cases j3 with
              | zero =>
                cases kv with
                | zero => omega
                | succ k1 =>
                  cases k1 with
                  | zero => omega
                  | succ k2 =>
                    cases k2 with
                    | zero => omega
                    | succ k3 =>
                      cases k3 with
                      | zero => omega
                      | succ k4 =>
                        cases k4 with
                        | zero =>
                          exact cover_shift_cols gp holeRows orbRows constRows ⟨2, by decide⟩
                            ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ _ _ _ a b d rfl rfl rfl
                            (cover_ord_012 gp holeRows orbRows constRows hL1 a b d ha' hb' hd')
                        | succ _ => omega
              | succ _ => omega
      | succ _ => omega

/--
**MASTER REDUCTION CONSTRUCTION (`mkCyclicITDStar5`).**
Constructs a genuine `ITDStar5 q holeRows.length` from valid `GoldenParams` and
decidable exact bijectivity of `listL1` and `listL2`.
-/
def mkCyclicITDStar5 {q c inv1 inv2 : Nat}
    (gp : GoldenParams q c inv1 inv2)
    (holeRows : List (Fin 4 → Nat))
    (orbRows : List (Fin 5 → Nat))
    (constRows : List Nat)
    (hL1 : isBijList q (listL1 q c inv1 holeRows orbRows constRows) = true)
    (hL2 : isBijList q (listL2 q c inv2 holeRows orbRows constRows) = true) :
    ITDStar5 q holeRows.length where
  Idx := BaseIdx holeRows.length orbRows.length constRows.length × (Fin q × Fin q)
  block := evalBlock q c (by have := gp.hq; omega) holeRows orbRows constRows
  unique_cover := by
    intro i j k hij hjk a b d hcnt
    have hij_ne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hij
    have hik_ne : i ≠ k := fun h => by subst h; exact Nat.lt_irrefl _ (Nat.lt_trans hij hjk)
    have hjk_ne : j ≠ k := fun h => by subst h; exact Nat.lt_irrefl _ hjk
    by_cases ha : a.val ≥ q
    · have hb : b.val < q := by
        dsimp only [holeCount3] at hcnt
        by_cases hbc : b.val ≥ q
        · simp only [ha, hbc, ↓reduceIte] at hcnt; omega
        · omega
      have hd : d.val < q := by
        dsimp only [holeCount3] at hcnt
        by_cases hdc : d.val ≥ q
        · simp only [ha, hdc, ↓reduceIte] at hcnt; omega
        · omega
      exact cover_one_hole gp holeRows orbRows constRows i j k hij_ne hik_ne hjk_ne a b d ha hb hd
    · by_cases hb : b.val ≥ q
      · have ha' : a.val < q := by omega
        have hd : d.val < q := by
          dsimp only [holeCount3] at hcnt
          by_cases hdc : d.val ≥ q
          · simp only [hb, hdc, ↓reduceIte] at hcnt; omega
          · omega
        rcases cover_one_hole gp holeRows orbRows constRows j i k hij_ne.symm hjk_ne hik_ne b a d hb ha' hd
          with ⟨idx0, ⟨h0, h1, h2⟩, hu⟩
        exact ⟨idx0, ⟨h1, h0, h2⟩, fun idx ⟨ha', hb', hd'⟩ => hu idx ⟨hb', ha', hd'⟩⟩
      · by_cases hd : d.val ≥ q
        · have ha' : a.val < q := by omega
          have hb' : b.val < q := by omega
          rcases cover_one_hole gp holeRows orbRows constRows k i j hik_ne.symm hjk_ne.symm hij_ne d a b hd ha' hb'
            with ⟨idx0, ⟨h0, h1, h2⟩, hu⟩
          exact ⟨idx0, ⟨h1, h2, h0⟩, fun idx ⟨ha', hb', hd'⟩ => hu idx ⟨hd', ha', hb'⟩⟩
        · exact cover_ord_all gp holeRows orbRows constRows hL1 hL2 i j k hij hjk a b d
            (by omega) (by omega) (by omega)
  no_two_holes := by
    have hq1 : q ≥ 1 := by have := gp.hq; omega
    intro ⟨bi, ab⟩ i j hne ⟨hi, hj⟩
    cases bi with
    | hole h s =>
      dsimp only [evalBlock] at hi hj
      by_cases hdi : (subCol i s).val = 0
      · by_cases hdj : (subCol j s).val = 0
        · apply hne; apply Fin.ext; dsimp only [subCol] at hdi hdj; omega
        · simp only [hdj, ↓reduceDIte] at hj
          have hlt := Nat.mod_lt (holeOrdLookup q holeRows[h.val] (subCol j s).val + Pval q c ab.1 ab.2 j) (by omega : q > 0)
          omega
      · simp only [hdi, ↓reduceDIte] at hi
        have hlt := Nat.mod_lt (holeOrdLookup q holeRows[h.val] (subCol i s).val + Pval q c ab.1 ab.2 i) (by omega : q > 0)
        omega
    | orb r s =>
      dsimp only [evalBlock] at hi
      have hlt := Nat.mod_lt (orbRows[r.val] (subCol i s) % q + Pval q c ab.1 ab.2 i) (by omega : q > 0)
      omega
    | const t =>
      dsimp only [evalBlock] at hi
      have hlt := Nat.mod_lt (constRows[t.val] % q + Pval q c ab.1 ab.2 i) (by omega : q > 0)
      omega

/-- Propositional form of `mkCyclicITDStar5`. -/
theorem cyclicSeed_exists_ITDStar5 {q c inv1 inv2 : Nat}
    (gp : GoldenParams q c inv1 inv2)
    (holeRows : List (Fin 4 → Nat))
    (orbRows : List (Fin 5 → Nat))
    (constRows : List Nat)
    (hL1 : isBijList q (listL1 q c inv1 holeRows orbRows constRows) = true)
    (hL2 : isBijList q (listL2 q c inv2 holeRows orbRows constRows) = true) :
    ExistsITDStar5 q holeRows.length :=
  ⟨mkCyclicITDStar5 gp holeRows orbRows constRows hL1 hL2⟩

/-! ### Convenience Constructors for Concrete Seeds (`f = 1` with `±R` Orbits & Zero-`R` Pairs) -/

def mkHole4 (w0 w1 w2 w3 : Nat) : Fin 4 → Nat
  | ⟨0, _⟩ => w0
  | ⟨1, _⟩ => w1
  | ⟨2, _⟩ => w2
  | ⟨3, _⟩ => w3

def mkRow5 (r0 r1 r2 r3 r4 : Nat) : Fin 5 → Nat
  | ⟨0, _⟩ => r0
  | ⟨1, _⟩ => r1
  | ⟨2, _⟩ => r2
  | ⟨3, _⟩ => r3
  | ⟨4, _⟩ => r4

def negRow5 (q : Nat) (r : Fin 5 → Nat) : Fin 5 → Nat :=
  fun i => (q - r i % q) % q

def expandPM (q : Nat) (rs : List (Fin 5 → Nat)) : List (Fin 5 → Nat) :=
  rs.flatMap (fun r => [r, negRow5 q r])

def complementC (q : Nat) (used : List Nat) : List Nat :=
  (List.range q).filter (fun t => !(used.contains t))

def f1ConstRows (q c inv1 : Nat) (h4 : Fin 4 → Nat) (rs : List (Fin 5 → Nat)) : List Nat :=
  complementC q (listL1 q c inv1 [h4] (expandPM q rs) [])

theorem f1Seed_exists_ITDStar5 {q c inv1 inv2 : Nat}
    (gp : GoldenParams q c inv1 inv2)
    (h4 : Fin 4 → Nat) (rs : List (Fin 5 → Nat))
    (h1 : isBijList q (listL1 q c inv1 [h4] (expandPM q rs) (f1ConstRows q c inv1 h4 rs)) = true)
    (h2 : isBijList q (listL2 q c inv2 [h4] (expandPM q rs) (f1ConstRows q c inv1 h4 rs)) = true) :
    ExistsITDStar5 q 1 :=
  cyclicSeed_exists_ITDStar5 gp [h4] (expandPM q rs) (f1ConstRows q c inv1 h4 rs) h1 h2

/-- Build a zero-`R` hole-row list from `pairs : List (Nat × Nat)`:
each `(a, b)` yields `H = (∞, (2-c)*a mod q, 0, 0, (2-c)*b mod q)`. -/
def zeroRHoleRows (q c : Nat) (pairs : List (Nat × Nat)) : List (Fin 4 → Nat) :=
  let m := (q + 2 - c) % q
  pairs.map (fun ab => mkHole4 ((m * ab.1) % q) 0 0 ((m * ab.2) % q))

def zeroRConstRows (q : Nat) (pairs : List (Nat × Nat)) : List Nat :=
  complementC q (pairs.flatMap (fun ab => [ab.1 % q, ab.2 % q]))

theorem zeroR_pairs_exists_ITDStar5 {q c inv1 inv2 f : Nat}
    (gp : GoldenParams q c inv1 inv2)
    (pairs : List (Nat × Nat))
    (hlen : pairs.length = f)
    (h1 : isBijList q (listL1 q c inv1 (zeroRHoleRows q c pairs) [] (zeroRConstRows q pairs)) = true)
    (h2 : isBijList q (listL2 q c inv2 (zeroRHoleRows q c pairs) [] (zeroRConstRows q pairs)) = true) :
    ExistsITDStar5 q f := by
  have hlen' : (zeroRHoleRows q c pairs).length = f := by
    dsimp only [zeroRHoleRows]; rw [List.length_map, hlen]
  exact existsITDStar5_cast hlen'
    (cyclicSeed_exists_ITDStar5 gp (zeroRHoleRows q c pairs) [] (zeroRConstRows q pairs) h1 h2)

end OA35.CyclicSeed
