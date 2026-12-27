import OA35.CyclicSeed

/-!
# OA35.HalfHole — Universal Closed-Form Half-Hole Theorem for `ITD*(3, 5; q + (q-1)/2, (q-1)/2)`

Pure `Init`-only Lean 4.33.1 (zero Mathlib, fully kernel-verified).
Proves our closed-form infinite family theorem:

  For EVERY odd integer `q ≥ 5` admitting `GoldenParams q c inv1 inv2`
  (in particular, every odd prime `q ≡ ±1 (mod 5)` — e.g. `q = 11, 19, 29, 31, 41, 59, 61, 71, 79, ...`),
  there exists a genuine `ITD*(3, 5; q + (q-1)/2, (q-1)/2)` given in closed form by
  `H_k = (∞_k, (2-c)k, 0, 0, -(2-c)k)` (`1 ≤ k ≤ (q-1)/2`) and the single constant row `(0,0,0,0,0)`.

Key algebraic identity proved cleanly in `Int`:
  `c^2 + c ≡ 1 (mod q)  ⟹  c^2 - c ≡ -c^3 (mod q)`
  with explicit multiplicative inverse `-(c + 1)^3 (mod q)`, forcing `L2` to permute `Fin q \ {0}`
  bijectively with zero extra hypotheses!

Author: Anders Houlberg, Ainders Math Lab, Copenhagen (ORCID: 0009-0001-5943-3957)
-/

namespace OA35.HalfHole

open OA35.CyclicSeed

/-! ### Pure-`Init` Pigeonhole: Length `q` + Surjectivity onto `Fin q` ⟹ `isBijList q l = true` -/

private theorem sum_count_le_length (l : List Nat) :
    ∀ (xs : List Nat), xs.Nodup →
      (xs.map (fun v => l.count v)).sum ≤ l.length := by
  intro xs hnd
  induction l with
  | nil =>
    have hz : ∀ ys : List Nat, (ys.map (fun _ => 0)).sum = 0 := by
      intro ys; induction ys with
      | nil => rfl
      | cons _ t ih => simp [ih]
    simp [hz]
  | cons a tl ih =>
    have hstep : ∀ (ys : List Nat), ys.Nodup →
        (ys.map (fun v => (a :: tl).count v)).sum ≤
        (ys.map (fun v => tl.count v)).sum + 1 := by
      intro ys hys
      induction ys with
      | nil => simp
      | cons y yt iht =>
        have hnd_cons : y ∉ yt ∧ yt.Nodup := List.nodup_cons.mp hys
        have hrec := iht hnd_cons.2
        by_cases hay : a = y
        · subst hay
          have hnotmem : ∀ z ∈ yt, (a :: tl).count z = tl.count z := by
            intro z hz
            have hne : a ≠ z := fun h => hnd_cons.1 (h ▸ hz)
            simp [List.count_cons, beq_false_of_ne hne]
          have heq_map : yt.map (fun v => (a :: tl).count v) = yt.map (fun v => tl.count v) :=
            List.map_congr_left hnotmem
          simp only [List.map_cons, List.sum_cons, List.count_cons_self, heq_map]
          omega
        · have hne : (a == y) = false := beq_false_of_ne hay
          rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.count_cons, hne]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          omega
    have h1 := hstep xs hnd
    have h2 := ih
    simp only [List.length_cons]
    omega

private theorem all_eq_one_of_ge_one_sum_le :
    ∀ (l : List Nat), (∀ x ∈ l, x ≥ 1) → l.sum ≤ l.length → ∀ x ∈ l, x = 1
  | [], _, _, _, hx => by cases hx
  | a :: t, hge, hsum, x, hx => by
    have ha : a ≥ 1 := hge a (List.mem_cons_self ..)
    have ht_ge : ∀ y ∈ t, y ≥ 1 := fun y hy => hge y (List.mem_cons_of_mem a hy)
    have ht_sum_ge : t.sum ≥ t.length := by
      clear hsum ha hge hx a
      induction t with
      | nil => simp
      | cons b bs ih =>
        have hb := ht_ge b (List.mem_cons_self ..)
        have hbs := ih (fun y hy => ht_ge y (List.mem_cons_of_mem b hy))
        simp only [List.sum_cons, List.length_cons]
        omega
    simp only [List.sum_cons, List.length_cons] at hsum
    have ha1 : a = 1 := by omega
    have ht_sum_le : t.sum ≤ t.length := by omega
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact ha1
    · exact all_eq_one_of_ge_one_sum_le t ht_ge ht_sum_le x hxt

/-- Pigeonhole criterion: if `l.length = q` and every `v < q` appears in `l`, then `isBijList q l = true`. -/
theorem isBijList_of_surj {q : Nat} {l : List Nat}
    (hlen : l.length = q)
    (hsurj : ∀ v : Nat, v < q → v ∈ l) :
    isBijList q l = true := by
  dsimp only [isBijList]
  have h1 : (l.length == q) = true := beq_iff_eq.mpr hlen
  rw [h1, Bool.true_and]
  apply List.all_eq_true.mpr
  intro v hv_mem
  have hv : v < q := List.mem_range.mp hv_mem
  let counts := (List.range q).map (fun x => l.count x)
  have hge1 : ∀ c ∈ counts, c ≥ 1 := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨x, hx_rng, rfl⟩
    have hx : x < q := List.mem_range.mp hx_rng
    exact List.count_pos_iff.mpr (hsurj x hx)
  have hsum_le : counts.sum ≤ counts.length := by
    have hcl : counts.length = q := by dsimp only [counts]; simp
    rw [hcl, ← hlen]
    exact sum_count_le_length l (List.range q) List.nodup_range
  have hv_in_counts : l.count v ∈ counts := List.mem_map.mpr ⟨v, hv_mem, rfl⟩
  have hcnt1 : l.count v = 1 := all_eq_one_of_ge_one_sum_le counts hge1 hsum_le _ hv_in_counts
  exact beq_iff_eq.mpr hcnt1

/-! ### Closed-Form Half-Hole Construction -/

/-- Closed-form half-hole pairs `[(1, q-1), (2, q-2), ..., (f, q-f)]` where `f = (q-1)/2`. -/
def halfHolePairs (q : Nat) : List (Nat × Nat) :=
  (List.range ((q - 1) / 2)).map (fun i => (i + 1, q - (i + 1)))

private theorem emod_congr_eq' {q : Nat} {x y : Int} (h : (x - y) % (q : Int) = 0) :
    x % (q : Int) = y % (q : Int) := by
  have h1 : x = (x - y) + y := by omega
  conv => lhs; rw [h1]
  rw [Int.add_emod, h, Int.zero_add, Int.emod_emod]

private theorem emod_sub_zero' {q : Nat} {x y : Int} (h : x % (q : Int) = y % (q : Int)) :
    (x - y) % (q : Int) = 0 := by
  rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod]

private theorem gold_int' {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2) :
    ((c : Int) * (c : Int) + (c : Int) - 1) % (q : Int) = 0 := by
  have h1 : (((c * c + c) % q : Nat) : Int) = 1 := by rw [gp.hgold]; rfl
  have h2 : (((c * c + c : Nat) : Int)) % (q : Int) = 1 := by rw [← Int.natCast_emod]; exact h1
  apply emod_sub_zero'
  have hq1 : (1 : Int) % (q : Int) = 1 := Int.emod_eq_of_lt (by omega) (by have := gp.hq; omega)
  rw [hq1]
  have hcast : ((c * c + c : Nat) : Int) = (c : Int) * (c : Int) + (c : Int) := by
    simp [Int.natCast_add, Int.natCast_mul]
  rw [← hcast]; exact h2

private theorem inv1_int' {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2) :
    (((2 : Int) - (c : Int)) * (inv1 : Int) - 1) % (q : Int) = 0 := by
  have h1 : (((q + 2 - c) * inv1 : Nat) : Int) % (q : Int) = 1 := by
    rw [← Int.natCast_emod, gp.hinv1]; rfl
  have hcast : (((q + 2 - c) * inv1 : Nat) : Int) =
      ((q : Int) + ((2 : Int) - (c : Int))) * (inv1 : Int) := by
    rw [Int.natCast_mul]; congr 1; have := gp.hc; omega
  rw [hcast, Int.add_mul, Int.add_emod, Int.mul_emod_right, Int.zero_add, Int.emod_emod] at h1
  apply emod_sub_zero'
  rw [h1, Int.emod_eq_of_lt (by omega) (by have := gp.hq; omega)]

private theorem inv2_int' {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2) :
    ((2 * (c : Int) + 1) * (inv2 : Int) - 1) % (q : Int) = 0 := by
  have h1 : (((2 * c + 1) * inv2 : Nat) : Int) % (q : Int) = 1 := by
    rw [← Int.natCast_emod, gp.hinv2]; rfl
  have hcast : (((2 * c + 1) * inv2 : Nat) : Int) = (2 * (c : Int) + 1) * (inv2 : Int) := by
    simp [Int.natCast_mul, Int.natCast_add]
  rw [hcast] at h1
  apply emod_sub_zero'
  rw [h1, Int.emod_eq_of_lt (by omega) (by have := gp.hq; omega)]

/-- Key identity: `(2 - c) * inv2 ≡ c (mod q)`.
Proof: `c * (2c + 1) = 2(c^2 + c) - c ≡ 2 - c (mod q)`. -/
private theorem two_sub_c_mul_inv2 {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2) :
    (((2 : Int) - (c : Int)) * (inv2 : Int) - (c : Int)) % (q : Int) = 0 := by
  have hg := gold_int' gp
  have hi2 := inv2_int' gp
  have hid : ((2 : Int) - c) * inv2 - c =
      (c : Int) * ((2 * (c : Int) + 1) * inv2 - 1) - 2 * ((c : Int) * c + c - 1) * inv2 := by
    have h1 : (c : Int) * ((2 * (c : Int) + 1) * inv2 - 1) =
        (2 * ((c : Int) * c) + c) * inv2 - c := by
      rw [Int.mul_sub, Int.mul_one, ← Int.mul_assoc]
      congr 1; congr 1
      rw [Int.mul_add, Int.mul_one, ← Int.mul_assoc, Int.mul_comm (c : Int) 2, Int.mul_assoc]
    have h2 : 2 * ((c : Int) * c + c - 1) * inv2 = (2 * ((c : Int) * c) + 2 * c - 2) * inv2 := by
      congr 1; rw [Int.mul_sub, Int.mul_add, Int.mul_one]
    have h3 : ((2 : Int) - c) * inv2 = (2 - c) * inv2 := rfl
    have h4 : (2 * ((c : Int) * c) + c) * inv2 - (2 * ((c : Int) * c) + 2 * c - 2) * inv2 =
        ((2 : Int) - c) * inv2 := by
      rw [← Int.sub_mul]; congr 1; omega
    omega
  rw [hid, Int.sub_emod, Int.mul_emod (c : Int), hi2, Int.mul_zero, Int.zero_emod,
      Int.mul_emod (2 * _), Int.mul_emod 2, hg, Int.mul_zero, Int.zero_emod,
      Int.zero_mul, Int.zero_emod, Int.sub_self, Int.zero_emod]

/-- Key identity: `c^2 - c ≡ -c^3 (mod q)` (actually `(c^2 - c) + c^3 = c*(c^2 + c - 1) ≡ 0`). -/
private theorem c2_sub_c_eq_neg_c3 {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2) :
    (((c : Int) * c - c) + (c : Int) * c * c) % (q : Int) = 0 := by
  have hg := gold_int' gp
  have hid : ((c : Int) * c - c) + (c : Int) * c * c = (c : Int) * ((c : Int) * c + c - 1) := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_one, Int.mul_assoc]; omega
  rw [hid, Int.mul_emod, hg, Int.mul_zero, Int.zero_emod]

/-- Explicit inverse of `c^3`: `(c^3) * ((c + 1)^3) ≡ 1 (mod q)`. -/
private theorem c3_inv {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2) :
    (((c : Int) * c * c) * (((c : Int) + 1) * ((c : Int) + 1) * ((c : Int) + 1)) - 1) % (q : Int) = 0 := by
  have hg := gold_int' gp
  have h1 : ((c : Int) * ((c : Int) + 1)) % (q : Int) = 1 := by
    have h1' : ((c : Int) * ((c : Int) + 1)) % (q : Int) = 1 % (q : Int) := by
      apply emod_congr_eq'
      have : (c : Int) * ((c : Int) + 1) - 1 = (c : Int) * c + c - 1 := by
        rw [Int.mul_add, Int.mul_one]
      rw [this]; exact hg
    rw [h1', Int.emod_eq_of_lt (by omega) (by have := gp.hq; omega)]
  have hprod : ((c : Int) * c * c) * (((c : Int) + 1) * ((c : Int) + 1) * ((c : Int) + 1)) =
      ((c : Int) * ((c : Int) + 1)) * ((c : Int) * ((c : Int) + 1)) * ((c : Int) * ((c : Int) + 1)) := by
    have ha : (c : Int) * ((c : Int) + 1) = ((c : Int) + 1) * (c : Int) := Int.mul_comm _ _
    calc ((c : Int) * c * c) * (((c : Int) + 1) * ((c : Int) + 1) * ((c : Int) + 1))
        = (c : Int) * ((c : Int) * ((c : Int) * (((c : Int) + 1) * (((c : Int) + 1) * ((c : Int) + 1))))) := by
            simp only [Int.mul_assoc]
      _ = (c : Int) * ((c : Int) * ((((c : Int) * ((c : Int) + 1)) * (((c : Int) + 1) * ((c : Int) + 1))))) := by
            simp only [Int.mul_assoc]
      _ = (c : Int) * (((c : Int) * ((c : Int) + 1)) * ((c : Int) * (((c : Int) + 1) * ((c : Int) + 1)))) := by
            congr 1
            rw [← Int.mul_assoc (c : Int) ((c : Int) * ((c : Int) + 1)),
                Int.mul_comm (c : Int) ((c : Int) * ((c : Int) + 1)), Int.mul_assoc]
      _ = (c : Int) * (((c : Int) * ((c : Int) + 1)) * (((c : Int) * ((c : Int) + 1)) * ((c : Int) + 1))) := by
            congr 1; congr 1; simp only [Int.mul_assoc]
      _ = ((c : Int) * ((c : Int) + 1)) * ((c : Int) * ((c : Int) + 1)) * ((c : Int) * ((c : Int) + 1)) := by
            let P := (c : Int) * ((c : Int) + 1)
            calc (c : Int) * (P * (P * ((c : Int) + 1)))
                = (c : Int) * ((P * P) * ((c : Int) + 1)) := by rw [Int.mul_assoc P P]
              _ = ((c : Int) * (P * P)) * ((c : Int) + 1) := (Int.mul_assoc _ _ _).symm
              _ = ((P * P) * (c : Int)) * ((c : Int) + 1) := by rw [Int.mul_comm (c : Int) (P * P)]
              _ = (P * P) * ((c : Int) * ((c : Int) + 1)) := Int.mul_assoc _ _ _
              _ = P * P * P := rfl
  apply emod_sub_zero'
  rw [hprod, Int.mul_emod, Int.mul_emod ((c : Int) * ((c : Int) + 1)), h1]
  simp only [Int.mul_one, Int.emod_emod]

/-- Helper: `L1` evaluation of `(m * k mod q, 0, 0)` equals `k` for `k < q`. -/
private theorem L1_half_pos {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2)
    (k : Nat) (hk : k < q) :
    L1 q c inv1 (((q + 2 - c) % q * k) % q) 0 0 = k := by
  have hq1 : q ≥ 1 := by have := gp.hq; omega
  have hi1 := inv1_int' gp
  dsimp only [L1]
  have hcast_k : (((q + 2 - c) % q * k) % q : Nat) = ((q + 2 - c) * k) % q := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [hcast_k]
  have hsub : ((((q + 2 - c) * k % q : Nat) : Int) - (c : Int) * (0 : Nat) + (0 : Nat)) =
      (((q + 2 - c) * k : Nat) : Int) % (q : Int) := by
    rw [← Int.natCast_emod]; simp
  rw [hsub]
  have hqpos : (0 : Int) < (q : Int) := by omega
  have hmod : ((((q + 2 - c) * k : Nat) : Int) % (q : Int) * (inv1 : Int)) % (q : Int) = (k : Int) % (q : Int) := by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have hmc : (((q + 2 - c) * k : Nat) : Int) = ((q : Int) + ((2 : Int) - c)) * (k : Int) := by
      rw [Int.natCast_mul]; congr 1; have := gp.hc; omega
    rw [hmc]
    apply emod_congr_eq'
    have hid : ((q : Int) + ((2 : Int) - c)) * (k : Int) * (inv1 : Int) - (k : Int) =
        (q : Int) * ((k : Int) * (inv1 : Int)) + (k : Int) * (((2 : Int) - c) * (inv1 : Int) - 1) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_one]
      have ha : (q : Int) * (k : Int) * (inv1 : Int) = (q : Int) * ((k : Int) * (inv1 : Int)) := Int.mul_assoc _ _ _
      have hb : ((2 : Int) - c) * (k : Int) * (inv1 : Int) = (k : Int) * (((2 : Int) - c) * (inv1 : Int)) := by
        rw [Int.mul_comm ((2 : Int) - c) (k : Int), Int.mul_assoc]
      omega
    rw [hid, Int.add_emod, Int.mul_emod_right, Int.zero_add, Int.emod_emod,
        Int.mul_emod (k : Int), hi1, Int.mul_zero, Int.zero_emod]
  have hfin : ((((q + 2 - c) * k : Nat) : Int) % (q : Int) * (inv1 : Int)) % (q : Int) = (k : Int) := by
    rw [hmod, Int.emod_eq_of_lt (by omega) (by omega)]
  dsimp only [modQ]
  rw [hfin]
  omega

/-- Helper: `L1` evaluation of `(0, 0, m * k mod q)` equals `k` for `k < q`. -/
private theorem L1_half_neg {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2)
    (k : Nat) (hk : k < q) :
    L1 q c inv1 0 0 (((q + 2 - c) % q * k) % q) = k := by
  have h1 := L1_half_pos gp k hk
  dsimp only [L1] at h1 ⊢
  have heq : ((0 : Nat) : Int) - (c : Int) * (0 : Nat) + ((((q + 2 - c) % q * k) % q : Nat) : Int) =
      ((((q + 2 - c) % q * k) % q : Nat) : Int) - (c : Int) * (0 : Nat) + (0 : Nat) := by simp
  rw [heq]; exact h1

/-- Helper: `L2` on `s = 2` (`(0, m*(q-k), m*k)`) equals `(c^3 * k) mod q`. -/
private theorem L2_half_s2 {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2)
    (k : Nat) (_hk0 : 1 ≤ k) (hk : k < q) :
    L2 q c inv2 0 (((q + 2 - c) % q * (q - k)) % q) (((q + 2 - c) % q * k) % q) =
    ((((c : Int) * c * c * (k : Int)) % (q : Int)).toNat) := by
  have hq1 : q ≥ 1 := by have := gp.hq; omega
  have h2c := two_sub_c_mul_inv2 gp
  have hc3 := c2_sub_c_eq_neg_c3 gp
  dsimp only [L2, modQ]
  congr 1
  -- Both sides are `... % (q : Int)`
  have hmod1 : ((((q + 2 - c) % q * (q - k)) % q : Nat) : Int) % (q : Int) =
      (((2 : Int) - c) * (-(k : Int))) % (q : Int) := by
    rw [← Int.natCast_emod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Int.natCast_emod]
    have hc : (((q + 2 - c) * (q - k) : Nat) : Int) = ((q : Int) + ((2 : Int) - c)) * ((q : Int) - (k : Int)) := by
      rw [Int.natCast_mul]; congr 1 <;> (have := gp.hc; omega)
    rw [hc]
    apply emod_congr_eq'
    have hid : ((q : Int) + ((2 : Int) - c)) * ((q : Int) - (k : Int)) - ((2 : Int) - c) * (-(k : Int)) =
        (q : Int) * ((q : Int) - (k : Int) + ((2 : Int) - c)) := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_neg, Int.mul_add, Int.mul_sub]
      have := Int.mul_comm ((2 : Int) - c) (q : Int)
      omega
    rw [hid, Int.mul_emod_right]
  have hmod2 : ((((q + 2 - c) % q * k) % q : Nat) : Int) % (q : Int) =
      (((2 : Int) - c) * (k : Int)) % (q : Int) := by
    rw [← Int.natCast_emod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Int.natCast_emod]
    have hc : (((q + 2 - c) * k : Nat) : Int) = ((q : Int) + ((2 : Int) - c)) * (k : Int) := by
      rw [Int.natCast_mul]; congr 1; have := gp.hc; omega
    rw [hc]
    apply emod_congr_eq'
    have hid : ((q : Int) + ((2 : Int) - c)) * (k : Int) - ((2 : Int) - c) * (k : Int) = (q : Int) * (k : Int) := by
      rw [Int.add_mul]; omega
    rw [hid, Int.mul_emod_right]
  have hinner : ((c : Int) * (0 : Nat) + (c : Int) * ((((q + 2 - c) % q * (q - k)) % q : Nat) : Int) +
      ((((q + 2 - c) % q * k) % q : Nat) : Int)) % (q : Int) =
      (((2 : Int) - c) * (1 - (c : Int)) * (k : Int)) % (q : Int) := by
    have h0 : (c : Int) * (0 : Nat) = 0 := by simp
    rw [h0, Int.zero_add, Int.add_emod, Int.mul_emod (c : Int), hmod1, ← Int.mul_emod,
        hmod2, ← Int.add_emod]
    congr 1
    have hL : (c : Int) * (((2 : Int) - c) * (-(k : Int))) = -((2 : Int) - c) * (c : Int) * (k : Int) := by
      rw [Int.mul_neg, Int.mul_neg, ← Int.mul_assoc, Int.mul_comm (c : Int) ((2 : Int) - c), Int.neg_mul, Int.neg_mul]
    have hR : ((2 : Int) - c) * (1 - (c : Int)) * (k : Int) =
        ((2 : Int) - c) * (k : Int) - ((2 : Int) - c) * (c : Int) * (k : Int) := by
      rw [Int.mul_sub, Int.mul_one, Int.sub_mul]
    have hneg : -((2 : Int) - c) * (c : Int) * (k : Int) = -(((2 : Int) - c) * (c : Int) * (k : Int)) := by
      rw [Int.neg_mul, Int.neg_mul]
    omega
  rw [Int.mul_emod, hinner, ← Int.mul_emod]
  -- Now `((2 - c) * (1 - c) * k * inv2) % q = (c^3 * k) % q`
  have hprod : ((2 : Int) - c) * (1 - (c : Int)) * (k : Int) * (inv2 : Int) =
      (((2 : Int) - c) * (inv2 : Int)) * ((1 - (c : Int)) * (k : Int)) := by
    have h1 : ((2 : Int) - c) * (1 - (c : Int)) * (k : Int) * (inv2 : Int) =
        ((2 : Int) - c) * (((1 - (c : Int)) * (k : Int)) * (inv2 : Int)) := by
      simp only [Int.mul_assoc]
    rw [h1, Int.mul_comm ((1 - (c : Int)) * (k : Int)) (inv2 : Int), ← Int.mul_assoc]
  rw [hprod]
  have h2c_eq : (((2 : Int) - c) * (inv2 : Int)) % (q : Int) = (c : Int) % (q : Int) :=
    emod_congr_eq' h2c
  rw [Int.mul_emod, h2c_eq, ← Int.mul_emod]
  apply emod_congr_eq'
  have hid : (c : Int) * ((1 - (c : Int)) * (k : Int)) - (c : Int) * c * c * (k : Int) =
      -(((c : Int) * c - c + (c : Int) * c * c) * (k : Int)) := by
    rw [← Int.mul_assoc, Int.mul_sub, Int.mul_one, Int.sub_mul, Int.add_mul, Int.sub_mul]
    omega
  rw [hid]
  have hz : (((c : Int) * c - c + (c : Int) * c * c) * (k : Int)) % (q : Int) = 0 := by
    rw [Int.mul_emod, hc3, Int.zero_mul, Int.zero_emod]
  have hneg : ∀ x : Int, x % (q : Int) = 0 → (-x) % (q : Int) = 0 := by
    intro x hx; have : -x = 0 - x := by omega
    rw [this, Int.sub_emod, Int.zero_emod, hx, Int.sub_self, Int.zero_emod]
  exact hneg _ hz

/-- Helper: `L2` on `s = 4` (`(m*k, 0, m*(q-k))`) equals `(-c^3 * k) mod q`. -/
private theorem L2_half_s4 {q c inv1 inv2 : Nat} (gp : GoldenParams q c inv1 inv2)
    (k : Nat) (_hk0 : 1 ≤ k) (hk : k < q) :
    L2 q c inv2 (((q + 2 - c) % q * k) % q) 0 (((q + 2 - c) % q * (q - k)) % q) =
    (((-((c : Int) * c * c * (k : Int))) % (q : Int)).toNat) := by
  have hq1 : q ≥ 1 := by have := gp.hq; omega
  have h2c := two_sub_c_mul_inv2 gp
  have hc3 := c2_sub_c_eq_neg_c3 gp
  dsimp only [L2, modQ]
  congr 1
  have hmod1 : ((((q + 2 - c) % q * (q - k)) % q : Nat) : Int) % (q : Int) =
      (((2 : Int) - c) * (-(k : Int))) % (q : Int) := by
    rw [← Int.natCast_emod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Int.natCast_emod]
    have hc : (((q + 2 - c) * (q - k) : Nat) : Int) = ((q : Int) + ((2 : Int) - c)) * ((q : Int) - (k : Int)) := by
      rw [Int.natCast_mul]; congr 1 <;> (have := gp.hc; omega)
    rw [hc]
    apply emod_congr_eq'
    have hid : ((q : Int) + ((2 : Int) - c)) * ((q : Int) - (k : Int)) - ((2 : Int) - c) * (-(k : Int)) =
        (q : Int) * ((q : Int) - (k : Int) + ((2 : Int) - c)) := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_neg, Int.mul_add, Int.mul_sub]
      have := Int.mul_comm ((2 : Int) - c) (q : Int)
      omega
    rw [hid, Int.mul_emod_right]
  have hmod2 : ((((q + 2 - c) % q * k) % q : Nat) : Int) % (q : Int) =
      (((2 : Int) - c) * (k : Int)) % (q : Int) := by
    rw [← Int.natCast_emod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Int.natCast_emod]
    have hc : (((q + 2 - c) * k : Nat) : Int) = ((q : Int) + ((2 : Int) - c)) * (k : Int) := by
      rw [Int.natCast_mul]; congr 1; have := gp.hc; omega
    rw [hc]
    apply emod_congr_eq'
    have hid : ((q : Int) + ((2 : Int) - c)) * (k : Int) - ((2 : Int) - c) * (k : Int) = (q : Int) * (k : Int) := by
      rw [Int.add_mul]; omega
    rw [hid, Int.mul_emod_right]
  have hinner : ((c : Int) * ((((q + 2 - c) % q * k) % q : Nat) : Int) + (c : Int) * (0 : Nat) +
      ((((q + 2 - c) % q * (q - k)) % q : Nat) : Int)) % (q : Int) =
      (((2 : Int) - c) * ((c : Int) - 1) * (k : Int)) % (q : Int) := by
    have h0 : (c : Int) * (0 : Nat) = 0 := by simp
    rw [h0, Int.add_zero, Int.add_emod, Int.mul_emod (c : Int), hmod2, ← Int.mul_emod,
        hmod1, ← Int.add_emod]
    congr 1
    have hL1 : (c : Int) * (((2 : Int) - c) * (k : Int)) = ((2 : Int) - c) * (c : Int) * (k : Int) := by
      rw [← Int.mul_assoc, Int.mul_comm (c : Int) ((2 : Int) - c)]
    have hL2 : ((2 : Int) - c) * (-(k : Int)) = -(((2 : Int) - c) * (k : Int)) := Int.mul_neg _ _
    have hR : ((2 : Int) - c) * ((c : Int) - 1) * (k : Int) =
        ((2 : Int) - c) * (c : Int) * (k : Int) - ((2 : Int) - c) * (k : Int) := by
      rw [Int.mul_sub, Int.mul_one, Int.sub_mul]
    omega
  rw [Int.mul_emod, hinner, ← Int.mul_emod]
  have hprod : ((2 : Int) - c) * ((c : Int) - 1) * (k : Int) * (inv2 : Int) =
      (((2 : Int) - c) * (inv2 : Int)) * (((c : Int) - 1) * (k : Int)) := by
    have h1 : ((2 : Int) - c) * ((c : Int) - 1) * (k : Int) * (inv2 : Int) =
        ((2 : Int) - c) * ((((c : Int) - 1) * (k : Int)) * (inv2 : Int)) := by
      simp only [Int.mul_assoc]
    rw [h1, Int.mul_comm (((c : Int) - 1) * (k : Int)) (inv2 : Int), ← Int.mul_assoc]
  rw [hprod]
  have h2c_eq : (((2 : Int) - c) * (inv2 : Int)) % (q : Int) = (c : Int) % (q : Int) :=
    emod_congr_eq' h2c
  rw [Int.mul_emod, h2c_eq, ← Int.mul_emod]
  apply emod_congr_eq'
  have hid : (c : Int) * (((c : Int) - 1) * (k : Int)) - -((c : Int) * c * c * (k : Int)) =
      ((c : Int) * c - c + (c : Int) * c * c) * (k : Int) := by
    rw [← Int.mul_assoc, Int.mul_sub, Int.mul_one, Int.add_mul, Int.sub_mul]
    omega
  rw [hid, Int.mul_emod, hc3, Int.zero_mul, Int.zero_emod]

/--
**UNIVERSAL CYCLIC-GOLDEN HALF-HOLE THEOREM (`cyclic_halfHole_exists_ITDStar5`).**
For EVERY odd `q ≥ 5` with `GoldenParams q c inv1 inv2`, there exists a genuine
`ITD*(3, 5; q + (q - 1) / 2, (q - 1) / 2)`!
-/
theorem cyclic_halfHole_exists_ITDStar5 {q c inv1 inv2 : Nat}
    (gp : GoldenParams q c inv1 inv2) (hq_odd : q % 2 = 1) :
    ExistsITDStar5 q ((q - 1) / 2) := by
  have hq5 : q ≥ 5 := gp.hq
  have hq1 : q ≥ 1 := by omega
  let f := (q - 1) / 2
  have h2f : 2 * f + 1 = q := by dsimp only [f]; omega
  let hs := zeroRHoleRows q c (halfHolePairs q)
  have hhs_len : hs.length = f := by
    dsimp only [hs, zeroRHoleRows, halfHolePairs, f]; simp
  have hL1_bij : isBijList q (listL1 q c inv1 hs [] [0]) = true := by
    apply isBijList_of_surj
    · dsimp only [listL1]; simp [hhs_len]; omega
    · intro v hv
      dsimp only [listL1]
      simp only [List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map]
      by_cases hv0 : v = 0
      · subst hv0
        right
        refine ⟨0, List.mem_cons_self .., ?_⟩
        dsimp only [L1, modQ]
        have : ((0 % q : Nat) : Int) - (c : Int) * (0 % q : Nat) + (0 % q : Nat) = 0 := by simp
        rw [this, Int.zero_mul, Int.zero_emod]; rfl
      · by_cases hvf : v ≤ f
        · left; right
          let w := mkHole4 (((q + 2 - c) % q * v) % q) 0 0 (((q + 2 - c) % q * (q - v)) % q)
          have hw_mem : w ∈ hs := by
            dsimp only [hs, zeroRHoleRows, halfHolePairs]
            apply List.mem_map.mpr
            refine ⟨(v, q - v), ?_, rfl⟩
            apply List.mem_map.mpr
            refine ⟨v - 1, List.mem_range.mpr (by omega), ?_⟩
            have : v - 1 + 1 = v := by omega
            rw [this]
          refine ⟨w, hw_mem, ?_⟩
          dsimp only [w, mkHole4]
          have h0q : 0 % q = 0 := Nat.zero_mod q
          rw [Nat.mod_mod, h0q]
          exact L1_half_pos gp v hv
        · left; left
          let k := q - v
          have hk_le : 1 ≤ k ∧ k ≤ f := by omega
          let w := mkHole4 (((q + 2 - c) % q * k) % q) 0 0 (((q + 2 - c) % q * (q - k)) % q)
          have hw_mem : w ∈ hs := by
            dsimp only [hs, zeroRHoleRows, halfHolePairs]
            apply List.mem_map.mpr
            refine ⟨(k, q - k), ?_, rfl⟩
            apply List.mem_map.mpr
            refine ⟨k - 1, List.mem_range.mpr (by omega), ?_⟩
            have : k - 1 + 1 = k := by omega
            rw [this]
          refine ⟨w, hw_mem, ?_⟩
          dsimp only [w, mkHole4]
          have h0q : 0 % q = 0 := Nat.zero_mod q
          have hqk : q - k = v := by omega
          rw [Nat.mod_mod, h0q, hqk]
          exact L1_half_neg gp v hv
  have hL2_bij : isBijList q (listL2 q c inv2 hs [] [0]) = true := by
    apply isBijList_of_surj
    · dsimp only [listL2]; simp [hhs_len]; omega
    · intro v hv
      dsimp only [listL2]
      simp only [List.flatMap_nil, List.append_nil, List.mem_append, List.mem_map]
      by_cases hv0 : v = 0
      · subst hv0
        right
        refine ⟨0, List.mem_cons_self .., ?_⟩
        dsimp only [L2, modQ]
        have : (c : Int) * (0 % q : Nat) + (c : Int) * (0 % q : Nat) + (0 % q : Nat) = 0 := by simp
        rw [this, Int.zero_mul, Int.zero_emod]; rfl
      · -- Invert `c^3`: let `w = ((c + 1)^3 * v) mod q`
        let invC3 : Int := ((c : Int) + 1) * ((c : Int) + 1) * ((c : Int) + 1)
        let wInt : Int := (invC3 * (v : Int)) % (q : Int)
        let wNat : Nat := wInt.toNat
        have hw_nonneg : 0 ≤ wInt := Int.emod_nonneg _ (by omega)
        have hw_lt : wNat < q := by
          have : wInt < (q : Int) := Int.emod_lt_of_pos _ (by omega)
          dsimp only [wNat]; omega
        have hw_coe : (wNat : Int) = wInt := Int.toNat_of_nonneg hw_nonneg
        have hc3w : ((c : Int) * c * c * (wNat : Int)) % (q : Int) = (v : Int) := by
          rw [hw_coe]
          have h1 : ((c : Int) * c * c * ((invC3 * (v : Int)) % (q : Int))) % (q : Int) =
              (((c : Int) * c * c * invC3) * (v : Int)) % (q : Int) := by
            rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.mul_assoc]
          rw [h1]
          have hinv := emod_congr_eq' (c3_inv gp)
          rw [Int.mul_emod, hinv, ← Int.mul_emod, Int.one_mul, Int.emod_eq_of_lt (by omega) (by omega)]
        have hw_pos : 1 ≤ wNat := by
          by_cases hwz : wNat = 0
          · rw [hwz] at hc3w; simp at hc3w; omega
          · omega
        by_cases hwf : wNat ≤ f
        · left; left
          let r := mkHole4 (((q + 2 - c) % q * wNat) % q) 0 0 (((q + 2 - c) % q * (q - wNat)) % q)
          have hr_mem : r ∈ hs := by
            dsimp only [hs, zeroRHoleRows, halfHolePairs]
            apply List.mem_map.mpr
            refine ⟨(wNat, q - wNat), ?_, rfl⟩
            apply List.mem_map.mpr
            refine ⟨wNat - 1, List.mem_range.mpr (by omega), ?_⟩
            have : wNat - 1 + 1 = wNat := by omega
            rw [this]
          refine ⟨r, hr_mem, ?_⟩
          dsimp only [r, mkHole4]
          have h0q : 0 % q = 0 := Nat.zero_mod q
          rw [Nat.mod_mod, Nat.mod_mod, h0q, L2_half_s2 gp wNat hw_pos hw_lt, hc3w]
          omega
        · left; right
          let k := q - wNat
          have hk_pos : 1 ≤ k := by omega
          have hk_le : k ≤ f := by omega
          have hk_lt : k < q := by omega
          let r := mkHole4 (((q + 2 - c) % q * k) % q) 0 0 (((q + 2 - c) % q * (q - k)) % q)
          have hr_mem : r ∈ hs := by
            dsimp only [hs, zeroRHoleRows, halfHolePairs]
            apply List.mem_map.mpr
            refine ⟨(k, q - k), ?_, rfl⟩
            apply List.mem_map.mpr
            refine ⟨k - 1, List.mem_range.mpr (by omega), ?_⟩
            have : k - 1 + 1 = k := by omega
            rw [this]
          refine ⟨r, hr_mem, ?_⟩
          dsimp only [r, mkHole4]
          have h0q : 0 % q = 0 := Nat.zero_mod q
          rw [Nat.mod_mod, Nat.mod_mod, h0q, L2_half_s4 gp k hk_pos hk_lt]
          have hneg_k : (-((c : Int) * c * c * (k : Int))) % (q : Int) =
              ((c : Int) * c * c * (wNat : Int)) % (q : Int) := by
            apply emod_congr_eq'
            have hkc : (k : Int) = (q : Int) - (wNat : Int) := by dsimp only [k]; omega
            rw [hkc]
            have hid : -((c : Int) * c * c * ((q : Int) - (wNat : Int))) - (c : Int) * c * c * (wNat : Int) =
                -((c : Int) * c * c) * (q : Int) := by
              rw [Int.mul_sub, Int.neg_mul]; omega
            rw [hid, Int.mul_emod_left]
          rw [hneg_k, hc3w]
          omega
  exact existsITDStar5_cast hhs_len (cyclicSeed_exists_ITDStar5 gp hs [] [0] hL1_bij hL2_bij)

end OA35.HalfHole
