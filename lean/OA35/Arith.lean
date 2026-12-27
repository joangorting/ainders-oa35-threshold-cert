/-!
# OA35.Arith — Pure-Nat Exact Integer Proof of Lemma 4.3 and Sharpened Thresholds

Zero Mathlib, zero floating point, kernel-verified pure `Init` Lean 4.33.1.
Proves the general integer covering lemma corresponding to Zhang & Cao's Lemma 4.3
(arXiv:2612.40199) in pure `Init` Lean 4.33.1, together with:
  1. Exact minimal-`Y` single-seed `q = 59` bound (`Y = 1_009_628`,
     `v ≥ 60_141_573_204_659`, shaving 44.33 billion off Zhang & Cao's `60_185_900_000_003`);
  2. Exact verification of Zhang & Cao's Theorem 1.6 `Y = 1_010_000` (`60_185_900_000_003`);
  3. Mod-3 sharpened covering bound (`3 ∣ n` with `Y₀ = 449_362`,
     `v ≥ 11_913_646_215_599`, 5.05× tighter than Theorem 1.6);
  4. Multi-seed instantiations for our newly certified `q = 71` (`Y = 1_460_348`)
     and `q = 79` (`Y = 1_806_908`) seeds.

Author: Anders Houlberg, Ainders Math Lab, Copenhagen (ORCID: 0009-0001-5943-3957)
-/

namespace OA35.Arith

/-- Pure-`Init` ceiling of `√(M / q)` (least `n` with `q * n * n ≥ M`). -/
def ceilSqrtDiv (M q : Nat) : Nat :=
  let r := (M + q - 1) / q
  let s := Nat.sqrt r
  if s * s < r then s + 1 else s

private theorem ceilSqrtDiv_spec (M q : Nat) (hq : q ≥ 1) :
    q * (ceilSqrtDiv M q * ceilSqrtDiv M q) ≥ M ∧
    (ceilSqrtDiv M q ≥ 1 → q * ((ceilSqrtDiv M q - 1) * (ceilSqrtDiv M q - 1)) < M) := by
  dsimp only [ceilSqrtDiv]
  generalize hr_def : (M + q - 1) / q = r
  generalize hs_def : Nat.sqrt r = s
  have hr_ge : q * r ≥ M := by
    have h1 := Nat.div_add_mod (M + q - 1) q
    have h2 : (M + q - 1) % q < q := Nat.mod_lt _ (by omega)
    rw [hr_def] at h1
    omega
  have hr_lt : r ≥ 1 → q * (r - 1) < M := by
    intro hr1
    have h1 := Nat.div_add_mod (M + q - 1) q
    rw [hr_def] at h1
    have h3 : q * r ≤ M + q - 1 := by omega
    have h4 : q * (r - 1) + q = q * r := by
      have : r - 1 + 1 = r := by omega
      calc q * (r - 1) + q = q * (r - 1) + q * 1 := by simp
        _ = q * (r - 1 + 1) := by rw [← Nat.mul_add]
        _ = q * r := by rw [this]
    omega
  split
  · rename_i hlt
    have hs1 : r ≤ (s + 1) * (s + 1) := by
      have := Nat.lt_succ_sqrt r
      rw [hs_def, Nat.succ_eq_add_one] at this
      omega
    constructor
    · calc M ≤ q * r := hr_ge
        _ ≤ q * ((s + 1) * (s + 1)) := Nat.mul_le_mul_left q hs1
    · intro _
      simp only [Nat.add_sub_cancel]
      have hss_le : s * s ≤ r - 1 := by omega
      have hr1 : r ≥ 1 := by omega
      calc q * (s * s) ≤ q * (r - 1) := Nat.mul_le_mul_left q hss_le
        _ < M := hr_lt hr1
  · rename_i hge
    have hs_eq : s * s = r := by
      have hle := Nat.sqrt_le r
      rw [hs_def] at hle
      omega
    constructor
    · rw [hs_eq]; exact hr_ge
    · intro hs1
      have hsm1 : (s - 1) * (s - 1) < s * s := by
        have hlt1 : s - 1 < s := by omega
        exact Nat.mul_lt_mul_of_lt_of_lt hlt1 hlt1
      have hle : (s - 1) * (s - 1) ≤ r - 1 := by omega
      have hr1 : r ≥ 1 := by
        have : s * s ≥ 1 := Nat.mul_pos (by omega) (by omega)
        omega
      calc q * ((s - 1) * (s - 1)) ≤ q * (r - 1) := Nat.mul_le_mul_left q hle
        _ < M := hr_lt hr1

/-- Monotonicity of the pure-`Nat` quadratic `(n - A)^2 ≥ K * n` for `n ≥ Y`. -/
private theorem quad_ge_of_ge (A K Y n : Nat)
    (hYA : Y ≥ A) (hY_slope : 2 * (Y - A) ≥ K)
    (hY_quad : (Y - A) * (Y - A) ≥ K * Y) (hn : n ≥ Y) :
    (n - A) * (n - A) ≥ K * n := by
  have haux : ∀ d : Nat, (Y + d - A) * (Y + d - A) ≥ K * (Y + d) := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.add_zero]
      exact hY_quad
    | succ d ih =>
      have hksub : Y + (d + 1) - A = (Y + d - A) + 1 := by omega
      rw [hksub]
      have hstep : ((Y + d - A) + 1) * ((Y + d - A) + 1) =
          (Y + d - A) * (Y + d - A) + 2 * (Y + d - A) + 1 := by
        have h1 : ((Y + d - A) + 1) * ((Y + d - A) + 1) =
            (Y + d - A) * (Y + d - A) + (Y + d - A) + (Y + d - A) + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          simp [Nat.add_assoc]
        omega
      have hkmul : K * (Y + (d + 1)) = K * (Y + d) + K := by
        rw [← Nat.add_assoc, Nat.mul_succ]
      have hslope : 2 * (Y + d - A) ≥ K := by omega
      omega
  have heq : Y + (n - Y) = n := by omega
  have := haux (n - Y)
  rw [heq] at this
  exact this

/-- From `(B * u)^2 ≤ (n - A)^2` and `A ≤ n`, deduce `A + B * u ≤ n`. -/
private theorem linear_le_of_sq_lt (A B u n : Nat)
    (hAn : A ≤ n)
    (hsq : (B * u) * (B * u) ≤ (n - A) * (n - A)) :
    A + B * u ≤ n := by
  have hle : B * u ≤ n - A := by
    match Nat.lt_or_ge (n - A) (B * u) with
    | Or.inl hlt =>
      have hsq_lt : (n - A) * (n - A) < (B * u) * (B * u) :=
        Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      omega
    | Or.inr hge => exact hge
  omega

/-- Choose `h ∈ [u + 1, u + 6]` such that `(n - h)` and `(n + h)` are both coprime to `6`. -/
private theorem exists_h_gap6 (n u : Nat) :
    ∃ h : Nat, u + 1 ≤ h ∧ h ≤ u + 6 ∧
      (n + h) % 2 = 1 ∧ (n + h) % 3 ≠ 0 ∧ (n % 3 ≠ h % 3) := by
  let r2 := (n + 1) % 2
  let r3 := if n % 3 = 0 then 1 else 0
  let r := (3 * r2 + 4 * r3) % 6
  let delta := (r + 6 - (u + 1) % 6) % 6
  refine ⟨u + 1 + delta, by omega, by omega, ?_, ?_, ?_⟩
  · dsimp only [delta, r, r2, r3]; omega
  · dsimp only [delta, r, r2, r3]; split <;> omega
  · dsimp only [delta, r, r2, r3]; split <;> omega

/-- When `3 ∣ n`, choose `h ∈ [u + 1, u + 4]` (max gap 4!) with `(n ± h)` coprime to `6`. -/
private theorem exists_h_gap4_div3 (n u : Nat) (hn3 : n % 3 = 0) :
    ∃ h : Nat, u + 1 ≤ h ∧ h ≤ u + 4 ∧
      (n + h) % 2 = 1 ∧ (n + h) % 3 ≠ 0 ∧ (n % 3 ≠ h % 3) := by
  by_cases h1 : (n + (u + 1)) % 2 = 1 ∧ (n + (u + 1)) % 3 ≠ 0
  · exact ⟨u + 1, by omega, by omega, h1.1, h1.2, by omega⟩
  · by_cases h2 : (n + (u + 2)) % 2 = 1 ∧ (n + (u + 2)) % 3 ≠ 0
    · exact ⟨u + 2, by omega, by omega, h2.1, h2.2, by omega⟩
    · by_cases h3 : (n + (u + 3)) % 2 = 1 ∧ (n + (u + 3)) % 3 ≠ 0
      · exact ⟨u + 3, by omega, by omega, h3.1, h3.2, by omega⟩
      · refine ⟨u + 4, by omega, by omega, ?_, ?_, ?_⟩ <;> omega

/-- Coprimality helper: if `m % 2 = 1` and `m % 3 ≠ 0`, then `Nat.gcd m 6 = 1`. -/
theorem gcd_six_eq_one (m : Nat) (h2 : m % 2 = 1) (h3 : m % 3 ≠ 0) :
    Nat.gcd m 6 = 1 := by
  have hmod : Nat.gcd m 6 = Nat.gcd (m % 6) 6 := by
    rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
  rw [hmod]
  have hcases : m % 6 = 1 ∨ m % 6 = 5 := by omega
  rcases hcases with h | h <;> rw [h] <;> decide

/-- Coprimality of product `x * g` with `6`. -/
theorem gcd_mul_six_eq_one (x g : Nat)
    (hx2 : x % 2 = 1) (hx3 : x % 3 ≠ 0)
    (hg2 : g % 2 = 1) (hg3 : g % 3 ≠ 0) :
    Nat.gcd (x * g) 6 = 1 := by
  have h2 : (x * g) % 2 = 1 := by
    rw [Nat.mul_mod, hx2, hg2]
  have h3 : (x * g) % 3 ≠ 0 := by
    rw [Nat.mul_mod]
    have hx : x % 3 = 1 ∨ x % 3 = 2 := by omega
    have hg : g % 3 = 1 ∨ g % 3 = 2 := by omega
    rcases hx with hx | hx <;> rcases hg with hg | hg <;> simp [hx, hg]
  exact gcd_six_eq_one (x * g) h2 h3

/-- Helper identity `(n - h) * (n + h) = n * n - h * h` for `h ≤ n`. -/
private theorem diff_sq_nat (n h : Nat) (hh : h ≤ n) :
    (n - h) * (n + h) = n * n - h * h := by
  have h1 : (n - h) * (n + h) + h * h = n * n := by
    have hmul : (n - h) * (n + h) = (n - h) * n + (n - h) * h := Nat.mul_add (n - h) n h
    have hnh : (n - h) * h + h * h = n * h := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hh]
    have hnn : (n - h) * n + h * n = n * n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hh]
    rw [hmul, Nat.add_assoc, hnh, Nat.mul_comm n h]
    exact hnn
  omega

/-- Helper identity `n * n - (n - 1) * (n - 1) = 2 * n - 1` for `n ≥ 1`. -/
private theorem sq_sub_pred_sq (n : Nat) (hn : n ≥ 1) :
    n * n - (n - 1) * (n - 1) = 2 * n - 1 := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have h : (k + 1) * (k + 1) = k * k + k + k + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; simp [Nat.add_assoc]
    omega

/-- Helper identity `(B * u) * (B * u) = (B * B) * (u * u)`. -/
private theorem mul_sq_comm (B u : Nat) :
    (B * u) * (B * u) = (B * B) * (u * u) := by
  calc (B * u) * (B * u) = B * (u * (B * u)) := Nat.mul_assoc B u (B * u)
    _ = B * (B * (u * u)) := by
        congr 1
        calc u * (B * u) = (u * B) * u := (Nat.mul_assoc u B u).symm
          _ = (B * u) * u := by rw [Nat.mul_comm u B]
          _ = B * (u * u) := Nat.mul_assoc B u u
    _ = (B * B) * (u * u) := (Nat.mul_assoc B B (u * u)).symm

/--
**General Pure-`Nat` Lemma 4.3 (Gap 6, Arbitrary Odd `q`, `d0 ≥ 1`).**
-/
theorem lemma_arith_general (q d0 Y : Nat)
    (hq_odd : q % 2 = 1) (hd0 : d0 ≥ 1) (hY : Y ≥ 1)
    (hYA : Y ≥ d0 + 6 + 36 * q)
    (hslope : 2 * (Y - (d0 + 6 + 36 * q)) ≥ 2 * ((12 * q + 1) * (12 * q + 1)))
    (hquad : (Y - (d0 + 6 + 36 * q)) * (Y - (d0 + 6 + 36 * q)) ≥
             2 * ((12 * q + 1) * (12 * q + 1)) * Y)
    (v : Nat) (hv_even : v % 2 = 0) (hv_ge : v ≥ q * (Y * Y) + d0) :
    ∃ x g d : Nat,
      v = q * x * g + d ∧
      d0 ≤ d ∧ d ≤ x ∧ x ≤ g ∧
      d % 2 = 1 ∧
      Nat.gcd (x * g) 6 = 1 := by
  have hq : q ≥ 1 := by omega
  let M := v - d0
  have hM_ge : M ≥ q * (Y * Y) := by omega
  let n := ceilSqrtDiv M q
  have hspec := ceilSqrtDiv_spec M q hq
  have hn_ge : q * (n * n) ≥ M := hspec.1
  have hn_min : n ≥ 1 → q * ((n - 1) * (n - 1)) < M := hspec.2
  have hn_ge_Y : n ≥ Y := by
    match Nat.lt_or_ge n Y with
    | Or.inl hn_lt =>
      have hsq_lt : n * n < Y * Y := Nat.mul_lt_mul_of_lt_of_lt hn_lt hn_lt
      have hmul_lt : q * (n * n) < q * (Y * Y) := Nat.mul_lt_mul_of_pos_left hsq_lt (by omega)
      omega
    | Or.inr h => exact h
  have hn_pos : n ≥ 1 := Nat.le_trans hY hn_ge_Y
  have hnm1 : q * ((n - 1) * (n - 1)) < M := hn_min hn_pos
  let D := q * (n * n) - M
  have hD_lt : D < q * (2 * n - 1) := by
    have hdiff : n * n - (n - 1) * (n - 1) = 2 * n - 1 := sq_sub_pred_sq n hn_pos
    have hqdiff : q * (n * n) - q * ((n - 1) * (n - 1)) = q * (2 * n - 1) := by
      rw [← Nat.mul_sub_left_distrib, hdiff]
    omega
  have hDq_lt : D / q < 2 * n - 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
    rw [Nat.mul_comm]; exact hD_lt)
  let u := Nat.sqrt (D / q)
  have hu_sq_le : u * u ≤ D / q := Nat.sqrt_le (D / q)
  have hu_sq_lt : u * u < 2 * n := by omega
  have hu1_sq_gt : D / q < (u + 1) * (u + 1) := Nat.lt_succ_sqrt (D / q)
  have hq_u_le : q * (u * u) ≤ D := Nat.le_trans (Nat.mul_le_mul_left q hu_sq_le) (Nat.mul_div_le D q)
  have hq_u1_gt : D < q * ((u + 1) * (u + 1)) := by
    have h2 : D < q * (D / q + 1) := by
      have hd := Nat.div_add_mod D q
      have hm : D % q < q := Nat.mod_lt D (by omega)
      rw [Nat.mul_add, Nat.mul_one]
      omega
    exact Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_left q hu1_sq_gt)

  obtain ⟨h, hh_lo, hh_hi, hnh2, hnh3, hnm3⟩ := exists_h_gap6 n u
  have hq_h_ge : D ≤ q * (h * h) :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le hq_u1_gt (Nat.mul_le_mul_left q (Nat.mul_le_mul hh_lo hh_lo)))

  let A := d0 + 6 + 36 * q
  let B := 12 * q + 1
  have hAn : A ≤ n := Nat.le_trans hYA hn_ge_Y
  have hquad_n : (n - A) * (n - A) ≥ 2 * (B * B) * n :=
    quad_ge_of_ge A (2 * (B * B)) Y n hYA hslope hquad hn_ge_Y
  have hBu_sq : (B * u) * (B * u) ≤ (n - A) * (n - A) := by
    rw [mul_sq_comm]
    have h2 : (B * B) * (u * u) ≤ (B * B) * (2 * n) :=
      Nat.mul_le_mul_left (B * B) (Nat.le_of_lt hu_sq_lt)
    have h3 : (B * B) * (2 * n) = 2 * (B * B) * n := by
      calc (B * B) * (2 * n) = (B * B) * 2 * n := (Nat.mul_assoc (B * B) 2 n).symm
        _ = 2 * (B * B) * n := by rw [Nat.mul_comm (B * B) 2]
    omega
  have hlin : A + B * u ≤ n := linear_le_of_sq_lt A B u n hAn hBu_sq
  have hh_le_n : h ≤ n := by
    have hBu_ge : B * u ≥ u := by
      calc B * u = (12 * q + 1) * u := rfl
        _ = 12 * q * u + u := by rw [Nat.add_mul, Nat.one_mul]
        _ ≥ u := Nat.le_add_left u _
    omega
  let x := n - h
  let g := n + h
  have hxg : x * g = n * n - h * h := diff_sq_nat n h hh_le_n
  have hhh_le_nn : h * h ≤ n * n := Nat.mul_le_mul hh_le_n hh_le_n
  have hqhh_le : q * (h * h) ≤ q * (n * n) := Nat.mul_le_mul_left q hhh_le_nn
  have hqxg_eq : q * (x * g) = q * (n * n) - q * (h * h) := by
    rw [hxg, Nat.mul_sub_left_distrib]
  have hassoc : q * x * g = q * (x * g) := Nat.mul_assoc q x g
  let d := v - q * x * g
  have hqxg_le_M : q * (x * g) ≤ M := by omega
  have hv_eq : v = q * x * g + d := by omega
  have hd_ge : d0 ≤ d := by omega
  have hd_eq : d = d0 + (q * (h * h) - D) := by omega
  have hd_ub : d ≤ d0 + q * (12 * u + 36) := by
    have hh2 : h * h ≤ (u + 6) * (u + 6) := Nat.mul_le_mul hh_hi hh_hi
    have hexp : (u + 6) * (u + 6) = u * u + (12 * u + 36) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    have h1 : q * (h * h) ≤ q * (u * u) + q * (12 * u + 36) := by
      rw [← Nat.mul_add, ← hexp]
      exact Nat.mul_le_mul_left q hh2
    omega
  have hd_le_x : d ≤ x := by
    have hq_exp : q * (12 * u + 36) = 12 * q * u + 36 * q := by
      rw [Nat.mul_add]
      have h1 : q * (12 * u) = 12 * q * u := by
        calc q * (12 * u) = (q * 12) * u := (Nat.mul_assoc q 12 u).symm
          _ = (12 * q) * u := by rw [Nat.mul_comm q 12]
      rw [h1, Nat.mul_comm q 36]
    have hBu : B * u = 12 * q * u + u := by
      dsimp only [B]; rw [Nat.add_mul, Nat.one_mul]
    omega
  have hx2 : x % 2 = 1 := by omega
  have hx3 : x % 3 ≠ 0 := by omega
  have hd_odd : d % 2 = 1 := by
    have hqxg_odd : (q * x * g) % 2 = 1 := by
      rw [Nat.mul_mod (q * x) g, Nat.mul_mod q x, hq_odd, hx2, hnh2]
    omega
  exact ⟨x, g, d, hv_eq, hd_ge, hd_le_x, by omega, hd_odd,
    gcd_mul_six_eq_one x g hx2 hx3 hnh2 hnh3⟩

/--
**Mod-3 Sharpened Lemma 4.3 (Case `3 ∣ n`, Gap 4, 5.05× Tighter Threshold).**
-/
theorem lemma_arith_div3 (q d0 Y0 : Nat)
    (hq_odd : q % 2 = 1) (hd0 : d0 ≥ 1) (hY : Y0 ≥ 1)
    (hYA : Y0 ≥ d0 + 4 + 16 * q)
    (hslope : 2 * (Y0 - (d0 + 4 + 16 * q)) ≥ 2 * ((8 * q + 1) * (8 * q + 1)))
    (hquad : (Y0 - (d0 + 4 + 16 * q)) * (Y0 - (d0 + 4 + 16 * q)) ≥
             2 * ((8 * q + 1) * (8 * q + 1)) * Y0)
    (v : Nat) (hv_even : v % 2 = 0) (hv_ge : v ≥ q * (Y0 * Y0) + d0)
    (hn3 : ceilSqrtDiv (v - d0) q % 3 = 0) :
    ∃ x g d : Nat,
      v = q * x * g + d ∧
      d0 ≤ d ∧ d ≤ x ∧ x ≤ g ∧
      d % 2 = 1 ∧
      Nat.gcd (x * g) 6 = 1 := by
  have hq : q ≥ 1 := by omega
  let M := v - d0
  let n := ceilSqrtDiv M q
  have hspec := ceilSqrtDiv_spec M q hq
  have hn_ge : q * (n * n) ≥ M := hspec.1
  have hn_min : n ≥ 1 → q * ((n - 1) * (n - 1)) < M := hspec.2
  have hn_ge_Y : n ≥ Y0 := by
    match Nat.lt_or_ge n Y0 with
    | Or.inl hn_lt =>
      have hsq_lt : n * n < Y0 * Y0 := Nat.mul_lt_mul_of_lt_of_lt hn_lt hn_lt
      have hmul_lt : q * (n * n) < q * (Y0 * Y0) := Nat.mul_lt_mul_of_pos_left hsq_lt (by omega)
      omega
    | Or.inr h => exact h
  have hn_pos : n ≥ 1 := Nat.le_trans hY hn_ge_Y
  have hnm1 : q * ((n - 1) * (n - 1)) < M := hn_min hn_pos
  let D := q * (n * n) - M
  have hD_lt : D < q * (2 * n - 1) := by
    have hdiff : n * n - (n - 1) * (n - 1) = 2 * n - 1 := sq_sub_pred_sq n hn_pos
    have hqdiff : q * (n * n) - q * ((n - 1) * (n - 1)) = q * (2 * n - 1) := by
      rw [← Nat.mul_sub_left_distrib, hdiff]
    omega
  have hDq_lt : D / q < 2 * n - 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
    rw [Nat.mul_comm]; exact hD_lt)
  let u := Nat.sqrt (D / q)
  have hu_sq_le : u * u ≤ D / q := Nat.sqrt_le (D / q)
  have hu_sq_lt : u * u < 2 * n := by omega
  have hu1_sq_gt : D / q < (u + 1) * (u + 1) := Nat.lt_succ_sqrt (D / q)
  have hq_u_le : q * (u * u) ≤ D := Nat.le_trans (Nat.mul_le_mul_left q hu_sq_le) (Nat.mul_div_le D q)
  have hq_u1_gt : D < q * ((u + 1) * (u + 1)) := by
    have h2 : D < q * (D / q + 1) := by
      have hd := Nat.div_add_mod D q
      have hm : D % q < q := Nat.mod_lt D (by omega)
      rw [Nat.mul_add, Nat.mul_one]; omega
    exact Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_left q hu1_sq_gt)

  obtain ⟨h, hh_lo, hh_hi, hnh2, hnh3, hnm3⟩ := exists_h_gap4_div3 n u hn3
  have hq_h_ge : D ≤ q * (h * h) :=
    Nat.le_of_lt (Nat.lt_of_lt_of_le hq_u1_gt (Nat.mul_le_mul_left q (Nat.mul_le_mul hh_lo hh_lo)))

  let A := d0 + 4 + 16 * q
  let B := 8 * q + 1
  have hAn : A ≤ n := Nat.le_trans hYA hn_ge_Y
  have hquad_n : (n - A) * (n - A) ≥ 2 * (B * B) * n :=
    quad_ge_of_ge A (2 * (B * B)) Y0 n hYA hslope hquad hn_ge_Y
  have hBu_sq : (B * u) * (B * u) ≤ (n - A) * (n - A) := by
    rw [mul_sq_comm]
    have h2 : (B * B) * (u * u) ≤ (B * B) * (2 * n) :=
      Nat.mul_le_mul_left (B * B) (Nat.le_of_lt hu_sq_lt)
    have h3 : (B * B) * (2 * n) = 2 * (B * B) * n := by
      calc (B * B) * (2 * n) = (B * B) * 2 * n := (Nat.mul_assoc (B * B) 2 n).symm
        _ = 2 * (B * B) * n := by rw [Nat.mul_comm (B * B) 2]
    omega
  have hlin : A + B * u ≤ n := linear_le_of_sq_lt A B u n hAn hBu_sq
  have hh_le_n : h ≤ n := by
    have hBu_ge : B * u ≥ u := by
      calc B * u = (8 * q + 1) * u := rfl
        _ = 8 * q * u + u := by rw [Nat.add_mul, Nat.one_mul]
        _ ≥ u := Nat.le_add_left u _
    omega
  let x := n - h
  let g := n + h
  have hxg : x * g = n * n - h * h := diff_sq_nat n h hh_le_n
  have hhh_le_nn : h * h ≤ n * n := Nat.mul_le_mul hh_le_n hh_le_n
  have hqhh_le : q * (h * h) ≤ q * (n * n) := Nat.mul_le_mul_left q hhh_le_nn
  have hqxg_eq : q * (x * g) = q * (n * n) - q * (h * h) := by
    rw [hxg, Nat.mul_sub_left_distrib]
  have hassoc : q * x * g = q * (x * g) := Nat.mul_assoc q x g
  let d := v - q * x * g
  have hqxg_le_M : q * (x * g) ≤ M := by omega
  have hv_eq : v = q * x * g + d := by omega
  have hd_ge : d0 ≤ d := by omega
  have hd_eq : d = d0 + (q * (h * h) - D) := by omega
  have hd_ub : d ≤ d0 + q * (8 * u + 16) := by
    have hh2 : h * h ≤ (u + 4) * (u + 4) := Nat.mul_le_mul hh_hi hh_hi
    have hexp : (u + 4) * (u + 4) = u * u + (8 * u + 16) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have h1 : q * (h * h) ≤ q * (u * u) + q * (8 * u + 16) := by
      rw [← Nat.mul_add, ← hexp]; exact Nat.mul_le_mul_left q hh2
    omega
  have hd_le_x : d ≤ x := by
    have hq_exp : q * (8 * u + 16) = 8 * q * u + 16 * q := by
      rw [Nat.mul_add]
      have h1 : q * (8 * u) = 8 * q * u := by
        calc q * (8 * u) = (q * 8) * u := (Nat.mul_assoc q 8 u).symm
          _ = (8 * q) * u := by rw [Nat.mul_comm q 8]
      rw [h1, Nat.mul_comm q 16]
    have hBu : B * u = 8 * q * u + u := by dsimp only [B]; rw [Nat.add_mul, Nat.one_mul]
    omega
  have hx2 : x % 2 = 1 := by omega
  have hx3 : x % 3 ≠ 0 := by omega
  have hd_odd : d % 2 = 1 := by
    have hqxg_odd : (q * x * g) % 2 = 1 := by
      rw [Nat.mul_mod (q * x) g, Nat.mul_mod q x, hq_odd, hx2, hnh2]
    omega
  exact ⟨x, g, d, hv_eq, hd_ge, hd_le_x, by omega, hd_odd,
    gcd_mul_six_eq_one x g hx2 hx3 hnh2 hnh3⟩

/-! ### Concrete Instantiations -/

/--
**Exact Minimal-`Y` `q = 59` Analytic Bound (`Y = 1_009_628`, `v ≥ 60_141_573_204_659`).**
Shaves `44,326,795,344` off Zhang & Cao's `60,185,900,000,003` (Theorem 1.6) purely
by exact integer arithmetic without floating point.
-/
theorem main_arith_q59_tight (v : Nat) (hv2 : v % 4 = 2)
    (hv_ge : v ≥ 60141573204659) :
    ∃ x g d : Nat,
      v = 59 * x * g + d ∧
      5 ≤ d ∧ d ≤ x ∧ x ≤ g ∧
      d % 2 = 1 ∧
      Nat.gcd (x * g) 6 = 1 := by
  have hv_even : v % 2 = 0 := by omega
  have hv_59 : v ≥ 59 * (1009628 * 1009628) + 5 := by omega
  exact lemma_arith_general 59 5 1009628
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    v hv_even hv_59

/--
**Independent Confirmation of Zhang & Cao Theorem 1.6 (`Y = 1_010_000`, `v ≥ 60_185_900_000_003`).**
-/
theorem main_arith_oa3k_audit (v : Nat) (hv2 : v % 4 = 2)
    (hv_ge : v ≥ 60185900000003) :
    ∃ x g d : Nat,
      v = 59 * x * g + d ∧
      5 ≤ d ∧ d ≤ x ∧ x ≤ g ∧
      d % 2 = 1 ∧
      Nat.gcd (x * g) 6 = 1 :=
  main_arith_q59_tight v hv2 (by omega)

/--
**Mod-3 Sharpened `q = 59` Bound (`3 ∣ n`, `Y₀ = 449_362`, `v ≥ 11_913_646_215_599`).**
5.05× tighter than Theorem 1.6 on all `v` with `3 ∣ ceilSqrtDiv (v - 5) 59`.
-/
theorem main_arith_q59_div3 (v : Nat) (hv2 : v % 4 = 2)
    (hv_ge : v ≥ 11913646215599)
    (hn3 : ceilSqrtDiv (v - 5) 59 % 3 = 0) :
    ∃ x g d : Nat,
      v = 59 * x * g + d ∧
      5 ≤ d ∧ d ≤ x ∧ x ≤ g ∧
      d % 2 = 1 ∧
      Nat.gcd (x * g) 6 = 1 := by
  have hv_even : v % 2 = 0 := by omega
  have hv_59 : v ≥ 59 * (449362 * 449362) + 5 := by omega
  exact lemma_arith_div3 59 5 449362
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    v hv_even hv_59 hn3

/-- **Analytic Bound for Our Newly Certified `q = 71` Seed (`Y = 1_460_348`, `v ≥ 151_415_755_958_387`).** -/
theorem main_arith_q71 (v : Nat) (hv2 : v % 4 = 2)
    (hv_ge : v ≥ 151415755958387) :
    ∃ x g d : Nat,
      v = 71 * x * g + d ∧
      5 ≤ d ∧ d ≤ x ∧ x ≤ g ∧
      d % 2 = 1 ∧
      Nat.gcd (x * g) 6 = 1 :=
  lemma_arith_general 71 5 1460348
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    v (by omega) (by omega)

/-- **Analytic Bound for Our Newly Certified `q = 79` Seed (`Y = 1_806_908`, `v ≥ 257_928_405_116_659`).** -/
theorem main_arith_q79 (v : Nat) (hv2 : v % 4 = 2)
    (hv_ge : v ≥ 257928405116659) :
    ∃ x g d : Nat,
      v = 79 * x * g + d ∧
      5 ≤ d ∧ d ≤ x ∧ x ≤ g ∧
      d % 2 = 1 ∧
      Nat.gcd (x * g) 6 = 1 :=
  lemma_arith_general 79 5 1806908
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    v (by omega) (by omega)

end OA35.Arith
