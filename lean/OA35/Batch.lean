/-!
# OA35.Batch — Formal Parameter Arithmetic for Lemma A.2 and Set `E`

Pure `Init`-only Lean 4.33.1 (zero Mathlib, fully kernel-verified).
Formalizes the exact integer parameter conditions of Zhang & Cao's Lemma A.2
(arXiv:2612.40199, Appendix A), generalized to any certified `(q, S_q)` family:

  1. `inE n`: membership in `E = {n ≥ 5 : n odd and (3 ∤ n ∨ 9 ∣ n)}`, and proof
     that `gcd(n, 6) = 1 ∧ n ≥ 5 → inE n = true`.
  2. `Decomp S s k`: inductive witness that `s` is a sum of `k` elements from `S`.
  3. `BatchParams q S v x g`: exact parameter certificate (`v = q * x * g + d`,
     `inE x`, `inE g`, `1 ≤ d ≤ g`, `d` odd, `d ≠ 3`, `a = min d (g / d)`,
     `p = (d + a - 1) / a`, `p + k ≤ x` with `Decomp S (d - p) k`).
  4. `basic_interval_satisfies_batch`: proves that EVERY basic-interval target
     `v ∈ {q*x*g + 1} ∪ [q*x*g + 5, q*x*g + x]` (with `x, g ∈ E`, `x ≤ g`, `v ≡ 2 mod 4`,
     `q` odd, `1 ∈ S`) satisfies `BatchParams q S v x g` (including `a * d ≤ g`,
     `p * a ≥ d`, `p + (d - p) ≤ x`, and `d * d ≤ x * g`).
  5. `batch_implies_d_sq_le_xg`: formally proves the pruning bound `d^2 ≤ x * g`
     used in `scripts/verify_bridge.cpp` and Zhang & Cao (arXiv:2612.40199, Appendix A)!

Author: Anders Houlberg, Ainders Math Lab, Copenhagen (ORCID: 0009-0001-5943-3957)
-/

namespace OA35.Batch

/-- Membership in `E = {n ≥ 5 : n odd and (3 ∤ n or 9 ∣ n)}`. -/
def inE (n : Nat) : Bool :=
  (n ≥ 5) && (n % 2 == 1) && ((n % 3 != 0) || (n % 9 == 0))

/-- Every integer `n ≥ 5` with `gcd(n, 6) = 1` belongs to `E`. -/
theorem inE_of_gcd_six {n : Nat} (hn : n ≥ 5) (hg : Nat.gcd n 6 = 1) : inE n = true := by
  have h2 : n % 2 = 1 := by
    by_cases he : n % 2 = 0
    · have h2dvd : 2 ∣ Nat.gcd n 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero he) (by decide)
      rw [hg] at h2dvd
      rcases h2dvd with ⟨k, hk⟩; omega
    · omega
  have h3 : n % 3 ≠ 0 := by
    intro h3z
    have h3dvd : 3 ∣ Nat.gcd n 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h3z) (by decide)
    rw [hg] at h3dvd
    rcases h3dvd with ⟨k, hk⟩; omega
  dsimp only [inE]
  have hb1 : decide (n ≥ 5) = true := decide_eq_true hn
  have hb2 : (n % 2 == 1) = true := beq_iff_eq.mpr h2
  have hb3 : (n % 3 != 0) = true := by simp [bne, h3]
  simp [hb1, hb2, hb3]

/-- Inductive witness that `s` is a sum of `k` elements from `S`. -/
inductive Decomp (S : List Nat) : Nat → Nat → Prop
  | zero : Decomp S 0 0
  | step (b : Nat) {s k : Nat} : b ∈ S → Decomp S s k → Decomp S (s + b) (k + 1)

/-- If `1 ∈ S`, then any `s` admits a trivial decomposition into `s` ones (`C(s) ≤ s`). -/
theorem decomp_ones {S : List Nat} (h1 : 1 ∈ S) : ∀ s : Nat, Decomp S s s
  | 0 => .zero
  | s + 1 => .step 1 h1 (decomp_ones h1 s)

/-- Exact parameter certificate for Lemma A.2 at seed `q` and hole-size set `S`. -/
structure BatchParams (q : Nat) (S : List Nat) (v x g : Nat) : Prop where
  hxE : inE x = true
  hgE : inE g = true
  hge : v ≥ q * x * g + 1
  hd_le_g : v - q * x * g ≤ g
  hd_odd : (v - q * x * g) % 2 = 1
  hd_ne3 : v - q * x * g ≠ 3
  hbatch :
    let d := v - q * x * g
    let a := min d (g / d)
    let p := (d + a - 1) / a
    a ≥ 1 ∧ a * d ≤ g ∧ d ≤ p * a ∧ p ≤ d ∧
    ∃ k : Nat, Decomp S (d - p) k ∧ p + k ≤ x

/-- Soundness of the ceiling division `p = (d + a - 1) / a` for `a ≥ 1`. -/
theorem ceil_div_spec (d a : Nat) (ha : a ≥ 1) :
    d ≤ ((d + a - 1) / a) * a ∧ ((d + a - 1) / a) ≤ d := by
  constructor
  · have hdiv := Nat.div_add_mod (d + a - 1) a
    have hmod : (d + a - 1) % a < a := Nat.mod_lt _ (by omega)
    rw [Nat.mul_comm] at hdiv
    omega
  · by_cases hd0 : d = 0
    · subst hd0
      have hlt : a - 1 < a := by omega
      simp [Nat.div_eq_of_lt hlt]
    · have h1 : d + a - 1 < (d + 1) * a := by
        have hda : d * a ≥ d := by
          calc d * a ≥ d * 1 := Nat.mul_le_mul_left d ha
            _ = d := Nat.mul_one d
        rw [Nat.add_mul, Nat.one_mul]
        omega
      have hdiv : (d + a - 1) / a < d + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr h1
      omega

/--
**Basic-Interval Coverage Lemma (`basic_interval_satisfies_batch`).**
For any odd `q`, any `S` containing `1`, any `x, g ∈ E` with `x ≤ g`, and any
`v ≡ 2 (mod 4)` with `v = q*x*g + 1` or `q*x*g + 5 ≤ v ≤ q*x*g + x`,
`BatchParams q S v x g` holds unconditionally.
-/
theorem basic_interval_satisfies_batch {q : Nat} {S : List Nat} {v x g : Nat}
    (hq_odd : q % 2 = 1) (h1S : 1 ∈ S)
    (hxE : inE x = true) (hgE : inE g = true) (hxg : x ≤ g)
    (hv2 : v % 4 = 2)
    (hrange : v = q * x * g + 1 ∨ (q * x * g + 5 ≤ v ∧ v ≤ q * x * g + x)) :
    BatchParams q S v x g := by
  have hx_ge5 : x ≥ 5 := by
    dsimp only [inE] at hxE
    have ⟨h1, _⟩ := Bool.and_eq_true _ _ |>.mp hxE
    have ⟨h2, _⟩ := Bool.and_eq_true _ _ |>.mp h1
    exact of_decide_eq_true h2
  have hx_odd : x % 2 = 1 := by
    dsimp only [inE] at hxE
    have ⟨h1, _⟩ := Bool.and_eq_true _ _ |>.mp hxE
    have ⟨_, h2⟩ := Bool.and_eq_true _ _ |>.mp h1
    exact beq_iff_eq.mp h2
  have hg_odd : g % 2 = 1 := by
    dsimp only [inE] at hgE
    have ⟨h1, _⟩ := Bool.and_eq_true _ _ |>.mp hgE
    have ⟨_, h2⟩ := Bool.and_eq_true _ _ |>.mp h1
    exact beq_iff_eq.mp h2
  have hge : v ≥ q * x * g + 1 := by rcases hrange with h | ⟨h, _⟩ <;> omega
  have hd_le_x : v - q * x * g ≤ x := by rcases hrange with h | ⟨_, h⟩ <;> omega
  have hd_le_g : v - q * x * g ≤ g := Nat.le_trans hd_le_x hxg
  have hd_ne3 : v - q * x * g ≠ 3 := by rcases hrange with h | ⟨h, _⟩ <;> omega
  have hd_odd : (v - q * x * g) % 2 = 1 := by
    have hqxg_odd : (q * x * g) % 2 = 1 := by
      rw [Nat.mul_mod (q * x) g, Nat.mul_mod q x, hq_odd, hx_odd, hg_odd]
    omega
  refine ⟨hxE, hgE, hge, hd_le_g, hd_odd, hd_ne3, ?_⟩
  dsimp only
  let d := v - q * x * g
  have hd_pos : d ≥ 1 := by dsimp only [d]; omega
  have hg_div_pos : g / d ≥ 1 := Nat.div_pos hd_le_g hd_pos
  let a := min d (g / d)
  have ha_pos : a ≥ 1 := by
    dsimp only [a]; exact Nat.le_min.mpr ⟨hd_pos, hg_div_pos⟩
  have had_le_g : a * d ≤ g := by
    have ha_le : a ≤ g / d := Nat.min_le_right d (g / d)
    calc a * d ≤ (g / d) * d := Nat.mul_le_mul_right d ha_le
      _ = d * (g / d) := Nat.mul_comm _ _
      _ ≤ g := Nat.mul_div_le g d
  have ⟨hdp, hp_le_d⟩ := ceil_div_spec d a ha_pos
  refine ⟨ha_pos, had_le_g, hdp, hp_le_d, d - (d + a - 1) / a, decomp_ones h1S _, ?_⟩
  dsimp only [d, a] at hp_le_d hd_le_x ⊢
  omega

/--
**Pruning Soundness (`batch_implies_d_sq_le_xg`).**
Every valid `BatchParams q S v x g` satisfies `(v - q*x*g)^2 ≤ x * g`.
This formally justifies the `d * d > x * g` early-exit pruning in `scripts/verify_bridge.cpp`
and Zhang & Cao's `lower.cpp` (arXiv:2612.40199, Appendix A).
-/
theorem batch_implies_d_sq_le_xg {q : Nat} {S : List Nat} {v x g : Nat}
    (bp : BatchParams q S v x g) :
    (v - q * x * g) * (v - q * x * g) ≤ x * g := by
  rcases bp.hbatch with ⟨_, had_le_g, hdp, _, k, _, hpk_le_x⟩
  have hp_le_x : (v - q * x * g + min (v - q * x * g) (g / (v - q * x * g)) - 1) /
      min (v - q * x * g) (g / (v - q * x * g)) ≤ x := by omega
  calc (v - q * x * g) * (v - q * x * g)
      ≤ ((v - q * x * g + min (v - q * x * g) (g / (v - q * x * g)) - 1) /
          min (v - q * x * g) (g / (v - q * x * g)) *
          min (v - q * x * g) (g / (v - q * x * g))) * (v - q * x * g) :=
        Nat.mul_le_mul_right _ hdp
    _ = ((v - q * x * g + min (v - q * x * g) (g / (v - q * x * g)) - 1) /
          min (v - q * x * g) (g / (v - q * x * g))) *
        (min (v - q * x * g) (g / (v - q * x * g)) * (v - q * x * g)) := Nat.mul_assoc _ _ _
    _ ≤ x * g := Nat.mul_le_mul hp_le_x had_le_g

/--
**Example Verification from Zhang & Cao Appendix A (`161_110_982 = 59 * 13 * 210_053 + 331`).**
Proves `BatchParams 59 [1, 13, 28, 29] 161110982 13 210053` directly.
-/
theorem oa3k_appendix_example :
    BatchParams 59 [1, 13, 28, 29] 161110982 13 210053 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, 12, ?_, by decide⟩
  -- 330 = 9 * 29 + 2 * 28 + 13
  exact .step 13 (by decide)
    (.step 28 (by decide) (.step 28 (by decide)
      (.step 29 (by decide) (.step 29 (by decide) (.step 29 (by decide)
        (.step 29 (by decide) (.step 29 (by decide) (.step 29 (by decide)
          (.step 29 (by decide) (.step 29 (by decide) (.step 29 (by decide) .zero)))))))))))

end OA35.Batch
