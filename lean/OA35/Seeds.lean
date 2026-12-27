import OA35.CyclicSeed

/-!
# OA35.Seeds — Formal Kernel Verification of All 76 Certified `ITD*(3, 5; q + f, f)` Seeds

Pure `Init`-only Lean 4.33.1 (zero Mathlib, fully kernel-verified).
Proves the FULL `(5*)` combinatorial design existence theorem `ExistsITDStar5 q f` for:
  - Zhang & Cao's verbatim printed Lemma 4.1 reference seed (`audit_oa3k_q59_f1`, `q = 59, f = 1`);
  - 3 primary `f = 1` seeds (`seed_q59_f1`, the canonicalized `H = (∞, 1, 0, 0, 58)`
    normalization of Zhang & Cao's Lemma 4.1 seed via `41×` scaling and column reflection of
    `R_2, R_3`, plus 2 new `f = 1` seeds `seed_q71_f1` and `seed_q79_f1`);
  - 72 explicit zero-`R` general hole-pair multi-`f` seeds across `q ∈ {59, 71, 79}`
    (all 72 supplied with explicit coordinates and pure-`Init` Lean witnesses here; prior parameter
    existence covers 7 of these pairs: the 5 hole sizes `f ∈ {7, 12, 13, 28, 29}` at `q = 59`
    announced without printed coordinates in Zhang & Cao Section 5—where Appendix A uses only
    `{1, 13, 28, 29}`—and the odd-prime-power half-hole parameters `(59, 29)`, `(71, 35)`,
    `(79, 39)` established by Li & Cao (2024, 2026), leaving 65 additional multi-`f` parameter
    pairs across `q ∈ {59, 71, 79}` not appearing in those sources):
    * `q = 59`: `S_59` has 22 elements (`f = 1` + 21 zero-`R` values up to `29`);
    * `q = 71`: `S_71` has 24 elements (`f = 1` + 23 zero-`R` values up to `35`);
    * `q = 79`: `S_79` has 29 elements (`f = 1` + 28 zero-`R` values up to `39`).

Generated deterministically from `scripts/seeds_data.json`.
Author: Anders Houlberg, Ainders Math Lab, Copenhagen (ORCID: 0009-0001-5943-3957)
-/

namespace OA35.Seeds

open OA35.CyclicSeed

theorem gp_59 : GoldenParams 59 25 41 22 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem gp_71 : GoldenParams 71 8 59 46 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem gp_79 : GoldenParams 79 29 38 75 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Independent Lean kernel check of Zhang & Cao's Lemma 4.1 (`ITD*(3,5; 60, 1)`). -/
theorem audit_oa3k_q59_f1 : ExistsITDStar5 59 1 :=
  f1Seed_exists_ITDStar5 gp_59 (mkHole4 36 0 0 23) [mkRow5 0 0 6 51 22, mkRow5 0 0 5 31 34, mkRow5 0 0 11 6 42] (by decide) (by decide)

/-- Canonicalized `H = (∞, 1, 0, 0, 58)` normalization of Zhang & Cao's Lemma 4.1 seed (`q = 59`, `c = 25`). -/
theorem seed_q59_f1 : ExistsITDStar5 59 1 :=
  f1Seed_exists_ITDStar5 gp_59 (mkHole4 1 0 0 58) [mkRow5 0 0 49 33 42, mkRow5 0 0 37 32 28, mkRow5 0 0 30 18 11] (by decide) (by decide)

/-- Certified `f = 1` cyclic-golden seed `ITD*(3, 5; 72, 1)` (`q = 71`, `c = 8`). -/
theorem seed_q71_f1 : ExistsITDStar5 71 1 :=
  f1Seed_exists_ITDStar5 gp_71 (mkHole4 1 0 0 70) [mkRow5 0 0 56 5 8, mkRow5 0 0 38 51 64, mkRow5 0 0 18 4 58, mkRow5 0 0 45 25 16] (by decide) (by decide)

/-- Certified `f = 1` cyclic-golden seed `ITD*(3, 5; 80, 1)` (`q = 79`, `c = 29`). -/
theorem seed_q79_f1 : ExistsITDStar5 79 1 :=
  f1Seed_exists_ITDStar5 gp_79 (mkHole4 1 0 0 78) [mkRow5 0 0 74 70 29, mkRow5 0 0 76 58 69, mkRow5 0 0 72 1 9, mkRow5 0 0 55 59 17] (by decide) (by decide)

theorem seed_q59_f5 : ExistsITDStar5 59 5 :=
  zeroR_pairs_exists_ITDStar5 gp_59 [(53, 10), (52, 1), (40, 37), (39, 23), (16, 24)] rfl (by decide) (by decide)

theorem seed_q59_f7 : ExistsITDStar5 59 7 :=
  zeroR_pairs_exists_ITDStar5 gp_59 [(23, 35), (24, 36), (28, 33), (26, 31), (29, 34), (27, 32), (25, 30)] rfl (by decide) (by decide)

theorem seed_q59_f8 : ExistsITDStar5 59 8 :=
  zeroR_pairs_exists_ITDStar5 gp_59 [(32, 9), (13, 25), (47, 40), (6, 28), (53, 38), (0, 20), (1, 18), (51, 49)] rfl (by decide) (by decide)

theorem seed_q59_f12 : ExistsITDStar5 59 12 :=
  zeroR_pairs_exists_ITDStar5 gp_59 [(14, 18), (44, 58), (51, 55), (2, 33), (11, 53), (3, 10), (6, 20), (36, 1), (25, 19), (52, 46), (24, 40), (50, 12)] rfl (by decide) (by decide)

theorem seed_q59_f13 : ExistsITDStar5 59 13 :=
  zeroR_pairs_exists_ITDStar5 gp_59 [(2, 5), (16, 19), (40, 43), (54, 57), (3, 21), (38, 56), (11, 32), (27, 48), (7, 41), (15, 31), (28, 44), (17, 42), (18, 52)] rfl (by decide) (by decide)

theorem seed_q59_f14 : ExistsITDStar5 59 14 :=
  zeroR_pairs_exists_ITDStar5 gp_59 [(16, 42), (43, 17), (18, 40), (41, 19), (23, 35), (36, 24), (21, 38), (26, 33), (28, 30), (31, 29), (20, 37), (39, 22), (25, 27), (34, 32)] rfl (by decide) (by decide)

theorem seed_q59_f15 : ExistsITDStar5 59 15 :=
  zeroR_pairs_exists_ITDStar5 gp_59 [(16, 38), (43, 21), (19, 26), (40, 33), (17, 24), (42, 35), (23, 28), (36, 31), (15, 27), (44, 32), (20, 25), (39, 34), (18, 30), (41, 29), (22, 37)] rfl (by decide) (by decide)

theorem seed_q59_f16 : ExistsITDStar5 59 16 :=
  zeroR_pairs_exists_ITDStar5 gp_59 [(15, 32), (44, 27), (20, 35), (39, 24), (17, 34), (42, 25), (22, 37), (18, 30), (41, 29), (28, 31), (19, 36), (40, 23), (14, 26), (45, 33), (16, 43), (21, 38)] rfl (by decide) (by decide)

theorem seed_q59_f17 : ExistsITDStar5 59 17 :=
  zeroR_pairs_exists_ITDStar5 gp_59 [(14, 26), (45, 33), (16, 42), (43, 17), (21, 38), (28, 31), (19, 36), (40, 23), (15, 20), (44, 39), (22, 27), (37, 32), (13, 35), (46, 24), (18, 30), (41, 29), (25, 34)] rfl (by decide) (by decide)

theorem seed_q59_f18 : ExistsITDStar5 59 18 :=
  zeroR_pairs_exists_ITDStar5 gp_59 [(13, 44), (46, 15), (22, 37), (20, 32), (39, 27), (12, 18), (47, 41), (25, 28), (34, 31), (17, 36), (42, 23), (24, 29), (35, 30), (14, 33), (45, 26), (16, 38), (43, 21), (19, 40)] rfl (by decide) (by decide)

theorem seed_q59_f19 : ExistsITDStar5 59 19 :=
  zeroR_pairs_exists_ITDStar5 gp_59 [(11, 33), (48, 26), (12, 43), (47, 16), (21, 36), (38, 23), (14, 31), (45, 28), (24, 29), (35, 30), (19, 40), (17, 32), (42, 27), (18, 25), (41, 34), (13, 46), (15, 37), (44, 22), (20, 39)] rfl (by decide) (by decide)

theorem seed_q59_f20 : ExistsITDStar5 59 20 :=
  zeroR_pairs_exists_ITDStar5 gp_59 [(10, 21), (49, 38), (16, 33), (43, 26), (12, 29), (47, 30), (11, 37), (48, 22), (17, 36), (42, 23), (14, 45), (28, 31), (18, 25), (41, 34), (13, 19), (46, 40), (15, 39), (44, 20), (24, 27), (35, 32)] rfl (by decide) (by decide)

theorem seed_q59_f21 : ExistsITDStar5 59 21 :=
  zeroR_pairs_exists_ITDStar5 gp_59 [(9, 26), (50, 33), (19, 21), (40, 38), (14, 43), (45, 16), (12, 24), (47, 35), (15, 20), (44, 39), (17, 22), (42, 37), (13, 18), (46, 41), (25, 30), (34, 29), (11, 23), (48, 36), (10, 28), (49, 31), (27, 32)] rfl (by decide) (by decide)

theorem seed_q59_f22 : ExistsITDStar5 59 22 :=
  zeroR_pairs_exists_ITDStar5 gp_59 [(8, 44), (51, 15), (25, 28), (34, 31), (13, 27), (46, 32), (9, 20), (50, 39), (12, 18), (47, 41), (11, 35), (48, 24), (10, 14), (49, 45), (16, 37), (43, 22), (17, 36), (42, 23), (19, 38), (40, 21), (26, 29), (33, 30)] rfl (by decide) (by decide)

theorem seed_q59_f23 : ExistsITDStar5 59 23 :=
  zeroR_pairs_exists_ITDStar5 gp_59 [(7, 11), (52, 48), (24, 33), (35, 26), (17, 29), (42, 30), (10, 47), (49, 12), (9, 41), (50, 18), (13, 40), (46, 19), (16, 37), (43, 22), (21, 23), (38, 36), (15, 34), (44, 25), (8, 51), (14, 31), (45, 28), (20, 39), (27, 32)] rfl (by decide) (by decide)

theorem seed_q59_f24 : ExistsITDStar5 59 24 :=
  zeroR_pairs_exists_ITDStar5 gp_59 [(6, 50), (53, 9), (21, 38), (14, 29), (45, 30), (11, 12), (48, 47), (8, 40), (51, 19), (10, 24), (49, 35), (7, 13), (52, 46), (26, 28), (33, 31), (15, 44), (18, 20), (41, 39), (17, 32), (42, 27), (16, 37), (43, 22), (23, 25), (36, 34)] rfl (by decide) (by decide)

theorem seed_q59_f25 : ExistsITDStar5 59 25 :=
  zeroR_pairs_exists_ITDStar5 gp_59 [(12, 41), (47, 18), (21, 33), (38, 26), (6, 45), (53, 14), (5, 44), (54, 15), (19, 20), (40, 39), (7, 52), (8, 51), (9, 22), (50, 37), (27, 31), (32, 28), (25, 29), (34, 30), (13, 35), (46, 24), (10, 49), (11, 42), (48, 17), (16, 43), (23, 36)] rfl (by decide) (by decide)

theorem seed_q59_f26 : ExistsITDStar5 59 26 :=
  zeroR_pairs_exists_ITDStar5 gp_59 [(23, 31), (36, 28), (5, 37), (54, 22), (8, 45), (51, 14), (6, 35), (53, 24), (18, 25), (41, 34), (15, 27), (44, 32), (13, 42), (46, 17), (7, 19), (52, 40), (11, 43), (48, 16), (12, 29), (47, 30), (9, 49), (50, 10), (4, 20), (55, 39), (21, 26), (38, 33)] rfl (by decide) (by decide)

theorem seed_q59_f27 : ExistsITDStar5 59 27 :=
  zeroR_pairs_exists_ITDStar5 gp_59 [(3, 15), (56, 44), (17, 22), (42, 37), (26, 29), (33, 30), (13, 18), (46, 41), (5, 40), (54, 19), (11, 47), (48, 12), (23, 28), (36, 31), (7, 21), (52, 38), (4, 55), (8, 39), (51, 20), (6, 35), (53, 24), (9, 49), (50, 10), (14, 45), (16, 27), (43, 32), (25, 34)] rfl (by decide) (by decide)

theorem seed_q59_f28 : ExistsITDStar5 59 28 :=
  zeroR_pairs_exists_ITDStar5 gp_59 [(2, 10), (57, 49), (4, 54), (55, 5), (19, 21), (40, 38), (25, 28), (34, 31), (8, 22), (51, 37), (17, 35), (42, 24), (9, 48), (50, 11), (13, 27), (46, 32), (23, 30), (36, 29), (6, 45), (53, 14), (15, 43), (44, 16), (3, 18), (56, 41), (7, 52), (12, 33), (47, 26), (20, 39)] rfl (by decide) (by decide)

theorem seed_q59_f29 : ExistsITDStar5 59 29 :=
  zeroR_pairs_exists_ITDStar5 gp_59 [(1, 58), (2, 57), (3, 56), (4, 55), (5, 54), (6, 53), (7, 52), (8, 51), (9, 50), (10, 49), (11, 48), (12, 47), (13, 46), (14, 45), (15, 44), (16, 43), (17, 42), (18, 41), (19, 40), (20, 39), (21, 38), (22, 37), (23, 36), (24, 35), (25, 34), (26, 33), (27, 32), (28, 31), (29, 30)] rfl (by decide) (by decide)

theorem seed_q71_f5 : ExistsITDStar5 71 5 :=
  zeroR_pairs_exists_ITDStar5 gp_71 [(18, 15), (44, 8), (12, 39), (65, 68), (40, 36)] rfl (by decide) (by decide)

theorem seed_q71_f7 : ExistsITDStar5 71 7 :=
  zeroR_pairs_exists_ITDStar5 gp_71 [(49, 68), (6, 59), (16, 58), (12, 61), (18, 29), (35, 24), (4, 41)] rfl (by decide) (by decide)

theorem seed_q71_f8 : ExistsITDStar5 71 8 :=
  zeroR_pairs_exists_ITDStar5 gp_71 [(34, 43), (33, 42), (32, 41), (31, 40), (30, 39), (29, 38), (28, 37), (35, 36)] rfl (by decide) (by decide)

theorem seed_q71_f16 : ExistsITDStar5 71 16 :=
  zeroR_pairs_exists_ITDStar5 gp_71 [(24, 42), (47, 29), (23, 41), (48, 30), (22, 40), (49, 31), (21, 39), (50, 32), (20, 38), (51, 33), (25, 43), (46, 28), (26, 44), (45, 27), (34, 36), (37, 35)] rfl (by decide) (by decide)

theorem seed_q71_f17 : ExistsITDStar5 71 17 :=
  zeroR_pairs_exists_ITDStar5 gp_71 [(26, 27), (45, 44), (25, 46), (34, 35), (37, 36), (20, 29), (51, 42), (19, 47), (52, 24), (28, 39), (43, 32), (23, 33), (48, 38), (21, 50), (22, 49), (30, 31), (41, 40)] rfl (by decide) (by decide)

theorem seed_q71_f18 : ExistsITDStar5 71 18 :=
  zeroR_pairs_exists_ITDStar5 gp_71 [(25, 33), (46, 38), (18, 27), (53, 44), (23, 41), (48, 30), (22, 40), (49, 31), (21, 39), (50, 32), (20, 29), (51, 42), (19, 47), (52, 24), (26, 43), (45, 28), (34, 35), (37, 36)] rfl (by decide) (by decide)

theorem seed_q71_f19 : ExistsITDStar5 71 19 :=
  zeroR_pairs_exists_ITDStar5 gp_71 [(32, 39), (24, 41), (31, 42), (22, 51), (21, 50), (30, 47), (23, 52), (29, 40), (20, 49), (18, 48), (36, 54), (25, 35), (17, 37), (33, 44), (26, 43), (34, 53), (19, 38), (27, 46), (28, 45)] rfl (by decide) (by decide)

theorem seed_q71_f20 : ExistsITDStar5 71 20 :=
  zeroR_pairs_exists_ITDStar5 gp_71 [(19, 49), (52, 22), (20, 47), (51, 24), (21, 50), (30, 41), (32, 39), (23, 31), (48, 40), (16, 34), (55, 37), (29, 38), (42, 33), (17, 54), (18, 27), (53, 44), (25, 46), (26, 45), (28, 36), (43, 35)] rfl (by decide) (by decide)

theorem seed_q71_f21 : ExistsITDStar5 71 21 :=
  zeroR_pairs_exists_ITDStar5 gp_71 [(19, 50), (52, 21), (22, 33), (49, 38), (29, 40), (42, 31), (15, 51), (56, 20), (30, 39), (41, 32), (23, 44), (48, 27), (18, 47), (53, 24), (34, 36), (37, 35), (25, 43), (46, 28), (16, 45), (55, 26), (17, 54)] rfl (by decide) (by decide)

theorem seed_q71_f22 : ExistsITDStar5 71 22 :=
  zeroR_pairs_exists_ITDStar5 gp_71 [(14, 18), (57, 53), (16, 21), (55, 50), (17, 46), (54, 25), (19, 48), (52, 23), (27, 44), (26, 37), (45, 34), (24, 35), (47, 36), (20, 51), (29, 30), (42, 41), (15, 43), (56, 28), (22, 32), (49, 39), (31, 33), (40, 38)] rfl (by decide) (by decide)

theorem seed_q71_f23 : ExistsITDStar5 71 23 :=
  zeroR_pairs_exists_ITDStar5 gp_71 [(16, 36), (55, 35), (17, 53), (54, 18), (26, 45), (21, 47), (50, 24), (25, 46), (28, 30), (43, 41), (27, 29), (44, 42), (14, 51), (57, 20), (15, 34), (56, 37), (19, 48), (52, 23), (13, 33), (58, 38), (22, 31), (49, 40), (32, 39)] rfl (by decide) (by decide)

theorem seed_q71_f24 : ExistsITDStar5 71 24 :=
  zeroR_pairs_exists_ITDStar5 gp_71 [(14, 44), (57, 27), (21, 48), (50, 23), (15, 20), (56, 51), (16, 55), (24, 43), (47, 28), (12, 39), (59, 32), (22, 41), (49, 30), (29, 40), (42, 31), (13, 18), (58, 53), (19, 45), (52, 26), (25, 36), (46, 35), (17, 38), (54, 33), (34, 37)] rfl (by decide) (by decide)

theorem seed_q71_f25 : ExistsITDStar5 71 25 :=
  zeroR_pairs_exists_ITDStar5 gp_71 [(13, 31), (58, 40), (22, 33), (49, 38), (12, 41), (59, 30), (11, 48), (60, 23), (14, 50), (57, 21), (16, 25), (55, 46), (15, 56), (20, 37), (51, 34), (29, 39), (42, 32), (28, 35), (43, 36), (17, 47), (54, 24), (18, 19), (53, 52), (26, 27), (45, 44)] rfl (by decide) (by decide)

theorem seed_q71_f26 : ExistsITDStar5 71 26 :=
  zeroR_pairs_exists_ITDStar5 gp_71 [(12, 21), (59, 50), (18, 28), (53, 43), (15, 36), (56, 35), (13, 27), (58, 44), (25, 34), (46, 37), (10, 19), (61, 52), (20, 30), (51, 41), (16, 54), (55, 17), (26, 42), (45, 29), (14, 33), (57, 38), (11, 39), (60, 32), (22, 49), (23, 24), (48, 47), (31, 40)] rfl (by decide) (by decide)

theorem seed_q71_f27 : ExistsITDStar5 71 27 :=
  zeroR_pairs_exists_ITDStar5 gp_71 [(11, 38), (60, 33), (9, 47), (62, 24), (25, 26), (46, 45), (19, 29), (52, 42), (16, 35), (55, 36), (12, 56), (59, 15), (10, 20), (61, 51), (17, 53), (54, 18), (22, 44), (49, 27), (23, 34), (48, 37), (14, 28), (57, 43), (13, 41), (58, 30), (21, 39), (50, 32), (31, 40)] rfl (by decide) (by decide)

theorem seed_q71_f28 : ExistsITDStar5 71 28 :=
  zeroR_pairs_exists_ITDStar5 gp_71 [(9, 49), (62, 22), (8, 47), (63, 24), (17, 25), (54, 46), (14, 44), (57, 27), (18, 45), (53, 26), (35, 36), (21, 33), (50, 38), (29, 37), (42, 34), (28, 40), (43, 31), (10, 13), (61, 58), (11, 41), (60, 30), (23, 32), (48, 39), (12, 56), (59, 15), (16, 52), (55, 19), (20, 51)] rfl (by decide) (by decide)

theorem seed_q71_f29 : ExistsITDStar5 71 29 :=
  zeroR_pairs_exists_ITDStar5 gp_71 [(8, 38), (63, 33), (9, 57), (62, 14), (18, 49), (53, 22), (19, 27), (52, 44), (16, 17), (55, 54), (7, 45), (64, 26), (28, 35), (43, 36), (20, 34), (51, 37), (15, 23), (56, 48), (29, 31), (42, 40), (12, 41), (59, 30), (10, 58), (61, 13), (21, 47), (50, 24), (11, 60), (25, 46), (32, 39)] rfl (by decide) (by decide)

theorem seed_q71_f30 : ExistsITDStar5 71 30 :=
  zeroR_pairs_exists_ITDStar5 gp_71 [(7, 44), (64, 27), (16, 25), (55, 46), (17, 34), (54, 37), (29, 31), (42, 40), (11, 48), (60, 23), (19, 39), (52, 32), (9, 47), (62, 24), (22, 49), (8, 58), (63, 13), (15, 20), (56, 51), (14, 45), (57, 26), (10, 61), (6, 33), (65, 38), (18, 53), (12, 59), (21, 28), (50, 43), (30, 36), (41, 35)] rfl (by decide) (by decide)

theorem seed_q71_f31 : ExistsITDStar5 71 31 :=
  zeroR_pairs_exists_ITDStar5 gp_71 [(9, 24), (62, 47), (13, 18), (58, 53), (12, 57), (59, 14), (17, 34), (54, 37), (16, 33), (55, 38), (22, 31), (49, 40), (6, 64), (65, 7), (8, 20), (63, 51), (10, 60), (61, 11), (15, 56), (25, 46), (21, 23), (50, 48), (5, 32), (66, 39), (30, 41), (29, 42), (19, 45), (52, 26), (27, 36), (44, 35), (28, 43)] rfl (by decide) (by decide)

theorem seed_q71_f32 : ExistsITDStar5 71 32 :=
  zeroR_pairs_exists_ITDStar5 gp_71 [(4, 6), (67, 65), (15, 16), (56, 55), (11, 49), (60, 22), (7, 19), (64, 52), (31, 33), (40, 38), (14, 23), (57, 48), (12, 59), (5, 41), (66, 30), (21, 47), (50, 24), (10, 36), (61, 35), (8, 39), (63, 32), (17, 27), (54, 44), (25, 37), (46, 34), (13, 26), (58, 45), (9, 29), (62, 42), (18, 53), (20, 28), (51, 43)] rfl (by decide) (by decide)

theorem seed_q71_f33 : ExistsITDStar5 71 33 :=
  zeroR_pairs_exists_ITDStar5 gp_71 [(3, 53), (68, 18), (5, 28), (66, 43), (12, 23), (59, 48), (13, 49), (58, 22), (4, 67), (11, 20), (60, 51), (8, 15), (63, 56), (6, 30), (65, 41), (19, 39), (52, 32), (10, 47), (61, 24), (35, 36), (9, 40), (62, 31), (34, 37), (17, 42), (54, 29), (7, 27), (64, 44), (14, 57), (16, 33), (55, 38), (21, 50), (25, 26), (46, 45)] rfl (by decide) (by decide)

theorem seed_q71_f34 : ExistsITDStar5 71 34 :=
  zeroR_pairs_exists_ITDStar5 gp_71 [(2, 34), (69, 37), (4, 40), (67, 31), (20, 49), (51, 22), (7, 47), (64, 24), (5, 25), (66, 46), (3, 65), (68, 6), (21, 42), (50, 29), (10, 11), (61, 60), (16, 38), (55, 33), (13, 54), (58, 17), (9, 53), (62, 18), (19, 36), (52, 35), (8, 48), (63, 23), (15, 44), (56, 27), (26, 43), (45, 28), (12, 57), (59, 14), (30, 39), (41, 32)] rfl (by decide) (by decide)

theorem seed_q71_f35 : ExistsITDStar5 71 35 :=
  zeroR_pairs_exists_ITDStar5 gp_71 [(1, 70), (2, 69), (3, 68), (4, 67), (5, 66), (6, 65), (7, 64), (8, 63), (9, 62), (10, 61), (11, 60), (12, 59), (13, 58), (14, 57), (15, 56), (16, 55), (17, 54), (18, 53), (19, 52), (20, 51), (21, 50), (22, 49), (23, 48), (24, 47), (25, 46), (26, 45), (27, 44), (28, 43), (29, 42), (30, 41), (31, 40), (32, 39), (33, 38), (34, 37), (35, 36)] rfl (by decide) (by decide)

theorem seed_q79_f5 : ExistsITDStar5 79 5 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(33, 57), (78, 71), (72, 41), (18, 42), (37, 3)] rfl (by decide) (by decide)

theorem seed_q79_f6 : ExistsITDStar5 79 6 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(19, 18), (69, 55), (45, 25), (63, 58), (66, 52), (47, 76)] rfl (by decide) (by decide)

theorem seed_q79_f8 : ExistsITDStar5 79 8 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(34, 45), (35, 46), (32, 43), (36, 47), (33, 44), (37, 40), (38, 41), (39, 42)] rfl (by decide) (by decide)

theorem seed_q79_f10 : ExistsITDStar5 79 10 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(29, 8), (10, 64), (34, 68), (61, 60), (72, 0), (38, 40), (17, 32), (75, 52), (71, 57), (78, 30)] rfl (by decide) (by decide)

theorem seed_q79_f13 : ExistsITDStar5 79 13 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(1, 78), (22, 57), (10, 69), (62, 17), (21, 58), (67, 12), (52, 27), (38, 41), (46, 33), (64, 15), (65, 14), (8, 71), (18, 61)] rfl (by decide) (by decide)

theorem seed_q79_f16 : ExistsITDStar5 79 16 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(25, 36), (54, 43), (30, 33), (49, 46), (27, 38), (52, 41), (24, 35), (55, 44), (29, 32), (50, 47), (26, 37), (53, 42), (28, 39), (51, 40), (31, 34), (48, 45)] rfl (by decide) (by decide)

theorem seed_q79_f18 : ExistsITDStar5 79 18 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(46, 32), (42, 43), (49, 58), (62, 9), (57, 51), (11, 14), (67, 73), (45, 2), (8, 53), (52, 64), (41, 71), (19, 4), (35, 26), (5, 50), (44, 6), (70, 34), (12, 48), (31, 29)] rfl (by decide) (by decide)

theorem seed_q79_f19 : ExistsITDStar5 79 19 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(23, 42), (56, 37), (28, 47), (51, 32), (26, 43), (53, 36), (34, 45), (25, 39), (54, 40), (21, 57), (58, 22), (29, 49), (50, 30), (31, 48), (27, 46), (52, 33), (24, 35), (55, 44), (38, 41)] rfl (by decide) (by decide)

theorem seed_q79_f20 : ExistsITDStar5 79 20 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(21, 32), (58, 47), (22, 53), (57, 26), (20, 50), (59, 29), (23, 56), (31, 42), (48, 37), (34, 45), (28, 39), (51, 40), (27, 30), (52, 49), (24, 54), (55, 25), (35, 44), (33, 36), (46, 43), (38, 41)] rfl (by decide) (by decide)

theorem seed_q79_f21 : ExistsITDStar5 79 21 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(20, 51), (59, 28), (23, 56), (26, 43), (53, 36), (25, 42), (54, 37), (31, 34), (48, 45), (29, 46), (50, 33), (21, 52), (58, 27), (22, 39), (57, 40), (19, 44), (60, 35), (30, 38), (49, 41), (24, 32), (55, 47)] rfl (by decide) (by decide)

theorem seed_q79_f22 : ExistsITDStar5 79 22 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(31, 36), (48, 43), (20, 59), (18, 29), (61, 50), (23, 56), (34, 45), (26, 53), (37, 42), (21, 51), (58, 28), (32, 35), (47, 44), (25, 39), (54, 40), (22, 55), (57, 24), (27, 52), (30, 46), (49, 33), (19, 41), (60, 38)] rfl (by decide) (by decide)

theorem seed_q79_f23 : ExistsITDStar5 79 23 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(18, 60), (61, 19), (21, 40), (58, 39), (26, 43), (53, 36), (25, 50), (54, 29), (20, 34), (59, 45), (28, 47), (51, 32), (22, 30), (57, 49), (23, 56), (17, 62), (24, 55), (27, 52), (31, 48), (33, 42), (46, 37), (35, 44), (38, 41)] rfl (by decide) (by decide)

theorem seed_q79_f24 : ExistsITDStar5 79 24 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(19, 52), (60, 27), (22, 36), (57, 43), (24, 49), (55, 30), (16, 61), (63, 18), (26, 46), (53, 33), (32, 35), (47, 44), (38, 40), (41, 39), (20, 34), (59, 45), (17, 62), (21, 54), (58, 25), (23, 56), (28, 51), (29, 37), (50, 42), (31, 48)] rfl (by decide) (by decide)

theorem seed_q79_f25 : ExistsITDStar5 79 25 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(16, 41), (63, 38), (19, 26), (60, 53), (30, 35), (49, 44), (24, 43), (55, 36), (22, 52), (57, 27), (25, 28), (54, 51), (17, 21), (62, 58), (20, 39), (59, 40), (15, 48), (64, 31), (18, 29), (61, 50), (23, 56), (32, 46), (47, 33), (34, 37), (45, 42)] rfl (by decide) (by decide)

theorem seed_q79_f26 : ExistsITDStar5 79 26 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(17, 59), (62, 20), (35, 37), (44, 42), (34, 45), (25, 31), (54, 48), (15, 51), (64, 28), (14, 32), (65, 47), (36, 39), (43, 40), (19, 50), (60, 29), (18, 46), (61, 33), (21, 49), (58, 30), (16, 23), (63, 56), (22, 52), (57, 27), (24, 55), (26, 53), (38, 41)] rfl (by decide) (by decide)

theorem seed_q79_f27 : ExistsITDStar5 79 27 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(13, 23), (66, 56), (16, 57), (63, 22), (17, 62), (29, 48), (50, 31), (21, 38), (58, 41), (37, 40), (42, 39), (18, 59), (61, 20), (25, 36), (54, 43), (30, 35), (49, 44), (27, 52), (19, 60), (24, 55), (26, 32), (53, 47), (28, 34), (51, 45), (14, 15), (65, 64), (33, 46)] rfl (by decide) (by decide)

theorem seed_q79_f28 : ExistsITDStar5 79 28 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(12, 40), (67, 39), (23, 53), (56, 26), (31, 37), (48, 42), (17, 59), (62, 20), (15, 22), (64, 57), (14, 50), (65, 29), (28, 51), (34, 36), (45, 43), (18, 54), (61, 25), (13, 44), (66, 35), (33, 46), (19, 38), (60, 41), (16, 58), (63, 21), (24, 47), (55, 32), (27, 52), (30, 49)] rfl (by decide) (by decide)

theorem seed_q79_f29 : ExistsITDStar5 79 29 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(11, 33), (68, 46), (22, 41), (57, 38), (20, 23), (59, 56), (14, 61), (65, 18), (28, 42), (51, 37), (21, 25), (58, 54), (24, 55), (17, 47), (62, 32), (19, 60), (12, 43), (67, 36), (16, 27), (63, 52), (26, 50), (53, 29), (13, 49), (66, 30), (15, 45), (64, 34), (31, 48), (35, 40), (44, 39)] rfl (by decide) (by decide)

theorem seed_q79_f30 : ExistsITDStar5 79 30 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(24, 47), (55, 32), (14, 39), (65, 40), (17, 59), (62, 20), (12, 43), (67, 36), (15, 37), (64, 42), (21, 48), (58, 31), (10, 38), (69, 41), (23, 30), (56, 49), (11, 61), (68, 18), (19, 60), (26, 53), (28, 50), (51, 29), (25, 45), (54, 34), (13, 66), (22, 57), (27, 33), (52, 46), (16, 44), (63, 35)] rfl (by decide) (by decide)

theorem seed_q79_f31 : ExistsITDStar5 79 31 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(15, 40), (64, 39), (9, 69), (70, 10), (13, 46), (66, 33), (14, 59), (65, 20), (32, 45), (47, 34), (23, 56), (18, 55), (61, 24), (26, 29), (53, 50), (11, 44), (68, 35), (17, 42), (62, 37), (25, 48), (54, 31), (12, 67), (28, 36), (51, 43), (19, 38), (60, 41), (16, 58), (63, 21), (22, 57), (27, 49), (52, 30)] rfl (by decide) (by decide)

theorem seed_q79_f32 : ExistsITDStar5 79 32 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(12, 16), (67, 63), (28, 33), (51, 46), (14, 29), (65, 50), (9, 10), (70, 69), (22, 30), (57, 49), (32, 38), (47, 41), (18, 36), (61, 43), (8, 52), (71, 27), (17, 54), (62, 25), (11, 66), (68, 13), (20, 26), (59, 53), (15, 19), (64, 60), (24, 40), (55, 39), (37, 42), (21, 44), (58, 35), (23, 56), (31, 45), (48, 34)] rfl (by decide) (by decide)

theorem seed_q79_f33 : ExistsITDStar5 79 33 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(12, 61), (67, 18), (31, 40), (48, 39), (19, 35), (60, 44), (29, 43), (50, 36), (15, 26), (64, 53), (28, 37), (51, 42), (8, 47), (71, 32), (23, 41), (56, 38), (10, 52), (69, 27), (9, 59), (70, 20), (7, 11), (72, 68), (16, 34), (63, 45), (22, 57), (30, 49), (25, 33), (54, 46), (13, 66), (14, 24), (65, 55), (17, 58), (62, 21)] rfl (by decide) (by decide)

theorem seed_q79_f34 : ExistsITDStar5 79 34 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(36, 39), (43, 40), (7, 22), (72, 57), (15, 18), (64, 61), (16, 35), (63, 44), (12, 45), (67, 34), (11, 56), (68, 23), (31, 48), (24, 37), (55, 42), (17, 27), (62, 52), (13, 25), (66, 54), (28, 51), (14, 65), (26, 53), (19, 50), (60, 29), (8, 47), (71, 32), (9, 20), (70, 59), (10, 41), (69, 38), (6, 58), (73, 21), (30, 33), (49, 46)] rfl (by decide) (by decide)

theorem seed_q79_f35 : ExistsITDStar5 79 35 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(8, 37), (71, 42), (22, 29), (57, 50), (9, 56), (70, 23), (25, 47), (54, 32), (12, 62), (67, 17), (7, 48), (72, 31), (27, 40), (52, 39), (5, 55), (74, 24), (18, 41), (61, 38), (14, 16), (65, 63), (15, 30), (64, 49), (19, 60), (20, 21), (59, 58), (6, 13), (73, 66), (10, 69), (26, 53), (28, 44), (51, 35), (11, 68), (33, 46), (34, 36), (45, 43)] rfl (by decide) (by decide)

theorem seed_q79_f36 : ExistsITDStar5 79 36 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(4, 14), (75, 65), (34, 39), (45, 40), (15, 63), (64, 16), (26, 31), (53, 48), (8, 71), (11, 30), (68, 49), (29, 35), (50, 44), (5, 23), (74, 56), (7, 52), (72, 27), (10, 42), (69, 37), (19, 28), (60, 51), (21, 22), (58, 57), (6, 59), (73, 20), (17, 54), (62, 25), (12, 38), (67, 41), (9, 18), (70, 61), (13, 66), (24, 47), (55, 32), (33, 36), (46, 43)] rfl (by decide) (by decide)

theorem seed_q79_f37 : ExistsITDStar5 79 37 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(3, 56), (76, 23), (4, 30), (75, 49), (20, 51), (59, 28), (18, 34), (61, 45), (10, 42), (69, 37), (9, 17), (70, 62), (6, 32), (73, 47), (7, 26), (72, 53), (25, 54), (35, 36), (44, 43), (11, 19), (68, 60), (13, 52), (66, 27), (15, 46), (64, 33), (12, 22), (67, 57), (24, 55), (16, 63), (14, 31), (65, 48), (5, 71), (74, 8), (21, 40), (58, 39), (29, 41), (50, 38)] rfl (by decide) (by decide)

theorem seed_q79_f38 : ExistsITDStar5 79 38 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(2, 55), (77, 24), (8, 59), (71, 20), (9, 65), (70, 14), (3, 53), (76, 26), (11, 35), (68, 44), (12, 43), (67, 36), (21, 30), (58, 49), (23, 50), (56, 29), (18, 57), (61, 22), (28, 41), (51, 38), (16, 52), (63, 27), (5, 34), (74, 45), (7, 69), (72, 10), (25, 54), (32, 47), (15, 19), (64, 60), (17, 46), (62, 33), (4, 39), (75, 40), (6, 48), (73, 31), (13, 66), (37, 42)] rfl (by decide) (by decide)

theorem seed_q79_f39 : ExistsITDStar5 79 39 :=
  zeroR_pairs_exists_ITDStar5 gp_79 [(1, 78), (2, 77), (3, 76), (4, 75), (5, 74), (6, 73), (7, 72), (8, 71), (9, 70), (10, 69), (11, 68), (12, 67), (13, 66), (14, 65), (15, 64), (16, 63), (17, 62), (18, 61), (19, 60), (20, 59), (21, 58), (22, 57), (23, 56), (24, 55), (25, 54), (26, 53), (27, 52), (28, 51), (29, 50), (30, 49), (31, 48), (32, 47), (33, 46), (34, 45), (35, 44), (36, 43), (37, 42), (38, 41), (39, 40)] rfl (by decide) (by decide)

/-- Master bundle: simultaneous existence of all 22 certified `q = 59` seeds (`S_59`). -/
theorem certified_S59 : ∀ f ∈ [1, 5, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], ExistsITDStar5 59 f := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seed_q59_f1
  · exact seed_q59_f5
  · exact seed_q59_f7
  · exact seed_q59_f8
  · exact seed_q59_f12
  · exact seed_q59_f13
  · exact seed_q59_f14
  · exact seed_q59_f15
  · exact seed_q59_f16
  · exact seed_q59_f17
  · exact seed_q59_f18
  · exact seed_q59_f19
  · exact seed_q59_f20
  · exact seed_q59_f21
  · exact seed_q59_f22
  · exact seed_q59_f23
  · exact seed_q59_f24
  · exact seed_q59_f25
  · exact seed_q59_f26
  · exact seed_q59_f27
  · exact seed_q59_f28
  · exact seed_q59_f29

/-- Master bundle: simultaneous existence of all 24 certified `q = 71` seeds (`S_71`). -/
theorem certified_S71 : ∀ f ∈ [1, 5, 7, 8, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], ExistsITDStar5 71 f := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seed_q71_f1
  · exact seed_q71_f5
  · exact seed_q71_f7
  · exact seed_q71_f8
  · exact seed_q71_f16
  · exact seed_q71_f17
  · exact seed_q71_f18
  · exact seed_q71_f19
  · exact seed_q71_f20
  · exact seed_q71_f21
  · exact seed_q71_f22
  · exact seed_q71_f23
  · exact seed_q71_f24
  · exact seed_q71_f25
  · exact seed_q71_f26
  · exact seed_q71_f27
  · exact seed_q71_f28
  · exact seed_q71_f29
  · exact seed_q71_f30
  · exact seed_q71_f31
  · exact seed_q71_f32
  · exact seed_q71_f33
  · exact seed_q71_f34
  · exact seed_q71_f35

/-- Master bundle: simultaneous existence of all 29 certified `q = 79` seeds (`S_79`). -/
theorem certified_S79 : ∀ f ∈ [1, 5, 6, 8, 10, 13, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], ExistsITDStar5 79 f := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact seed_q79_f1
  · exact seed_q79_f5
  · exact seed_q79_f6
  · exact seed_q79_f8
  · exact seed_q79_f10
  · exact seed_q79_f13
  · exact seed_q79_f16
  · exact seed_q79_f18
  · exact seed_q79_f19
  · exact seed_q79_f20
  · exact seed_q79_f21
  · exact seed_q79_f22
  · exact seed_q79_f23
  · exact seed_q79_f24
  · exact seed_q79_f25
  · exact seed_q79_f26
  · exact seed_q79_f27
  · exact seed_q79_f28
  · exact seed_q79_f29
  · exact seed_q79_f30
  · exact seed_q79_f31
  · exact seed_q79_f32
  · exact seed_q79_f33
  · exact seed_q79_f34
  · exact seed_q79_f35
  · exact seed_q79_f36
  · exact seed_q79_f37
  · exact seed_q79_f38
  · exact seed_q79_f39

end OA35.Seeds
