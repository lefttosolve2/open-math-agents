import OMAStatements.S_mo_310913
import Mathlib

/-!
For a coupling, a+b = 1/2 and a+c = p give c - b = p - 1/2, so |p - 1/2| ≤ b + c
since b, c ≥ 0. The bound is attained by putting all the excess mass on one
off-diagonal entry, depending on the sign of p - 1/2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_310913.main := by
  intro p D hp hp1 hD
  refine ⟨?_, ?_⟩
  · rintro a b c d ⟨ha, hb, hc, hd, h1, h2, h3, h4⟩
    apply mul_le_mul_of_nonneg_left _ hD
    rw [abs_le]
    constructor <;> linarith
  · rcases le_or_gt (1/2) p with h | h
    · refine ⟨1/2, 0, p - 1/2, 1 - p, ⟨by norm_num, le_refl _, by linarith, by linarith,
        by norm_num, by ring, by ring, by ring⟩, ?_⟩
      rw [abs_of_nonneg (by linarith), zero_add]
    · refine ⟨p, 1/2 - p, 0, 1/2, ⟨hp, by linarith, le_refl _, by norm_num,
        by ring, by ring, by ring, by ring⟩, ?_⟩
      rw [abs_of_neg (by linarith), add_zero]
      ring
