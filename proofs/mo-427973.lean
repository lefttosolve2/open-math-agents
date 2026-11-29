import OMAStatements.S_mo_427973
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_427973.main := by
  refine ⟨?_, fun q l => by ring⟩
  intro q l hq
  have hs := Real.sqrt_nonneg q
  have hsq := Real.sq_sqrt hq
  constructor
  · rintro ⟨h1, h2⟩
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  · intro h
    constructor
    · by_contra hc
      push_neg at hc
      have hB : (0 : ℝ) < q + 1 + 2 * Real.sqrt q - l := by linarith
      nlinarith [mul_pos (sub_pos.2 hc) hB]
    · by_contra hc
      push_neg at hc
      have hB : (0 : ℝ) < l - (q + 1 - 2 * Real.sqrt q) := by linarith
      nlinarith [mul_pos (sub_pos.2 hc) hB]
