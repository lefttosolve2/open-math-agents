import OMAStatements.S_mo_427973
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_427973.main := by
  refine ⟨fun q l hq => ?_, fun q l => by ring⟩
  have hs := Real.sq_sqrt hq
  have h0 := Real.sqrt_nonneg q
  set s := Real.sqrt q
  have key : l ^ 2 + q ^ 2 - 2 * l * q - 2 * l - 2 * q + 1 = (l - (q + 1) - 2 * s) * (l - (q + 1) + 2 * s) := by
    rw [← hs]; ring
  rw [key]
  constructor
  · rintro ⟨h1, h2⟩
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  · intro h
    by_contra hc
    rw [not_and_or] at hc
    rcases hc with hc | hc
    · push Not at hc
      have : 0 < (l - (q + 1) - 2 * s) * (l - (q + 1) + 2 * s) := by
        apply mul_pos_of_neg_of_neg <;> linarith
      linarith
    · push Not at hc
      have : 0 < (l - (q + 1) - 2 * s) * (l - (q + 1) + 2 * s) := by
        apply mul_pos <;> linarith
      linarith
