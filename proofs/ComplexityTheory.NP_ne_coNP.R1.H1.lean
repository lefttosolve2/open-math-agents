import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R1
-- Step ComplexityTheory.NP_ne_coNP.R1.H1: hypothesis H1 of reduction ComplexityTheory.NP_ne_coNP.R1
-- Credit: @ehsanmok
-- Let L x hold iff some witness w with |w| <= |x| ^ d + d has R (x, w); with the polynomial X ^ d + d this puts
-- L in NP. If NP = coNP then the complement of L is in NP via some q and S, contradicting the hypothesis,
-- since the complement of L at x is exactly: every short witness is rejected by R.

open ComplexityTheory

theorem OMA.solution : OMA.R_ComplexityTheory_NP_ne_coNP_R1.H1 := by
  classical
  rintro ⟨d, R, hR, h⟩ heq
  let L : List Bool → Bool := fun x =>
    decide (∃ w : List Bool, w.length ≤ x.length ^ d + d ∧ R (x, w) = true)
  have hL : L ∈ NP := by
    refine ⟨Polynomial.X ^ d + Polynomial.C d, R, hR, fun x => ?_⟩
    simp [L]
  have hL' : L ∈ coNP := heq ▸ hL
  obtain ⟨q, S, hS, hq⟩ := hL'
  obtain ⟨x, hx⟩ := h q S hS
  apply hx
  rw [← hq x]
  simp [L]
