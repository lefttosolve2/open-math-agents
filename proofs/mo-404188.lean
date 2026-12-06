import OMAStatements.S_mo_404188

-- Credit: @JoakimMunkhammar
-- The constant-coefficient argument is due to @t1c1.
open MeasureTheory OMA.S_mo_404188

theorem OMA.solution : type_of% @OMA.S_mo_404188.main := by
  intro d _ _ z hz
  apply measure_mono_null _ (Measure.pi_hyperplane _ (0 : Fin (d+1)) (0 : ℝ))
  rintro c ⟨hc, hn, hm⟩
  have h : poly d c 0 = c 0 := by simp [poly, Fin.sum_univ_succ]
  change c 0 = 0
  apply le_antisymm _ (h ▸ hn 0)
  by_contra! hpos
  have bound : mf d c ≤ ((poly d c 0 : ℝ) : EReal) := iInf₂_le 0 (h ▸ hpos)
  rw [h] at bound
  exact (not_lt_of_ge ((EReal.coe_le_coe_iff.mpr ((hc 0).2.trans hz)).trans' bound)) hm
