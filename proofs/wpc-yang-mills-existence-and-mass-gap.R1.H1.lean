import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H1
-- Credit: @green-notes

open OMA.S_wpc_yang_mills_existence_and_mass_gap

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1.H1 := by
  intro h g hsimple
  have hn : 1 ≤ g.n := by
    by_contra hlt
    have h0 : g.n = 0 := by omega
    obtain ⟨⟨X, _, Y, _, hne⟩, _⟩ := hsimple
    apply hne
    ext i j
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 0 := Fin.ext (by omega)
    subst hi; subst hj
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply]
    refine sub_eq_zero.mpr (Finset.sum_congr rfl fun k _ => ?_)
    have hk : k = 0 := Fin.ext (by omega)
    subst hk
    ring
  obtain ⟨C, hC, order, horder, T, hT, hcurv, hstress, k, m, hk, hm⟩ := h g hn hsimple
  refine ⟨C, hC, order, horder, T, hT, hcurv, hstress,
    1 / ((k : ℝ) + 1), (m : ℝ) + 1, by positivity, by positivity, hk, hm⟩
