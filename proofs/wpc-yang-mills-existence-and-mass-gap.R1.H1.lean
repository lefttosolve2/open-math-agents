import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1.H1 := by
  intro hcore g hsimp
  have hgn : 1 ≤ g.n := by
    by_contra hlt
    have hn0 : g.n = 0 := by omega
    obtain ⟨X, _, Y, _, hne⟩ := hsimp.1
    apply hne
    rw [sub_eq_zero]
    ext i j
    have hi : i = (⟨0, by omega⟩ : Fin (g.n + 1)) := Fin.ext (by omega)
    have hj : j = (⟨0, by omega⟩ : Fin (g.n + 1)) := Fin.ext (by omega)
    subst hi hj
    simp only [Matrix.mul_apply]
    have hsum : ∀ f : Fin (g.n + 1) → ℂ, ∑ k : Fin (g.n + 1), f k = f ⟨0, by omega⟩ := by
      intro f
      refine Finset.sum_eq_single (⟨0, by omega⟩ : Fin (g.n + 1)) (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ _) h)
      exact absurd (Fin.ext (by omega)) hb
    rw [hsum, hsum]
    ring
  obtain ⟨C, hC, order, hord, T, hTp, hcurv, hstress, k, m, h0, hne⟩ := hcore g hgn hsimp
  exact ⟨C, hC, order, hord, T, hTp, hcurv, hstress,
    1 / ((k : ℝ) + 1), (m : ℝ) + 1, by positivity, by positivity, h0, hne⟩
