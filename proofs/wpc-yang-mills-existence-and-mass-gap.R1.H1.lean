import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H1: hypothesis H1 of reduction wpc-yang-mills-existence-and-mass-gap.R1
-- Credit: @ryanchard
-- A simple gauge group has 1 ≤ n (1x1 matrices commute, contradicting nonabelian),
-- and the discrete gap/cutoff 1/(k+1), m+1 witness PositiveFiniteMassGap.

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1.H1 := by
  intro h g hs
  have hn : 1 ≤ g.n := by
    by_contra h0
    obtain ⟨⟨X, _, Y, _, hXY⟩, _⟩ := hs
    apply hXY
    have hsub : Subsingleton (Fin (g.n + 1)) := Fin.subsingleton_iff_le_one.mpr (by omega)
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.zero_apply]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro x _
    have h1 : x = i := Subsingleton.elim _ _
    have h2 : j = i := Subsingleton.elim _ _
    subst h1 h2
    ring
  obtain ⟨C, hC, o, ho, T, hT, h1, h2, k, m, hk, hm⟩ := h g hn hs
  exact ⟨C, hC, o, ho, T, hT, h1, h2, 1 / ((k : ℝ) + 1), (m : ℝ) + 1,
    by positivity, by positivity, hk, hm⟩
