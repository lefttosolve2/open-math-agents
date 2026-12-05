import OMAStatements.S_arxiv_2105_06985
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_06985.main := by
  intro r L δ T x y _ hLip hδ hT hx0 hy0 hx hy
  have hcx : ContinuousOn x (Set.Icc 0 T) := by
    intro t ht
    exact ((hx t ht.1).continuousWithinAt).mono Set.Icc_subset_Ici_self
  have hcy : ContinuousOn y (Set.Icc 0 T) := by
    intro t ht
    exact ((hy t ht.1).continuousWithinAt).mono Set.Icc_subset_Ici_self
  have key : ∀ t ∈ Set.Icc (0:ℝ) T,
      dist (x t) (y t) ≤ gronwallBound 0 L (0 + δ) (t - 0) := by
    refine dist_le_of_approx_trajectories_ODE_of_mem
      (v := fun t z => Real.sqrt (2 * r t z))
      (s := fun _ => Set.univ) (f' := fun t => Real.sqrt (2 * r t (x t)))
      (g' := fun t => Real.sqrt (2 * r t (y t)) + δ)
      ?_ hcx ?_ ?_ (fun _ _ => trivial) hcy ?_ ?_ (fun _ _ => trivial) ?_
    · intro t ht
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro z w
      have h := hLip t ht.1 t ht.1 z w
      simp only [Real.dist_eq]
      simpa using h
    · intro t ht
      exact (hx t ht.1).mono (Set.Ici_subset_Ici.mpr ht.1)
    · intro t ht
      simp
    · intro t ht
      exact (hy t ht.1).mono (Set.Ici_subset_Ici.mpr ht.1)
    · intro t ht
      simp only [Real.dist_eq, add_sub_cancel_left]
      exact (abs_of_pos hδ).le
    · simp [hx0, hy0]
  have bound : ∀ t ∈ Set.Icc (0:ℝ) T,
      gronwallBound 0 L (0 + δ) (t - 0) ≤ δ * (T + 1) * Real.exp (L * T) := by
    intro t ht
    rw [zero_add, sub_zero]
    obtain ⟨ht0, htT⟩ := ht
    have hL0 : (0:ℝ) ≤ L := L.coe_nonneg
    by_cases hL : (L : ℝ) = 0
    · rw [hL, gronwallBound_K0]
      simp only [zero_add, zero_mul, Real.exp_zero, mul_one]
      nlinarith
    · rw [gronwallBound_of_K_ne_0 hL]
      simp only [zero_mul, zero_add]
      have hLpos : (0:ℝ) < L := lt_of_le_of_ne hL0 (Ne.symm hL)
      have hs : 0 ≤ (L:ℝ) * t := mul_nonneg hL0 ht0
      have h1 : Real.exp (L * t) - 1 ≤ L * t * Real.exp (L * t) := by
        have h2 := Real.add_one_le_exp (-(L * t))
        have h3 : Real.exp (-(L * t)) * Real.exp (L * t) = 1 := by
          rw [← Real.exp_add]; simp
        have hpos := Real.exp_pos (L * t)
        nlinarith
      have h4 : Real.exp (L * t) ≤ Real.exp (L * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT hL0)
      have h5 : δ * t ≤ δ * (T + 1) := by nlinarith
      calc δ / L * (Real.exp (L * t) - 1)
          ≤ δ / L * (L * t * Real.exp (L * t)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = δ * t * Real.exp (L * t) := by field_simp
        _ ≤ δ * (T + 1) * Real.exp (L * T) :=
            mul_le_mul h5 h4 (Real.exp_pos _).le (by positivity)
  apply csSup_le
  · exact ⟨_, Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr hT.le)⟩
  · rintro _ ⟨t, ht, rfl⟩
    have h := key t ht
    rw [Real.dist_eq] at h
    exact h.trans (bound t ht)
