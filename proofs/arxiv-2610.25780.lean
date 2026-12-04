import OMAStatements.S_arxiv_2610_25780

open OMA.S_arxiv_2610_25780

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_25780.main := by
  intro d N _ T hT A _ _ heven hsymm hradial s _ _ z hode
  have hM_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => ∑ i : Fin N, z u i) 0 (Set.Icc 0 T) t := by
    intro t ht
    have hsum : HasDerivWithinAt (fun u => ∑ i : Fin N, z u i)
        (∑ i : Fin N, force A (s t) (z t) i) (Set.Icc 0 T) t :=
      HasDerivWithinAt.fun_sum fun i _ => hode t ht i
    have hzero : ∑ i : Fin N, force A (s t) (z t) i = 0 := by
      unfold force
      rw [← Finset.smul_sum]
      suffices hS : ∑ i : Fin N, ∑ j : Fin N, A (z t i - z t j) (s t (z t i) - s t (z t j)) = 0 by
        rw [hS, smul_zero]
      set S : Velocity d := ∑ i : Fin N, ∑ j : Fin N, A (z t i - z t j) (s t (z t i) - s t (z t j))
      have hneg : S = -S := by
        calc S = ∑ j : Fin N, ∑ i : Fin N, A (z t i - z t j) (s t (z t i) - s t (z t j)) :=
              Finset.sum_comm
          _ = ∑ i : Fin N, ∑ j : Fin N, A (z t j - z t i) (s t (z t j) - s t (z t i)) := rfl
          _ = ∑ i : Fin N, ∑ j : Fin N, -A (z t i - z t j) (s t (z t i) - s t (z t j)) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              have h1 : z t j - z t i = -(z t i - z t j) := by abel
              have h2 : s t (z t j) - s t (z t i) = -(s t (z t i) - s t (z t j)) := by abel
              rw [h1, h2, heven, map_neg]
          _ = -S := by simp [S, Finset.sum_neg_distrib]
      have h2S : (2 : ℝ) • S = 0 := by
        rw [two_smul]
        nth_rw 2 [hneg]
        exact add_neg_cancel S
      exact (smul_eq_zero.mp h2S).resolve_left two_ne_zero
    rwa [hzero] at hsum
  have hE_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (fun u => ∑ i : Fin N, ‖z u i‖ ^ 2) 0 (Set.Icc 0 T) t := by
    intro t ht
    have hterm : ∀ i : Fin N, HasDerivWithinAt (fun u => ‖z u i‖ ^ 2)
        (2 * inner ℝ (z t i) (force A (s t) (z t) i)) (Set.Icc 0 T) t := by
      intro i
      have hinner : HasDerivWithinAt (fun u => inner ℝ (z u i) (z u i))
          (inner ℝ (z t i) (force A (s t) (z t) i) + inner ℝ (force A (s t) (z t) i) (z t i))
          (Set.Icc 0 T) t :=
        (hode t ht i).inner ℝ (hode t ht i)
      have heq_fn : (fun u => ‖z u i‖ ^ 2) = fun u => inner ℝ (z u i) (z u i) := by
        funext u
        exact (real_inner_self_eq_norm_sq (z u i)).symm
      rw [heq_fn]
      convert hinner using 1
      rw [real_inner_comm (force A (s t) (z t) i) (z t i)]
      ring
    have hsum : HasDerivWithinAt (fun u => ∑ i : Fin N, ‖z u i‖ ^ 2)
        (∑ i : Fin N, 2 * inner ℝ (z t i) (force A (s t) (z t) i)) (Set.Icc 0 T) t :=
      HasDerivWithinAt.fun_sum fun i _ => hterm i
    have hzero : ∑ i : Fin N, 2 * inner ℝ (z t i) (force A (s t) (z t) i) = 0 := by
      have hpull : ∑ i : Fin N, 2 * inner ℝ (z t i) (force A (s t) (z t) i) =
          2 * (-(N : ℝ)⁻¹) * ∑ i : Fin N, ∑ j : Fin N,
            inner ℝ (z t i) (A (z t i - z t j) (s t (z t i) - s t (z t j))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold force
        rw [inner_smul_right, inner_sum]
        ring
      rw [hpull]
      suffices hS : ∑ i : Fin N, ∑ j : Fin N,
          inner ℝ (z t i) (A (z t i - z t j) (s t (z t i) - s t (z t j))) = 0 by
        rw [hS, mul_zero]
      set S : ℝ := ∑ i : Fin N, ∑ j : Fin N,
        inner ℝ (z t i) (A (z t i - z t j) (s t (z t i) - s t (z t j)))
      have hswap : S = ∑ i : Fin N, ∑ j : Fin N,
          -(inner ℝ (z t j) (A (z t i - z t j) (s t (z t i) - s t (z t j)))) := by
        calc S = ∑ j : Fin N, ∑ i : Fin N,
              inner ℝ (z t i) (A (z t i - z t j) (s t (z t i) - s t (z t j))) := Finset.sum_comm
          _ = ∑ i : Fin N, ∑ j : Fin N,
              inner ℝ (z t j) (A (z t j - z t i) (s t (z t j) - s t (z t i))) := rfl
          _ = ∑ i : Fin N, ∑ j : Fin N,
              -(inner ℝ (z t j) (A (z t i - z t j) (s t (z t i) - s t (z t j)))) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              have h1 : z t j - z t i = -(z t i - z t j) := by abel
              have h2 : s t (z t j) - s t (z t i) = -(s t (z t i) - s t (z t j)) := by abel
              rw [h1, h2, heven, map_neg, inner_neg_right]
      have h2S : S + S = 0 := by
        nth_rw 2 [hswap]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← sub_eq_add_neg, ← inner_sub_left, hsymm, hradial, inner_zero_left]
      linarith
    rwa [hzero] at hsum
  have hM_const : ∀ t ∈ Set.Icc (0 : ℝ) T, (∑ i : Fin N, z t i) = ∑ i : Fin N, z 0 i := by
    have hdiff : DifferentiableOn ℝ (fun u => ∑ i : Fin N, z u i) (Set.Icc 0 T) :=
      fun u hu => (hM_deriv u hu).differentiableWithinAt
    have hf0 : ∀ u ∈ Set.Icc (0 : ℝ) T,
        fderivWithin ℝ (fun v => ∑ i : Fin N, z v i) (Set.Icc 0 T) u = 0 := fun u hu => by
      rw [(hM_deriv u hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hT u hu)]
      ext; simp
    intro t ht
    exact (convex_Icc (0 : ℝ) T).is_const_of_fderivWithin_eq_zero hdiff hf0 ht ⟨le_rfl, hT.le⟩
  have hE_const : ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∑ i : Fin N, ‖z t i‖ ^ 2) = ∑ i : Fin N, ‖z 0 i‖ ^ 2 := by
    have hdiff : DifferentiableOn ℝ (fun u => ∑ i : Fin N, ‖z u i‖ ^ 2) (Set.Icc 0 T) :=
      fun u hu => (hE_deriv u hu).differentiableWithinAt
    have hf0 : ∀ u ∈ Set.Icc (0 : ℝ) T,
        fderivWithin ℝ (fun v => ∑ i : Fin N, ‖z v i‖ ^ 2) (Set.Icc 0 T) u = 0 := fun u hu => by
      rw [(hE_deriv u hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hT u hu)]
      ext; simp
    intro t ht
    exact (convex_Icc (0 : ℝ) T).is_const_of_fderivWithin_eq_zero hdiff hf0 ht ⟨le_rfl, hT.le⟩
  intro t ht
  exact ⟨congrArg ((N : ℝ)⁻¹ • ·) (hM_const t ht), congrArg ((N : ℝ)⁻¹ * ·) (hE_const t ht)⟩
