import OMAStatements.S_mo_286399
import Mathlib

open Matrix in
theorem X1 (t : ℝ) : (!![Real.cos t, -Real.sin t, 0; Real.sin t, Real.cos t, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  have h := Real.sin_sq_add_cos_sq t
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith
  · simp [Matrix.det_fin_three]; nlinarith

open Matrix in
theorem X2 (t : ℝ) : (!![Real.cos t, 0, Real.sin t; 0, 1, 0; -Real.sin t, 0, Real.cos t] : Matrix (Fin 3) (Fin 3) ℝ) ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  have h := Real.sin_sq_add_cos_sq t
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith
  · simp [Matrix.det_fin_three]; nlinarith

open Matrix in
theorem X3 (t : ℝ) : (!![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t] : Matrix (Fin 3) (Fin 3) ℝ) ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  have h := Real.sin_sq_add_cos_sq t
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith
  · simp [Matrix.det_fin_three]; nlinarith

theorem X4 : Filter.Tendsto (fun t : ℝ => (!![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t] : Matrix (Fin 3) (Fin 3) ℝ)) (nhds 0) (nhds 1) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
  all_goals first
    | exact tendsto_const_nhds
    | (have := (Real.continuous_cos.tendsto 0); simpa using this)
    | (have := (Real.continuous_sin.tendsto 0); simpa using this)
    | (have := (Real.continuous_sin.tendsto 0).neg; simpa using this)

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_286399.main := by
  intro Rz Ry euler SO
  refine ⟨?_, ?_⟩
  · intro a
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (X1 _) (X2 _)) (X1 _)
  refine ⟨fun R => 1 + R 0 2 ^ 2 - R 1 2 ^ 2, by fun_prop, ?_, ?_, ?_⟩
  · intro R hR
    have h1 : R ∈ orthogonalGroup (Fin 3) ℝ := (mem_specialOrthogonalGroup_iff.mp hR).1
    rw [mem_orthogonalGroup_iff] at h1
    have h2 := congrFun (congrFun h1 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h2
    nlinarith [sq_nonneg (R 0 2), sq_nonneg (R 1 0), sq_nonneg (R 1 1), sq_nonneg (R 1 2)]
  · have hc : ∀ᶠ a : ℝ × ℝ × ℝ in nhds 0, 0 < Real.cos a.1 ^ 2 - Real.sin a.1 ^ 2 := by
      have : Continuous fun a : ℝ × ℝ × ℝ => Real.cos a.1 ^ 2 - Real.sin a.1 ^ 2 := by fun_prop
      have h := this.tendsto 0
      simp at h
      exact h.eventually (lt_mem_nhds one_pos)
    filter_upwards [hc] with a ha
    simp [euler, Rz, Ry, Function.comp, Matrix.mul_apply, Fin.sum_univ_three]
    nlinarith [mul_nonneg (sq_nonneg (Real.sin a.2.1)) ha.le]
  · intro h
    have hT : Filter.Tendsto (fun t : ℝ => (!![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t] : Matrix (Fin 3) (Fin 3) ℝ)) (nhdsWithin 0 (Set.Ioo 0 1)) (nhdsWithin 1 SO) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨X4.mono_left nhdsWithin_le_nhds, Filter.Eventually.of_forall fun t => X3 t⟩
    have h2 := hT.eventually h
    have h3 : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioo 0 1), t ∈ Set.Ioo 0 1 := self_mem_nhdsWithin
    have hne : (nhdsWithin (0:ℝ) (Set.Ioo 0 1)).NeBot := by
      apply mem_closure_iff_nhdsWithin_neBot.mp
      rw [closure_Ioo (by norm_num)]; simp
    obtain ⟨t, ht, ht2⟩ := (h2.and h3).exists
    have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht2.1 (by linarith [ht2.2, Real.pi_gt_three])
    simp at ht
    nlinarith
