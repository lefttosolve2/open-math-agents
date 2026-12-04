import OMAStatements.S_mo_286399

namespace OMA.P_mo_286399

open OMA.S_mo_286399 Matrix Filter
open scoped Topology

theorem solution : type_of% @OMA.S_mo_286399.main := by
  dsimp only
  let Rz := fun t : ℝ => !![Real.cos t, -Real.sin t, 0;
    Real.sin t, Real.cos t, 0; 0, 0, 1]
  let Ry := fun t : ℝ => !![Real.cos t, 0, Real.sin t;
    0, 1, 0; -Real.sin t, 0, Real.cos t]
  let euler := fun a : ℝ × ℝ × ℝ => Rz a.1 * Ry a.2.1 * Rz a.2.2
  let SO := (specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ))
  have hRz_mem : ∀ t : ℝ, Rz t ∈ SO := by
    intro t
    change Rz t ∈ specialOrthogonalGroup (Fin 3) ℝ
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Rz, Matrix.mul_apply, Fin.sum_univ_three] <;>
        nlinarith [Real.sin_sq_add_cos_sq t]
    · simp [Rz, Matrix.det_fin_three]
      nlinarith [Real.sin_sq_add_cos_sq t]
  have hRy_mem : ∀ t : ℝ, Ry t ∈ SO := by
    intro t
    change Ry t ∈ specialOrthogonalGroup (Fin 3) ℝ
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Ry, Matrix.mul_apply, Fin.sum_univ_three] <;>
        nlinarith [Real.sin_sq_add_cos_sq t]
    · simp [Ry, Matrix.det_fin_three]
      nlinarith [Real.sin_sq_add_cos_sq t]
  have heuler_mem : ∀ a : ℝ × ℝ × ℝ, euler a ∈ SO := fun a =>
    (specialOrthogonalGroup (Fin 3) ℝ).mul_mem
      ((specialOrthogonalGroup (Fin 3) ℝ).mul_mem (hRz_mem a.1) (hRy_mem a.2.1))
      (hRz_mem a.2.2)
  refine ⟨heuler_mem, ?_⟩
  -- Explicit continuous nonnegative objective with spurious local min at gimbal lock!
  let f : Matrix (Fin 3) (Fin 3) ℝ → ℝ := fun R => max 0 (1 + |R 0 2| - |R 1 2|)
  have hf_cont : Continuous f := by
    dsimp only [f]
    fun_prop
  have hf_nonneg : ∀ R ∈ SO, 0 ≤ f R := fun _ _ => le_max_left _ _
  have heuler_02 : ∀ a : ℝ × ℝ × ℝ, euler a 0 2 = Real.cos a.1 * Real.sin a.2.1 := by
    intro a
    simp [euler, Rz, Ry]
  have heuler_12 : ∀ a : ℝ × ℝ × ℝ, euler a 1 2 = Real.sin a.1 * Real.sin a.2.1 := by
    intro a
    simp [euler, Rz, Ry]
  have hf_euler0 : (f ∘ euler) 0 = 1 := by
    simp [f, heuler_02, heuler_12]
  have hloc_min : IsLocalMin (f ∘ euler) 0 := by
    rw [IsLocalMin, IsMinFilter]
    have hnbhd : {a : ℝ × ℝ × ℝ | |a.1| < Real.pi / 4} ∈ 𝓝 (0 : ℝ × ℝ × ℝ) := by
      have hopen : IsOpen {a : ℝ × ℝ × ℝ | |a.1| < Real.pi / 4} :=
        isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
      exact hopen.mem_nhds (by simp [Real.pi_pos])
    filter_upwards [hnbhd] with a ha
    rw [hf_euler0]
    change 1 ≤ max 0 (1 + |euler a 0 2| - |euler a 1 2|)
    rw [heuler_02, heuler_12, abs_mul, abs_mul]
    have hsin_le_cos : |Real.sin a.1| ≤ |Real.cos a.1| := by
      have h1 : |a.1| ≤ Real.pi / 4 := le_of_lt ha
      have hcos_pos : 0 ≤ Real.cos |a.1| :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, abs_nonneg a.1], by linarith [Real.pi_pos]⟩
      have hsin_nonneg : 0 ≤ Real.sin |a.1| :=
        Real.sin_nonneg_of_mem_Icc ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
      have hsin_le : Real.sin |a.1| ≤ Real.sin (Real.pi / 4) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, abs_nonneg a.1])
          (by linarith [Real.pi_pos]) h1
      have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos |a.1| :=
        Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h1
      rw [Real.sin_pi_div_four] at hsin_le
      rw [Real.cos_pi_div_four] at hcos_ge
      have habs_sin : |Real.sin a.1| = Real.sin |a.1| := by
        rcases le_total 0 a.1 with h0 | h0
        · rw [abs_of_nonneg h0, abs_of_nonneg (by rwa [abs_of_nonneg h0] at hsin_nonneg)]
        · have hneg : Real.sin a.1 ≤ 0 := by
            rw [abs_of_nonpos h0, Real.sin_neg] at hsin_nonneg
            linarith
          rw [abs_of_nonpos h0, Real.sin_neg, abs_of_nonpos hneg]
      rw [habs_sin, ← Real.cos_abs, abs_of_nonneg hcos_pos]
      linarith
    have hmul_le : |Real.sin a.1| * |Real.sin a.2.1| ≤ |Real.cos a.1| * |Real.sin a.2.1| :=
      mul_le_mul_of_nonneg_right hsin_le_cos (abs_nonneg _)
    exact le_trans (by linarith) (le_max_right _ _)
  have hnot_min : ¬ IsLocalMinOn f SO 1 := by
    intro hmin
    let Rx : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t =>
      !![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t]
    have hRx_mem : ∀ t : ℝ, Rx t ∈ SO := by
      intro t
      change Rx t ∈ specialOrthogonalGroup (Fin 3) ℝ
      rw [Matrix.mem_specialOrthogonalGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [Matrix.mem_unitaryGroup_iff]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Rx, Matrix.mul_apply, Fin.sum_univ_three] <;>
          nlinarith [Real.sin_sq_add_cos_sq t]
      · simp [Rx, Matrix.det_fin_three]
        nlinarith [Real.sin_sq_add_cos_sq t]
    have hRx_cont : Continuous Rx := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      fin_cases i <;> fin_cases j <;> simp [Rx] <;> fun_prop
    have hRx_zero : Rx 0 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Rx]
    have hRx_tend : Tendsto Rx (𝓝[>] (0 : ℝ)) (𝓝[SO] 1) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall hRx_mem⟩
      rw [← hRx_zero]
      exact (hRx_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), f 1 ≤ f (Rx t) := hRx_tend.eventually hmin
    have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < Real.pi / 2 := by
      have h1 : Set.Ioo (0 : ℝ) (Real.pi / 2) ∈ 𝓝[>] (0 : ℝ) :=
        Ioo_mem_nhdsGT (by linarith [Real.pi_pos])
      exact h1
    obtain ⟨t, hle, ht0, htpi⟩ := (hev.and hev_pos).exists
    have hf1 : f 1 = 1 := by simp [f]
    have hfR : f (Rx t) = max 0 (1 - Real.sin t) := by
      have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
      simp [f, Rx, abs_of_pos hsin_pos]
    rw [hf1, hfR] at hle
    have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
    have : max 0 (1 - Real.sin t) < 1 := max_lt zero_lt_one (by linarith)
    linarith
  exact ⟨f, hf_cont, hf_nonneg, hloc_min, hnot_min⟩

end OMA.P_mo_286399

theorem OMA.solution : type_of% @OMA.S_mo_286399.main :=
  OMA.P_mo_286399.solution
