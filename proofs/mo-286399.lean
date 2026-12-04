import OMAStatements.S_mo_286399
import Mathlib

open Matrix Filter Topology

noncomputable def OMA.Rz (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos t, -Real.sin t, 0; Real.sin t, Real.cos t, 0; 0, 0, 1]

noncomputable def OMA.Ry (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos t, 0, Real.sin t; 0, 1, 0; -Real.sin t, 0, Real.cos t]

noncomputable def OMA.Rx (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t]

theorem OMA.Rz_mem (t : ℝ) : OMA.Rz t ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.Rz, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]
  · rw [Matrix.det_fin_three]
    simp [OMA.Rz]
    nlinarith [Real.sin_sq_add_cos_sq t]

theorem OMA.Ry_mem (t : ℝ) : OMA.Ry t ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.Ry, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]
  · rw [Matrix.det_fin_three]
    simp [OMA.Ry]
    nlinarith [Real.sin_sq_add_cos_sq t]

theorem OMA.Rx_mem (t : ℝ) : OMA.Rx t ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.Rx, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]
  · rw [Matrix.det_fin_three]
    simp [OMA.Rx]
    nlinarith [Real.sin_sq_add_cos_sq t]

theorem OMA.euler_02 (a b c : ℝ) :
    (OMA.Rz a * OMA.Ry b * OMA.Rz c) 0 2 = Real.cos a * Real.sin b := by
  simp [OMA.Rz, OMA.Ry, Matrix.mul_apply, Fin.sum_univ_three]

theorem OMA.euler_12 (a b c : ℝ) :
    (OMA.Rz a * OMA.Ry b * OMA.Rz c) 1 2 = Real.sin a * Real.sin b := by
  simp [OMA.Rz, OMA.Ry, Matrix.mul_apply, Fin.sum_univ_three]

theorem OMA.solution : type_of% @OMA.S_mo_286399.main := by
  intro Rz Ry euler SO
  have heuler : ∀ a : ℝ × ℝ × ℝ, euler a = OMA.Rz a.1 * OMA.Ry a.2.1 * OMA.Rz a.2.2 :=
    fun a => rfl
  have hmem : ∀ a, euler a ∈ SO := by
    intro a
    show OMA.Rz a.1 * OMA.Ry a.2.1 * OMA.Rz a.2.2 ∈ specialOrthogonalGroup (Fin 3) ℝ
    exact mul_mem (mul_mem (OMA.Rz_mem _) (OMA.Ry_mem _)) (OMA.Rz_mem _)
  refine ⟨hmem, fun R => |1 + R 0 2 ^ 2 - R 1 2 ^ 2|, ?_, fun R _ => abs_nonneg _, ?_, ?_⟩
  · have h02 : Continuous fun R : Matrix (Fin 3) (Fin 3) ℝ => R 0 2 :=
      continuous_id.matrix_elem 0 2
    have h12 : Continuous fun R : Matrix (Fin 3) (Fin 3) ℝ => R 1 2 :=
      continuous_id.matrix_elem 1 2
    fun_prop
  · have hnhds : {a : ℝ × ℝ × ℝ | a.1 ∈ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4)} ∈
        𝓝 (0 : ℝ × ℝ × ℝ) := by
      apply (isOpen_Ioo.preimage continuous_fst).mem_nhds
      simp [Real.pi_pos]
    show ∀ᶠ a in 𝓝 (0 : ℝ × ℝ × ℝ), _ ≤ _
    filter_upwards [hnhds] with a ha
    simp only [Function.comp_apply]
    rw [heuler, heuler, OMA.euler_02, OMA.euler_12, OMA.euler_02, OMA.euler_12]
    have hcos : 0 ≤ Real.cos (2 * a.1) := by
      apply Real.cos_nonneg_of_mem_Icc
      have h1 := ha.1
      have h2 := ha.2
      constructor <;> linarith
    have h1 : 0 ≤ Real.cos a.1 ^ 2 - Real.sin a.1 ^ 2 := by
      have := Real.cos_two_mul a.1
      nlinarith [Real.sin_sq_add_cos_sq a.1]
    have h2 : 1 ≤ 1 + (Real.cos a.1 * Real.sin a.2.1) ^ 2 - (Real.sin a.1 * Real.sin a.2.1) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg (Real.sin a.2.1)) h1]
    calc |1 + (Real.cos (0 : ℝ × ℝ × ℝ).1 * Real.sin (0 : ℝ × ℝ × ℝ).2.1) ^ 2
          - (Real.sin (0 : ℝ × ℝ × ℝ).1 * Real.sin (0 : ℝ × ℝ × ℝ).2.1) ^ 2| = 1 := by simp
      _ ≤ 1 + (Real.cos a.1 * Real.sin a.2.1) ^ 2 - (Real.sin a.1 * Real.sin a.2.1) ^ 2 := h2
      _ ≤ _ := le_abs_self _
  · intro h
    have hc_cont : Continuous OMA.Rx := by
      apply continuous_matrix
      intro i j
      fin_cases i <;> fin_cases j <;> simp [OMA.Rx] <;> fun_prop
    have hc0 : OMA.Rx 0 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [OMA.Rx]
    have hT : Tendsto OMA.Rx (𝓝[>] (0 : ℝ)) (𝓝[SO] 1) :=
      tendsto_nhdsWithin_iff.mpr ⟨(hc_cont.tendsto' 0 1 hc0).mono_left nhdsWithin_le_nhds,
        Filter.Eventually.of_forall OMA.Rx_mem⟩
    have h1 := hT.eventually h
    have h2 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Set.Ioo 0 Real.pi := Ioo_mem_nhdsGT Real.pi_pos
    obtain ⟨θ, hθ1, hθ2⟩ := (h1.and h2).exists
    have hs := Real.sin_pos_of_pos_of_lt_pi hθ2.1 hθ2.2
    have e02 : OMA.Rx θ 0 2 = 0 := by simp [OMA.Rx]
    have e12 : OMA.Rx θ 1 2 = -Real.sin θ := by simp [OMA.Rx]
    simp only [e02, e12] at hθ1
    have h3 : (0 : ℝ) ≤ 1 + 0 ^ 2 - (-Real.sin θ) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
    rw [abs_of_nonneg h3] at hθ1
    simp at hθ1
    nlinarith
