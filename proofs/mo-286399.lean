import OMAStatements.S_mo_286399

open Matrix Filter Topology

namespace Mo286399Proof

noncomputable def Rz (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos t, -Real.sin t, 0; Real.sin t, Real.cos t, 0; 0, 0, 1]
noncomputable def Ry (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos t, 0, Real.sin t; 0, 1, 0; -Real.sin t, 0, Real.cos t]
noncomputable def Rx (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t]

lemma Rz_mem (t : ℝ) : Rz t ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  have h := Real.sin_sq_add_cos_sq t
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Rz, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> nlinarith
  · simp [Rz, Matrix.det_fin_three]; nlinarith

lemma Ry_mem (t : ℝ) : Ry t ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  have h := Real.sin_sq_add_cos_sq t
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Ry, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> nlinarith
  · simp [Ry, Matrix.det_fin_three]; nlinarith

lemma Rx_mem (t : ℝ) : Rx t ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  have h := Real.sin_sq_add_cos_sq t
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Rx, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> nlinarith
  · simp [Rx, Matrix.det_fin_three]; nlinarith

noncomputable def F (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  1 - ((M 2 1 - M 1 2) / 2) ^ 2 + 4 * ((M 0 2 - M 2 0) / 2) ^ 2

lemma entry_sq_le (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (i : Fin 3) : M i 0 ^ 2 ≤ 1 ∧ M i 1 ^ 2 ≤ 1 ∧ M i 2 ^ 2 ≤ 1 := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff] at hM
  have h := congrFun (congrFun hM.1 i) i
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.one_apply_eq] at h
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (M i 0), sq_nonneg (M i 1), sq_nonneg (M i 2)]

end Mo286399Proof

open Mo286399Proof

theorem OMA.solution : type_of% @OMA.S_mo_286399.main := by
  intro Rz' Ry' euler SO
  have hRz : Rz' = Rz := rfl
  have hRy : Ry' = Ry := rfl
  refine ⟨fun a => ?_, F, ?_, ?_, ?_, ?_⟩
  · show Rz a.1 * Ry a.2.1 * Rz a.2.2 ∈ specialOrthogonalGroup (Fin 3) ℝ
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Rz_mem _) (Ry_mem _)) (Rz_mem _)
  · unfold F; fun_prop
  · intro M hM
    have h1 := (entry_sq_le M hM 2).2.1
    have h2 := (entry_sq_le M hM 1).2.2
    unfold F
    nlinarith [sq_nonneg ((M 0 2 - M 2 0) / 2), sq_nonneg (M 2 1 + M 1 2)]
  · have hU : {p : ℝ × ℝ × ℝ | |p.1| < 1 ∧ |p.2.2| < 1} ∈ 𝓝 (0 : ℝ × ℝ × ℝ) := by
      have h1 : IsOpen {p : ℝ × ℝ × ℝ | |p.1| < 1 ∧ |p.2.2| < 1} := by
        apply IsOpen.inter
        · exact isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
        · exact isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd))
            continuous_const
      exact h1.mem_nhds (by simp)
    filter_upwards [hU] with p hp
    obtain ⟨a, b, c⟩ := p
    obtain ⟨ha, hc⟩ := hp
    simp only at ha hc
    have hca : 1 / 2 ≤ Real.cos a := by
      have := Real.one_sub_sq_div_two_le_cos (x := a)
      have : a ^ 2 < 1 := by nlinarith [abs_lt.mp ha, sq_abs a]
      linarith
    have hcc : 1 / 2 ≤ Real.cos c := by
      have := Real.one_sub_sq_div_two_le_cos (x := c)
      have : c ^ 2 < 1 := by nlinarith [abs_lt.mp hc, sq_abs c]
      linarith
    have hsa := Real.sin_sq_add_cos_sq a
    have hsc := Real.sin_sq_add_cos_sq c
    simp only [Function.comp, euler, hRz, hRy, F, Rz, Ry, Matrix.mul_apply, Fin.sum_univ_three]
    simp
    nlinarith [sq_nonneg (Real.sin b), sq_nonneg (Real.sin c - Real.sin a),
      sq_nonneg (Real.sin c + Real.sin a), mul_nonneg (sq_nonneg (Real.sin b))
        (show (0 : ℝ) ≤ (Real.cos a + Real.cos c) ^ 2 - (Real.sin c - Real.sin a) ^ 2 / 4 by
          nlinarith [sq_nonneg (Real.sin c + Real.sin a)])]
  · intro h
    have hcont : Continuous Rx := by
      unfold Rx
      refine continuous_pi fun i => continuous_pi fun j => ?_
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop
    have h0 : Rx 0 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Rx, Matrix.one_apply]
    have ht : Tendsto Rx (𝓝[>] (0 : ℝ)) (𝓝[SO] 1) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, Eventually.of_forall fun t => Rx_mem t⟩
      have := hcont.tendsto 0
      rw [h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hev := (ht.eventually h).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))
    obtain ⟨t, ht1, ht2⟩ := hev.exists
    have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht2.1 (by linarith [Real.pi_gt_three, ht2.2])
    have hF1 : F 1 = 1 := by simp [F, Matrix.one_apply]
    have hFt : F (Rx t) = 1 - Real.sin t ^ 2 := by simp [F, Rx]
    rw [hF1, hFt] at ht1
    nlinarith
