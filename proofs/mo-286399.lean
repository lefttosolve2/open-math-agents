import OMAStatements.S_mo_286399
import Mathlib

/-!
# Proof of OMA.S_mo_286399.main

We verify that every Z-Y-Z Euler rotation matrix `euler a = Rz a.1 * Ry a.2.1 * Rz a.2.2`
belongs to `SO(3)`, and construct the continuous nonnegative objective
`f R = max 0 (1 + (1 / 2) * Real.sqrt ((R 0 2) ^ 2 + (R 1 2) ^ 2) - R 2 1)`.
Under `euler`, `|(euler a 2 1)| = |sin a.2.1 * sin a.2.2| ≤ (1 / 2) * |sin a.2.1|` for
`|a.2.2| ≤ 1 / 2`, so `f ∘ euler ≥ 1 = (f ∘ euler) 0` near `0`, whereas along X-axis
rotations `Rx t ∈ SO(3)` (`t > 0` small), `f (Rx t) = 1 - (1 / 2) * sin t < 1 = f 1`.
-/

open Matrix

namespace OMA.P_mo_286399

private noncomputable def Rz (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos t, -Real.sin t, 0; Real.sin t, Real.cos t, 0; 0, 0, 1]

private noncomputable def Ry (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos t, 0, Real.sin t; 0, 1, 0; -Real.sin t, 0, Real.cos t]

private noncomputable def Rx (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t]

private lemma Rz_mem_SO (t : ℝ) : Rz t ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Rz, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.cos_sq_add_sin_sq t]
  · simp [Rz, Matrix.det_fin_three]
    nlinarith [Real.cos_sq_add_sin_sq t]

private lemma Ry_mem_SO (t : ℝ) : Ry t ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Ry, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.cos_sq_add_sin_sq t]
  · simp [Ry, Matrix.det_fin_three]
    nlinarith [Real.cos_sq_add_sin_sq t]

private lemma Rx_mem_SO (t : ℝ) : Rx t ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Rx, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.cos_sq_add_sin_sq t]
  · simp [Rx, Matrix.det_fin_three]
    nlinarith [Real.cos_sq_add_sin_sq t]

private noncomputable def obj (R : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  max 0 (1 + (1 / 2) * Real.sqrt ((R 0 2) ^ 2 + (R 1 2) ^ 2) - R 2 1)

end OMA.P_mo_286399

theorem OMA.solution : type_of% @OMA.S_mo_286399.main := by
  intro Rz' Ry' euler SO
  have hRz_eq : Rz' = OMA.P_mo_286399.Rz := rfl
  have hRy_eq : Ry' = OMA.P_mo_286399.Ry := rfl
  have hSO_all : ∀ a, euler a ∈ SO := by
    intro a
    change Rz' a.1 * Ry' a.2.1 * Rz' a.2.2 ∈ specialOrthogonalGroup (Fin 3) ℝ
    rw [hRz_eq, hRy_eq]
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (OMA.P_mo_286399.Rz_mem_SO a.1) (OMA.P_mo_286399.Ry_mem_SO a.2.1))
      (OMA.P_mo_286399.Rz_mem_SO a.2.2)
  refine ⟨hSO_all, OMA.P_mo_286399.obj, ?_, fun R _ => le_max_left 0 _, ?_, ?_⟩
  · unfold OMA.P_mo_286399.obj
    have hentry : ∀ i j : Fin 3, Continuous fun R : Matrix (Fin 3) (Fin 3) ℝ => R i j :=
      fun i j => (continuous_apply j).comp (continuous_apply i)
    exact continuous_const.max
      ((continuous_const.add (continuous_const.mul
        (Real.continuous_sqrt.comp (((hentry 0 2).pow 2).add ((hentry 1 2).pow 2))))).sub
        (hentry 2 1))
  · have heuler0 : euler 0 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [euler, Rz', Ry']
    have hf0 : (OMA.P_mo_286399.obj ∘ euler) 0 = 1 := by
      simp [OMA.P_mo_286399.obj, heuler0]
    rw [IsLocalMin, IsMinFilter, Filter.Eventually, Metric.mem_nhds_iff]
    refine ⟨1 / 2, by norm_num, fun a ha => ?_⟩
    rw [hf0]
    have ha22 : |a.2.2| ≤ 1 / 2 := by
      have h1 : dist a.2 0 ≤ dist a 0 := le_max_right _ _
      have h2 : dist a.2.2 0 ≤ dist a.2 0 := le_max_right _ _
      have hdist : dist a.2.2 0 ≤ dist a 0 := h2.trans h1
      rw [Real.dist_eq, sub_zero] at hdist
      exact hdist.trans ha.le
    have h02 : euler a 0 2 = Real.cos a.1 * Real.sin a.2.1 := by
      simp [euler, Rz', Ry']
    have h12 : euler a 1 2 = Real.sin a.1 * Real.sin a.2.1 := by
      simp [euler, Rz', Ry']
    have h21 : euler a 2 1 = Real.sin a.2.1 * Real.sin a.2.2 := by
      simp [euler, Rz', Ry']
    have hsq : (euler a 0 2) ^ 2 + (euler a 1 2) ^ 2 = (Real.sin a.2.1) ^ 2 := by
      rw [h02, h12]
      calc (Real.cos a.1 * Real.sin a.2.1) ^ 2 + (Real.sin a.1 * Real.sin a.2.1) ^ 2
          = (Real.cos a.1 ^ 2 + Real.sin a.1 ^ 2) * Real.sin a.2.1 ^ 2 := by ring
        _ = Real.sin a.2.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
    have hsqrt : Real.sqrt ((euler a 0 2) ^ 2 + (euler a 1 2) ^ 2) = |Real.sin a.2.1| := by
      rw [hsq, Real.sqrt_sq_eq_abs]
    have hbd : euler a 2 1 ≤ (1 / 2) * |Real.sin a.2.1| := by
      rw [h21]
      calc Real.sin a.2.1 * Real.sin a.2.2
          ≤ |Real.sin a.2.1 * Real.sin a.2.2| := le_abs_self _
        _ = |Real.sin a.2.1| * |Real.sin a.2.2| := abs_mul _ _
        _ ≤ |Real.sin a.2.1| * (1 / 2) :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs.trans ha22) (abs_nonneg _)
        _ = (1 / 2) * |Real.sin a.2.1| := mul_comm _ _
    have hge1 : 1 ≤ 1 + (1 / 2) * Real.sqrt ((euler a 0 2) ^ 2 + (euler a 1 2) ^ 2) - euler a 2 1 := by
      rw [hsqrt]
      linarith
    exact le_trans hge1 (le_max_right 0 _)
  · intro hmin
    have hcont : Continuous OMA.P_mo_286399.Rx := by
      refine continuous_matrix fun i j => ?_
      fin_cases i <;> fin_cases j <;>
        simp [OMA.P_mo_286399.Rx] <;>
        fun_prop
    have hRx0 : OMA.P_mo_286399.Rx 0 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [OMA.P_mo_286399.Rx]
    have htend : Filter.Tendsto OMA.P_mo_286399.Rx (nhds 0) (nhdsWithin 1 SO) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa [hRx0] using hcont.tendsto 0
      · exact Filter.Eventually.of_forall OMA.P_mo_286399.Rx_mem_SO
    have hev : ∀ᶠ t : ℝ in nhds 0, OMA.P_mo_286399.obj 1 ≤ OMA.P_mo_286399.obj (OMA.P_mo_286399.Rx t) :=
      htend.eventually hmin
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hle⟩ := hev
    let t : ℝ := min (δ / 2) 1
    have htpos : 0 < t := lt_min (half_pos hδ) zero_lt_one
    have htdist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos htpos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hsin_pos : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi htpos (lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.two_le_pi]))
    have hsin_le : Real.sin t ≤ 1 := Real.sin_le_one t
    have hf1 : OMA.P_mo_286399.obj 1 = 1 := by simp [OMA.P_mo_286399.obj]
    have hfR : OMA.P_mo_286399.obj (OMA.P_mo_286399.Rx t) = max 0 (1 - (1 / 2) * Real.sin t) := by
      have h02 : OMA.P_mo_286399.Rx t 0 2 = 0 := by simp [OMA.P_mo_286399.Rx]
      have h12 : OMA.P_mo_286399.Rx t 1 2 = -Real.sin t := by simp [OMA.P_mo_286399.Rx]
      have h21 : OMA.P_mo_286399.Rx t 2 1 = Real.sin t := by simp [OMA.P_mo_286399.Rx]
      have hsq : (0 : ℝ) ^ 2 + (-Real.sin t) ^ 2 = (Real.sin t) ^ 2 := by ring
      unfold OMA.P_mo_286399.obj
      rw [h02, h12, h21, hsq, Real.sqrt_sq hsin_pos.le]
      congr 1
      ring
    have hval := hle htdist
    rw [hf1, hfR] at hval
    have hlt1 : max (0 : ℝ) (1 - (1 / 2) * Real.sin t) < 1 :=
      max_lt zero_lt_one (by linarith)
    linarith
