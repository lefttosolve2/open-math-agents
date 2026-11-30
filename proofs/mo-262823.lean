import OMAStatements.S_mo_262823
import Mathlib.Analysis.SpecialFunctions.Pow.Real

-- u⁻¹ = -1+√2 and v⁻¹ = -1-√2, so u = -v⁻¹ and v = -u⁻¹. Under the real embedding √2 ↦ √2,
-- every power of u is positive while v ↦ 1 - √2 < 0.

namespace OMA.P262823

theorem sqrt2_mul : Real.sqrt 2 * Real.sqrt 2 = ((2 : ℤ) : ℝ) := by
  rw [Real.mul_self_sqrt (by norm_num)]
  norm_num

noncomputable def φ : Zsqrtd 2 →+* ℝ := Zsqrtd.lift ⟨Real.sqrt 2, sqrt2_mul⟩

theorem φ_apply (a b : ℤ) : φ ⟨a, b⟩ = a + b * Real.sqrt 2 := by
  simp [φ]

end OMA.P262823

open OMA.P262823 in
theorem OMA.solution : type_of% @OMA.S_mo_262823.main := by
  have e1 : (⟨1, 1⟩ : Zsqrtd 2) * ⟨-1, 1⟩ = 1 := by decide
  have e2 : (⟨1, -1⟩ : Zsqrtd 2) * ⟨-1, -1⟩ = 1 := by decide
  refine ⟨IsUnit.of_mul_eq_one _ e1, IsUnit.of_mul_eq_one _ e2, fun u v hu hv => ⟨?_, ?_⟩⟩
  · intro heq
    have hmem : v ∈ Subgroup.zpowers u := by rw [heq]; exact Subgroup.mem_zpowers v
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hmem
    have h := congrArg (fun w => ((Units.map (φ : Zsqrtd 2 →* ℝ) w : ℝˣ) : ℝ)) hk
    simp only [map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map, MonoidHom.coe_coe] at h
    rw [hu, hv, φ_apply, φ_apply] at h
    have hs : 1 < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpos : (0 : ℝ) < ((1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * Real.sqrt 2 := by
      push_cast; linarith
    have := zpow_pos hpos k
    rw [h] at this
    push_cast at this
    linarith
  · have hui : ((u⁻¹ : (Zsqrtd 2)ˣ) : Zsqrtd 2) = ⟨-1, 1⟩ :=
      Units.inv_eq_of_mul_eq_one_right (by rw [hu]; exact e1)
    have hvi : ((v⁻¹ : (Zsqrtd 2)ˣ) : Zsqrtd 2) = ⟨-1, -1⟩ :=
      Units.inv_eq_of_mul_eq_one_right (by rw [hv]; exact e2)
    have hu' : u = -1 * v⁻¹ := by
      apply Units.ext
      rw [Units.val_mul, Units.val_neg, Units.val_one, hvi, hu]
      decide
    have hv' : v = -1 * u⁻¹ := by
      apply Units.ext
      rw [Units.val_mul, Units.val_neg, Units.val_one, hui, hv]
      decide
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro w hw
      rcases hw with rfl | rfl
      · exact Subgroup.subset_closure (by simp)
      · rw [hu']
        exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
    · rw [Subgroup.closure_le]
      intro w hw
      rcases hw with rfl | rfl
      · exact Subgroup.subset_closure (by simp)
      · rw [hv']
        exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
