import OMAStatements.S_mo_450807
open OMA.S_mo_450807
namespace OMAAux_S_mo_450807

theorem main_aux :
    (∀ f : ℝ →ₗ[ℚ] ℝ, Monotone f → ∀ x : ℝ, f x = x * f 1) ∧
    (∃ f g : ℝ →ₗ[ℚ] ℝ, (∀ q : ℚ, f (q : ℝ) = g (q : ℝ)) ∧
      f (Real.sqrt 2) ≠ g (Real.sqrt 2))  := by
  refine ⟨fun f hf x => ?_, ?_⟩
  · have hq : ∀ q : ℚ, f (q : ℝ) = (q : ℝ) * f 1 := by
      intro q
      have : (q : ℝ) = q • (1 : ℝ) := by rw [Rat.smul_def, mul_one]
      rw [this, map_smul, Rat.smul_def, Rat.smul_def, mul_one]
    have h1 : 0 ≤ f 1 := by
      have := hf (zero_le_one : (0 : ℝ) ≤ 1)
      rwa [map_zero] at this
    have key : ∀ ε : ℝ, 0 < ε → |f x - x * f 1| ≤ ε := by
      intro ε hε
      set δ := ε / (f 1 + 1) with hδ
      have hδ0 : 0 < δ := div_pos hε (by linarith)
      have hδ1 : δ * f 1 ≤ ε := by
        rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
      obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x - δ < x by linarith)
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show x < x + δ by linarith)
      have l1 := hf ha2.le
      have l2 := hf hb1.le
      rw [hq] at l1 l2
      have m1 : (x - δ) * f 1 ≤ (a : ℝ) * f 1 := mul_le_mul_of_nonneg_right ha1.le h1
      have m2 : (b : ℝ) * f 1 ≤ (x + δ) * f 1 := mul_le_mul_of_nonneg_right hb2.le h1
      rw [abs_le]
      constructor <;> nlinarith
    have : |f x - x * f 1| ≤ 0 :=
      le_of_forall_pos_le_add fun ε hε => by simpa using key ε hε
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  · have hs : Real.sqrt 2 ∉ Submodule.span ℚ ({1} : Set ℝ) := by
      intro h
      obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 h
      rw [Rat.smul_def, mul_one] at hq
      exact irrational_sqrt_two ⟨q, hq⟩
    obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hs inferInstance
    have h1 : φ 1 = 0 := by
      have : φ 1 ∈ Submodule.map φ (Submodule.span ℚ ({1} : Set ℝ)) :=
        Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self 1)
      rwa [hmap, Submodule.mem_bot] at this
    refine ⟨0, (Algebra.linearMap ℚ ℝ).comp φ, fun q => ?_, ?_⟩
    · have : (q : ℝ) = q • (1 : ℝ) := by rw [Rat.smul_def, mul_one]
      rw [LinearMap.zero_apply, LinearMap.comp_apply, this, map_smul, h1, smul_zero, map_zero]
    · rw [LinearMap.zero_apply, LinearMap.comp_apply]
      intro h
      exact hφ ((map_eq_zero (algebraMap ℚ ℝ)).1 h.symm)
end OMAAux_S_mo_450807

theorem OMA.solution : type_of% @OMA.S_mo_450807.main := by exact @OMAAux_S_mo_450807.main_aux
