import OMAStatements.S_mo_363166
import Mathlib.Tactic

namespace OMA.P_mo_363166

open OMA.S_mo_363166

lemma main_proof : type_of% @OMA.S_mo_363166.main := by
  intro n d w₁ w₂ am ap vm vp um up hum hup
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hum1 : RatFunc.X * um.fst = 1 := by
    have h := congrArg TrivSqZeroExt.fst hum
    rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_one] at h
    exact h
  have hum2 : RatFunc.X * um.snd + algebraMap ℚ (RatFunc ℚ) am * um.fst = 0 := by
    have h := congrArg TrivSqZeroExt.snd hum
    rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_one] at h
    simpa [smul_eq_mul, add_comm] using h
  have hup1 : -RatFunc.X * up.fst = 1 := by
    have h := congrArg TrivSqZeroExt.fst hup
    rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_one] at h
    exact h
  have hup2 : -RatFunc.X * up.snd + (-algebraMap ℚ (RatFunc ℚ) ap) * up.fst = 0 := by
    have h := congrArg TrivSqZeroExt.snd hup
    rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_one] at h
    simpa [smul_eq_mul, add_comm] using h
  have hum_snd : um.snd = -algebraMap ℚ (RatFunc ℚ) am / RatFunc.X ^ 2 := by
    have h1 : um.fst = 1 / RatFunc.X := eq_one_div_of_mul_eq_one_right hum1
    rw [h1] at hum2
    field_simp [hX] at hum2 ⊢
    linear_combination hum2
  have hup_snd : up.snd = algebraMap ℚ (RatFunc ℚ) ap / RatFunc.X ^ 2 := by
    have h1 : up.fst = -1 / RatFunc.X := by
      field_simp [hX]
      linear_combination -hup1
    rw [h1] at hup2
    field_simp [hX] at hup2 ⊢
    linear_combination -hup2
  have hI1 : equivIntegral vm um = -algebraMap ℚ (RatFunc ℚ) (vm * am) / RatFunc.X ^ 2 := by
    rw [equivIntegral, hum_snd, map_mul]
    ring
  have hI2 : equivIntegral vp up = algebraMap ℚ (RatFunc ℚ) (vp * ap) / RatFunc.X ^ 2 := by
    rw [equivIntegral, hup_snd, map_mul]
    ring
  refine ⟨hI1, hI2, ?_, ?_⟩
  · rw [hI1, hI2, map_sub]
    set S : RatFunc ℚ := ∑ p : Fin n, 1 / ((d p : RatFunc ℚ) * (w₁ p : RatFunc ℚ) * (w₂ p : RatFunc ℚ) * RatFunc.X ^ 2)
    constructor <;> intro h <;> field_simp [hX] at h ⊢ <;> linear_combination -h
  · intro h
    rw [hI1, hI2] at h
    rw [map_sub]
    set S : RatFunc ℚ := ∑ p : Fin n, 1 / ((d p : RatFunc ℚ) * (w₁ p : RatFunc ℚ) * (w₂ p : RatFunc ℚ) * RatFunc.X ^ 2)
    have hS : S = (algebraMap ℚ (RatFunc ℚ) (vm * am) - algebraMap ℚ (RatFunc ℚ) (vp * ap)) / RatFunc.X ^ 2 := by
      field_simp [hX] at h ⊢
      linear_combination -h
    rw [hS, div_eq_zero_iff]
    simp [hX]

end OMA.P_mo_363166

theorem OMA.solution : type_of% @OMA.S_mo_363166.main :=
  OMA.P_mo_363166.main_proof
