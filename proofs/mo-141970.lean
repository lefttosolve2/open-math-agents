import OMAStatements.S_mo_141970
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_141970.main := by
  intro n A hS hZ h1
  rw [← hS, vecMul_transpose] at h1
  have P (x : Fin n → ℝ) (hx : 0 ≤ A *ᵥ x) i : 0 ≤ x i := by
    obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ x ⟨i, Finset.mem_univ i⟩
    have s : ∑ j, A k j * (x j - x k) ≤ 0 := Finset.sum_nonpos fun j _ => by
      by_cases h : k = j
      · simp [h]
      · nlinarith [hZ k j h, hk j (Finset.mem_univ j)]
    have h := congrFun h1 k
    have := hx k
    simp only [mulVec, dotProduct, mul_one, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at *
    rw [h] at s
    linarith [hk i (Finset.mem_univ i)]
  have hd : IsUnit A := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hd
    obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr hd
    exact hv0 (funext fun i => le_antisymm (by simpa using P (-v) (by simp [mulVec_neg, hv]) i) (P v (by simp [hv]) i))
  refine ⟨hZ, hd, fun i j => ?_⟩
  simpa using P (A⁻¹ *ᵥ Pi.single j 1) (by rw [mulVec_mulVec, A.mul_nonsing_inv ((isUnit_iff_isUnit_det _).1 hd), one_mulVec]; simp) i
