import OMAStatements.S_mo_264814
import Mathlib

open OMA.S_mo_264814

theorem OMA.solution : type_of% @OMA.S_mo_264814.main := by
  intro a d n hd
  have key : (((Finset.range (n+1)).product (Finset.range (n+1))).image
      (fun ij => (a+d*ij.1)+(a+d*ij.2))) =
      (Finset.range (2*n+1)).image (fun k : ℕ => 2*a + d*(k:ℤ)) := by
    ext x
    simp only [Finset.product_eq_sprod, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩
      exact ⟨i + j, by omega, by push_cast; ring⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨(min k n, k - min k n), ⟨by omega, by omega⟩, ?_⟩
      have : ((min k n : ℕ) : ℤ) + ((k - min k n : ℕ) : ℤ) = k := by omega
      simp only
      linear_combination d * this
  rw [key, Finset.card_image_of_injective, Finset.card_range]
  intro k1 k2 h
  simp only at h
  have : d * (k1 : ℤ) = d * k2 := by linarith
  exact_mod_cast mul_left_cancel₀ hd.ne' this
