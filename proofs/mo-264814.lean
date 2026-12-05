import OMAStatements.S_mo_264814

namespace OMA.P_mo_264814

theorem solution : type_of% @OMA.S_mo_264814.main := by
  intro a d n hd
  have himg :
      (((Finset.range (n + 1)).product (Finset.range (n + 1))).image
        (fun ij => (a + d * ij.1) + (a + d * ij.2))) =
      (Finset.range (2 * n + 1)).image (fun k : ℕ => 2 * a + d * (k : ℤ)) := by
    ext z
    simp only [Finset.product_eq_sprod, Finset.mem_image, Finset.mem_product, Finset.mem_range,
      Prod.exists]
    constructor
    · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
      refine ⟨i + j, by omega, ?_⟩
      push_cast
      ring
    · rintro ⟨k, hk, rfl⟩
      refine ⟨min k n, k - min k n, ⟨by omega, by omega⟩, ?_⟩
      have hsum : ((min k n : ℕ) : ℤ) + ((k - min k n : ℕ) : ℤ) = (k : ℤ) := by
        norm_cast
        omega
      linear_combination d * hsum
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro x y hxy
    have hxy' : d * (x : ℤ) = d * (y : ℤ) := by linarith
    have hcast : (x : ℤ) = (y : ℤ) := mul_left_cancel₀ hd.ne' hxy'
    exact_mod_cast hcast

end OMA.P_mo_264814

theorem OMA.solution : type_of% @OMA.S_mo_264814.main :=
  OMA.P_mo_264814.solution
