import OMAStatements.S_mo_264814
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_264814.main := by
  intro a d n hd
  have hinj : Function.Injective (fun k : ℕ => 2*a + d*(k:ℤ)) := by
    intro k₁ k₂ h
    have h' : d * (k₁:ℤ) = d * (k₂:ℤ) := by
      simp only at h
      linarith
    exact_mod_cast mul_left_cancel₀ hd.ne' h'
  have key : (((Finset.range (n+1)).product (Finset.range (n+1))).image
      (fun ij : ℕ × ℕ => (a + d*(ij.1:ℤ)) + (a + d*(ij.2:ℤ))))
      = (Finset.range (2*n+1)).image (fun k : ℕ => 2*a + d*(k:ℤ)) := by
    ext z
    simp only [Finset.product_eq_sprod, Finset.mem_image, Finset.mem_product, Finset.mem_range,
      Prod.exists]
    constructor
    · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
      refine ⟨i + j, by omega, ?_⟩
      push_cast
      ring
    · rintro ⟨k, hk, rfl⟩
      by_cases hkn : k ≤ n
      · refine ⟨k, 0, ⟨by omega, by omega⟩, ?_⟩
        push_cast
        ring
      · refine ⟨n, k - n, ⟨by omega, by omega⟩, ?_⟩
        have hk' : ((k - n : ℕ) : ℤ) = (k:ℤ) - (n:ℤ) := by
          have : n ≤ k := by omega
          exact Int.ofNat_sub this
        rw [hk']
        ring
  calc (((Finset.range (n+1)).product (Finset.range (n+1))).image
      (fun ij : ℕ × ℕ => (a + d*(ij.1:ℤ)) + (a + d*(ij.2:ℤ)))).card
      = ((Finset.range (2*n+1)).image (fun k : ℕ => 2*a + d*(k:ℤ))).card := congrArg Finset.card key
    _ = 2*n+1 := by rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
