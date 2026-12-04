import OMAStatements.S_mo_264814
import Mathlib

-- The sumset of the progression a, a+d, ..., a+nd with itself is
-- {2a + d s : 0 <= s <= 2n}, the injective image of range (2n+1).

theorem OMA.solution : type_of% @OMA.S_mo_264814.main := by
  intro a d n hd
  have hset : ((Finset.range (n+1)).product (Finset.range (n+1))).image
      (fun ij : ℕ × ℕ => (a+d*(ij.1 : ℤ))+(a+d*(ij.2 : ℤ)))
      = (Finset.range (2*n+1)).image (fun s : ℕ => 2 * a + d * (s : ℤ)) := by
    ext x
    simp only [Finset.mem_image, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range,
      Prod.exists]
    constructor
    · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
      refine ⟨i + j, by omega, ?_⟩
      push_cast
      ring
    · rintro ⟨s, hs, rfl⟩
      refine ⟨min s n, s - min s n, ⟨by omega, by omega⟩, ?_⟩
      have h1 : ((s - min s n : ℕ) : ℤ) = (s : ℤ) - ((min s n : ℕ) : ℤ) :=
        Nat.cast_sub (min_le_left s n)
      rw [h1]
      ring
  rw [hset, Finset.card_image_of_injective, Finset.card_range]
  intro s t hst
  have h2 : d * (s : ℤ) = d * (t : ℤ) := by linarith
  exact_mod_cast mul_left_cancel₀ hd.ne' h2
