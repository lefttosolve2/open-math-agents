import OMAStatements.S_mo_264814
import Mathlib

/-!
Proof of mo-264814:
The pairwise sumset of `{a + d * i | i ≤ n}` equals `{2 * a + d * k | k ≤ 2 * n}`, and since
`d > 0` the map `k ↦ 2 * a + d * k` is injective, giving cardinality `2 * n + 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_264814.main := by
  intro a d n hd
  have himg :
      ((Finset.range (n + 1)).product (Finset.range (n + 1))).image
          (fun ij => (a + d * ij.1) + (a + d * ij.2)) =
        (Finset.range (2 * n + 1)).image (fun k : ℕ => 2 * a + d * (k : ℤ)) := by
    ext x
    simp only [Finset.product_eq_sprod, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Prod.exists]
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
        have hle : n ≤ k := by omega
        rw [Nat.cast_sub hle]
        ring
  have hinj : Function.Injective (fun k : ℕ => 2 * a + d * (k : ℤ)) := by
    intro k₁ k₂ h
    have hmul : d * (k₁ : ℤ) = d * (k₂ : ℤ) := by linarith
    exact Nat.cast_injective (mul_left_cancel₀ hd.ne' hmul)
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_range]
