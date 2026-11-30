import OMAReductions.R_oeis_a108068_R1

-- Step oeis-a108068.R1.H1: hypothesis H1 of reduction oeis-a108068.R1
-- Credit: @DataCraftsmanAU
-- a 720 = 6: the pairs (0,6), (1,6), (6,0), (6,1), (3,5), (5,3). A pair with i! j! = 720 has
-- i, j < 7 because 7! > 720, so the filter over [0, 720]^2 equals the filter over [0, 6]^2,
-- which the kernel counts.

open OMA.S_oeis_a108068

theorem OMA.solution : OMA.R_oeis_a108068_R1.H1 := by
  refine ⟨720, ?_⟩
  have small : ∀ i j : ℕ, Nat.factorial i * Nat.factorial j = 720 → i < 7 := by
    intro i j h
    by_contra hc
    have h7 : Nat.factorial 7 ≤ Nat.factorial i := Nat.factorial_le (by omega)
    have hm : Nat.factorial 7 * 1 ≤ Nat.factorial i * Nat.factorial j :=
      Nat.mul_le_mul h7 (Nat.factorial_pos j)
    rw [h] at hm
    exact absurd hm (by decide)
  have key : ((Finset.range (720 + 1) ×ˢ Finset.range (720 + 1)).filter
      (fun p : ℕ × ℕ => Nat.factorial p.1 * Nat.factorial p.2 = 720)) =
      ((Finset.range 7 ×ˢ Finset.range 7).filter
      (fun p : ℕ × ℕ => Nat.factorial p.1 * Nat.factorial p.2 = 720)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨⟨small i j h, small j i (by rw [mul_comm]; exact h)⟩, h⟩
    · rintro ⟨⟨hi, hj⟩, h⟩
      exact ⟨⟨by omega, by omega⟩, h⟩
  unfold a
  rw [key]
  decide +kernel
