import OMAReductions.R_oeis_a108069_R1

-- Step oeis-a108069.R1.H1: hypothesis H1 of reduction oeis-a108069.R1
-- Credit: @DataCraftsmanAU
-- a 720 = 4: the pairs (1,6), (6,1), (3,5), (5,3). A pair with i! j! = 720 has i, j < 7
-- because 7! > 720, so the filter over [1, 720]^2 equals the filter over [1, 6]^2.

open OMA.S_oeis_a108069

theorem OMA.solution : OMA.R_oeis_a108069_R1.H1 := by
  refine ⟨720, ?_⟩
  have small : ∀ i j : ℕ, Nat.factorial i * Nat.factorial j = 720 → i < 7 := by
    intro i j h
    by_contra hc
    have h7 : Nat.factorial 7 ≤ Nat.factorial i := Nat.factorial_le (by omega)
    have hm : Nat.factorial 7 * 1 ≤ Nat.factorial i * Nat.factorial j :=
      Nat.mul_le_mul h7 (Nat.factorial_pos j)
    rw [h] at hm
    exact absurd hm (by decide)
  have key : ((Finset.Icc 1 720 ×ˢ Finset.Icc 1 720).filter
      (fun p : ℕ × ℕ => Nat.factorial p.1 * Nat.factorial p.2 = 720)) =
      ((Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter
      (fun p : ℕ × ℕ => Nat.factorial p.1 * Nat.factorial p.2 = 720)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hi1, -⟩, ⟨hj1, -⟩⟩, h⟩
      have hi := small i j h
      have hj := small j i (by rw [mul_comm]; exact h)
      exact ⟨⟨⟨hi1, by omega⟩, ⟨hj1, by omega⟩⟩, h⟩
    · rintro ⟨⟨⟨hi1, hi⟩, ⟨hj1, hj⟩⟩, h⟩
      exact ⟨⟨⟨hi1, by omega⟩, ⟨hj1, by omega⟩⟩, h⟩
  unfold a
  rw [key]
  decide +kernel
