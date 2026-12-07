import OMAReductions.R_oeis_a294205_R1

-- Step oeis-a294205.R1.H1: hypothesis H1 of reduction oeis-a294205.R1
-- Credit: @shayan621993
-- Bits at positions above x + y vanish in both numbers. So distance one means that exactly
-- one bit k differs, and comparing bits gives y = x xor 2^k. Conversely, x xor 2^k differs from
-- x only at k, and k < x + y + 1 because one of the two numbers is at least 2^k.

theorem OMA.solution : OMA.R_oeis_a294205_R1.H1 := by
  intro x y
  unfold OMA.S_oeis_a294205.hammingDist
  have big : ∀ n i : ℕ, n < i → n.testBit i = false := fun n i h =>
    Nat.testBit_eq_false_of_lt (lt_trans h (Nat.lt_two_pow_self))
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨k, hk⟩
    have hmem : ∀ i, (i < x + y + 1 ∧ x.testBit i ≠ y.testBit i) ↔ i = k := by
      intro i
      have := congrArg (i ∈ ·) hk
      simpa [Finset.mem_filter, Finset.mem_range] using this
    refine ⟨k, Nat.eq_of_testBit_eq fun j => ?_⟩
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hj : j = k
    · subst hj
      have h := ((hmem j).2 rfl).2
      simp only [decide_true]
      cases hx : x.testBit j <;> cases hy : y.testBit j <;> simp_all
    · have hne : k ≠ j := fun h => hj h.symm
      simp only [hne, decide_false, Bool.xor_false]
      by_cases hlt : j < x + y + 1
      · by_contra hc
        exact hj ((hmem j).1 ⟨hlt, fun h => hc h.symm⟩)
      · rw [big x j (by omega), big y j (by omega)]
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Nat.testBit_xor,
      Nat.testBit_two_pow]
    constructor
    · rintro ⟨-, h⟩
      by_contra hik
      have : k ≠ i := fun h => hik h.symm
      simp [this] at h
    · rintro rfl
      refine ⟨?_, by simp⟩
      by_contra hlt
      have h1 := big x i (by omega)
      have h2 := big (x ^^^ 2 ^ i) i (by omega)
      rw [Nat.testBit_xor, h1, Nat.testBit_two_pow] at h2
      simp at h2
