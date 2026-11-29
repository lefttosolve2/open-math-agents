import OMAStatements.S_mo_192308

open Finset

/-- Translation reduces the image to Euler's criterion on the finite field, and a nonsquare
realizes the negative value. -/
theorem OMA.solution : type_of% @OMA.S_mo_192308.main := by
  intro p _ hp2 s
  have prime : p.Prime := Fact.out
  have hp : 2 ≤ p := prime.two_le
  have exponent_pos : (p - 1) / 2 ≠ 0 := by omega
  have charOdd : ringChar (ZMod p) ≠ 2 := by simpa [ZMod.ringChar_zmod_n] using hp2
  have half : (p - 1) / 2 = Fintype.card (ZMod p) / 2 := by
    rw [ZMod.card]
    obtain ⟨k, hk⟩ := prime.odd_of_ne_two hp2
    omega
  have roots : (univ.filter (fun x : ZMod p => (x - s) ^ ((p - 1) / 2) = 0)) = {s} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hx
      by_contra hne
      exact (pow_ne_zero _ (sub_ne_zero.mpr hne)) hx
    · rintro rfl
      simp [zero_pow exponent_pos]
  have values : univ.image (fun x : ZMod p => (x - s) ^ ((p - 1) / 2)) =
      ({0, 1, -1} : Finset (ZMod p)) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, _, rfl⟩ := mem_image.mp hy
      by_cases hz : x - s = 0
      · simp [hz, zero_pow exponent_pos]
      · rw [half]
        simp only [mem_insert, mem_singleton]
        exact Or.inr (FiniteField.pow_dichotomy charOdd hz)
    · intro hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact mem_image.mpr ⟨s, mem_univ _, by simp [zero_pow exponent_pos]⟩
      · exact mem_image.mpr ⟨1 + s, mem_univ _, by simp⟩
      · obtain ⟨z, nz⟩ := FiniteField.exists_nonsquare charOdd
        have hz : z ≠ 0 := by rintro rfl; exact nz IsSquare.zero
        have hneg : z ^ (Fintype.card (ZMod p) / 2) = -1 :=
          (FiniteField.pow_dichotomy charOdd hz).resolve_left
            (fun he => nz ((FiniteField.isSquare_iff charOdd hz).2 he))
        exact mem_image.mpr ⟨z + s, mem_univ _, by rw [add_sub_cancel_right, half, hneg]⟩
  have unequal : (1 : ZMod p) ≠ -1 := (Ring.neg_one_ne_one_of_char_ne_two charOdd).symm
  rw [roots, values]
  simp [Finset.card_insert_of_notMem, unequal]
