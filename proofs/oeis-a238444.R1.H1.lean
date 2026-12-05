import OMAReductions.R_oeis_a238444_R1

theorem OMA.solution : OMA.R_oeis_a238444_R1.H1 := by
  intro p hp h5
  haveI : Fact p.Prime := ⟨hp⟩
  have W : (((p - 1).factorial : ℕ) : ZMod p) = -1 := ZMod.wilsons_lemma p
  have crit : ∀ i, i ≤ p - 2 →
      (p ∣ i.factorial + (p - 1).factorial / i.factorial ↔
        ((i.factorial : ZMod p) = 1 ∨ (i.factorial : ZMod p) = -1)) := by
    intro i hi
    have d : i.factorial ∣ (p - 1).factorial := Nat.factorial_dvd_factorial (by omega)
    have m : (((p - 1).factorial / i.factorial : ℕ) : ZMod p) * (i.factorial : ZMod p) = -1 := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel d, W]
    have nz : (i.factorial : ZMod p) ≠ 0 := by
      intro z
      rw [z, mul_zero] at m
      exact one_ne_zero (neg_eq_zero.1 m.symm)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ← sq_eq_one_iff]
    constructor
    · intro h
      have h' : (((p - 1).factorial / i.factorial : ℕ) : ZMod p) = -(i.factorial : ZMod p) :=
        eq_neg_of_add_eq_zero_right h
      rw [h', neg_mul] at m
      rw [sq]
      exact neg_injective m
    · intro h
      have : ((i.factorial : ZMod p) + (((p - 1).factorial / i.factorial : ℕ) : ZMod p))
          * (i.factorial : ZMod p) = 0 := by
        rw [add_mul, m, ← sq, h]
        ring
      exact (mul_eq_zero.1 this).resolve_right nz
  have one : (((1 : ℕ).factorial : ℕ) : ZMod p) = 1 := by
    rw [Nat.factorial_one, Nat.cast_one]
  have last : (((p - 2).factorial : ℕ) : ZMod p) = 1 := by
    have e : (p - 1).factorial = (p - 1) * (p - 2).factorial := by
      obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by omega⟩
      rfl
    rw [e, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, zero_sub,
      Nat.cast_one, neg_one_mul] at W
    exact neg_injective W
  unfold OMA.S_oeis_a238444.count
  have f : (Finset.Icc 1 (p - 2)).filter
        (fun i => p ∣ i.factorial + (p - 1).factorial / i.factorial)
      = insert 1 (insert (p - 2) ((Finset.Icc 2 (p - 3)).filter
        (fun i => (i.factorial : ZMod p) = 1 ∨ (i.factorial : ZMod p) = -1))) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      by_cases x : i = 1
      · exact Or.inl x
      by_cases y : i = p - 2
      · exact Or.inr (Or.inl y)
      exact Or.inr (Or.inr ⟨⟨by omega, by omega⟩, (crit i b).1 c⟩)
    · rintro (rfl | rfl | ⟨⟨a, b⟩, c⟩)
      · exact ⟨⟨le_rfl, by omega⟩, (crit 1 (by omega)).2 (Or.inl one)⟩
      · exact ⟨⟨by omega, le_rfl⟩, (crit _ le_rfl).2 (Or.inl last)⟩
      · exact ⟨⟨by omega, by omega⟩, (crit i (by omega)).2 c⟩
  rw [f, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
  · omega
  · simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    omega
