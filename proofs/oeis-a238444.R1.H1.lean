import OMAReductions.R_oeis_a238444_R1

-- Step oeis-a238444.R1.H1
/-! Wilson: `i! * ((p-1)!/i!) ≡ -1`, so `p ∣ i! + (p-1)!/i!` iff `(i!)^2 ≡ 1` iff `i! ≡ ±1 (mod p)`; the ends
`i = 1` and `i = p - 2` (where `(p-2)! ≡ 1`) always count. -/
open OMA.S_oeis_a238444

theorem OMA.solution : OMA.R_oeis_a238444_R1.H1 := by
  intro p hp h5
  have := Fact.mk hp
  have key : ∀ i, i ≤ p - 1 → (p ∣ i.factorial + (p - 1).factorial / i.factorial ↔
      ((i.factorial : ZMod p) = 1 ∨ (i.factorial : ZMod p) = -1)) := by
    intro i hi
    have hdvd : i.factorial ∣ (p - 1).factorial := Nat.factorial_dvd_factorial hi
    have hmul : (i.factorial : ZMod p) * (((p - 1).factorial / i.factorial : ℕ) : ZMod p) = -1 := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd, ZMod.wilsons_lemma]
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add]
    generalize (((p - 1).factorial / i.factorial : ℕ) : ZMod p) = y at hmul ⊢
    generalize (i.factorial : ZMod p) = x at hmul ⊢
    constructor
    · intro hs
      have hy : y = -x := by linear_combination hs
      rw [hy] at hmul
      exact mul_self_eq_one_iff.mp (by linear_combination -hmul)
    · rintro (rfl | rfl)
      · linear_combination hmul
      · linear_combination -hmul
  have hQ2 : ((p - 2).factorial : ZMod p) = 1 := by
    have hw := ZMod.wilsons_lemma (p := p)
    have hp1 : p - 1 = (p - 2) + 1 := by omega
    rw [hp1, Nat.factorial_succ, Nat.cast_mul] at hw
    have hc : (((p - 2 + 1 : ℕ)) : ZMod p) = -1 := by
      rw [← hp1, Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self]; simp
    rw [hc] at hw
    linear_combination -hw
  have hcount : count p = ((Finset.Icc 1 (p - 2)).filter
      (fun i => (i.factorial : ZMod p) = 1 ∨ (i.factorial : ZMod p) = -1)).card := by
    unfold count
    congr 1
    apply Finset.filter_congr
    intro i hi
    exact key i (by simp only [Finset.mem_Icc] at hi; omega)
  have hsplit : (Finset.Icc 1 (p - 2)).filter
      (fun i => (i.factorial : ZMod p) = 1 ∨ (i.factorial : ZMod p) = -1) =
      insert 1 (insert (p - 2) ((Finset.Icc 2 (p - 3)).filter
        (fun i => (i.factorial : ZMod p) = 1 ∨ (i.factorial : ZMod p) = -1))) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨h1, h2⟩, hq⟩
      by_cases hi1 : i = 1
      · exact Or.inl hi1
      · by_cases hi2 : i = p - 2
        · exact Or.inr (Or.inl hi2)
        · exact Or.inr (Or.inr ⟨⟨by omega, by omega⟩, hq⟩)
    · rintro (rfl | rfl | ⟨⟨h1, h2⟩, hq⟩)
      · exact ⟨⟨le_refl _, by omega⟩, Or.inl (by simp)⟩
      · exact ⟨⟨by omega, le_refl _⟩, Or.inl hQ2⟩
      · exact ⟨⟨by omega, by omega⟩, hq⟩
  rw [hcount, hsplit, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
  · omega
  · simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]; omega
