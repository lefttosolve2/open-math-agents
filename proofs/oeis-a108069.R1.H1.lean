import OMAReductions.R_oeis_a108069_R1

/-!
# Four ordered factorial products at 720

The pairs are (1,6), (3,5), and their reversals. Every larger
coordinate is impossible since 7! > 720. This proves only the
attainment step, not the global upper bound conjectured by Kane.
Source: https://oeis.org/A108069. Credit: @AndrewG179.
-/

set_option maxRecDepth 8000 in
theorem OMA.solution : OMA.R_oeis_a108069_R1.H1 := by
  refine ⟨720, ?_⟩
  unfold OMA.S_oeis_a108069.a
  let f (p : ℕ × ℕ) := p.1.factorial * p.2.factorial = 720
  let box (k : ℕ) := Finset.Icc 1 k ×ˢ Finset.Icc 1 k
  change ((box 720).filter f).card = 4
  have bound {i : ℕ} (hi : i.factorial ≤ 720) : i ≤ 6 := by
    by_contra! h
    have hf := Nat.factorial_le (show 7 ≤ i by omega)
    have hh : (7 : ℕ).factorial = 5040 := by decide
    omega
  have hbox : (box 720).filter f = (box 6).filter f := by
    ext p
    simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, he⟩
      have he' : p.1.factorial * p.2.factorial = 720 := he
      have h1 := Nat.le_mul_of_pos_right p.1.factorial (Nat.factorial_pos p.2)
      have h2 := Nat.le_mul_of_pos_left p.2.factorial (Nat.factorial_pos p.1)
      exact ⟨⟨⟨ha, bound (by omega)⟩, ⟨hb, bound (by omega)⟩⟩, he⟩
    · rintro ⟨⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩, he⟩
      exact ⟨⟨⟨ha, by omega⟩, ⟨hb, by omega⟩⟩, he⟩
  have hsmall : ((box 6).filter f).card = 4 := by decide +kernel
  exact (congrArg Finset.card hbox).trans hsmall
