import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1_H3_R1_H2_R1

-- Cancel the squarefree denominator and strip the power of two.
-- The odd part of the reduced numerator must be paid for by c.
def H1 : Prop :=
  ∀ x u v c a d : ℕ, 0 < x → 0 < u → 0 < v → 0 < d →
    x * d * u = c * 2^a * v → 2^a ≤ 2 * d * x →
    let m := x * u / Nat.gcd (x * u) v
    m / 2^(m.factorization 2) ≤ c ∧ u ≤ 2 * c * v

-- At large cyclotomic indices, every shifted-prime product has either
-- large relative size or a large odd part after denominator cancellation.
def H2 : Prop :=
  ∀ k T : ℕ, ∃ B : ℕ, ∀ p : ℕ, p.Prime → Odd p → B < p →
    let x := (2^((2^k)*p) + 1) / (2^(2^k : ℕ) + 1)
    Squarefree x → ∀ s : Finset ℕ,
      (∀ q ∈ s, Nat.Prime q ∧ 3 ≤ q) →
      let u := ∏ q ∈ s, (1+q)
      let v := s.prod id
      let m := x * u / Nat.gcd (x * u) v
      T * v < u ∨ T < m / 2^(m.factorization 2)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1_H3_R1.H2 := by
  intro cancel growth c _ _ k
  obtain ⟨B, hB⟩ := growth k (2*c)
  refine ⟨B, ?_⟩
  intro p hp ho
  dsimp only
  intro hsq s a d hd hs heq hsize
  by_contra! hlarge
  have hx : 0 < ((2^((2^k)*p) + 1) / (2^(2^k : ℕ) + 1)) := by
    apply Nat.div_pos _ (by positivity)
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_right _ ho.pos)) 1
  have hu : 0 < ∏ q ∈ s, (1+q) := Finset.prod_pos fun q _ => by omega
  have hv : 0 < s.prod id := Finset.prod_pos fun q hq => (hs q hq).1.pos
  obtain ⟨hm, hr⟩ := cancel _ _ _ c a d hx hu hv hd heq hsize
  rcases hB p hp ho hlarge hsq s hs with h | h
  · exact (Nat.not_lt_of_ge hr) h
  · exact (Nat.not_lt_of_ge (hm.trans (by omega : c ≤ 2*c))) h

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R1_H1_R1_H3_R1_H2_R1
