import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2_H3_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2_H3_R1_H2_R1_H2_R1

/-- Gauss's lemma and separability in characteristic zero give two distinct
simple complex roots, preserved by any nonzero scalar multiple. -/
def H1 : Prop :=
  ∀ f : Polynomial ℤ, Squarefree f → 2 ≤ f.natDegree → ∀ c : ℤ, c ≠ 0 →
    let g := (Polynomial.C c * f).map (Int.castRingHom ℂ)
    ∃ a b : ℂ, a ≠ b ∧ g.eval a = 0 ∧ g.derivative.eval a ≠ 0 ∧
      g.eval b = 0 ∧ g.derivative.eval b ≠ 0

/-- The cubic case of the superelliptic finiteness criterion for a
polynomial with two simple roots. Other roots may have any multiplicity. -/
def H2 : Prop :=
  ∀ F : Polynomial ℤ,
    let g := F.map (Int.castRingHom ℂ)
    (∃ a b : ℂ, a ≠ b ∧ g.eval a = 0 ∧ g.derivative.eval a ≠ 0 ∧
      g.eval b = 0 ∧ g.derivative.eval b ≠ 0) →
    ∃ B : ℕ, ∀ q : ℕ, ∀ z : ℤ, F.eval (q : ℤ) = z ^ 3 → q ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2_H3_R1_H2_R1.H2 := by
  intro hroots hcubes f hf hn d
  by_cases hd : d = 0
  · subst d
    obtain ⟨B, hB⟩ := hcubes _ (hroots f hf hn 1 one_ne_zero)
    refine ⟨B, ?_⟩
    intro q y hy
    apply hB q 0
    simpa using hy
  · obtain ⟨B, hB⟩ := hcubes _ (hroots f hf hn (d ^ 2) (pow_ne_zero _ hd))
    refine ⟨B, ?_⟩
    intro q y hy
    apply hB q (d * y)
    rw [Polynomial.eval_mul, Polynomial.eval_C, hy]
    ring

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2_H3_R1_H2_R1_H2_R1
