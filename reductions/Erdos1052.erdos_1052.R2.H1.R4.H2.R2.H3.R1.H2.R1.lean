import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2_H3_R1_H2_R1

/-- Reducing the exponents of the primes at most P modulo three gives
a finite list of signed representatives modulo cubes. -/
def H1 : Prop :=
  ∀ P : ℕ, ∃ D : Finset ℤ, ∀ n : ℤ,
    (∀ r : ℕ, r.Prime → r ∣ n.natAbs → r ≤ P) →
    ∃ d ∈ D, ∃ y : ℤ, n = d * y ^ 3

/-- Each nonzero cubic twist has positive genus by squarefreeness
and the degree bound, so Siegel finiteness applies to its integral
points. For the zero coefficient only the roots of f occur. -/
def H2 : Prop :=
  ∀ f : Polynomial ℤ, Squarefree f → 2 ≤ f.natDegree → ∀ d : ℤ,
    ∃ B : ℕ, ∀ q : ℕ, ∀ y : ℤ, f.eval (q : ℤ) = d * y ^ 3 → q ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2_H3_R1.H2 := by
  intro hcube hcurve f hfree hdeg P
  obtain ⟨D, hD⟩ := hcube P
  choose B hB using hcurve f hfree hdeg
  refine ⟨D.sup B, ?_⟩
  intro q hq
  obtain ⟨d, hd, y, hy⟩ := hD (f.eval (q : ℤ)) hq
  exact (hB d q y hy).trans (Finset.le_sup hd)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2_H3_R1_H2_R1
