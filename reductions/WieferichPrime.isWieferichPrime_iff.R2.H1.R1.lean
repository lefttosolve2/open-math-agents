import OMAReductions.R_WieferichPrime_isWieferichPrime_iff_R2

-- Credit: @para1lel

namespace OMA.R_WieferichPrime_isWieferichPrime_iff_R2_H1_R1

/-- Below degree 144 all binary cyclotomic values are squarefree. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n.totient < 144 →
  Squarefree (((Polynomial.cyclotomic n ℤ).eval 2).natAbs)

/-- At and above the first repeated-factor degree, exclude the two known indices. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → 144 ≤ n.totient → n ≠ 364 → n ≠ 1755 →
  Squarefree (((Polynomial.cyclotomic n ℤ).eval 2).natAbs)

theorem main : H1 → H2 → OMA.R_WieferichPrime_isWieferichPrime_iff_R2.H1 := by
  intro hlow hhigh n hn ha hb
  rcases lt_or_ge n.totient 144 with h | h
  · exact hlow n hn h
  · exact hhigh n hn h ha hb

end OMA.R_WieferichPrime_isWieferichPrime_iff_R2_H1_R1
