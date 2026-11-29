import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1_H2_R1

/-- Bound the primes of the squarefree tail which divide the binary shift. -/
def H1 : Prop :=
  ∀ C : ℕ, Odd C → (∀ p ∈ C.primeFactors, 2 ≤ C.factorization p) →
    (7*43*601*1201).Coprime C → ∃ B : ℕ, ∀ a : ℕ,
    let b := 2^a * (7^3*C)
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    ∀ T : Finset ℕ, 5 ≤ a → 3 ≤ T.card → 43 ∉ T → T ⊆ Finset.Icc 3 u →
      (∀ p ∈ T, p.Prime ∧ ¬ p ∣ b) →
      u * (44 * ∏ p ∈ T, (1+p)) = (2*b) * (43 * ∏ p ∈ T, p) →
      ∀ p ∈ T, p ∣ 2^a + 1 → p ≤ B

/-- Outside the fixed odd cofactor, the balance places every binary-shift
prime in the squarefree tail. -/
def H2 : Prop :=
  ∀ (D a : ℕ), Odd D → 0 < a →
    let b := 2^a * D
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
      u * (44 * ∏ p ∈ T, (1+p)) = (2*b) * (43 * ∏ p ∈ T, p) →
      ∀ p : ℕ, p.Prime → p ∣ 2^a + 1 → p ≤ 43*D ∨ p ∈ T

/-- A primitive prime divisor of the double exponent divides the plus factor
and has multiplicative order twice the exponent. -/
def H3 : Prop :=
  ∀ a : ℕ, 5 ≤ a → ∃ p : ℕ, p.Prime ∧ p ∣ 2^a + 1 ∧ a < p

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1.H2 := by
  intro bound cover large C oddC powerful cop
  obtain ⟨B, hb⟩ := bound C oddC powerful cop
  apply (Set.finite_Iic (max (43*(7^3*C)) B)).subset
  intro a ha
  obtain ⟨lo,T,card,excluded,sub,pr,bal⟩ := ha
  obtain ⟨p,prime,dvd,lt⟩ := large a lo
  have oddD : Odd (7^3*C) := (by decide : Odd (7^3 : ℕ)).mul oddC
  have hc := cover (7^3*C) a oddD (by omega) T (fun q h => (pr q h).1) bal p prime dvd
  change a ≤ max _ _
  rcases hc with small | mem
  · exact lt.le.trans (small.trans (le_max_left _ _))
  · exact lt.le.trans ((hb a T lo card excluded sub pr bal p mem dvd).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1_H2_R1
