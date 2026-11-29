import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

open scoped Classical

/- Trace prime divisors backwards through the balance equation, stopping at its fixed factors. -/
def H1 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), Odd a → a.Prime → 53 ≤ a →
    a ∉ ({59,73,83} : Finset ℕ) →
    (∀ q ∈ P, q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q) →
    let C := (Finset.Icc 5 (2^a+1)).filter fun p =>
      ∃ t : ℕ, t.Prime ∧ t ∉ ({2,3,139} : Finset ℕ) ∧ t ∣ 2^a+1 ∧
        Relation.ReflTransGen (fun q r : ℕ =>
          r.Prime ∧ r ∉ ({2,3,139} : Finset ℕ) ∧ r ∣ q+1) t p
    P = C

/- Sieve the roots in the divisor closure computed solely from the exponent. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ a : ℕ, Odd a → a.Prime → 53 ≤ a →
    a ∉ ({59,73,83} : Finset ℕ) →
    let C := (Finset.Icc 5 (2^a+1)).filter fun p =>
      ∃ t : ℕ, t.Prime ∧ t ∉ ({2,3,139} : Finset ℕ) ∧ t ∣ 2^a+1 ∧
        Relation.ReflTransGen (fun q r : ℕ =>
          r.Prime ∧ r ∉ ({2,3,139} : Finset ℕ) ∧ r ∣ q+1) t p
    (∀ q ∈ C, q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ q ∈ C, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ C, q) →
    ∀ p ∈ C, ¬ 3 ∣ p+1 → (p+1)/2 ∉ C → ∃ r ≤ B, r.Prime ∧ Odd r ∧
      ∃ j : ℕ, r ∣ 2^j*(p-1)+1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  rintro support ⟨B, sieve⟩
  refine ⟨B, ?_⟩
  intro a P odd prime low avoid good balance
  have eqP := support a P odd prime low avoid good balance
  exact eqP ▸ sieve a odd prime low avoid (eqP ▸ good) (eqP ▸ balance)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
