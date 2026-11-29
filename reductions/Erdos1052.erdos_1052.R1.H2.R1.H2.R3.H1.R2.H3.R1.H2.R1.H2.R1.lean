import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H2_R1

/-! When every simple donor is absent, the z-adic budget is carried only by repeated
suppliers. Equality against the supplier count separates the shallow closure. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H2_R1_H2_R1

/-- The z-adic valuation saturates the supplier count. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n / 2^padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) →
    (∀ r∈S, 128≤r ∧ S.card+3≤r) →
    ∏ r∈S, (((r:ℚ)+1)/((r:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097 →
    let a := padicValNat 2 n
    let F := fun r : ℕ => 1+r^n.factorization r
    4≤a → 4∣a → ordCompl[2] a=1 → n.factorization 3=1 →
    a+1=∑ p∈n.primeFactors.erase 2,(F p).factorization 2 → 64≤a →
    (∀ r∈S, 6299+2101*S.card≤4*r ∧ 2100≤r) →
    ∀ z∈S, z.Prime → 137≤z → z%24=17 → z∣2^a+1 → 2*a∣z-1 →
    Even (n.factorization z) → (F z).factorization 2=1 → 2*a+1≤z →
    n.factorization z=1+∑ p∈n.primeFactors.erase 2,(F p).factorization z →
    (2^a+1).factorization z=1 →
    let R := S.filter (fun p => z ∣ F p)
    let T := (n.primeFactors.erase 2).filter (fun q => q∉S ∧ z ∣ F q)
    R.Nonempty → z∉R → R.card+1≤S.card →
    (∀ p∈R, let b := Nat.gcd a (n.factorization p)
        let X := 2^(a/b)
        let Y := p^(n.factorization p/b)
        ∃ j < 2*b, Odd j ∧ Y ≡ X^j [MOD z] ∧ ¬Y ≡ X^(j*z) [MOD z^2]) →
    T=∅ → n.factorization z=1+R.card → Odd R.card → n.factorization z≤S.card →
    n.factorization z=S.card → a≤A

/-- The z-adic valuation stays strictly below the supplier count. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n / 2^padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) →
    (∀ r∈S, 128≤r ∧ S.card+3≤r) →
    ∏ r∈S, (((r:ℚ)+1)/((r:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097 →
    let a := padicValNat 2 n
    let F := fun r : ℕ => 1+r^n.factorization r
    4≤a → 4∣a → ordCompl[2] a=1 → n.factorization 3=1 →
    a+1=∑ p∈n.primeFactors.erase 2,(F p).factorization 2 → 64≤a →
    (∀ r∈S, 6299+2101*S.card≤4*r ∧ 2100≤r) →
    ∀ z∈S, z.Prime → 137≤z → z%24=17 → z∣2^a+1 → 2*a∣z-1 →
    Even (n.factorization z) → (F z).factorization 2=1 → 2*a+1≤z →
    n.factorization z=1+∑ p∈n.primeFactors.erase 2,(F p).factorization z →
    (2^a+1).factorization z=1 →
    let R := S.filter (fun p => z ∣ F p)
    let T := (n.primeFactors.erase 2).filter (fun q => q∉S ∧ z ∣ F q)
    R.Nonempty → z∉R → R.card+1≤S.card →
    (∀ p∈R, let b := Nat.gcd a (n.factorization p)
        let X := 2^(a/b)
        let Y := p^(n.factorization p/b)
        ∃ j < 2*b, Odd j ∧ Y ≡ X^j [MOD z] ∧ ¬Y ≡ X^(j*z) [MOD z^2]) →
    T=∅ → n.factorization z=1+R.card → Odd R.card → n.factorization z≤S.card →
    n.factorization z<S.card → a≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H2_R1.H2 := by
  rintro ⟨A₁,bound₁⟩ ⟨A₂,bound₂⟩
  refine ⟨max A₁ A₂, fun n hn ns S exactS minS prodS a4 four pure three binary a64 strong z zS pz zmin modz seedD period
    evenZ parityZ room ledger once neR notSelf card surface empty identity odd cap => ?_⟩
  rcases Nat.eq_or_lt_of_le cap with heq|hlt
  · exact (bound₁ n hn ns S exactS minS prodS a4 four pure three binary a64 strong z zS pz zmin modz seedD period
      evenZ parityZ room ledger once neR notSelf card surface empty identity odd cap heq).trans (le_max_left _ _)
  · exact (bound₂ n hn ns S exactS minS prodS a4 four pure three binary a64 strong z zS pz zmin modz seedD period
      evenZ parityZ room ledger once neR notSelf card surface empty identity odd cap hlt).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H2_R1_H2_R1