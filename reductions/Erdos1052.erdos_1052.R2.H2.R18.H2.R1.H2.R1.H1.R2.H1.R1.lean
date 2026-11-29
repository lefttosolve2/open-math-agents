import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1_H2_R1_H1_R2
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1_H2_R1_H1_R2_H1_R1

/-- Count shifts meeting a fixed odd divisor using its prime multiplicities
and the squarefree product of distinct primes on the right. -/
def H1 : Prop :=
  ∀ D : ℕ, Odd D → ∃ K : ℕ, ∀ (a : ℕ) (T : Finset ℕ),
    (∀ p ∈ T, p.Prime) →
    (∏ p ∈ T, (1+p)) ∣ 2^a * D * ∏ p ∈ T, p →
    (T.filter (fun p => ¬ (1+p).Coprime D)).card ≤ K

/-- Uniformly bound the shifts avoiding every prime of the odd core. -/
def H2 : Prop :=
  ∀ C : ℕ, Odd C → (∀ p ∈ C.primeFactors, 2 ≤ C.factorization p) →
    (7*43*601*1201).Coprime C → ∃ B : ℕ, ∀ a : ℕ,
    let b := 2^a * (7^3*C)
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    ∀ T : Finset ℕ, 5 ≤ a → 3 ≤ T.card → 43 ∉ T → T ⊆ Finset.Icc 3 u →
      (∀ p ∈ T, p.Prime ∧ ¬ p ∣ b) →
      u * (44 * ∏ p ∈ T, (1+p)) = (2*b) * (43 * ∏ p ∈ T, p) →
      (T.filter (fun p => (1+p).Coprime (43*(7^3*C)))).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1_H2_R1_H1_R2.H1 := by
  intro shared rough C oddC powerful cop
  let D := 43*(7^3*C)
  have oddD : Odd D := (by decide : Odd (43 : ℕ)).mul ((by decide : Odd (7^3 : ℕ)).mul oddC)
  obtain ⟨K,hK⟩ := shared D oddD
  obtain ⟨B,hB⟩ := rough C oddC powerful cop
  refine ⟨B+K, ?_⟩
  intro a b u T lo size exc sub pr bal
  have hdiv : (∏ p ∈ T, (1+p)) ∣ 2^(a+1) * D * ∏ p ∈ T, p := by
    refine ⟨u*44, ?_⟩
    calc
      _ = (2*b) * (43 * ∏ p ∈ T, p) := by dsimp [D,b]; rw [pow_succ]; ring
      _ = _ := bal.symm.trans (by ring)
  have bad := hK (a+1) T (fun p hp => (pr p hp).1) hdiv
  have good := hB a T lo size exc sub pr bal
  change (T.filter (fun p => (1+p).Coprime D)).card ≤ B at good
  have total := Finset.card_filter_add_card_filter_not (s := T) (fun p => (1+p).Coprime D)
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1_H2_R1_H1_R2_H1_R1
