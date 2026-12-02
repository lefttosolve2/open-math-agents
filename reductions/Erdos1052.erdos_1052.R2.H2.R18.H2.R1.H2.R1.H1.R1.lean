import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1_H2_R1
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1_H2_R1_H1_R1
def H1 : Prop :=
  ∀ C : ℕ, Odd C → (∀ p ∈ C.primeFactors, 2 ≤ C.factorization p) →
    (7*43*601*1201).Coprime C → ∃ B : ℕ, ∀ a : ℕ,
    let b := 2^a * (7^3*C)
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    ∀ T : Finset ℕ, 5 ≤ a → 3 ≤ T.card → 43 ∉ T → T ⊆ Finset.Icc 3 u →
      (∀ p ∈ T, p.Prime ∧ ¬ p ∣ b) →
      u * (44 * ∏ p ∈ T, (1+p)) = (2*b) * (43 * ∏ p ∈ T, p) →
      T.card ≤ B

/-- Fixed positive product ratios at bounded length bound the binary exponent. -/
def H2 : Prop :=
  ∀ A D K : ℕ, 0 < A → 0 < D → ∃ M : ℕ, ∀ a : ℕ, ∀ T : Finset ℕ,
    T.card ≤ K → A * (2^a + 1) * (∏ p ∈ T, (1+p)) =
      D * 2^a * (∏ p ∈ T, p) → (∀ p ∈ T, 0 < p) → a ≤ M

/-- Separate the binary prime power from the odd cofactor. -/
def H3 : Prop :=
  ∀ D a : ℕ, Odd D → 0 < a →
    (∏ q ∈ (2^a * D).primeFactors, (1 + q ^ (2^a * D).factorization q)) =
    (2^a + 1) * (∏ q ∈ D.primeFactors, (1 + q ^ D.factorization q))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1_H2_R1.H1 := by
  intro sparse finiteLength separate C oddC powerful cop
  let D := 7^3*C
  let U := ∏ q ∈ D.primeFactors, (1 + q ^ D.factorization q)
  have oddD : Odd D := (by decide : Odd (7^3 : ℕ)).mul oddC
  have posD : 0 < D := by obtain ⟨k,h⟩ := oddD; omega
  have posU : 0 < U := Finset.prod_pos fun q _ => by positivity
  obtain ⟨K,hK⟩ := sparse C oddC powerful cop
  obtain ⟨M,hM⟩ := finiteLength (U*44) (2*D*43) K (by positivity) (by positivity)
  refine ⟨2^M+1, ?_⟩
  intro a b u T lo card exc sub pr bal p hp dvd
  have size := hK a T lo card exc sub pr bal
  change (∏ q ∈ (2^a * D).primeFactors, (1 + q ^ (2^a * D).factorization q)) *
    (44 * ∏ q ∈ T, (1+q)) = (2*(2^a*D)) * (43 * ∏ q ∈ T, q) at bal
  rw [separate D a oddD (by omega)] at bal
  have bound := hM a T size (by dsimp [U]; convert bal using 1 <;> ring) (fun q h => (pr q h).1.pos)
  exact (Nat.le_of_dvd (by positivity) dvd).trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) bound) 1)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1_H2_R1_H1_R1
