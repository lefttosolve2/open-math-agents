import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4_H2_R2

-- Uniform relative deficit after removing the two marked primes.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ q ∈ S, ∀ p r w : ℕ, p ∈ S → r ∈ S → w.Prime → w ≠ 2 →
      p ≠ r → w ≠ p → w ≠ r → p < q → r < q →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      (w ∣ c ∨ w ∈ S) → p * r * w ∣ 1 + q →
      let T := (S.erase p).erase r
      let A := u * ∏ s ∈ T, (1 + s)
      let D := (2 * b) * ∏ s ∈ T, s
      A ≤ B * (D - A)

-- Recover the smaller factor from the deficit in a two-factor completion.
def H2 : Prop :=
  ∀ A D p r K : ℕ, 0 < A → 0 < p → 0 < r →
    A * (1 + p) * (1 + r) = D * p * r →
    A ≤ K * (D - A) → min p r ≤ 3 * K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4.H2 := by
  intro hgap hbound c hc hpow
  obtain ⟨K, hK⟩ := hgap c hc hpow
  refine ⟨3 * K, ?_⟩
  intro a S b u ha hcard hsub hs heq q hq p r w hp hr hw hw2 hpr hwp hwr
    hpq hrq hps hrs huniq hloc hdvd
  let T := (S.erase p).erase r
  have hr' : r ∈ S.erase p := Finset.mem_erase.mpr ⟨Ne.symm hpr, hr⟩
  have factor (f : ℕ → ℕ) : (∏ s ∈ S, f s) = f p * (f r * ∏ s ∈ T, f s) := by
    rw [← Finset.mul_prod_erase S f hp, ← Finset.mul_prod_erase (S.erase p) f hr']
  apply hbound (u * ∏ s ∈ T, (1 + s)) ((2 * b) * ∏ s ∈ T, s) p r K
  · have hu : 0 < u := Finset.prod_pos fun _ _ => by positivity
    exact Nat.mul_pos hu (Finset.prod_pos fun _ _ => by positivity)
  · exact (hs p hp).1.pos
  · exact (hs r hr).1.pos
  · rw [factor (fun s => 1 + s), factor (fun s => s)] at heq
    simpa only [id_eq, mul_comm, mul_left_comm, mul_assoc] using heq
  · exact hK a S ha hcard hsub hs heq q hq p r w hp hr hw hw2 hpr hwp hwr
      hpq hrq hps hrs huniq hloc hdvd

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4_H2_R2
