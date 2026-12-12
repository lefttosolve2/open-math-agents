import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4_H1_R2

-- Remove a branching prime and its two children from a product balance.
def H1 : Prop :=
  ∀ (S : Finset ℕ) (q p r u d k : ℕ), q ∈ S → p ∈ S → r ∈ S →
    p < q → r < q → p ≠ r → 0 < p → 0 < r → 1 + q = k * (p * r) →
    u * (∏ s ∈ S, (1 + s)) = d * ∏ s ∈ S, s →
    let T := ((S.erase q).erase p).erase r
    u * k * (1 + p) * (1 + r) * (∏ s ∈ T, (1 + s)) = d * q * ∏ s ∈ T, s

-- The residual equation is bilinear in the two missing primes after substituting for q.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ (a : ℕ) (T : Finset ℕ) (p r k : ℕ),
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      let q := k * (p * r) - 1
      5 ≤ a → T.Nonempty → T ⊆ Finset.Icc 3 u →
      (∀ s ∈ T, s.Prime ∧ ¬ s ∣ b) →
      p.Prime → r.Prime → q.Prime → p ≠ r → p < q → r < q → q ≤ u →
      ¬ p ∣ b → ¬ r ∣ b → ¬ q ∣ b →
      p ∉ T → r ∉ T → q ∉ T → k = 2 ^ (1 + q).factorization 2 →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ T, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      ¬ p ∣ 1 + r → ¬ r ∣ 1 + p →
      u * k * (1 + p) * (1 + r) * (∏ s ∈ T, (1 + s)) =
        (2 * b) * q * ∏ s ∈ T, s → min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4.H1 := by
  intro h1 h2 c hc hpow
  obtain ⟨B, hB⟩ := h2 c hc hpow
  refine ⟨B, ?_⟩
  intro a S b u ha hcard hsub hS heq q hq p r hp hr hpr hpq hrq hps hrs hu hk
  let T := ((S.erase q).erase p).erase r
  have hp' := Finset.mem_erase.mpr ⟨hpq.ne, hp⟩
  have hr' := Finset.mem_erase.mpr ⟨hrq.ne, hr⟩
  have hr'' := Finset.mem_erase.mpr ⟨hpr.symm, hr'⟩
  have hT : T ⊆ S.erase q := fun _ ht => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht)
  have hTS : T ⊆ S := hT.trans (Finset.erase_subset _ _)
  have hne : T.Nonempty := by
    apply Finset.card_pos.mp
    dsimp [T]
    rw [Finset.card_erase_of_mem hr'', Finset.card_erase_of_mem hp', Finset.card_erase_of_mem hq]
    omega
  have hred := h1 S q p r u (2*b) _ hq hp hr hpq hrq hpr (hS p hp).1.pos
    (hS r hr).1.pos hk heq
  have hh := hB a T p r (2 ^ (1 + q).factorization 2)
  dsimp only at hh
  rw [← hk, Nat.add_sub_cancel_left] at hh
  exact hh ha hne (hTS.trans hsub) (fun s hs => hS s (hTS hs))
    (hS p hp).1 (hS r hr).1 (hS q hq).1 hpr hpq hrq (Finset.mem_Icc.mp (hsub hq)).2
    (hS p hp).2 (hS r hr).2 (hS q hq).2
    (fun ht => Finset.notMem_erase p _ (Finset.mem_of_mem_erase ht))
    (Finset.notMem_erase r _) (fun ht => Finset.notMem_erase q _ (hT ht)) rfl
    hps hrs (fun s hs => hu s (hT hs)) (hu r hr').1 (hu p hp').2 hred

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4_H1_R2
