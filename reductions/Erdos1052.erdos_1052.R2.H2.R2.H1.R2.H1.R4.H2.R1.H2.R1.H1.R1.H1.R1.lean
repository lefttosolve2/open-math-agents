import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H1_R1_H1_R1

-- A single odd-prime factorization cannot put large support primes on opposite sides.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ e l : ℕ, l.Prime → Odd l → a = e * l →
      (l ∣ c ∨ l.Coprime (2 ^ e + 1)) →
      ∀ s r : ℕ, r.Prime → Odd r → s * r ∣ e → Odd (e / (s * r)) →
      ∀ p ∈ S, ∀ q ∈ S, p ∣ 2 ^ s + 1 →
        q ∣ (2 ^ (s * r) + 1) / (2 ^ s + 1) → ¬ q ∣ 2 ^ s + 1 →
        min p q ≤ max B c

-- Unequal first exponents separate along one prime step down the odd divisor lattice.
def H2 : Prop :=
  ∀ e p q i j : ℕ, p.Prime → q.Prime → Odd p → Odd q →
    p ∣ 2 ^ e + 1 → q ∣ 2 ^ e + 1 →
    p ∣ 2 ^ i + 1 → (∀ k < i, ¬ p ∣ 2 ^ k + 1) →
    q ∣ 2 ^ j + 1 → (∀ k < j, ¬ q ∣ 2 ^ k + 1) → i < j →
    ∃ s r : ℕ, r.Prime ∧ Odd r ∧ s * r ∣ e ∧ Odd (e / (s * r)) ∧ p ∣ 2 ^ s + 1 ∧
      q ∣ (2 ^ (s * r) + 1) / (2 ^ s + 1) ∧ ¬ q ∣ 2 ^ s + 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro bound split c hc hf
  obtain ⟨B, hB⟩ := bound c hc hf
  refine ⟨B, ?_⟩
  intro a S b u ha hcard hsub hs hbal e l hl ho he hram
  have cut := hB a S ha hcard hsub hs hbal e l hl ho he hram
  by_cases active : ∃ p ∈ S, p ∣ 2 ^ e + 1 ∧ max B c < p
  · obtain ⟨p, hp, hpe, hpg⟩ := active
    have witness (x : ℕ) (h : x ∣ 2 ^ e + 1) : ∃ i : ℕ, x ∣ 2 ^ i + 1 := ⟨e, h⟩
    have oddPrime (x : ℕ) (hx : x ∈ S) : Odd x :=
      (hs x hx).1.odd_of_ne_two (by have := (Finset.mem_Icc.mp (hsub hx)).1; omega)
    have ordered (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S)
        (hxe : x ∣ 2 ^ e + 1) (hye : y ∣ 2 ^ e + 1)
        (hxg : max B c < x) (hyg : max B c < y) :
        ¬ Nat.find (witness x hxe) < Nat.find (witness y hye) := by
      intro h
      obtain ⟨s, r, hr, hro, hdiv, hodd, hxs, hyq, hys⟩ :=
        split e x y _ _ (hs x hx).1 (hs y hy).1 (oddPrime x hx) (oddPrime y hy)
          hxe hye (Nat.find_spec (witness x hxe)) (fun _ hk => Nat.find_min (witness x hxe) hk)
          (Nat.find_spec (witness y hye)) (fun _ hk => Nat.find_min (witness y hye) hk) h
      have := cut s r hr hro hdiv hodd x hx y hy hxs hyq hys
      omega
    refine ⟨Nat.find (witness p hpe), ?_⟩
    intro q hq hqe hqg
    have eqn := le_antisymm (le_of_not_gt (ordered q p hq hp hqe hpe hqg hpg))
      (le_of_not_gt (ordered p q hp hq hpe hqe hpg hqg))
    rw [eqn]
    exact ⟨Nat.find_spec (witness q hqe), fun _ hk => Nat.find_min (witness q hqe) hk⟩
  · exact ⟨0, fun p hp hd hg => (active ⟨p, hp, hd, hg⟩).elim⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H1_R1_H1_R1
