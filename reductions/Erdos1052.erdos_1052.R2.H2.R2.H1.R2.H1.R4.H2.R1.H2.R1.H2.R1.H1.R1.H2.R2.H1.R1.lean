import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1

-- Bound the number of dyadic intervals containing an odd part.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a e l : ℕ, 5 ≤ a → l.Prime → Odd l → a = e * l →
      (l ∣ c ∨ l.Coprime (2 ^ e + 1)) →
      ∀ T : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let U := u * ∏ q ∈ T, (1 + q)
      let V := (2 * b) * ∏ q ∈ T, q
      let D := V - U
      ∀ x : ℕ, 0 < D → x ∣ U * V → 0 < x →
      let p := (U + x) / D
      let r := (U + U * V / x) / D
      D ∣ U + x → D ∣ U + U * V / x →
      let S := insert p (insert r T)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      p ∉ T → r ∉ T → p ∣ 2 ^ e + 1 →
      r ∣ (2 ^ a + 1) / (2 ^ e + 1) → ¬ r ∣ 2 ^ e + 1 →
      let A := S.image (fun q : ℕ => (q + 1) / 2 ^ (q + 1).factorization 2)
      min (A.image Nat.log2).card (min p r) ≤ B

-- Bound the population of each individual dyadic interval.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a e l : ℕ, 5 ≤ a → l.Prime → Odd l → a = e * l →
      (l ∣ c ∨ l.Coprime (2 ^ e + 1)) →
      ∀ T : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let U := u * ∏ q ∈ T, (1 + q)
      let V := (2 * b) * ∏ q ∈ T, q
      let D := V - U
      ∀ x : ℕ, 0 < D → x ∣ U * V → 0 < x →
      let p := (U + x) / D
      let r := (U + U * V / x) / D
      D ∣ U + x → D ∣ U + U * V / x →
      let S := insert p (insert r T)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      p ∉ T → r ∉ T → p ∣ 2 ^ e + 1 →
      r ∣ (2 ^ a + 1) / (2 ^ e + 1) → ¬ r ∣ 2 ^ e + 1 →
      let A := S.image (fun q : ℕ => (q + 1) / 2 ^ (q + 1).factorization 2)
      ∀ j : ℕ, min (A.filter (fun d => d.log2 = j)).card (min p r) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2.H1 := by
  intro scales localBound c hc hf
  obtain ⟨K, hk⟩ := scales c hc hf
  obtain ⟨M, hm⟩ := localBound c hc hf
  refine ⟨max (M * K) (max K M), ?_⟩
  intro a e l ha hl ho he hr T b u U V D x hd hx hpos p r dx dy S hs hi hp hpt hrt hpd hrd hn
  let A := S.image (fun q : ℕ => (q + 1) / 2 ^ (q + 1).factorization 2)
  have k := hk a e l ha hl ho he hr T x hd hx hpos dx dy hs hi hp hpt hrt hpd hrd hn
  have m := hm a e l ha hl ho he hr T x hd hx hpos dx dy hs hi hp hpt hrt hpd hrd hn
  change min (A.image Nat.log2).card (min p r) ≤ K at k
  change ∀ j, min (A.filter (fun d => d.log2 = j)).card (min p r) ≤ M at m
  change min A.card (min p r) ≤ _
  by_cases small : min p r ≤ max K M
  · exact (min_le_right _ _).trans (small.trans (le_max_right _ _))
  have occupied : (A.image Nat.log2).card ≤ K := by omega
  have count := Finset.card_le_mul_card_image (f := Nat.log2) A M (by
    intro j _
    have := m j
    omega)
  exact (min_le_left _ _).trans ((count.trans (Nat.mul_le_mul_left M occupied)).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1
