import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1

-- Each nontrivial odd part consumes a prime valuation of the fixed cofactor.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∀ a e l : ℕ, 5 ≤ a → l.Prime → Odd l → a = e * l →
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
      ∀ d : ℕ, d ≠ 1 → (S.filter (fun q => (fun q : ℕ => (q + 1) / 2 ^ (q + 1).factorization 2) q = d)).card ≤ c + 1

-- Outside the bounded exceptional primes, Mersenne support primes must divide another shift.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∀ a e l : ℕ, 5 ≤ a → l.Prime → Odd l → a = e * l →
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
      ∀ q ∈ S, (fun q : ℕ => (q + 1) / 2 ^ (q + 1).factorization 2) q = 1 → c * c + 3 < q → ∃ t ∈ S, q ∣ t + 1

-- Bound the Mersenne primes supplied by other shifts, or one of the distinguished divisors.
def H3 : Prop :=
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
      min (S.filter (fun q => (fun q : ℕ => (q + 1) / 2 ^ (q + 1).factorization 2) q = 1 ∧ ∃ t ∈ S, q ∣ t + 1)).card (min p r) ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2.H2 := by
  classical
  intro mult cover internal c hc hf
  obtain ⟨B, hb⟩ := internal c hc hf
  refine ⟨B + c * c + c + 5, ?_⟩
  intro a e l ha hl ho he hr T b u U V D x hd hx hpos p r dx dy S hs hi hp hpt hrt hpd hrd hn d
  let f := (fun q : ℕ => (q + 1) / 2 ^ (q + 1).factorization 2)
  change min (S.filter (fun q => f q = d)).card (min p r) ≤ _
  by_cases h : d = 1
  · subst d
    have hiB := hb a e l ha hl ho he hr T x hd hx hpos dx dy hs hi hp hpt hrt hpd hrd hn
    let A := S.filter (fun q => f q = 1 ∧ ∃ t ∈ S, q ∣ t + 1)
    change min A.card (min p r) ≤ B at hiB
    have sub : S.filter (fun q => f q = 1) ⊆ A ∪ Finset.range (c * c + 4) := by
      intro q hq
      obtain ⟨hm, hv⟩ := Finset.mem_filter.mp hq
      by_cases small : q < c * c + 4
      · exact Finset.mem_union_right _ (Finset.mem_range.mpr small)
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, hv, cover c hc hf a e l ha hl ho he hr T x hd hx hpos dx dy hs hi hp hpt hrt hpd hrd hn q hm hv (by omega)⟩)
    have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at bound
    omega
  · have bound := mult c hc hf a e l ha hl ho he hr T x hd hx hpos dx dy hs hi hp hpt hrt hpd hrd hn d h
    change (S.filter (fun q => f q = d)).card ≤ c + 1 at bound
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1
