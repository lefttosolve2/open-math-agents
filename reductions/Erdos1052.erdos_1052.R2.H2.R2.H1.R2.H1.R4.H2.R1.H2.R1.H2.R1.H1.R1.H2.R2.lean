import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2

-- Count distinct odd parts among the shifted support primes.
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
      min (S.image (fun q : ℕ => (q + 1) / 2 ^ (q + 1).factorization 2)).card (min p r) ≤ B

-- Bound the multiplicity along a single sequence of doubled shifts.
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
      ∀ d : ℕ, min (S.filter (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 = d)).card (min p r) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro widths fibers c hc hf
  obtain ⟨W, hw⟩ := widths c hc hf
  obtain ⟨M, hm⟩ := fibers c hc hf
  refine ⟨max (M * W) (max W M), ?_⟩
  intro a e l ha hl ho he hr T b u U V D x hd hx hpos p r dx dy S hs hi hp hpt hrt hpd hrd hn
  have w := hw a e l ha hl ho he hr T x hd hx hpos dx dy hs hi hp hpt hrt hpd hrd hn
  have m := hm a e l ha hl ho he hr T x hd hx hpos dx dy hs hi hp hpt hrt hpd hrd hn
  let f := fun q : ℕ => (q + 1) / 2 ^ (q + 1).factorization 2
  change min (S.image f).card (min p r) ≤ W at w
  change ∀ d : ℕ, min (S.filter (fun q => f q = d)).card (min p r) ≤ M at m
  by_cases small : min p r ≤ max W M
  · exact (min_le_right _ _).trans (small.trans (le_max_right _ _))
  have width : (S.image f).card ≤ W := by omega
  have bound := Finset.card_le_mul_card_image (f := f) S M (by
    intro d _
    have := m d
    omega)
  exact (min_le_left _ _).trans ((bound.trans (Nat.mul_le_mul_left M width)).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2
