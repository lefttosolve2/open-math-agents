import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1

open scoped Classical

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ t : ℕ, ∀ S : Finset ℕ,
      let a := 4*t+2
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ((2 ^ a + 1 : ℕ).primeFactors.filter (fun r => r % 3 = 2)).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ t : ℕ, ∀ S : Finset ℕ,
      let a := 4*t+2
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      let T := S.filter (fun p =>
        (p ∣ 2 ^ (2*t+1) + 1 - 2 ^ (t+1) ∧ 1 + p = 2 * ordCompl[2] (1 + p)) ∧
        let q := ordCompl[2] (1 + p)
        q ∈ S ∧ 3 < q ∧ q % 8 = 7 ∧ q % 3 = 1 ∧ ordCompl[2] (1 + q) = 1)
      ∀ D : Finset ℕ, (∀ d ∈ D, d ∣ 2*t+1 ∧ ∃ p ∈ T,
        ¬ 2 ^ (t+1) ∣ 1 + ordCompl[2] (1+p) ∧ orderOf (2 : ZMod p) = 4*d) →
      (∀ d ∈ D, ∀ r ∈ ((2 ^ a + 1 : ℕ).primeFactors.filter (fun r => r % 3 = 2)), orderOf (2 : ZMod r) ≠ 4*d) →
      (∀ x ∈ D, ∀ y ∈ D, x ≠ y → ¬ x ∣ y) → D.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  classical
  intro budget exceptional c hc hpow
  obtain ⟨A, ha⟩ := budget c hc hpow
  obtain ⟨B, hb⟩ := exceptional c hc hpow
  refine ⟨A+B, ?_⟩
  intro t S a b u hmin hcard hsub hp heq T D repr anti
  let R := (2 ^ a + 1 : ℕ).primeFactors.filter (fun r => r % 3 = 2)
  let I := R.image (fun r => orderOf (2 : ZMod r) / 4)
  have hI : I.card ≤ A := Finset.card_image_le.trans (ha t S hmin hcard hsub hp heq)
  have hrest : (D \ I).card ≤ B := by
    apply hb t S hmin hcard hsub hp heq
    · intro d hd
      exact repr d (Finset.mem_sdiff.mp hd).1
    · intro d hd r hr he
      apply (Finset.mem_sdiff.mp hd).2
      exact Finset.mem_image.mpr ⟨r, hr, by omega⟩
    · intro x hx y hy
      exact anti x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
  calc
    D.card ≤ ((D \ I) ∪ I).card := Finset.card_le_card (by
      intro d hd
      by_cases hi : d ∈ I <;> simp [hi, hd])
    _ ≤ (D \ I).card + I.card := Finset.card_union_le _ _
    _ ≤ A + B := by omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
