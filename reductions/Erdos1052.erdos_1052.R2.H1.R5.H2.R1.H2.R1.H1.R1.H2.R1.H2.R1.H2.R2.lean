import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R2

def H1 : Prop :=
  ∀ p x a : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + x ^ a →
    let d := orderOf (x : ZMod p)
    d ∣ 2 * a ∧ ¬ d ∣ a ∧ (¬ p ∣ 1 + x → 2 < d)

def H2 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)
    let R₃ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)
    let R₃_odd := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3 ∧ Odd (n.factorization p))
    let c₁ := ∏ p ∈ R₁, p ^ n.factorization p
    let c₃ := ∏ p ∈ R₃, p ^ n.factorization p
    4 ≤ S₁.card →
    3 ∈ R₃ →
    2 ≤ n.factorization 3 →
    3 ≤ n.factorization 2 →
    S₁.card + R₁.card + R₃.card + R₃_odd.card ≤ n.factorization 2 + 1 →
    (∏ p ∈ R₁, (1 + p ^ n.factorization p)).factorization 2 = R₁.card →
    (∀ p ∈ R₁, 13 ≤ (1 + p ^ n.factorization p) / 2 ∧
      ((1 + p ^ n.factorization p) / 2) % 2 = 1 ∧
      (1 + p ^ n.factorization p) / 2 ∣ n ∧
      Nat.Coprime p ((1 + p ^ n.factorization p) / 2)) →
    7 * (∏ p ∈ R₁, (1 + p ^ n.factorization p)) ≤ 8 * c₁ →
    63 * (∏ p ∈ R₃, (1 + p ^ n.factorization p)) ≤ 80 * c₃ →
    ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors, r ≠ q →
      ∀ p : ℕ, p.Prime → p ≠ 2 →
      let d := orderOf (q : ZMod p)
      2 < d → d ∣ 2 * n.factorization q → ¬ d ∣ n.factorization q →
      p ∣ 1 + r → p ≤ P

def H3 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 1)
    let R₃ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3)
    let R₃_odd := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p ≠ 1 ∧ p % 4 = 3 ∧ Odd (n.factorization p))
    let c₁ := ∏ p ∈ R₁, p ^ n.factorization p
    let c₃ := ∏ p ∈ R₃, p ^ n.factorization p
    4 ≤ S₁.card →
    3 ∈ R₃ →
    2 ≤ n.factorization 3 →
    3 ≤ n.factorization 2 →
    S₁.card + R₁.card + R₃.card + R₃_odd.card ≤ n.factorization 2 + 1 →
    (∏ p ∈ R₁, (1 + p ^ n.factorization p)).factorization 2 = R₁.card →
    (∀ p ∈ R₁, 13 ≤ (1 + p ^ n.factorization p) / 2 ∧
      ((1 + p ^ n.factorization p) / 2) % 2 = 1 ∧
      (1 + p ^ n.factorization p) / 2 ∣ n ∧
      Nat.Coprime p ((1 + p ^ n.factorization p) / 2)) →
    7 * (∏ p ∈ R₁, (1 + p ^ n.factorization p)) ≤ 8 * c₁ →
    63 * (∏ p ∈ R₃, (1 + p ^ n.factorization p)) ≤ 80 * c₃ →
    ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors, r ≠ q →
      ∀ p : ℕ, p.Prime → p ≠ 2 →
      let d := orderOf (q : ZMod p)
      let e := orderOf (r : ZMod p)
      2 < d → d ∣ 2 * n.factorization q → ¬ d ∣ n.factorization q →
      2 < e → e ∣ 2 * n.factorization r → ¬ e ∣ n.factorization r → p ≤ P

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  rintro h ⟨P, hP⟩ ⟨Q, hQ⟩
  refine ⟨max P Q, ?_⟩
  intro n hn
  dsimp only
  intro hs h3 hv3 hv2 hc hval hd h₁ h₃ q hq p hp hp2 hlin hqdiv r hr hne hrdiv
  obtain ⟨hqd, hqn, hlarge⟩ := h p q _ hp hp2 hqdiv
  obtain ⟨hrd, hrn, hrlarge⟩ := h p r _ hp hp2 hrdiv
  by_cases hrlin : p ∣ 1 + r
  · exact (hP n hn hs h3 hv3 hv2 hc hval hd h₁ h₃ q hq r hr hne p hp hp2
      (hlarge hlin) hqd hqn hrlin).trans (le_max_left _ _)
  · exact (hQ n hn hs h3 hv3 hv2 hc hval hd h₁ h₃ q hq r hr hne p hp hp2
      (hlarge hlin) hqd hqn (hrlarge hrlin) hrd hrn).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R2
