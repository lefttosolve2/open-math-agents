import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1_H2_R2

def H1 : Prop :=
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
    ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors, q < r →
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ Nat.gcd (1 + q) (r - q) → p ≤ P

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
    ∀ q ∈ n.primeFactors, ∀ p : ℕ, p.Prime → p ≠ 2 →
      p ^ 2 ∣ 2 * n → ¬ p ∣ 1 + q → p ∣ 1 + q ^ n.factorization q → p ≤ P

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨max A B, ?_⟩
  intro n hn
  dsimp only
  intro hs h3 hv3 hv2 hc hval hd h₁ h₃ q hq r hr hqr p hp hp2 hqd hrd
  specialize ha n hn hs h3 hv3 hv2 hc hval hd h₁ h₃
  specialize hb n hn hs h3 hv3 hv2 hc hval hd h₁ h₃
  let f := fun s : ℕ => 1 + s ^ n.factorization s
  have hprod := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod
    (Nat.mem_primeFactors.mp hq).2.2).symm.trans
      (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
  have hsq : p ^ 2 ∣ 2 * n := by
    rw [← hprod, pow_two]
    change p * p ∣ ∏ s ∈ n.primeFactors, f s
    rw [← Finset.mul_prod_erase _ _ hq]
    apply Nat.mul_dvd_mul hqd
    exact dvd_trans hrd (Finset.dvd_prod_of_mem f (Finset.mem_erase.mpr ⟨hqr.symm, hr⟩))
  by_cases hq₁ : p ∣ 1 + q
  · by_cases hr₁ : p ∣ 1 + r
    · have bound (a b : ℕ) (hma : a ∈ n.primeFactors) (hmb : b ∈ n.primeFactors)
          (hab : a < b) (hpa : p ∣ 1 + a) (hpb : p ∣ 1 + b) : p ≤ A := by
        apply ha a hma b hmb hab p hp hp2
        apply Nat.dvd_gcd hpa
        have he : b - a = (1 + b) - (1 + a) := by omega
        rw [he]
        exact Nat.dvd_sub hpb hpa
      rcases lt_or_gt_of_ne hqr with h | h
      · exact (bound q r hq hr h hq₁ hr₁).trans (le_max_left _ _)
      · exact (bound r q hr hq h hr₁ hq₁).trans (le_max_left _ _)
    · exact (hb r hr p hp hp2 hsq hr₁ hrd).trans (le_max_right _ _)
  · exact (hb q hq p hp hp2 hsq hq₁ hqd).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1_H2_R2
