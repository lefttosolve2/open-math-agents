import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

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
    ∀ q ∈ n.primeFactors, ∀ p : ℕ, p.Prime → p ≠ 2 →
      ¬ p ∣ 1 + q → p ^ 2 ∣ 1 + q ^ n.factorization q → p ≤ P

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
      ¬ p ∣ 1 + q → p ∣ 1 + q ^ n.factorization q →
      ∀ r ∈ n.primeFactors, r ≠ q → p ∣ 1 + r ^ n.factorization r → p ≤ P

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨max A B, ?_⟩
  intro n hn
  dsimp only
  intro hs h3 hv3 hv2 hc hval hd h₁ h₃ q hq p hp hp2 hsq hlin hdiv
  let f := fun r : ℕ => 1 + r ^ n.factorization r
  by_cases hlocal : p ^ 2 ∣ f q
  · exact (ha n hn hs h3 hv3 hv2 hc hval hd h₁ h₃ q hq p hp hp2 hlin hlocal).trans
      (le_max_left _ _)
  have hprod := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod
    (Nat.mem_primeFactors.mp hq).2.2).symm.trans
      (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
  obtain ⟨k, hk⟩ : p ∣ f q := hdiv
  rw [← hprod, pow_two] at hsq
  change p * p ∣ ∏ r ∈ n.primeFactors, f r at hsq
  rw [← Finset.mul_prod_erase _ _ hq, hk, Nat.mul_assoc] at hsq
  have hsplit := hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hp.pos hsq)
  rcases hsplit with hk' | hrest
  · exact False.elim (hlocal (by rw [hk, pow_two]; exact Nat.mul_dvd_mul_left p hk'))
  · obtain ⟨r, hr, hrd⟩ := (hp.prime.dvd_finsetProd_iff f).mp hrest
    obtain ⟨hrq, hrn⟩ := Finset.mem_erase.mp hr
    exact (hb n hn hs h3 hv3 hv2 hc hval hd h₁ h₃ q hq p hp hp2 hlin ⟨k, hk⟩
      r hrn hrq hrd).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
