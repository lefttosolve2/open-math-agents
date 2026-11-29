import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1_H1_R1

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
    ∀ q ∈ n.primeFactors, ∀ k m : ℕ, Odd m → n.factorization q = 2 ^ k * m →
    ∀ p : ℕ, p ≠ 2 →
    let a := 1 + q ^ (2 ^ k)
    2 ≤ a.factorization p → p ≤ P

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
    ∀ q ∈ n.primeFactors, ∀ k m : ℕ, Odd m → n.factorization q = 2 ^ k * m →
    ∀ p : ℕ, p ≠ 2 →
    let a := 1 + q ^ (2 ^ k)
    let b := (1 + q ^ n.factorization q) / a
    2 ≤ b.factorization p → p ≤ P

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
    ∀ q ∈ n.primeFactors, ∀ k m : ℕ, Odd m → n.factorization q = 2 ^ k * m →
    ∀ p : ℕ, p ≠ 2 →
    let a := 1 + q ^ (2 ^ k)
    let b := (1 + q ^ n.factorization q) / a
    1 ≤ a.factorization p → 1 ≤ b.factorization p → p ≤ P

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn
  dsimp only
  intro hs h3 hv3 hv2 hc hval hd ha hb q hq p hp hv
  obtain ⟨hqprime, hqd, hn0⟩ := Nat.mem_primeFactors.mp hq
  have he := (hqprime.dvd_iff_one_le_factorization hn0).mp hqd
  obtain ⟨k, m, hm, heq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n.factorization q ≠ 0)
  let a := 1 + q ^ (2 ^ k)
  let t := 1 + q ^ n.factorization q
  have had : a ∣ t := by
    simpa only [a, t, heq, pow_mul, one_pow, Nat.add_comm 1] using
      hm.nat_add_dvd_pow_add_pow (q ^ (2 ^ k)) 1
  have hprod : t / a * a = t := Nat.div_mul_cancel had
  have ht : t ≠ 0 := by dsimp [t]; positivity
  have hquot : t / a ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hprod
    exact ht hprod.symm
  have hav : a ≠ 0 := by dsimp [a]; positivity
  have hsum := congrArg (fun z : ℕ => z.factorization p) hprod
  simp only [Nat.factorization_mul hquot hav, Finsupp.add_apply] at hsum
  change 2 ≤ t.factorization p at hv
  specialize hA n hn hs h3 hv3 hv2 hc hval hd ha hb q hq k m hm heq p hp
  specialize hB n hn hs h3 hv3 hv2 hc hval hd ha hb q hq k m hm heq p hp
  specialize hC n hn hs h3 hv3 hv2 hc hval hd ha hb q hq k m hm heq p hp
  change 2 ≤ a.factorization p → p ≤ A at hA
  change 2 ≤ (t / a).factorization p → p ≤ B at hB
  change 1 ≤ a.factorization p → 1 ≤ (t / a).factorization p → p ≤ C at hC
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H2_R1_H1_R1_H1_R1
