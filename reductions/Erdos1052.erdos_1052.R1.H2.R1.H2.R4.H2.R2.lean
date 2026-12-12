import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R4.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R4.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4_H2_R2

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ padicValNat 2 n)
    (P.filter (fun p => p%12=1 ∧ ¬ ((p+1)/2).Prime ∧ (p+1)/2 ∣ n)).card ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ padicValNat 2 n)
    (P.filter (fun p => p%12=1 ∧ (p+1)/2 ∈ S)).card ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4.H2 := by
  rintro ⟨A,ha⟩ ⟨B,hb⟩
  refine ⟨A+B, ?_⟩
  intro n hn ns S spec large prod four three ext
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ padicValNat 2 n)
  let C := P.filter (fun p => p%12=1 ∧ ¬ ((p+1)/2).Prime ∧ (p+1)/2 ∣ n)
  let R := P.filter (fun p => p%12=1 ∧ (p+1)/2 ∈ S)
  have hc : C.card ≤ A := ha n hn ns S spec large prod four three ext
  have hr : R.card ≤ B := hb n hn ns S spec large prod four three ext
  apply le_trans _ (Nat.add_le_add hc hr)
  apply le_trans _ (Finset.card_union_le C R)
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hstart, residue⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpP, miss⟩ := Finset.mem_filter.mp hstart
  obtain ⟨mem, two, he, bound⟩ := Finset.mem_filter.mp hpP
  let d := (p+1)/2
  have prime := Nat.prime_of_mem_primeFactors mem
  have lo := prime.two_le
  have twice : 1+p = 2*d := by dsimp [d]; omega
  have dvd := Finset.dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q) mem
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, he, pow_one, twice] at dvd
  have dn : d ∣ n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) dvd
  by_cases dp : d.Prime
  · apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨hpP,residue,(spec d).mpr ⟨dp, ?_, ?_⟩⟩
    · dsimp [d]; omega
    · apply (dp.pow_dvd_iff_le_factorization hn.2.ne').mpr
      have pos := dp.factorization_pos_of_dvd hn.2.ne' dn
      by_contra! small
      apply miss
      apply Finset.mem_filter.mpr
      exact ⟨Nat.mem_primeFactors.mpr ⟨dp,dn,hn.2.ne'⟩, by dsimp [d] at *; omega,
        by change n.factorization d = 1; omega, by dsimp [d] at *; omega⟩
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpP,residue,dp,dn⟩)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4_H2_R2
