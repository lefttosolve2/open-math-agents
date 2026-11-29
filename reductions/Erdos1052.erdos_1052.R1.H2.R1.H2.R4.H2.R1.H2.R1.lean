import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4_H2_R1_H2_R1

open scoped Classical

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
    (P.filter (fun p => p%12=1 ∧ (p+1)/2 ∈ S ∧ (p+1)/2 ∣ 1+2^n.factorization 2)).card ≤ A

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
    (P.filter (fun p => p%12=1 ∧ (p+1)/2 ∈ S ∧ ∃ q ∈ n.primeFactors.erase p, q ≠ 2 ∧ (p+1)/2 ∣ 1+q^n.factorization q)).card ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4_H2_R1.H2 := by
  classical
  rintro ⟨A,ha⟩ ⟨B,hb⟩
  refine ⟨A+B, ?_⟩
  intro n hn hns S spec large prod four three ext
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ≤ padicValNat 2 n)
  let U := P.filter (fun p => p%12=1 ∧ (p+1)/2 ∈ S ∧ (p+1)/2 ∣ 1+2^n.factorization 2)
  let V := P.filter (fun p => p%12=1 ∧ (p+1)/2 ∈ S ∧ ∃ q ∈ n.primeFactors.erase p, q ≠ 2 ∧ (p+1)/2 ∣ 1+q^n.factorization q)

  have hu : U.card ≤ A := ha n hn hns S spec large prod four three ext
  have hv : V.card ≤ B := hb n hn hns S spec large prod four three ext
  apply le_trans _ (Nat.add_le_add hu hv)
  apply le_trans _ (Finset.card_union_le U V)
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hpP,hr,hs⟩ := Finset.mem_filter.mp hp
  obtain ⟨hm,_,he,_⟩ := Finset.mem_filter.mp hpP
  let d := (p+1)/2
  obtain ⟨hd,_,k,hk⟩ := (spec d).mp hs
  have eqn := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase n.primeFactors (fun q => 1+q^n.factorization q) hm] at eqn
  simp only [he,pow_one] at eqn
  have eqp : 1+p = 2*d := by dsimp [d]; omega
  rw [eqp] at eqn
  have hdvd : d ∣ ∏ q ∈ n.primeFactors.erase p, (1+q^n.factorization q) := by
    use k
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2*d by have := hd.pos; omega)
    calc
      _ = 2*n := eqn
      _ = _ := by rw [hk]; ring
  obtain ⟨q,hq,hdiv⟩ := (Prime.dvd_finsetProd_iff hd.prime (fun q => 1+q^n.factorization q)).mp hdvd
  by_cases h : q = 2
  · subst q
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpP,hr,hs,hdiv⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpP,hr,hs,q,hq,h,hdiv⟩)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R4_H2_R1_H2_R1
