import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2
-- Credit: @athenasgarden
-- Split: on whether a = padicValNat 2 n has a prime divisor d with d % 3 = 2.
-- The step already assumes a % 2 = 1. The two cases are genuinely different
-- problems, and they are the two routes in the guide for the parent reduction.
-- When such a d exists, the parent machinery (branch_odd) forces a distinct
-- prime r in S with r % 3 = 2 and r | 2 ^ d + 1 for each such d, so the number
-- of these d is at most S.card, and the non-admissibility hypothesis bounds
-- S.card through a small member of S. When no such d exists, every prime
-- divisor of a is 3 or congruent to 1 modulo 3, so m = p ^ (j + 1) with
-- p % 3 = 1 and m | a is built entirely from the 1 modulo 3 part of a, and
-- the bound must come from the weight method with the forced r instead; this
-- is also the case that contains the a = 7 ^ k dead end for the d-condition.
-- Proving the uniform bound on m in each case separately proves the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 →
    (∃ d : ℕ, d.Prime ∧ d ∣ padicValNat 2 n ∧ d % 3 = 2) →
    ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
    ∀ p j : ℕ, p.Prime → p % 3 = 1 → orderOf (-2 : ZMod r) = p ^ (j+1) →
    let a := padicValNat 2 n
    let m := p^(j+1)
    let e := n.factorization r
    let c := (2^(r-1)-1).factorization r
    let T := ∑ q∈n.primeFactors.erase 2, (1+q^n.factorization q).factorization r
    m∣a → m∣r-1 → r∣2^m+1 → e=c+a.factorization r+T →
    (∀ k : ℕ, r^e∣2^(a*r^k)+1 ↔ T≤k) →
    orderOf (-2:ZMod (r^e))=m*r^(a.factorization r+T) →
    (r∈S ∧ T=0 ∧ 2≤c ∧ 65536≤r ∧ r^2∣2^m+1 ∧ m*r^(e-c)∣a) → m≤A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 →
    ¬ (∃ d : ℕ, d.Prime ∧ d ∣ padicValNat 2 n ∧ d % 3 = 2) →
    ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
    ∀ p j : ℕ, p.Prime → p % 3 = 1 → orderOf (-2 : ZMod r) = p ^ (j+1) →
    let a := padicValNat 2 n
    let m := p^(j+1)
    let e := n.factorization r
    let c := (2^(r-1)-1).factorization r
    let T := ∑ q∈n.primeFactors.erase 2, (1+q^n.factorization q).factorization r
    m∣a → m∣r-1 → r∣2^m+1 → e=c+a.factorization r+T →
    (∀ k : ℕ, r^e∣2^(a*r^k)+1 ↔ T≤k) →
    orderOf (-2:ZMod (r^e))=m*r^(a.factorization r+T) →
    (r∈S ∧ T=0 ∧ 2≤c ∧ 65536≤r ∧ r^2∣2^m+1 ∧ m*r^(e-c)∣a) → m≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hup hS hcard hnot hfac3 haodd r hr p j hp hp3 hord a m e c T hm_a hm_r1 hr2m heq hk hord2 hbundle
  by_cases hcase : ∃ d : ℕ, d.Prime ∧ d ∣ padicValNat 2 n ∧ d % 3 = 2
  · exact (h1 n hup hS hcard hnot hfac3 haodd hcase r hr p j hp hp3 hord hm_a hm_r1 hr2m heq hk hord2 hbundle).trans (le_max_left _ _)
  · exact (h2 n hup hS hcard hnot hfac3 haodd hcase r hr p j hp hp3 hord hm_a hm_r1 hr2m heq hk hord2 hbundle).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
