import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R3_H1_R1

/-! The simple odd primes have unique sources in the exponent-seven balance.
Two of the seven available primes in the residue class 2 modulo 3 are already
used by the initial factor and by 137+1. -/
-- Credit: @para1lel. Uses @muhuuh's exponent-seven balance reduction.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R3_H1_R1_H2_R1
open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- At most five primes in class 1 have an odd class-2 divisor of p+1 or an even dyadic valuation. -/
def H1 : Prop := ∀ (a : ℕ) (P : Finset ℕ), 0<a → Even a →
    (∀ p∈P, p.Prime ∧ p≠2 ∧ p≠3) →
    (2^a+1)*2188*(∏ p∈P, (p+1))=2^(a+1)*2187*(∏ p∈P, p) →
    (P.filter (fun p => p%3=1 ∧ (Even ((p+1).factorization 2) ∨
      ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q%3=2 ∧ q∣p+1))).card ≤ 5

/-- It suffices to bound primes whose successor has odd dyadic valuation and whose odd prime divisors all lie in class 1. -/
def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → 262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (¬1291 ∣ n) → (¬1048576 ∣ padicValNat 2 n) → padicValNat 2 n % 2 = 0 →
    (((n.primeFactors.erase 2).erase 3).filter (fun p => p % 3 = 1 ∧ Odd ((p+1).factorization 2) ∧
      ¬ ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q%3=2 ∧ q∣p+1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R3_H1_R1.H2 := by
  rintro exc ⟨K, core⟩
  refine ⟨5+K, ?_⟩
  intro n perfect kernel seven large sieve fermat no1291 nohigh even
  have hn : n ≠ 0 := perfect.2.ne'
  have simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp h2 h3
    have prime := Nat.prime_of_mem_primeFactors hp
    have pos := prime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬2 ≤ n.factorization p := fun h =>
      h3 ((kernel p).mp ⟨prime, h2, (prime.pow_dvd_iff_le_factorization hn).mpr h⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn⟩
  obtain ⟨hpr, balance⟩ := kernel_balance_one perfect h3 (by decide) simple
  rw [seven] at balance
  have heqP : (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3} : Finset ℕ)) =
      (n.primeFactors.erase 2).erase 3 := by
    ext p
    simp [and_comm]
  rw [heqP] at hpr balance
  have balNat : (2 ^ n.factorization 2 + 1) * 2188 *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (p + 1)) =
      2 ^ (n.factorization 2 + 1) * 2187 * (∏ p ∈ (n.primeFactors.erase 2).erase 3, p) := by
    exact balance
  let P := (n.primeFactors.erase 2).erase 3
  have ha : n.factorization 2=padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hE := exc (n.factorization 2) P (by omega) (Nat.even_iff.mpr (by omega))
    (fun p hp => ⟨(hpr p hp).1,(hpr p hp).2,ne_of_mem_erase hp⟩) balNat
  have hK := core n perfect kernel seven large sieve fermat no1291 nohigh even
  let E := P.filter (fun p => p%3=1 ∧ (Even ((p+1).factorization 2) ∨
    ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q%3=2 ∧ q∣p+1))
  let C := P.filter (fun p => p%3=1 ∧ Odd ((p+1).factorization 2) ∧
    ¬ ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q%3=2 ∧ q∣p+1)
  have hsub : P.filter (fun p => p%3=1) ⊆ E∪C := by
    intro p hp
    obtain ⟨hp,hm⟩ := mem_filter.mp hp
    by_cases bad : Even ((p+1).factorization 2) ∨ ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q%3=2 ∧ q∣p+1
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hm,bad⟩)
    · push_neg at bad
      exact mem_union_right _ (mem_filter.mpr ⟨hp,hm,by simpa using bad.1,by simpa using bad.2⟩)
  exact (card_le_card hsub).trans ((card_union_le E C).trans (Nat.add_le_add hE hK))
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H1_R3_H1_R1_H2_R1
