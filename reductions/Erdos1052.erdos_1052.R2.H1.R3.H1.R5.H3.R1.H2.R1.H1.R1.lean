import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1

/-! Count rough exponents by the multiplicative orders realized at each recipient. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1

open Polynomial Finset

/-- A primitive divisor at a rough index lies beyond its exceptional prime. -/
def H1 : Prop :=
  ∀ p a : ℕ, p.Prime → p ≠ 2 → (∃ q ∈ a.primeFactors, 3 < q) →
    ∃ r ∈ (eval (p : ℤ) (cyclotomic (2 * a) ℤ)).natAbs.primeFactors,
      (2 * a).primeFactors.sup id < r ∧ orderOf (p : ZMod r) = 2 * a ∧
      a ∣ (r - 1) / 2

/-- Bound the occupied divisors of a single half predecessor that are
realized as half orders by supported prime-power components. -/
def H2 : Prop :=
  ∀ J : ℕ, ∃ M B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ E : Finset ℕ, E.card ≤ J → ∀ r ∈ E, r.Prime →
    (((r - 1) / 2).divisors.filter (fun a =>
      (∃ q ∈ a.primeFactors, M + 2 < q) ∧
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = a ∧
        orderOf (p : ZMod r) = 2 * a ∧
        (eval (p : ℤ) (cyclotomic (2 * a) ℤ)).natAbs.primeFactors ⊆
          insert ((2 * a).primeFactors.sup id) E)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1.H1 := by
  classical
  intro primitive occupied J
  obtain ⟨M, B, bound⟩ := occupied J
  refine ⟨M + 1, J * B, ?_⟩
  intro n hn four E A size src
  let F (r : ℕ) := ((r - 1) / 2).divisors.filter (fun a =>
    (∃ q ∈ a.primeFactors, M + 2 < q) ∧
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = a ∧
      orderOf (p : ZMod r) = 2 * a ∧
      (eval (p : ℤ) (cyclotomic (2 * a) ℤ)).natAbs.primeFactors ⊆
        insert ((2 * a).primeFactors.sup id) E)
  let S := E.filter Nat.Prime
  have cover : A ⊆ S.biUnion F := by
    intro a ha
    obtain ⟨⟨q, hq, big⟩, p, hp, odd, exp, supp⟩ := src a ha
    obtain ⟨r, hr, large, ord, dvd⟩ :=
      primitive p a (Nat.prime_of_mem_primeFactors hp) odd ⟨q, hq, by omega⟩
    have re : r ∈ E := (mem_insert.mp (supp hr)).resolve_left (ne_of_gt large)
    have qa := Nat.dvd_of_mem_primeFactors hq
    have az := (Nat.mem_primeFactors.mp hq).2.2
    have qi : q ∈ (2 * a).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, dvd_mul_of_dvd_right qa _, by omega⟩
    have qr : q ≤ (2 * a).primeFactors.sup id := le_sup (f := id) qi
    exact mem_biUnion.mpr ⟨r, mem_filter.mpr ⟨re, Nat.prime_of_mem_primeFactors hr⟩,
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd, by omega⟩, ⟨q, hq, by omega⟩,
        p, hp, odd, exp, ord, supp⟩⟩
  calc
    A.card ≤ (S.biUnion F).card := card_le_card cover
    _ ≤ ∑ r ∈ S, (F r).card := card_biUnion_le
    _ ≤ ∑ _r ∈ S, B := sum_le_sum fun r hr =>
      bound n hn four E size r (mem_filter.mp hr).1 (mem_filter.mp hr).2
    _ = S.card * B := by simp
    _ ≤ J * B := Nat.mul_le_mul_right B ((card_filter_le ..).trans size)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H3_R1_H2_R1_H1_R1
