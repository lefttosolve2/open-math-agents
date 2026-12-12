import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H2_R2
import Mathlib

/-! Bound the omitted valuation by the number of contributors times their maximum. -/
-- Source: reductions/Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R1.H2.R2.lean

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H2_R2_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1

private def Uniform (P : ℕ → Finset ℕ → ℕ → Prop) : Prop :=
  ∀ q : ℕ, ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
    q.Prime → q ≠ 2 →
      P q T E

/-- Bound how many omitted primes contribute to q. -/
def H1 : Prop :=
  Uniform (fun q T K => (T.filter (fun r => (r + 1).factorization q ≠ 0)).card ≤ K)

/-- Bound each omitted contribution. -/
def H2 : Prop :=
  Uniform (fun q T M => ∀ r ∈ T, (r + 1).factorization q ≤ M)

private lemma bounded_sum (T : Finset ℕ) (f : ℕ → ℕ) {K M : ℕ}
    (hcount : (T.filter (fun r => f r ≠ 0)).card ≤ K)
    (hmax : ∀ r ∈ T, f r ≤ M) : ∑ r ∈ T, f r ≤ K * M := by
  let U := T.filter (fun r => f r ≠ 0)
  calc
    ∑ r ∈ T, f r = ∑ r ∈ U, f r := by
      unfold U
      rw [sum_filter_ne_zero]
    _ ≤ ∑ _r ∈ U, M := sum_le_sum fun r hr => hmax r (mem_filter.mp hr).1
    _ = U.card * M := by rw [sum_const, nsmul_eq_mul] <;> simp
    _ ≤ K * M := Nat.mul_le_mul_right M hcount

-- Source: reductions/Erdos1052.erdos_1052.R2.lean
private lemma total {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (q : ℕ) :
    n.factorization q ≤ ∑ r ∈ n.primeFactors, (1 + r ^ n.factorization r).factorization q := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have h : n.factorization q ≤ (2 * n).factorization q :=
    Nat.factorization_le_factorization_mul_right (b := n) (by decide : (2 : ℕ) ≠ 0) q
  rw [← hsum, Nat.factorization_prod_apply (g := fun r => 1 + r ^ n.factorization r) (S := n.primeFactors) (p := q) (fun r _ => by positivity)] at h
  exact h

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H2_R2.H2 := by
  intro countBound maxBound q
  obtain ⟨K, hK⟩ := countBound q
  obtain ⟨M, hM⟩ := maxBound q
  refine ⟨K * M, ?_⟩
  intro n hn ha hb S R c T hs hr htwo hq hq2
  have hsub : T ⊆ n.primeFactors :=
    (filter_subset _ _).trans (filter_subset _ _)
  have hsum := bounded_sum T (fun r => (r + 1).factorization q)
    (K := K) (M := M) (hK n hn ha hb hs hr htwo hq hq2)
    (hM n hn ha hb hs hr htwo hq hq2)
  have heq : (∑ r ∈ T, (1 + r ^ n.factorization r).factorization q) =
      ∑ r ∈ T, (r + 1).factorization q := by
    refine sum_congr rfl ?_
    intro r h
    have hr1 : n.factorization r = 1 := (mem_filter.mp (mem_filter.mp h).1).2.2
    rw [hr1, pow_one, add_comm 1]
  have h := total hn q
  rw [← sum_sdiff hsub, heq] at h
  exact h.trans (Nat.add_le_add_left hsum _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H2_R2_H2_R1
