import OMAStatements.S_oeis_a327966
import Mathlib

-- Reduce termination of the tamed arithmetic derivative to excluding escape and positive cycles.
-- Credit: @para1lel

namespace OMA.R_oeis_a327966_R1

open Function OMA.S_oeis_a327966

private theorem reduced_factorization (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (reducePrimeExponents n).factorization p < p := by
  unfold reducePrimeExponents
  rw [Nat.factorization_prod_apply
    (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  have off_diagonal (q : ℕ) (hq : q ∈ n.primeFactors) (hne : q ≠ p) :
      (q ^ (n.factorization q % q)).factorization p = 0 := by
    simp [(Nat.prime_of_mem_primeFactors hq).factorization_pow, hne]
  by_cases hmem : p ∈ n.primeFactors
  · rw [Finset.sum_eq_single_of_mem p hmem off_diagonal, hp.factorization_pow]
    simpa using Nat.mod_lt (n.factorization p) hp.pos
  · rw [Finset.sum_eq_zero (fun q hq => off_diagonal q hq (ne_of_mem_of_not_mem hq hmem))]
    exact hp.pos

private theorem step_factorization (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (step n).factorization p < p := by
  by_cases h : n ≤ 1
  · simpa [step, h] using hp.pos
  · simpa only [step, if_neg h] using reduced_factorization (arithmeticDerivative n) hp

/-- Every orbit starting with reduced exponents visits some finite interval at arbitrarily late times. -/
def H1 : Prop :=
  ∀ n : ℕ, (∀ p : ℕ, p.Prime → n.factorization p < p) →
    ∃ B : ℕ, ∀ cutoff : ℕ, ∃ t : ℕ, cutoff ≤ t ∧ step^[t] n ≤ B

/-- No integer above one with reduced exponents returns to itself in a positive number of steps. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → (∀ p : ℕ, p.Prime → n.factorization p < p) →
    ∀ t : ℕ, 0 < t → step^[t] n ≠ n

private theorem repeated_value {n B : ℕ}
    (returns : ∀ cutoff : ℕ, ∃ t : ℕ, cutoff ≤ t ∧ step^[t] n ≤ B) :
    ∃ i j : ℕ, i < j ∧ step^[i] n = step^[j] n := by
  classical
  choose visit hvisit using returns
  let t : ℕ → ℕ := Nat.rec (visit 0) (fun _ prev => visit (prev + 1))
  have ht : StrictMono t := strictMono_nat_of_lt_succ fun k =>
    (Nat.lt_succ_self (t k)).trans_le (hvisit (t k + 1)).1
  have hbound (k : ℕ) : step^[t k] n ≤ B := by
    cases k with
    | zero => exact (hvisit 0).2
    | succ k => exact (hvisit (t k + 1)).2
  let values (k : ℕ) : Fin (B + 1) := ⟨step^[t k] n, Nat.lt_succ_of_le (hbound k)⟩
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite values
  have hvalue : step^[t i] n = step^[t j] n := congrArg Fin.val heq
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ⟨t i, t j, ht hij, hvalue⟩
  · exact ⟨t j, t i, ht hji, hvalue.symm⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a327966.main := by
  intro hreturns hcycles n
  obtain ⟨B, hB⟩ := hreturns (step n) (fun _ hp => step_factorization n hp)
  obtain ⟨i, j, hij, heq⟩ := repeated_value hB
  have hperiod : step^[j - i] (step^[i] (step n)) = step^[i] (step n) := by
    rw [← iterate_add_apply, Nat.sub_add_cancel hij.le]
    exact heq.symm
  have hsmall : step^[i] (step n) ≤ 1 := by
    by_contra! hlarge
    have hvaluation (p : ℕ) (hp : p.Prime) : (step^[i] (step n)).factorization p < p := by
      rw [← iterate_succ_apply, iterate_succ_apply']
      exact step_factorization (step^[i] n) hp
    exact hcycles _ hlarge hvaluation _ (Nat.sub_pos_of_lt hij) hperiod
  refine ⟨(i + 1).succ, ?_⟩
  rw [iterate_succ_apply' step (i + 1) n, iterate_succ_apply step i n]
  exact if_pos hsmall

end OMA.R_oeis_a327966_R1
