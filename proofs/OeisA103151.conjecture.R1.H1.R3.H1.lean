import OMAReductions.R_OeisA103151_conjecture_R1_H1_R3
import Mathlib

open Finset

private theorem sieve_modEq_prod (a b : ℕ) (T : Finset ℕ)
    (hp : ∀ l ∈ T, l.Prime) :
    (a ≡ b [MOD ∏ l ∈ T, l]) ↔ ∀ l ∈ T, a ≡ b [MOD l] := by
  induction T using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert l T hl ih =>
    have hT : ∀ i ∈ T, i.Prime := fun i hi => hp i (mem_insert_of_mem hi)
    have hcop : l.Coprime (∏ i ∈ T, i) := Nat.coprime_prod_right_iff.mpr (by
      intro i hi
      exact (Nat.coprime_primes (hp l (mem_insert_self ..)) (hT i hi)).mpr
        (fun h => hl (h ▸ hi)))
    rw [prod_insert hl, ← Nat.modEq_and_modEq_iff_modEq_mul hcop, ih hT]
    simp

private theorem sieve_prod_indicator (T : Finset ℕ) (f : ℕ → Prop) [DecidablePred f] :
    ∏ i ∈ T, (if f i then (1 : ℚ) else 0) = if ∀ i ∈ T, f i then 1 else 0 := by
  classical
  by_cases h : ∀ i ∈ T, f i
  · rw [if_pos h]
    exact prod_eq_one (fun i hi => if_pos (h i hi))
  · obtain ⟨i, hi, hfi⟩ := not_forall₂.mp h
    rw [if_neg h]
    exact prod_eq_zero hi (if_neg hfi)

private theorem sieve_count (P S : Finset ℕ) (N : ℕ)
    (hS : ∀ l ∈ S, l.Prime ∧ 2 < l) :
    ((P.filter (fun p => ∀ l ∈ S, ¬ (2*p ≡ N [MOD l]))).card : ℚ) =
      ∑ T ∈ S.powerset,
        let d := ∏ l ∈ T, l
        (-1 : ℚ)^T.card * ((P.filter (fun p => 2*p ≡ N [MOD d])).card : ℚ) := by
  classical
  simp only [natCast_card_filter, mul_sum]
  rw [sum_comm (s := S.powerset)]
  apply sum_congr rfl
  intro p _
  let f (l : ℕ) : ℚ := if 2*p ≡ N [MOD l] then 1 else 0
  calc
    _ = ∏ l ∈ S, (if ¬ (2*p ≡ N [MOD l]) then (1 : ℚ) else 0) :=
      (sieve_prod_indicator S (fun l => ¬ (2*p ≡ N [MOD l]))).symm
    _ = ∏ l ∈ S, (1 - f l) := by
      apply prod_congr rfl
      intro l _
      by_cases h : 2*p ≡ N [MOD l] <;> simp [f, h]
    _ = _ := by
      rw [prod_sub (fun _ => (1 : ℚ)) f S]
      apply sum_congr rfl
      intro T hT
      have hp : ∀ l ∈ T, l.Prime := fun l hl => (hS l (mem_powerset.mp hT hl)).1
      simp [f, sieve_prod_indicator, sieve_modEq_prod _ _ T hp]

open scoped BigOperators

private theorem sieve_totient (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime) :
    (((∏ l ∈ T, l).totient : ℕ) : ℚ) = ∏ l ∈ T, ((l : ℚ) - 1) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    have hp := hT a (Finset.mem_insert_self a T)
    have ht (l) (hl : l ∈ T) := hT l (Finset.mem_insert_of_mem hl)
    have hc : a.Coprime (∏ l ∈ T, l) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro l hl
      exact (Nat.coprime_primes hp (ht l hl)).mpr (fun eq => ha (eq ▸ hl))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul hc, Nat.cast_mul,
      Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one, ih ht]

private theorem sieve_euler (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) :
    (∏ l ∈ S, (1 - 1 / ((l : ℚ) - 1))) =
      ∑ T ∈ S.powerset, (-1 : ℚ)^T.card / (∏ l ∈ T, l).totient := by
  classical
  simp_rw [sub_eq_add_neg (1 : ℚ), ← neg_div]
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.prod_div_distrib, Finset.prod_const, sieve_totient T
    (fun l hl => hS l (Finset.mem_powerset.mp hT hl))]

theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H1_R3.H1 := by
  classical
  intro P S N hS
  dsimp only
  rw [sieve_count P S N hS, sieve_euler S (fun l hl => (hS l hl).1), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro T _
  ring
