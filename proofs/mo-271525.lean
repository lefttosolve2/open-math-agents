import OMAStatements.S_mo_271525
import Mathlib

/-!
# Proof of MO 271525: Non-identical coin flip distribution polynomial and FFT work bound

1. By induction on `h`, `tree p s h = ∏ i ∈ range (2 ^ h), (C (p (s + i)) * X + C (1 - p (s + i)))`.
   Expanding the product via `Finset.prod_add` over `powerset` gives the coefficient formula.
2. By induction on `n`, `2 * (n + 1)^2 + (n + 1) ≤ 2 * (n + 2)^2` gives `work A n ≤ A * 2^n * (n + 1)^2`.
-/

namespace OMA.Mo271525

open Polynomial

private lemma tree_eq_prod (p : ℕ → ℝ) :
    ∀ (h s : ℕ), OMA.S_mo_271525.tree p s h =
      ∏ i ∈ Finset.range (2 ^ h), (C (p (s + i)) * X + C (1 - p (s + i))) := by
  intro h
  induction h with
  | zero =>
    intro s
    simp [OMA.S_mo_271525.tree]
  | succ m ih =>
    intro s
    rw [OMA.S_mo_271525.tree, ih s, ih (s + 2 ^ m)]
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    rw [hpow, Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [add_assoc]

end OMA.Mo271525

theorem OMA.solution : type_of% @OMA.S_mo_271525.main := by
  intro n p _ A
  constructor
  · intro k
    rw [OMA.Mo271525.tree_eq_prod p n 0]
    simp only [Nat.zero_add]
    rw [Finset.prod_add (fun i => Polynomial.C (p i) * Polynomial.X)
      (fun i => Polynomial.C (1 - p i)) (Finset.range (2 ^ n))]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hprod1 : ∏ i ∈ t, (Polynomial.C (p i) * Polynomial.X) =
        Polynomial.C (∏ i ∈ t, p i) * Polynomial.X ^ t.card := by
      rw [Finset.prod_mul_distrib, map_prod, Finset.prod_const]
    have hprod2 : ∏ i ∈ Finset.range (2 ^ n) \ t, Polynomial.C (1 - p i) =
        Polynomial.C (∏ i ∈ Finset.range (2 ^ n) \ t, (1 - p i)) :=
      (map_prod Polynomial.C _ _).symm
    rw [hprod1, hprod2]
    have hmul : Polynomial.C (∏ i ∈ t, p i) * Polynomial.X ^ t.card *
        Polynomial.C (∏ i ∈ Finset.range (2 ^ n) \ t, (1 - p i)) =
        Polynomial.C ((∏ i ∈ t, p i) * ∏ i ∈ Finset.range (2 ^ n) \ t, (1 - p i)) *
          Polynomial.X ^ t.card := by
      rw [map_mul]; ring
    rw [hmul, Polynomial.coeff_C_mul_X_pow, eq_comm]
  · induction n with
    | zero => simp [OMA.S_mo_271525.work]
    | succ m ih =>
      rw [OMA.S_mo_271525.work]
      have hquad : 2 * (m + 1) ^ 2 + (m + 1) ≤ 2 * (m + 2) ^ 2 := by nlinarith
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      calc
        2 * OMA.S_mo_271525.work A m + A * 2 ^ m * (m + 1) ≤
            2 * (A * 2 ^ m * (m + 1) ^ 2) + A * 2 ^ m * (m + 1) := by gcongr
        _ = A * 2 ^ m * (2 * (m + 1) ^ 2 + (m + 1)) := by ring
        _ ≤ A * 2 ^ m * (2 * (m + 2) ^ 2) := by gcongr
        _ = A * 2 ^ (m + 1) * (m + 1 + 1) ^ 2 := by rw [hpow]; ring
