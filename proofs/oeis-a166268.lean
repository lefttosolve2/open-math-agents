import OMAStatements.S_oeis_a166268
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Proof of OEIS A166268 identities

For every natural number `n`, we prove that `2 * a166268 n = a166270 n` and
`a166268 n = a165605 (2 * n)`.

Setting `N = 4 * n + 1` and `m = 24 * n + 7 = 6 * N + 1`, the three sequences
are partial sums of `i ↦ jacobiSym (i : ℤ) m` over the first `N`, `2 * N`, and
`3 * N` positive integers. Splitting the `2 * N` sum modulo 2 and the `3 * N`
sum modulo 3, and using the Jacobi symbol values `(-1 | m) = -1`, `(2 | m) = 1`,
and `(3 | m) = -1`, yields linear relations among the three length-`N` blocks
that immediately imply both identities.
-/

namespace OMA.A166268Proof

open OMA.S_oeis_a166268

private lemma jacobiSym_neg_one_mod24 (n : ℕ) :
    jacobiSym (-1) (24 * n + 7) = -1 := by
  rw [jacobiSym.at_neg_one (⟨12 * n + 3, by omega⟩ : Odd (24 * n + 7))]
  have h4 : ((24 * n + 7 : ℕ) : ZMod 4) = 3 := by
    rw [← ZMod.natCast_mod]
    norm_num [show (24 * n + 7) % 4 = 3 by omega]
  rw [h4]
  decide

private lemma jacobiSym_two_mod24 (n : ℕ) :
    jacobiSym 2 (24 * n + 7) = 1 := by
  rw [jacobiSym.at_two (⟨12 * n + 3, by omega⟩ : Odd (24 * n + 7))]
  have h8 : ((24 * n + 7 : ℕ) : ZMod 8) = 7 := by
    rw [← ZMod.natCast_mod]
    norm_num [show (24 * n + 7) % 8 = 7 by omega]
  rw [h8]
  decide

private lemma jacobiSym_three_mod24 (n : ℕ) :
    jacobiSym 3 (24 * n + 7) = -1 := by
  have hrec := jacobiSym.quadratic_reciprocity_three_mod_four
    (by decide : 3 % 4 = 3) (by omega : (24 * n + 7) % 4 = 3)
  have hmod : jacobiSym (24 * n + 7 : ℕ) 3 = jacobiSym 1 3 := by
    rw [jacobiSym.mod_left]
    have : ((24 * n + 7 : ℕ) : ℤ) % (3 : ℕ) = 1 := by omega
    rw [this]
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, hrec, hmod, jacobiSym.one_left]

private lemma jacobiSym_sub_mod24 (n : ℕ) (a : ℤ) :
    jacobiSym ((24 * n + 7 : ℕ) - a) (24 * n + 7) = -jacobiSym a (24 * n + 7) := by
  have h1 : jacobiSym ((24 * n + 7 : ℕ) - a) (24 * n + 7) =
      jacobiSym (-a) (24 * n + 7) := by
    rw [jacobiSym.mod_left, jacobiSym.mod_left (-a)]
    congr 1
    rw [sub_eq_add_neg, Int.add_emod_left]
  rw [h1, show -a = (-1) * a by ring, jacobiSym.mul_left, jacobiSym_neg_one_mod24]
  ring

private lemma jacobiSym_add_mod24 (n : ℕ) (a : ℤ) :
    jacobiSym (a + (24 * n + 7 : ℕ)) (24 * n + 7) = jacobiSym a (24 * n + 7) := by
  rw [jacobiSym.mod_left, jacobiSym.mod_left a]
  congr 1
  exact Int.add_emod_right a _

private lemma jacobiSym_two_mul_mod24 (n : ℕ) (a : ℤ) :
    jacobiSym (2 * a) (24 * n + 7) = jacobiSym a (24 * n + 7) := by
  rw [jacobiSym.mul_left, jacobiSym_two_mod24, one_mul]

private lemma jacobiSym_three_mul_mod24 (n : ℕ) (a : ℤ) :
    jacobiSym (3 * a) (24 * n + 7) = -jacobiSym a (24 * n + 7) := by
  rw [jacobiSym.mul_left, jacobiSym_three_mod24]
  ring

private lemma sum_range_two_mul (k : ℕ) (g : ℕ → ℤ) :
    ∑ i ∈ Finset.range (2 * k), g i =
      ∑ j ∈ Finset.range k, g (2 * j) + ∑ j ∈ Finset.range k, g (2 * j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

private lemma sum_range_three_mul (k : ℕ) (g : ℕ → ℤ) :
    ∑ i ∈ Finset.range (3 * k), g i =
      ∑ j ∈ Finset.range k, g (3 * j) +
      ∑ j ∈ Finset.range k, g (3 * j + 1) +
      ∑ j ∈ Finset.range k, g (3 * j + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

lemma main_proof :
    ∀ n : ℕ, 2 * a166268 n = a166270 n ∧ a166268 n = a165605 (2 * n) := by
  intro n
  let m : ℕ := 24 * n + 7
  let N : ℕ := 4 * n + 1
  let f : ℕ → ℤ := fun i => jacobiSym (i : ℤ) m
  have hf0 : f 0 = 0 := by
    simp [f, m, jacobiSym.zero_left (by omega : 1 < 24 * n + 7)]
  have hS1 : a166268 n = ∑ j ∈ Finset.range N, f (j + 1) := by
    change ∑ i ∈ Finset.range (2 * (2 * n) + 2), jacobiSym (i : ℤ) (12 * (2 * n) + 7) = _
    rw [show 2 * (2 * n) + 2 = N + 1 by omega, show 12 * (2 * n) + 7 = m by omega]
    change ∑ i ∈ Finset.range (N + 1), f i = _
    rw [Finset.sum_range_succ', hf0, add_zero]
  have hS2 : a166270 n = ∑ j ∈ Finset.range (2 * N), f (j + 1) := by
    change ∑ i ∈ Finset.range (4 * (2 * n) + 3), jacobiSym (i : ℤ) (12 * (2 * n) + 7) = _
    rw [show 4 * (2 * n) + 3 = 2 * N + 1 by omega, show 12 * (2 * n) + 7 = m by omega]
    change ∑ i ∈ Finset.range (2 * N + 1), f i = _
    rw [Finset.sum_range_succ', hf0, add_zero]
  have hS3 : a165605 (2 * n) = ∑ j ∈ Finset.range (3 * N), f (j + 1) := by
    change ∑ i ∈ Finset.range (2 * (3 * (2 * n) + 1) + 2),
      jacobiSym (i : ℤ) (4 * (3 * (2 * n) + 1) + 3) = _
    rw [show 2 * (3 * (2 * n) + 1) + 2 = 3 * N + 1 by omega,
      show 4 * (3 * (2 * n) + 1) + 3 = m by omega]
    change ∑ i ∈ Finset.range (3 * N + 1), f i = _
    rw [Finset.sum_range_succ', hf0, add_zero]
  let A : ℤ := ∑ j ∈ Finset.range N, f (j + 1)
  let B : ℤ := ∑ j ∈ Finset.range N, f (N + j + 1)
  let C : ℤ := ∑ j ∈ Finset.range N, f (2 * N + j + 1)
  have hAB : ∑ j ∈ Finset.range (2 * N), f (j + 1) = A + B := by
    rw [show 2 * N = N + N by omega, Finset.sum_range_add]
  have hABC : ∑ j ∈ Finset.range (3 * N), f (j + 1) = A + B + C := by
    rw [show 3 * N = 2 * N + N by omega, Finset.sum_range_add, hAB]
  have hmod2 : A + B = -C + A := by
    rw [← hAB, sum_range_two_mul]
    have hodd : ∑ j ∈ Finset.range N, f (2 * j + 1) = -C := by
      rw [← Finset.sum_range_reflect (fun j => f (2 * j + 1)) N, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < N := Finset.mem_range.mp hj
      have hcast : ((2 * (N - 1 - j) + 1 : ℕ) : ℤ) =
          (m : ℤ) - 2 * ((2 * N + j + 1 : ℕ) : ℤ) := by omega
      simp only [f]
      rw [hcast, jacobiSym_sub_mod24, jacobiSym_two_mul_mod24]
    have heven : ∑ j ∈ Finset.range N, f (2 * j + 1 + 1) = A := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcast : ((2 * j + 1 + 1 : ℕ) : ℤ) = 2 * ((j + 1 : ℕ) : ℤ) := by omega
      simp only [f]
      rw [hcast, jacobiSym_two_mul_mod24]
    rw [hodd, heven]
  have hmod3 : A + B + C = B + (-C) + (-A) := by
    rw [← hABC, sum_range_three_mul]
    have hr1 : ∑ j ∈ Finset.range N, f (3 * j + 1) = B := by
      rw [← Finset.sum_range_reflect (fun j => f (3 * j + 1)) N]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < N := Finset.mem_range.mp hj
      have hcast : ((3 * (N - 1 - j) + 1 : ℕ) : ℤ) =
          (m : ℤ) - 3 * ((N + j + 1 : ℕ) : ℤ) := by omega
      simp only [f]
      rw [hcast, jacobiSym_sub_mod24, jacobiSym_three_mul_mod24, neg_neg]
    have hr2 : ∑ j ∈ Finset.range N, f (3 * j + 1 + 1) = -C := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcast : ((3 * j + 1 + 1 : ℕ) : ℤ) + (m : ℤ) =
          3 * ((2 * N + j + 1 : ℕ) : ℤ) := by omega
      simp only [f]
      rw [← jacobiSym_add_mod24, hcast, jacobiSym_three_mul_mod24]
    have hr3 : ∑ j ∈ Finset.range N, f (3 * j + 2 + 1) = -A := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcast : ((3 * j + 2 + 1 : ℕ) : ℤ) = 3 * ((j + 1 : ℕ) : ℤ) := by omega
      simp only [f]
      rw [hcast, jacobiSym_three_mul_mod24]
    rw [hr1, hr2, hr3]
  rw [hS1, hS2, hS3, hAB, hABC]
  constructor <;> omega

end OMA.A166268Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a166268.main :=
  OMA.A166268Proof.main_proof
