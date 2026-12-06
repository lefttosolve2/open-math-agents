import OMAStatements.S_mo_236806
import Mathlib

/-!
# Proof of mo-236806

Proves `∏ t ∈ Finset.Icc 1 N, 1 / (2 - z ^ t) = 1 / (2 ^ (1 + N) * ∏ j ∈ Finset.range (1 + N), (1 - (1 / 2) * z ^ j))`
over any field of characteristic zero (`ℂ` and `ℝ`), by factoring out the `j = 0` factor
`2 * (1 - 1 / 2) = 1` and distributing one factor of `2` into each of the remaining `N` factors
`j ∈ Finset.Icc 1 N`. Equality of the real functions immediately yields equality of their
`k`-th iterated derivatives.
-/

open OMA.S_mo_236806

private lemma prod_id_field {K : Type*} [Field K] [CharZero K] (N : ℕ) (z : K) :
    ∏ t ∈ Finset.Icc 1 N, (1 / (2 - z ^ t)) =
      1 / (2 ^ (1 + N) * ∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : K) * z ^ j)) := by
  have hsplit : Finset.range (1 + N) = insert 0 (Finset.Icc 1 N) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0_nmem : (0 : ℕ) ∉ Finset.Icc 1 N := by simp
  have hden : (2 : K) ^ (1 + N) * ∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : K) * z ^ j) =
      ∏ x ∈ Finset.Icc 1 N, (2 - z ^ x) := by
    rw [hsplit, Finset.prod_insert h0_nmem, pow_zero, mul_one, pow_add, pow_one]
    have htwo : (2 : K) * (2 : K) ^ N *
        ((1 - (1 / 2 : K)) * ∏ j ∈ Finset.Icc 1 N, (1 - (1 / 2 : K) * z ^ j)) =
        (2 : K) ^ N * ∏ j ∈ Finset.Icc 1 N, (1 - (1 / 2 : K) * z ^ j) := by ring
    rw [htwo]
    have hcard : (Finset.Icc 1 N).card = N := by simp
    have hpow : (2 : K) ^ N = ∏ _ ∈ Finset.Icc 1 N, (2 : K) := by
      rw [Finset.prod_const, hcard]
    rw [hpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x _ => by ring
  rw [hden, one_div, ← Finset.prod_inv_distrib]
  simp only [one_div]

theorem OMA.solution : type_of% @OMA.S_mo_236806.main := by
  intro N
  constructor
  · intro z
    exact prod_id_field N z
  · intro k
    have hfun : (fun z : ℝ => ∏ t ∈ Finset.Icc 1 N, (1 / (2 - z ^ t))) =
        (fun z : ℝ =>
          1 / (2 ^ (1 + N) * ∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : ℝ) * z ^ j))) := by
      ext z
      exact prod_id_field N z
    rw [hfun]
