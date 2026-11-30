import OMAStatements.S_mo_361276
import Mathlib

-- Root `b ∈ [1, 2]` by the intermediate value theorem. With `c = 1 / b` and
-- `P m = ∑_{k < m} c^(k+1)`, `g^[m] y = y^(c^m) * a^(-P m)`. Take `a = b^(-1 / (1 + P n))`.

namespace OMA.P361276

theorem root (n : ℕ) : ∃ b : ℝ, 1 ≤ b ∧ b ^ (n + 1) - b ^ n - 1 = 0 := by
  have hc : ContinuousOn (fun b : ℝ => b ^ (n + 1) - b ^ n - 1) (Set.Icc 1 2) := by
    fun_prop
  have h := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hc
  have h0 : (0 : ℝ) ∈ Set.Icc ((1 : ℝ) ^ (n + 1) - 1 ^ n - 1) ((2 : ℝ) ^ (n + 1) - 2 ^ n - 1) := by
    constructor
    · norm_num
    · have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      rw [pow_succ]; linarith
  obtain ⟨b, ⟨hb1, -⟩, hb⟩ := h h0
  exact ⟨b, hb1, hb⟩

theorem iter (a b : ℝ) (ha : 0 < a) (m : ℕ) (y : ℝ) (hy : 0 < y) :
    (fun y : ℝ => (y / a) ^ (1 / b))^[m] y =
      y ^ ((1 / b) ^ m) * a ^ (-(∑ k ∈ Finset.range m, (1 / b) ^ (k + 1))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    set c := 1 / b
    set P := ∑ k ∈ Finset.range m, c ^ (k + 1)
    have e1 : y ^ (c ^ m) * a ^ (-P) / a = y ^ (c ^ m) * a ^ (-(P + 1)) := by
      rw [neg_add, Real.rpow_add ha, Real.rpow_neg_one]; ring
    have hP : ∑ k ∈ Finset.range (m + 1), c ^ (k + 1) = (P + 1) * c := by
      rw [Finset.sum_range_succ', add_mul, Finset.sum_mul]
      congr 1
    rw [e1, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hy.le,
      ← Real.rpow_mul ha.le, hP, pow_succ]
    ring_nf

end OMA.P361276

open OMA.P361276 in
theorem OMA.solution : type_of% @OMA.S_mo_361276.main := by
  intro n hn
  obtain ⟨b, hb1, hb⟩ := root n
  have hb0 : 0 < b := by linarith
  set c := 1 / b with hc
  set P := ∑ k ∈ Finset.range n, c ^ (k + 1) with hPdef
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun k _ => by positivity
  set a := b ^ (-(1 / (1 + P))) with hadef
  have ha : 0 < a := Real.rpow_pos_of_pos hb0 _
  refine ⟨a, b, ha, hb0, hb, ?_, ?_, ?_⟩
  · intro x hx
    rw [mul_div_cancel_left₀ _ ha.ne', ← Real.rpow_mul hx.le, mul_one_div_cancel hb0.ne',
      Real.rpow_one]
  · intro y hy
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hb0.ne', Real.rpow_one]
    field_simp
  · intro x hx
    have hd := (Real.hasDerivAt_rpow_const (p := b) (Or.inl hx.ne')).const_mul a
    refine hd.congr_deriv ?_
    rw [iter a b ha n x hx]
    have e1 : b - 1 = c ^ n := by
      have hbn : b ^ n * (b - 1) = 1 := by rw [pow_succ] at hb; linarith
      have hbn0 : b ^ n ≠ 0 := by positivity
      rw [hc, div_pow, one_pow]
      field_simp
      linarith
    have e2 : a * b = a ^ (-P) := by
      have h1 : (1 + P) ≠ 0 := by linarith
      rw [hadef, ← Real.rpow_mul hb0.le]
      rw [← Real.rpow_add_one hb0.ne']
      congr 1
      field_simp
      ring
    rw [e1, ← e2]
    ring
