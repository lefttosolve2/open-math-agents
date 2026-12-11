import OMAStatements.S_oeis_a007808
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

open scoped BigOperators

namespace OMA.P_oeis_a007808

open OMA.S_oeis_a007808

private noncomputable def pExp (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / k.factorial

private lemma closed (n : ℕ) (hn : 1 ≤ n) :
    (a007808 n : ℝ) = n.factorial * n * (pExp n - 2) + 1 ∧
    ∑ j ∈ Finset.range n, (a007808 (j + 1) : ℝ) = (n + 1).factorial * (pExp n - 2) + 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num [a007808, pExp, Finset.sum_range_succ]
    | succ m =>
      obtain ⟨iha, ihs⟩ := ih (by omega)
      have hp : pExp (m + 2) = pExp (m + 1) + 1 / (m + 2).factorial := Finset.sum_range_succ _ _
      have ha : (a007808 (m + 2) : ℝ) = (m + 2).factorial * (m + 2 : ℕ) * (pExp (m + 2) - 2) + 1 := by
        rw [a007808, Fin.sum_univ_eq_sum_range (fun j => a007808 (j + 1))]
        push_cast; rw [iha, ihs, hp, Nat.factorial_succ (m + 1)]; push_cast; field_simp; ring
      refine ⟨ha, ?_⟩
      rw [Finset.sum_range_succ, ha, ihs, hp, Nat.factorial_succ (m + 2),
        Nat.factorial_succ (m + 1)]
      push_cast; field_simp; ring

private lemma round_formula (n : ℕ) (hn : 1 ≤ n) :
    round ((n.factorial : ℝ) * n * (Real.exp 1 - 2)) = (a007808 n : ℤ) := by
  have h1 := Real.sum_le_exp_of_nonneg zero_le_one (n + 2)
  have h2 := Real.exp_bound' zero_le_one le_rfl n.succ_pos
  simp only [one_pow, Finset.sum_range_succ _ (n + 1), Nat.factorial_succ] at h1 h2
  rw [round_eq, Int.floor_eq_iff]
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast [(closed n hn).1, pExp] at *
  field_simp at h1 h2
  constructor <;> nlinarith [Real.exp_pos 1, Nat.factorial_pos n]

private lemma egf_formula (x : ℝ) (hx : |x| < 1) :
    HasSum (fun n : ℕ => (a007808 n : ℝ) / n.factorial * x ^ n)
      (1 + (-(x ^ 2 + 1) * Real.exp (-x) + 1) * Real.exp x / (-1 + x) ^ 2) := by
  have hx' : ‖x‖ < 1 := by simpa using hx
  have h1mx : 1 - x ≠ 0 := by have := abs_lt.1 hx; linarith
  rw [show 1 + (-(x ^ 2 + 1) * Real.exp (-x) + 1) * Real.exp x / (-1 + x) ^ 2 =
      Real.exp x * (1 / (1 - x) ^ 2) - 2 * (x / (1 - x) ^ 2) by
    rw [Real.exp_neg, show (-1 + x) ^ 2 = (1 - x) ^ 2 by ring]; field_simp; ring]
  have hExp : HasSum (fun k : ℕ => x ^ k / k.factorial) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  have hGeo := hasSum_coe_mul_geometric_of_norm_lt_one hx'
  have hInv : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * x ^ k) (1 / (1 - x) ^ 2) := by
    have h := hGeo.add (hasSum_geometric_of_norm_lt_one hx')
    rw [show x / (1 - x) ^ 2 + (1 - x)⁻¹ = 1 / (1 - x) ^ 2 by field_simp; ring] at h
    exact h.congr_fun fun k => by push_cast; ring
  have hE : Summable fun k => ‖x ^ k / (k.factorial : ℝ)‖ := hExp.summable.abs
  have hI : Summable fun k => ‖((k + 1 : ℕ) : ℝ) * x ^ k‖ := hInv.summable.abs
  have hC := (summable_norm_sum_mul_antidiagonal_of_summable_norm hE hI).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hE hI,
    hExp.tsum_eq, hInv.tsum_eq] at hC
  have hsum (n : ℕ) : ∑ p ∈ Finset.antidiagonal n,
      (x ^ p.1 / (p.1.factorial : ℝ)) * (((p.2 + 1 : ℕ) : ℝ) * x ^ p.2) =
      (∑ k ∈ Finset.range (n + 1), ((n + 1 - k : ℕ) : ℝ) / k.factorial) * x ^ n := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => (x ^ a / (a.factorial : ℝ)) * (((b + 1 : ℕ) : ℝ) * x ^ b)), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [show n - k + 1 = n + 1 - k by omega,
      show x ^ k / (k.factorial : ℝ) * (((n + 1 - k : ℕ) : ℝ) * x ^ (n - k)) =
        ((n + 1 - k : ℕ) : ℝ) / k.factorial * (x ^ k * x ^ (n - k)) by ring,
      ← pow_add, Nat.add_sub_of_le (by omega)]
  refine (hC.sub (hGeo.mul_left 2)).congr_fun fun n => ?_
  rw [hsum]
  cases n with
  | zero => simp [a007808]
  | succ m =>
    have h1 : ∑ k ∈ Finset.range (m + 2), ((m + 2 - k : ℕ) : ℝ) / k.factorial =
        (m + 2 : ℕ) * pExp (m + 1) - ∑ k ∈ Finset.range (m + 2), (k : ℝ) / k.factorial := by
      rw [pExp, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [Nat.cast_sub (by omega), sub_div, mul_one_div]
    have h2 : ∑ k ∈ Finset.range (m + 2), (k : ℝ) / k.factorial = pExp m := by
      rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_div, add_zero, pExp]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.factorial_succ, Nat.cast_mul]
      have : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have hp : pExp (m + 1) = pExp m + 1 / (m + 1).factorial := Finset.sum_range_succ _ _
    have hfnz : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
    rw [h1, h2, (closed (m + 1) (by omega)).1, hp]
    push_cast; field_simp; ring

end OMA.P_oeis_a007808

theorem OMA.solution : type_of% @OMA.S_oeis_a007808.main :=
  ⟨OMA.P_oeis_a007808.round_formula, OMA.P_oeis_a007808.egf_formula⟩
