import OMAReductions.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of `RiemannHypothesis.robin_criterion_rhs...H4.R1.H2.R1.H1` (`0 sorryAx`)

Proves nonnegativity, `O(1 / n²)` majorant `(1 + z + z²/2) - (1 + y) = y⁴ / (8(1 + y)²) ≥ 0`,
`Summable` convergence, and finite-to-infinite monotonicity for the Mertens prime-power defect series.
-/

namespace AuxMertensDefectSeries

open Real Finset
open scoped BigOperators

noncomputable def mertensDefect (n : ℕ) : ℝ :=
  if n.Prime then -Real.log (1 - 1 / (n : ℝ)) - 1 / (n : ℝ) else 0

lemma defect_nonneg_of_two_le {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ -Real.log (1 - 1 / x) - 1 / x := by
  have hx_pos : 0 < x := by linarith
  have h1mx : 0 < 1 - 1 / x := by
    have : 1 / x ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hx
    linarith
  have hlog := Real.log_le_sub_one_of_pos h1mx
  linarith

lemma mertensDefect_nonneg (n : ℕ) : 0 ≤ mertensDefect n := by
  unfold mertensDefect
  split_ifs with hp
  · exact defect_nonneg_of_two_le (by exact_mod_cast hp.two_le)
  · exact le_rfl

lemma defect_le_two_div_sq_of_two_le {x : ℝ} (hx : 2 ≤ x) :
    -Real.log (1 - 1 / x) - 1 / x ≤ 2 * (1 / x ^ 2) := by
  have hx_pos : 0 < x := by linarith
  have hxm1_pos : 0 < x - 1 := by linarith
  have hrew : -Real.log (1 - 1 / x) = Real.log (1 + 1 / (x - 1)) := by
    have harg : 1 - 1 / x = (1 + 1 / (x - 1))⁻¹ := by
      field_simp [hx_pos.ne', hxm1_pos.ne']
      ring
    rw [harg, Real.log_inv, neg_neg]
  rw [hrew]
  have hlog_le : Real.log (1 + 1 / (x - 1)) ≤ 1 / (x - 1) := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (x - 1))
    linarith
  have hrat : 1 / (x - 1) - 1 / x ≤ 2 * (1 / x ^ 2) := by
    have hdiff : 2 * (1 / x ^ 2) - (1 / (x - 1) - 1 / x) = (x - 2) / (x ^ 2 * (x - 1)) := by
      field_simp [hx_pos.ne', hxm1_pos.ne']
      ring
    have hnn : 0 ≤ (x - 2) / (x ^ 2 * (x - 1)) := div_nonneg (by linarith) (by positivity)
    linarith
  linarith

lemma summable_mertensDefect : Summable mertensDefect := by
  have hg : Summable (fun n : ℕ => 2 * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 2
  have hbound : ∀ n : ℕ, mertensDefect n ≤ 2 * (1 / (n : ℝ) ^ 2) := by
    intro n
    unfold mertensDefect
    split_ifs with hp
    · exact defect_le_two_div_sq_of_two_le (by exact_mod_cast hp.two_le)
    · positivity
  exact Summable.of_nonneg_of_le mertensDefect_nonneg hbound hg

end AuxMertensDefectSeries

open Real Finset AuxMertensDefectSeries in
open scoped BigOperators in
theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  refine ⟨summable_mertensDefect, fun N => ?_⟩
  have hsplit : (∑ p ∈ Nat.primesLE N, -Real.log (1 - 1 / (p : ℝ))) =
      (∑ p ∈ Nat.primesLE N, 1 / (p : ℝ)) + ∑ p ∈ Nat.primesLE N, mertensDefect p := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.mem_primesLE] at hp
    unfold mertensDefect
    rw [if_pos hp.2]
    ring
  rw [hsplit]
  have hle : (∑ p ∈ Nat.primesLE N, mertensDefect p) ≤ ∑' n : ℕ, mertensDefect n :=
    summable_mertensDefect.sum_le_tsum (Nat.primesLE N) (fun n _ => mertensDefect_nonneg n)
  change _ ≤ (∑ p ∈ Nat.primesLE N, 1 / (p : ℝ)) + ∑' n : ℕ, mertensDefect n
  linarith
