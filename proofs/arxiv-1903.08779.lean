import OMAStatements.S_arxiv_1903_08779
import Mathlib

-- Corollary 6.6 of arXiv:1903.08779. With q = exp(2 pi i tau) and r = |q| = exp(-2 pi y), each
-- factor satisfies |1 - q^(n+1)| <= 1 + r^(n+1) <= exp(r^(n+1)), so the product has norm at most
-- exp(r / (1 - r)). Since |q^(1/24)|^6 = exp(-pi y / 2), it remains to see
-- 6 r / (1 - r) <= 6 / (pi y), which follows from exp(2 pi y) >= 1 + 2 pi y.

namespace OMA.Proof_arxiv_1903_08779

open Real

theorem main_proof (τ : ℂ) (hτ : 0 < τ.im) :
    Real.log (τ.im ^ 2 * ‖ModularForm.eta τ‖ ^ 6) ≤
      2 * Real.log τ.im - π * τ.im / 2 + 6 / (π * τ.im) := by
  set y := τ.im with hy
  set q : ℂ := Function.Periodic.qParam 1 τ with hq
  set r : ℝ := ‖q‖ with hr
  have hr_eq : r = Real.exp (-2 * π * y) := by
    rw [hr, hq, Function.Periodic.norm_qParam, div_one]
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := Function.Periodic.norm_qParam_lt_one one_pos hτ
  set P : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1)) with hP
  have hmul : Multipliable fun n : ℕ => 1 - q ^ (n + 1) :=
    ModularForm.multipliable_one_sub_pow hr1
  have hgeo : ∑' n : ℕ, r ^ (n + 1) = r / (1 - r) := by
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  have hsum : Summable fun n : ℕ => r ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr0 hr1)
  have hfin : ∀ N : ℕ, ‖∏ i ∈ Finset.range N, (1 - q ^ (i + 1))‖ ≤ Real.exp (r / (1 - r)) := by
    intro N
    rw [norm_prod]
    calc ∏ i ∈ Finset.range N, ‖1 - q ^ (i + 1)‖
        ≤ ∏ i ∈ Finset.range N, Real.exp (r ^ (i + 1)) := by
          apply Finset.prod_le_prod (fun i _ => norm_nonneg _)
          intro i _
          calc ‖1 - q ^ (i + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ (i + 1)‖ := norm_sub_le _ _
            _ = r ^ (i + 1) + 1 := by rw [norm_one, norm_pow]; ring
            _ ≤ Real.exp (r ^ (i + 1)) := Real.add_one_le_exp _
      _ = Real.exp (∑ i ∈ Finset.range N, r ^ (i + 1)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (r / (1 - r)) := by
          rw [Real.exp_le_exp, ← hgeo]
          exact hsum.sum_le_tsum _ (fun i _ => by positivity)
  have hPle : ‖P‖ ≤ Real.exp (r / (1 - r)) :=
    le_of_tendsto' ((continuous_norm.tendsto _).comp hmul.hasProd.tendsto_prod_nat) hfin
  have heta : ModularForm.eta τ = Function.Periodic.qParam 24 τ * P := rfl
  have hne : ModularForm.eta τ ≠ 0 := ModularForm.eta_ne_zero hτ
  have hPne : P ≠ 0 := by
    intro h; apply hne; rw [heta, h, mul_zero]
  have hPpos : 0 < ‖P‖ := norm_pos_iff.mpr hPne
  have hlogP : Real.log ‖P‖ ≤ r / (1 - r) := by
    rw [Real.log_le_iff_le_exp hPpos]; exact hPle
  have hnorm : ‖ModularForm.eta τ‖ = Real.exp (-2 * π * y / 24) * ‖P‖ := by
    rw [heta, norm_mul, Function.Periodic.norm_qParam]
  have hpy : 0 < π * y := mul_pos pi_pos hτ
  have hkey : r / (1 - r) ≤ 1 / (π * y) := by
    rw [div_le_div_iff₀ (by linarith) hpy]
    have h1 : 1 + 2 * π * y ≤ Real.exp (2 * π * y) := by
      have := Real.add_one_le_exp (2 * π * y); linarith
    have h2 : r * Real.exp (2 * π * y) = 1 := by
      rw [hr_eq, ← Real.exp_add]; simp
    nlinarith
  have hlog : Real.log (y ^ 2 * ‖ModularForm.eta τ‖ ^ 6) =
      2 * Real.log y + 6 * (-2 * π * y / 24 + Real.log ‖P‖) := by
    rw [hnorm, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_mul (by positivity) hPpos.ne', Real.log_exp]
    push_cast; ring
  rw [hlog]
  have : 6 / (π * y) = 6 * (1 / (π * y)) := by ring
  rw [this]
  nlinarith

end OMA.Proof_arxiv_1903_08779

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_08779.main := by
  intro τ hτ
  exact OMA.Proof_arxiv_1903_08779.main_proof τ hτ
