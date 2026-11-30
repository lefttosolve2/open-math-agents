import OMAStatements.S_mo_224713
import Mathlib

-- Problem: zeros of phi(s, a) = sum e^{-an} (n+1)^{-s} (MathOverflow 224713)
-- Credit: @yhay81
-- Proof: |e^{-an} (n+1)^{-s}| <= e^{-an} since Re s >= 0; split off the n = 0 term, which is 1,
-- and bound the rest by the geometric series sum_{n>=1} e^{-an}.

theorem OMA.solution : type_of% @OMA.S_mo_224713.main := by
  intro a ha s hs
  set r := Real.exp (-a) with hr
  have r0 : 0 < r := Real.exp_pos _
  have r1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set f : ℕ → ℂ := fun n => (Real.exp (-a * n) : ℂ) * ((n : ℂ) + 1) ^ (-s) with hf
  have hb : ∀ n, ‖f n‖ ≤ r ^ n := by
    intro n
    simp only [hf, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have e1 : Real.exp (-a * n) = r ^ n := by rw [hr, ← Real.exp_nat_mul]; ring_nf
    have e2 : ‖((n : ℂ) + 1) ^ (-s)‖ = ((n : ℝ) + 1) ^ (-s).re := by
      have := Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n) (-s)
      push_cast at this; exact this
    rw [e1, e2]
    have : ((n : ℝ) + 1) ^ (-s).re ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [n.cast_nonneg (α := ℝ)])
        (by simp; linarith)
    calc r ^ n * ((n : ℝ) + 1) ^ (-s).re ≤ r ^ n * 1 :=
          mul_le_mul_of_nonneg_left this (pow_nonneg r0.le _)
      _ = r ^ n := mul_one _
  have hsum : Summable f := Summable.of_norm_bounded (summable_geometric_of_lt_one r0.le r1) hb
  have h0 : f 0 = 1 := by simp [hf]
  have hbound : ‖(∑' n, f n) - 1‖ ≤ r / (1 - r) := by
    rw [hsum.tsum_eq_zero_add, h0, add_sub_cancel_left]
    have hg : HasSum (fun n : ℕ => r ^ (n + 1)) (r / (1 - r)) := by
      have := (hasSum_geometric_of_lt_one r0.le r1).mul_left r
      simp only [← pow_succ'] at this
      rwa [div_eq_mul_inv]
    exact tsum_of_norm_bounded hg (fun n => hb (n + 1))
  refine ⟨hsum, hbound, fun hl h => ?_⟩
  rw [h, zero_sub, norm_neg, norm_one] at hbound
  have : r < 1 / 2 := by
    rw [hr]
    calc Real.exp (-a) < Real.exp (-Real.log 2) := Real.exp_lt_exp.2 (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  rw [le_div_iff₀ (by linarith)] at hbound
  linarith
