import OMAStatements.S_arxiv_2307_03144
import Mathlib

open OMA.S_arxiv_2307_03144 HurwitzZeta Complex

namespace OMA.P_arxiv_2307_03144

lemma coe_one_sub (a : ℝ) : ((1 - a : ℝ) : UnitAddCircle) = -((a : ℝ) : UnitAddCircle) := by
  rw [AddCircle.coe_sub]
  have : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period (1 : ℝ)
  rw [this, zero_sub]

lemma coe_ne_zero {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : ((a : ℝ) : UnitAddCircle) ≠ 0 := by
  rw [Ne, AddCircle.coe_eq_zero_iff]
  rintro ⟨n, hn⟩
  simp only [zsmul_eq_mul, mul_one] at hn
  have h0' : (0 : ℝ) < n := by rw [hn]; exact h0
  have h1' : (n : ℝ) < 1 := by rw [hn]; exact h1
  have : (0 : ℤ) < n := by exact_mod_cast h0'
  have : n < (1 : ℤ) := by exact_mod_cast h1'
  omega

lemma refl_zeta {a : ℝ} (h0 : 0 < a) (h1 : a < 1) (k : ℕ) :
    hurwitzZeta ((1 - a : ℝ) : UnitAddCircle) (-(k : ℂ)) =
      (-1) ^ (k + 1) * hurwitzZeta (a : UnitAddCircle) (-(k : ℂ)) := by
  rw [coe_one_sub, hurwitzZeta, hurwitzZeta, hurwitzZetaEven_neg, hurwitzZetaOdd_neg]
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · -- k = 2n : the even part vanishes
    have hE : hurwitzZetaEven (a : UnitAddCircle) (-((2 * n : ℕ) : ℂ)) = 0 := by
      rcases n with _ | n
      · simp [hurwitzZetaEven_apply_zero, coe_ne_zero h0 h1]
      · have := hurwitzZetaEven_neg_two_mul_nat_add_one (a : UnitAddCircle) n
        convert this using 2
        push_cast; ring
    rw [hE, pow_succ, pow_mul]
    simp
  · -- k = 2n+1 : the odd part vanishes
    have hO : hurwitzZetaOdd (a : UnitAddCircle) (-((2 * n + 1 : ℕ) : ℂ)) = 0 := by
      have := hurwitzZetaOdd_neg_two_mul_nat_sub_one (a : UnitAddCircle) n
      convert this using 2
      push_cast; ring
    rw [hO, pow_succ, pow_succ, pow_mul]
    simp

lemma exp_neg_nat (k : ℕ) : Complex.exp (Real.pi * I * (-(k : ℂ))) = (-1) ^ k := by
  rw [show (Real.pi : ℂ) * I * (-(k : ℂ)) = (k : ℂ) * (-(Real.pi * I)) by ring,
    Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

lemma neg_one_zpow_inv (κ : ℤ) : ((-1 : ℂ) ^ κ)⁻¹ = (-1) ^ κ := by
  rcases Int.even_or_odd κ with h | h
  · rw [h.neg_one_zpow]; simp
  · rw [h.neg_one_zpow]; simp

lemma neg_zpow_eq (x : ℂ) (κ : ℤ) : (-x) ^ (-κ) = (-1) ^ κ * x ^ (-κ) := by
  rw [neg_eq_neg_one_mul, mul_zpow, zpow_neg (-1 : ℂ), neg_one_zpow_inv]

lemma sum_refl (a : ℂ) (κ : ℤ) :
    ∑' m : ℤ, ((m : ℂ) + a) ^ (-κ) = (-1) ^ κ * ∑' m : ℤ, ((m : ℂ) - a) ^ (-κ) := by
  rw [← (Equiv.neg ℤ).tsum_eq, ← tsum_mul_left]
  congr 1
  funext m
  rw [Equiv.neg_apply, Int.cast_neg, show -(m : ℂ) + a = -((m : ℂ) - a) by ring, neg_zpow_eq]

lemma sum_log_refl (a : ℂ) (κ : ℤ) :
    ∑' m : ℤ, ((m : ℂ) + a) ^ (-κ) * Real.log ‖(m : ℂ) + a‖ =
      (-1) ^ κ * ∑' m : ℤ, ((m : ℂ) - a) ^ (-κ) * Real.log ‖(m : ℂ) - a‖ := by
  rw [← (Equiv.neg ℤ).tsum_eq, ← tsum_mul_left]
  congr 1
  funext m
  rw [Equiv.neg_apply, Int.cast_neg, show -(m : ℂ) + a = -((m : ℂ) - a) by ring, neg_zpow_eq,
    norm_neg, mul_assoc]

end OMA.P_arxiv_2307_03144

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_03144.main := by
  refine ⟨fun a h0 h1 k => OMA.P_arxiv_2307_03144.refl_zeta h0 h1 k, fun a _ κ _ => OMA.P_arxiv_2307_03144.sum_refl a κ,
    fun a _ κ _ => OMA.P_arxiv_2307_03144.sum_log_refl a κ, fun a h0 h1 k => ?_⟩
  rw [OMA.P_arxiv_2307_03144.refl_zeta h0 h1 k, OMA.P_arxiv_2307_03144.exp_neg_nat, pow_succ, ← mul_assoc, ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul]
  ring
