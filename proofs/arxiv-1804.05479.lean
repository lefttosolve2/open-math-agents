import OMAStatements.S_arxiv_1804_05479
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-1804.05479`: Conditional Brownian exit means are even in the drift

For `rho ≠ 0` and `u ≠ v`, reversing the sign of `rho` inverts the exponentials
`A = exp (-2 * rho * u)` and `B = exp (-2 * rho * v)`, yielding the identity
`exitRatio (-rho) u v = -1 - exitRatio rho u v`.

Substituting this identity into `upperMean` and `lowerMean` negates the linear combination
inside the outer parentheses, which cancels the sign flip in `1 / (-drift)`.
-/

namespace OMA.S_arxiv_1804_05479.ProofAux

open OMA.S_arxiv_1804_05479 (exitRatio upperMean lowerMean)

private lemma exitRatio_neg {rho u v : ℝ} (hrho : rho ≠ 0) (huv : u ≠ v) :
    exitRatio (-rho) u v = -1 - exitRatio rho u v := by
  unfold exitRatio
  have h1 : -2 * -rho * u = -(-2 * rho * u) := by ring
  have h2 : -2 * -rho * v = -(-2 * rho * v) := by ring
  rw [h1, h2, Real.exp_neg, Real.exp_neg]
  set A := Real.exp (-2 * rho * u)
  set B := Real.exp (-2 * rho * v)
  have hA : A ≠ 0 := Real.exp_ne_zero _
  have hB : B ≠ 0 := Real.exp_ne_zero _
  have hBA : B - A ≠ 0 := by
    intro h
    have heq : -2 * rho * v = -2 * rho * u := Real.exp_injective (sub_eq_zero.1 h)
    have h2rho : -2 * rho ≠ 0 := mul_ne_zero (by norm_num) hrho
    exact huv (mul_left_cancel₀ h2rho heq).symm
  have hAB : A - B ≠ 0 := fun h => hBA (by linarith)
  have hmulA : A⁻¹ * (A * B) = B := by
    rw [← mul_assoc, inv_mul_cancel₀ hA, one_mul]
  have hmulB : B⁻¹ * (A * B) = A := by
    rw [mul_comm A B, ← mul_assoc, inv_mul_cancel₀ hB, one_mul]
  have hinv : B⁻¹ - A⁻¹ = (A - B) / (A * B) := by
    rw [eq_div_iff (mul_ne_zero hA hB), sub_mul, hmulB, hmulA]
  have hneg : -1 - A / (B - A) = -B / (B - A) := by
    rw [eq_div_iff hBA, sub_mul, div_mul_cancel₀ _ hBA]
    ring
  have hdiv_ne : (A - B) / (A * B) ≠ 0 := div_ne_zero hAB (mul_ne_zero hA hB)
  rw [hinv, hneg, div_eq_iff hdiv_ne, div_mul_div_comm,
    eq_div_iff (mul_ne_zero hBA (mul_ne_zero hA hB)), mul_left_comm A⁻¹ (B - A) (A * B), hmulA]
  ring

private lemma main_proof : ∀ (x a b drift variance : ℝ),
    b < x → x < a → drift ≠ 0 → 0 < variance →
    upperMean x a b drift variance = upperMean x a b (-drift) variance ∧
    lowerMean x a b drift variance = lowerMean x a b (-drift) variance := by
  intro x a b drift variance hbx hxa hdrift hvar
  have hrho : drift / variance ≠ 0 := div_ne_zero hdrift hvar.ne'
  have hab : a ≠ b := (lt_trans hbx hxa).ne'
  have hxb : x ≠ b := hbx.ne'
  have hax : a ≠ x := hxa.ne'
  constructor
  · unfold upperMean
    rw [neg_div, exitRatio_neg hrho hab, exitRatio_neg hrho hxb, div_neg]
    ring
  · unfold lowerMean
    rw [neg_div, exitRatio_neg hrho hab, exitRatio_neg hrho hax, div_neg]
    ring

end OMA.S_arxiv_1804_05479.ProofAux

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_05479.main :=
  OMA.S_arxiv_1804_05479.ProofAux.main_proof
