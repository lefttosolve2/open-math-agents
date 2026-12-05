import OMAReductions.R_mo_322491_R1_H1_R1
import Mathlib

/-!
Power-saving gaps give summable squared relative gaps.  With `α = 1 - θ > 0`, each term is
bounded by `K * (p n ^ (-α) - p (n+1) ^ (-α))` (tangent-line bound for `t ↦ t ^ (-α)` obtained
from `1 + x ≤ exp x` and `log t ≤ t - 1`), and the latter telescopes.
-/

namespace OMA.Sol_mo_322491_R1_H1_R1_H2

lemma key (a b α : ℝ) (ha : 0 < a) (hab : a ≤ b) (hα : 0 < α) :
    α * b ^ (-α - 1) * (b - a) ≤ a ^ (-α) - b ^ (-α) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have ht : 0 < a / b := div_pos ha hb
  have h1 : a ^ (-α) = b ^ (-α) * (a / b) ^ (-α) := by
    rw [← Real.mul_rpow hb.le ht.le]; congr 1; field_simp
  have h2 : 1 + α * (1 - a / b) ≤ (a / b) ^ (-α) := by
    rw [Real.rpow_def_of_pos ht]
    have h5 := Real.add_one_le_exp (Real.log (a / b) * (-α))
    have h3 := Real.log_le_sub_one_of_pos ht
    nlinarith [mul_nonneg hα.le (sub_nonneg.mpr h3)]
  have h4 : b ^ (-α - 1) = b ^ (-α) / b := by
    rw [Real.rpow_sub_one hb.ne']
  have hbα : 0 < b ^ (-α) := Real.rpow_pos_of_pos hb _
  rw [h1, h4]
  have h6 : α * (b ^ (-α) / b) * (b - a) = b ^ (-α) * (α * (1 - a / b)) := by field_simp
  rw [h6]
  nlinarith

lemma term_le (p : ℕ → ℝ) (hp : ∀ n, 1 ≤ p n) (hmono : Monotone p) (θ C : ℝ) (hθ : θ < 1)
    (hC : 0 ≤ C) (hgap : ∀ n, p (n + 1) - p n ≤ C * (p n) ^ θ) (n : ℕ) :
    ((p (n + 1) - p n) / p n) ^ 2 ≤
      C * ((1 + C) ^ (1 - θ + 1) / (1 - θ)) * (p n ^ (-(1 - θ)) - p (n + 1) ^ (-(1 - θ))) := by
  set α := 1 - θ with hα
  have hαpos : 0 < α := by linarith
  set a := p n with hadef
  set b := p (n + 1) with hbdef
  have ha1 : 1 ≤ a := hp n
  have ha : 0 < a := by linarith
  have hab : a ≤ b := hmono (Nat.le_succ n)
  have hd : 0 ≤ b - a := by linarith
  have hgapn : b - a ≤ C * a ^ θ := hgap n
  have hθle : a ^ θ ≤ a := by
    calc a ^ θ ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1 hθ.le
      _ = a := Real.rpow_one _
  have hb : b ≤ (1 + C) * a := by nlinarith
  have hk := key a b α ha hab hαpos
  have h1C : 0 < 1 + C := by linarith
  have hpow : ((1 + C) * a) ^ (-α - 1) ≤ b ^ (-α - 1) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hb (by linarith)
  rw [Real.mul_rpow h1C.le ha.le] at hpow
  have e1 : (1 + C) ^ (-α - 1) = ((1 + C) ^ (α + 1))⁻¹ := by
    rw [← Real.rpow_neg h1C.le]; congr 1; ring
  have e2 : a ^ (-α - 1) = a ^ θ / a ^ 2 := by
    have h7 : -α - 1 = θ - 2 := by rw [hα]; ring
    rw [h7, Real.rpow_sub ha, Real.rpow_two]
  rw [e1, e2] at hpow
  set W := (1 + C) ^ (α + 1) with hW
  have hWpos : 0 < W := Real.rpow_pos_of_pos h1C _
  set Y := b ^ (-α - 1) with hY
  set G := a ^ (-α) - b ^ (-α) with hG
  have hX : 0 ≤ a ^ θ / a ^ 2 := by positivity
  -- term ≤ C * X * d
  have s1 : ((b - a) / a) ^ 2 ≤ C * (a ^ θ / a ^ 2) * (b - a) := by
    rw [div_pow]
    have : (b - a) ^ 2 ≤ C * a ^ θ * (b - a) := by nlinarith
    calc (b - a) ^ 2 / a ^ 2 ≤ C * a ^ θ * (b - a) / a ^ 2 := by gcongr
      _ = C * (a ^ θ / a ^ 2) * (b - a) := by ring
  have s2 : a ^ θ / a ^ 2 ≤ W * Y := by
    have := mul_le_mul_of_nonneg_left hpow hWpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hWpos.ne', one_mul] at this
  have s3 : Y * (b - a) ≤ G / α := by
    rw [le_div_iff₀ hαpos]; nlinarith
  calc ((b - a) / a) ^ 2 ≤ C * (a ^ θ / a ^ 2) * (b - a) := s1
    _ ≤ C * (W * Y) * (b - a) := by gcongr
    _ = C * W * (Y * (b - a)) := by ring
    _ ≤ C * W * (G / α) := by gcongr
    _ = C * (W / α) * G := by ring

end OMA.Sol_mo_322491_R1_H1_R1_H2

open OMA.Sol_mo_322491_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_mo_322491_R1_H1_R1.H2 := by
  intro p hp hmono θ C hθ hC hgap
  set K := C * ((1 + C) ^ (1 - θ + 1) / (1 - θ)) with hK
  have hKnn : 0 ≤ K := by
    have : 0 < 1 - θ := by linarith
    positivity
  have hg0 : ∀ n, 0 ≤ p n ^ (-(1 - θ)) := fun n =>
    Real.rpow_nonneg (by linarith [hp n]) _
  have hsum : Summable (fun n : ℕ => K * (p n ^ (-(1 - θ)) - p (n + 1) ^ (-(1 - θ)))) := by
    refine summable_of_sum_range_le (c := K * p 0 ^ (-(1 - θ))) ?_ ?_
    · intro n
      refine mul_nonneg hKnn (sub_nonneg.mpr ?_)
      exact Real.rpow_le_rpow_of_nonpos (by linarith [hp n]) (hmono (Nat.le_succ n))
        (by linarith)
    · intro N
      rw [← Finset.mul_sum, Finset.sum_range_sub']
      have := hg0 N
      nlinarith
  exact Summable.of_nonneg_of_le (fun n => sq_nonneg _)
    (fun n => term_le p hp hmono θ C hθ hC hgap n) hsum
