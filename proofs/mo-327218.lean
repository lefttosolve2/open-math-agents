import OMAStatements.S_mo_327218
import Mathlib

open OMA.S_mo_327218 Polynomial

lemma key_pt (a b : ℝ) (F : Polynomial ℂ) (t : ℝ) (ht : t ∈ Set.Ioc (0:ℝ) 1) :
    (((1-(2*t-1))^a * (1+(2*t-1))^b : ℝ) : ℂ) * F.eval ((((2*t-1)+1)/2 : ℝ) : ℂ)
      = ∑ k ∈ F.support, ((2^a*2^b : ℝ) : ℂ) * (F.coeff k *
          ((t:ℂ)^((b:ℂ)+k+1-1) * (1-(t:ℂ))^((a:ℂ)+1-1))) := by
  obtain ⟨h0, h1⟩ := ht
  have e1 : (1-(2*t-1)) = 2*(1-t) := by ring
  have e2 : (1+(2*t-1)) = 2*t := by ring
  have e3 : ((2*t-1)+1)/2 = t := by ring
  rw [e1, e2, e3, Real.mul_rpow (by norm_num) (by linarith),
    Real.mul_rpow (by norm_num) h0.le, eval_eq_sum, sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e4 : (b:ℂ)+k+1-1 = (b:ℂ) + (k:ℂ) := by ring
  have e5 : (a:ℂ)+1-1 = (a:ℂ) := by ring
  rw [e4, e5, Complex.cpow_add _ _ (by exact_mod_cast h0.ne'), Complex.cpow_natCast]
  have e6 : (1-(t:ℂ)) = ((1-t : ℝ) : ℂ) := by push_cast; ring
  rw [e6, ← Complex.ofReal_cpow h0.le, ← Complex.ofReal_cpow (by linarith : (0:ℝ) ≤ 1 - t)]
  push_cast
  ring

lemma beta_term (a b : ℝ) (ha : -1 < a) (hb : -1 < b) (k : ℕ) :
    ∫ t in (0:ℝ)..1, ((t:ℂ)^((b:ℂ)+k+1-1) * (1-(t:ℂ))^((a:ℂ)+1-1)) =
      Complex.Gamma ((b:ℂ)+k+1) * Complex.Gamma ((a:ℂ)+1) /
        Complex.Gamma (((b:ℂ)+k+1)+((a:ℂ)+1)) := by
  have hu : 0 < ((b:ℂ)+k+1).re := by simp; have := (Nat.cast_nonneg k : (0:ℝ) ≤ k); linarith
  have hv : 0 < ((a:ℂ)+1).re := by simp; linarith
  have huv : 0 < ((b:ℂ)+k+1+((a:ℂ)+1)).re := by simp; have := (Nat.cast_nonneg k : (0:ℝ) ≤ k); linarith
  rw [Complex.Gamma_mul_Gamma_eq_betaIntegral hu hv, mul_div_cancel_left₀ _
    (Complex.Gamma_ne_zero_of_re_pos huv)]
  rfl

lemma key (a b : ℝ) (ha : -1 < a) (hb : -1 < b) (F : Polynomial ℂ) :
    weighted a b F = gammaSum a b F := by
  unfold weighted gammaSum
  generalize hg : (fun x : ℝ => (((1-x)^a * (1+x)^b : ℝ) : ℂ) * F.eval (((x+1)/2 : ℝ) : ℂ)) = g
  have hgx : ∀ x, (((1-x)^a * (1+x)^b : ℝ) : ℂ) * F.eval (((x+1)/2 : ℝ) : ℂ) = g x := by
    intro x; rw [← hg]
  have hsub : ∫ x in (-1:ℝ)..1, g x = 2 * ∫ t in (0:ℝ)..1, g (2*t-1) := by
    rw [intervalIntegral.integral_comp_mul_sub g two_ne_zero 1]
    norm_num
    ring
  rw [hsub]
  rw [intervalIntegral.integral_congr_ae (g := fun t : ℝ => ∑ k ∈ F.support,
      ((2^a*2^b : ℝ) : ℂ) * (F.coeff k * ((t:ℂ)^((b:ℂ)+k+1-1) * (1-(t:ℂ))^((a:ℂ)+1-1))))]
  swap
  · refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [← hgx]
    exact key_pt a b F t ht
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro k _
    have hu : 0 < ((b:ℂ)+k+1).re := by simp; have := (Nat.cast_nonneg k : (0:ℝ) ≤ k); linarith
    have hv : 0 < ((a:ℂ)+1).re := by simp; linarith
    exact ((Complex.betaIntegral_convergent hu hv).const_mul _).const_mul _
  simp_rw [intervalIntegral.integral_const_mul, beta_term a b ha hb]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_mo_327218.main := by
  intro a b ha hb n j _
  exact ⟨key a b ha hb _, key a b ha hb _⟩
