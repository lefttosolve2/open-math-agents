import OMAStatements.S_mo_358431
import Mathlib

open OMA.S_mo_358431

private lemma chain {g f : ℝ → ℝ} {g' f' x y : ℝ} (hg : HasDerivAt g g' y)
    (hf : HasDerivAt f f' x) (e : f x = y) : HasDerivAt (fun t => g (f t)) (g' * f') x := by
  subst e
  exact hg.comp x hf

private lemma arc {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (h1 : 1 < f x) :
    HasDerivAt (fun t => Real.arcosh (f t)) ((Real.sqrt (f x ^ 2 - 1))⁻¹ * f') x := by
  have h : HasDerivAt Real.arcosh (Real.sqrt (f x ^ 2 - 1))⁻¹ (f x) :=
    Real.hasDerivAt_arcosh h1
  exact chain h hf rfl

private theorem jac (k ell tau : ℝ) (hk : 0 < k) (hl : 0 < ell) (ht : 0 < tau) :
    deriv (fun x ↦ newLength k x tau) ell * deriv (fun y ↦ newTwist k ell y) tau -
      deriv (fun y ↦ newLength k ell y) tau * deriv (fun x ↦ newTwist k x tau) ell = 1 := by
  set s := Real.sinh (ell / 2) with hs_def
  set c := Real.cosh (ell / 2) with hc_def
  set S := Real.sinh (tau / 2) with hS_def
  set T := Real.cosh (tau / 2) with hT_def
  have hs : 0 < s := Real.sinh_pos_iff.2 (by linarith)
  have hS : 0 < S := Real.sinh_pos_iff.2 (by linarith)
  have hc : 0 < c := Real.cosh_pos _
  have hT : 0 < T := Real.cosh_pos _
  have hq : 0 < s ^ 2 + k := add_pos_of_nonneg_of_pos (sq_nonneg _) hk
  set R := Real.sqrt (s ^ 2 + k) with hR_def
  have hR : 0 < R := Real.sqrt_pos.2 hq
  have hR2 : R ^ 2 = s ^ 2 + k := Real.sq_sqrt hq.le
  have hT2 : T ^ 2 = S ^ 2 + 1 := Real.cosh_sq _
  have hc2 : c ^ 2 = s ^ 2 + 1 := Real.cosh_sq _
  set A := lengthArgument k ell tau with hA_def
  have eA : A = T * R / s := rfl
  have hAs : A * s = T * R := by rw [eA, div_mul_cancel₀ _ hs.ne']
  have key : (A ^ 2 - 1) * s ^ 2 = S ^ 2 * R ^ 2 + k := by
    linear_combination (A * s + T * R) * hAs + R ^ 2 * hT2 + hR2
  have h1 : 0 < A ^ 2 - 1 := by
    have e : A ^ 2 - 1 = (S ^ 2 * R ^ 2 + k) / s ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hs.ne')]
      exact key
    rw [e]
    exact div_pos (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hk)
      (pow_pos hs 2)
  have h2 : 0 < A ^ 2 - 1 + k := add_pos h1 hk
  have hA0 : 0 < A := by
    rw [eA]
    exact div_pos (mul_pos hT hR) hs
  have hA1 : 1 < A := by nlinarith
  set B := Real.sqrt (A ^ 2 - 1) with hB_def
  set D := Real.sqrt (A ^ 2 - 1 + k) with hD_def
  have hB : 0 < B := Real.sqrt_pos.2 h1
  have hD : 0 < D := Real.sqrt_pos.2 h2
  have hB2 : B ^ 2 = A ^ 2 - 1 := Real.sq_sqrt h1.le
  have hD2 : D ^ 2 = A ^ 2 - 1 + k := Real.sq_sqrt h2.le
  have e1 : c ^ 2 * B ^ 2 - D ^ 2 = (S * R) ^ 2 := by
    rw [hc2, hB2, hD2]
    linear_combination key
  have hM2 : (c * (B / D)) ^ 2 - 1 = (S * R / D) ^ 2 := by
    rw [div_pow (S * R) D, ← e1, sub_div, div_self (pow_ne_zero 2 hD.ne'), mul_pow, div_pow,
      mul_div_assoc]
  have hE : 0 < S * R / D := div_pos (mul_pos hS hR) hD
  have hM0 : 0 < c * (B / D) := mul_pos hc (div_pos hB hD)
  have hM1 : 1 < c * (B / D) := by
    have : 0 < (S * R / D) ^ 2 := pow_pos hE 2
    nlinarith
  have hts : twistScale k A = B / D := rfl
  have hM1' : 1 < c * twistScale k A := hM1
  have hsq : Real.sqrt ((c * twistScale k A) ^ 2 - 1) = S * R / D := by
    rw [hts, hM2, Real.sqrt_sq hE.le]
  have u : DifferentiableAt ℝ (fun x : ℝ => Real.sinh (x / 2)) ell := by fun_prop
  have hAx : DifferentiableAt ℝ (fun x => lengthArgument k x tau) ell :=
    ((((u.pow 2).add_const k).sqrt hq.ne').const_mul T).div u hs.ne'
  obtain ⟨a, hx⟩ : ∃ a, HasDerivAt (fun x => lengthArgument k x tau) a ell :=
    ⟨_, hAx.hasDerivAt⟩
  have hy : HasDerivAt (fun y => lengthArgument k ell y) (S * (1 / 2) * R / s) tau :=
    (((hasDerivAt_id tau).div_const 2).cosh.mul_const R).div_const s
  have v : DifferentiableAt ℝ (fun a : ℝ => a ^ 2 - 1) A := by fun_prop
  have w : DifferentiableAt ℝ (fun a : ℝ => a ^ 2 - 1 + k) A := by fun_prop
  have hgd : DifferentiableAt ℝ (twistScale k) A :=
    (v.sqrt h1.ne').div (w.sqrt h2.ne') hD.ne'
  obtain ⟨g, hg⟩ : ∃ g, HasDerivAt (twistScale k) g A := ⟨_, hgd.hasDerivAt⟩
  have hcd : HasDerivAt (fun x : ℝ => Real.cosh (x / 2)) (s * (1 / 2)) ell :=
    ((hasDerivAt_id ell).div_const 2).cosh
  have d1 : HasDerivAt (fun x ↦ newLength k x tau) (2 * (B⁻¹ * a)) ell := by
    have h := (arc hx hA1).const_mul 2
    exact h
  have d2 : HasDerivAt (fun y ↦ newLength k ell y)
      (2 * (B⁻¹ * (S * (1 / 2) * R / s))) tau := by
    have h := (arc hy hA1).const_mul 2
    exact h
  have d3 : HasDerivAt (fun y ↦ newTwist k ell y)
      (-2 * ((Real.sqrt ((c * twistScale k A) ^ 2 - 1))⁻¹ *
        (c * (g * (S * (1 / 2) * R / s))))) tau := by
    have h := (arc ((chain hg hy rfl).const_mul c) hM1').const_mul (-2)
    exact h
  have d4 : HasDerivAt (fun x ↦ newTwist k x tau)
      (-2 * ((Real.sqrt ((c * twistScale k A) ^ 2 - 1))⁻¹ *
        (s * (1 / 2) * twistScale k A + c * (g * a)))) ell := by
    have h := (arc (hcd.mul (chain hg hx rfl)) hM1').const_mul (-2)
    exact h
  rw [d1.deriv, d2.deriv, d3.deriv, d4.deriv, hsq, hts]
  have := hs.ne'
  have := hS.ne'
  have := hR.ne'
  have := hB.ne'
  have := hD.ne'
  field_simp
  <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_358431.main := by
  intro ell₀ ell tau _ hl ht
  exact jac _ ell tau (by linarith [Real.cosh_pos (ell₀ / 2)]) hl ht
