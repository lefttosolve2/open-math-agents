import OMAStatements.S_mo_55147

open Real ProbabilityTheory Set
open scoped Real

namespace DirichletMixture

-- uses note #598104

/-- Primitives of the sine and cosine exponential moments of order n. -/
noncomputable def moments (L u : ℝ) : ℕ → ℝ × ℝ
  | 0 => let D := L^2+π^2
         (exp (L*u)*(L*sin (π*u)-π*cos (π*u))/D,
          exp (L*u)*(L*cos (π*u)+π*sin (π*u))/D)
  | n+1 => let D := L^2+π^2
           let (s,c) := moments L u n
           let a := exp (L*u)*(L*sin (π*u)-π*cos (π*u))/D
           let b := exp (L*u)*(L*cos (π*u)+π*sin (π*u))/D
           (u^(n+1)*a - (n+1:ℝ)*(L*s-π*c)/D,
            u^(n+1)*b - (n+1:ℝ)*(L*c+π*s)/D)

private theorem moments_deriv (L u : ℝ) (n : ℕ) :
    HasDerivAt (fun v => (moments L v n).1) (u^n*exp (L*u)*sin (π*u)) u ∧
    HasDerivAt (fun v => (moments L v n).2) (u^n*exp (L*u)*cos (π*u)) u := by
  let D := L^2+π^2
  have hd : D ≠ 0 := by dsimp [D]; positivity
  have idd := hasDerivAt_id u
  have ex := (idd.const_mul L).exp
  have sn := (idd.const_mul π).sin
  have cs := (idd.const_mul π).cos
  have ha : HasDerivAt (fun v => (moments L v 0).1) (exp (L*u)*sin (π*u)) u := by
    convert (ex.mul ((sn.const_mul L).sub (cs.const_mul π))).div_const D using 1 <;> try rfl
    dsimp [id]; field_simp [hd]; dsimp [D]; ring
  have hb : HasDerivAt (fun v => (moments L v 0).2) (exp (L*u)*cos (π*u)) u := by
    convert (ex.mul ((cs.const_mul L).add (sn.const_mul π))).div_const D using 1 <;> try rfl
    dsimp [id]; field_simp [hd]; dsimp [D]; ring
  induction n with
  | zero => simpa using And.intro ha hb
  | succ n ih =>
    have up := idd.pow (n+1)
    constructor
    · convert (up.mul ha).sub ((((ih.1.const_mul L).sub (ih.2.const_mul π)).const_mul (n+1:ℝ)).div_const D) using 1 <;> try rfl
      simp [moments, id, Nat.cast_succ, D]; field_simp; ring
    · convert (up.mul hb).sub ((((ih.2.const_mul L).add (ih.1.const_mul π)).const_mul (n+1:ℝ)).div_const D) using 1 <;> try rfl
      simp [moments, id, Nat.cast_succ, D]; field_simp; ring

private theorem conditional {x : ℝ} (hx : x ∈ Ioo 0 1) (u : ℝ) :
    betaPDFReal u (1-u) x = exp (log (x/(1-x))*u)*sin (π*u)/(π*x) := by
  have hpos := sub_pos.mpr hx.2
  have powers : x ^ (u-1) * (1-x) ^ (1-u-1) = exp (log (x/(1-x))*u)/x := by
    rw [rpow_def_of_pos hx.1, rpow_def_of_pos hpos, ← exp_add, log_div hx.1.ne' hpos.ne']
    rw [show log x*(u-1)+ log (1-x)*(1-u-1) = (log x-log (1-x))*u-log x by ring,
      exp_sub, exp_log hx.1]
  rw [betaPDFReal,if_pos (show 0<x ∧ x<1 from hx),beta,
    show u+(1-u)=1 by ring, Gamma_one,div_one,Gamma_mul_Gamma_one_sub,mul_assoc,powers]
  simp [div_eq_mul_inv]; ring

/-- A finite recurrence evaluates the mixture for every positive integer
first shape of the outer beta law. -/
theorem integer_shape (n : ℕ) (x : ℝ) (hx : x ∈ Ioo 0 1) :
    let L := log (x/(1-x))
    (∫ u in (0:ℝ)..1, betaPDFReal u (1-u) x * betaPDFReal ((n:ℝ)+1) 1 u) =
      ((n:ℝ)+1)/(π*x) * ((moments L 1 n).1 - (moments L 0 n).1) := by
  let L := log (x/(1-x))
  have he (u : ℝ) (hu : u ∈ Ioo 0 1) : betaPDFReal ((n:ℝ)+1) 1 u = ((n:ℝ)+1)*u^n := by
    rw [betaPDFReal,if_pos (show 0<u ∧ u<1 from hu), beta, Gamma_one,
      Gamma_add_one (by positivity : (n:ℝ)+1 ≠ 0)]
    have hG := (Gamma_pos_of_pos (show (0:ℝ)<n+1 by positivity)).ne'
    simp [Real.rpow_natCast, hG, div_eq_mul_inv, mul_comm, mul_left_comm]
  change _ = ((n:ℝ)+1)/(π*x) * ((moments L 1 n).1 - (moments L 0 n).1)
  have hdens (u : ℝ) (hu : u ∈ Ioo 0 1) : betaPDFReal u (1-u) x * betaPDFReal ((n:ℝ)+1) 1 u =
      ((n:ℝ)+1)/(π*x)*(u^n*exp (L*u)*sin (π*u)) := by
    rw [he u hu,conditional hx]; dsimp [L]; ring
  rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0:ℝ)≤1) hdens,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => (moments_deriv L u n).1)
      ((by fun_prop : Continuous (fun u : ℝ => u^n*exp (L*u)*sin (π*u))).intervalIntegrable 0 1)]


/-- Finite differences incorporate the other positive integer shape. -/
noncomputable def mixedMoment (L : ℝ) : ℕ → ℕ → ℝ
  | 0, m => (moments L 1 m).1 - (moments L 0 m).1
  | n+1, m => mixedMoment L n m - mixedMoment L n (m+1)

private theorem integrate_mixed (L : ℝ) (m n : ℕ) :
    (∫ u in (0:ℝ)..1, u^m*(1-u)^n*exp (L*u)*sin (π*u)) = mixedMoment L n m := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero, mul_one, mixedMoment]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => (moments_deriv L u m).1)
      ((by fun_prop : Continuous (fun u : ℝ => u^m*exp (L*u)*sin (π*u))).intervalIntegrable 0 1)
  | succ n ih =>
    let f (j : ℕ) (u : ℝ) := u^j*(1-u)^n*exp (L*u)*sin (π*u)
    have hf (j : ℕ) : Continuous (f j) := by dsimp [f]; fun_prop
    have hs (u : ℝ) : u^m*(1-u)^(n+1)*exp (L*u)*sin (π*u) = f m u - f (m+1) u := by
      dsimp [f]; ring
    simp_rw [hs]
    rw [intervalIntegral.integral_sub ((hf m).intervalIntegrable _ _) ((hf (m+1)).intervalIntegrable _ _)]
    exact congrArg₂ (·-·) (ih m) (ih (m+1))

/-- An explicit density, evaluated by finite recurrences, for all positive
integer outer beta shapes. The child shapes are u and 1-u. -/
theorem integer_shapes (m n : ℕ) (x : ℝ) (hx : x ∈ Ioo 0 1) :
    (∫ u in (0:ℝ)..1, betaPDFReal u (1-u) x * betaPDFReal ((m:ℝ)+1) ((n:ℝ)+1) u) =
      mixedMoment (log (x/(1-x))) n m / (π*x*beta ((m:ℝ)+1) ((n:ℝ)+1)) := by
  let L := log (x/(1-x))
  let b := beta ((m:ℝ)+1) ((n:ℝ)+1)
  have he (u : ℝ) (hu : u ∈ Ioo 0 1) :
      betaPDFReal u (1-u) x * betaPDFReal ((m:ℝ)+1) ((n:ℝ)+1) u =
        (u^m*(1-u)^n*exp (L*u)*sin (π*u))/(π*x*b) := by
    rw [conditional hx, betaPDFReal, if_pos (show 0<u ∧ u<1 from hu)]
    simp only [add_sub_cancel_right, Real.rpow_natCast]
    dsimp [L,b]; ring
  rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0:ℝ)≤1) he,
    intervalIntegral.integral_div,integrate_mixed]

end DirichletMixture

theorem OMA.solution : type_of% @OMA.S_mo_55147.main := by
  intro x hx
  let L := log (x/(1-x))
  let D := L^2+π^2
  have h := DirichletMixture.integer_shape 1 x hx
  norm_num [DirichletMixture.moments, ← show L = log (x/(1-x)) from rfl] at h
  dsimp only
  change _ = 2/(x*D^2)*(exp L*(D-2*L)-2*L)
  rw [h]
  have hd : D ≠ 0 := by dsimp [D]; positivity
  rw [← show D = L^2+π^2 from rfl]
  field_simp [Real.pi_ne_zero,hx.1.ne',hd] <;> ring
