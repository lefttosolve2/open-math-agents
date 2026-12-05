import OMAStatements.S_mo_366629

/-!
# Proof of mo-366629 (Order-two Riemann–Liouville integral equals twice-iterated integral)

Let `X s = ∫ u in (0 : ℝ)..s, x u`. Since `x` is continuous, `X` has derivative `x s`
everywhere, so `(t - s) * X s` has derivative `-X s + (t - s) * x s` and vanishes at both
endpoints `s = 0` and `s = t`. Applying the fundamental theorem of calculus on `0..t` and
splitting the integral gives `∫ s in 0..t, (t - s) * x s = ∫ s in 0..t, X s`.
-/

namespace OMA.P_mo_366629

open MeasureTheory

theorem main_proof : type_of% @OMA.S_mo_366629.main := by
  intro x hx t
  let X : ℝ → ℝ := fun u => ∫ y in (0 : ℝ)..u, x y
  have hX_deriv : ∀ s : ℝ, HasDerivAt X (x s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hx.intervalIntegrable 0 s)
      (hx.stronglyMeasurableAtFilter _ _) hx.continuousAt
  have hX_cont : Continuous X :=
    continuous_iff_continuousAt.mpr fun s => (hX_deriv s).continuousAt
  have hX0 : X 0 = 0 := intervalIntegral.integral_same
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u => (t - u) * X u) ((-1) * X s + (t - s) * x s) s :=
    fun s => ((hasDerivAt_id s).const_sub t).mul (hX_deriv s)
  have hInt1 : IntervalIntegrable (fun s => (-1) * X s) volume 0 t :=
    (continuous_const.mul hX_cont).intervalIntegrable 0 t
  have hInt2 : IntervalIntegrable (fun s => (t - s) * x s) volume 0 t :=
    ((continuous_const.sub continuous_id).mul hx).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s) (hInt1.add hInt2)
  simp only [sub_self, zero_mul, hX0, mul_zero, sub_zero] at hftc
  rw [intervalIntegral.integral_add hInt1 hInt2, intervalIntegral.integral_const_mul] at hftc
  linarith

end OMA.P_mo_366629

theorem OMA.solution : type_of% @OMA.S_mo_366629.main :=
  OMA.P_mo_366629.main_proof
