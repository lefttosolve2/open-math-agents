import OMAStatements.S_mo_324278
import Mathlib

open OMA.S_mo_324278
open Real Set MeasureTheory intervalIntegral

namespace OMA.P_mo_324278

lemma ed (k x : ℝ) :
    HasDerivAt (fun t => exp (k * cos t)) (-k * sin x * exp (k * cos x)) x := by
  convert ((Real.hasDerivAt_cos x).const_mul k).exp using 1 <;> ring

lemma fc {f d : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (d x) x) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt

lemma ft {f d : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (d x) x)
    (hc : Continuous d) (a b : ℝ) : (∫ x in a..b, d x) = f b - f a :=
  integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)

lemma monoC {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hg : Continuous g) (hh : ∀ x ∈ Icc a b, f x ≤ g x) :
    (∫ x in a..b, f x) ≤ ∫ x in a..b, g x :=
  integral_mono_on hab (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) hh

lemma ibp (h : ℝ) (f d e g v : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (d x) x) (hd : ∀ x, HasDerivAt d (e x) x)
    (hg : ∀ x, HasDerivAt g (v x) x) (he : Continuous e) (hv : Continuous v)
    (hl : d (-π) = 0) (hr : d π = 0) :
    (∫ x in (-π)..π, slOp h f x * g x * slWeight h x) =
    ∫ x in (-π)..π, d x * v x * slWeight h x := by
  have cd := fc hd
  have cg := fc hg
  have dd : deriv f = d := funext fun x => (hf x).deriv
  have de : deriv d = e := funext fun x => (hd x).deriv
  simp only [slOp, slWeight, dd, de]
  have H : ∀ x, HasDerivAt (fun t => d t * g t * exp (h * cos t))
      (d x * v x * exp (h * cos x) - (-e x + h * sin x * d x) * g x * exp (h * cos x)) x := by
    intro x
    rw [show d x * v x * exp (h * cos x) - (-e x + h * sin x * d x) * g x * exp (h * cos x) =
      (e x * g x + d x * v x) * exp (h*cos x) + (d x*g x)*(-h*sin x*exp (h*cos x)) by ring]
    exact ((hd x).mul (hg x)).mul (ed h x)
  have eq := ft H (by fun_prop) (-π) π
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop), hl, hr] at eq
  simp at eq
  linarith

lemma intertwine (h : ℝ) (f d e : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (d x) x) (hd : ∀ x, HasDerivAt d (e x) x) (x : ℝ) :
    schrodingerOp h (liouvilleMap h f) x = exp ((h / 2) * cos x) * slOp h f x := by
  have D : ∀ t, HasDerivAt (liouvilleMap h f)
      ((-(h/2) * sin t * exp ((h/2)*cos t)) * f t + exp ((h/2)*cos t) * d t) t :=
    fun t => (ed (h/2) t).mul (hf t)
  have E : ∀ t, HasDerivAt (fun u => -(h/2) * sin u * exp ((h/2)*cos u))
      ((-(h/2) * cos t) * exp ((h/2)*cos t) +
        (-(h/2)*sin t) * (-(h/2)*sin t*exp ((h/2)*cos t))) t :=
    fun t => ((Real.hasDerivAt_sin t).const_mul (-(h/2))).mul (ed (h/2) t)
  have dd : deriv f = d := funext fun t => (hf t).deriv
  have dl := funext fun t => (D t).deriv
  simp only [schrodingerOp, slOp, dd, (hd x).deriv, dl, liouvilleMap]
  have D2 : HasDerivAt (fun t => -(h/2)*sin t*exp ((h/2)*cos t)*f t + exp ((h/2)*cos t)*d t)
    (((-(h/2)*cos x*exp ((h/2)*cos x) + -(h/2)*sin x*(-(h/2)*sin x*exp ((h/2)*cos x)))*f x +
      -(h/2)*sin x*exp ((h/2)*cos x)*d x) +
      (-(h/2)*sin x*exp ((h/2)*cos x)*d x + exp ((h/2)*cos x)*e x)) x :=
    ((E x).mul (hf x)).add ((ed (h/2) x).mul (hd x))
  rw [D2.deriv]
  ring

lemma rescale (h : ℝ) (g d e : ℝ → ℝ)
    (hg : ∀ x, HasDerivAt g (d x) x) (hd : ∀ x, HasDerivAt d (e x) x) (y : ℝ) :
    4 * schrodingerOp h g (2*y) - h^2/2 * g (2*y) =
      whittakerHillOp h (fun t => g (2*t)) y := by
  have D : ∀ t, HasDerivAt (fun u => g (2*u)) (d (2*t)*2) t := by
    intro t
    have H : HasDerivAt (fun u : ℝ => 2*u) 2 t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (2 : ℝ))
    exact (hg (2*t)).comp t H
  have E : HasDerivAt (fun t => d (2*t)*2) (e (2*y)*2*2) y := by
    have H : HasDerivAt (fun u : ℝ => 2*u) 2 y := by
      simpa only [mul_one] using ((hasDerivAt_id' y).const_mul (2 : ℝ))
    exact ((hd (2*y)).comp y H).mul_const 2
  have dg := funext fun t => (hg t).deriv
  have ds := funext fun t => (D t).deriv
  simp only [schrodingerOp, whittakerHillOp, dg, (hd (2*y)).deriv, ds, E.deriv]
  rw [show 4*y = 2*(2*y) by ring, Real.cos_two_mul_eq_one_sub (2*y)]
  ring

lemma sqDiff (f d : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (d x) x) (cd : Continuous d)
    {a b L : ℝ} (hab : a ≤ b) (hL : 0 < L) (hlen : b-a ≤ L) :
    (f b-f a)^2 ≤ L * (∫ t in a..b, (d t)^2) := by
  let k := f b-f a
  have hi := monoC hab (f := fun t => 2*L*k*d t-k^2) (g := fun t => L^2*(d t)^2)
    (by fun_prop) (by fun_prop) (fun x _ => by nlinarith [sq_nonneg (L*d x-k)])
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, ft hf cd] at hi
  change (2*L*k)*k-(b-a)*k^2 ≤ L^2*(∫ t in a..b, (d t)^2) at hi
  apply (mul_le_mul_iff_right₀ hL).mp
  nlinarith [mul_le_mul_of_nonneg_right hlen (sq_nonneg k)]

lemma halfBound (f d : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (d x) x) (cd : Continuous d)
    {a b c : ℝ} (hab : a < b) (hc : c = a ∨ c = b) :
    (∫ x in a..b, (f x-f c)^2) ≤ (b-a)^2 * (∫ x in a..b, (d x)^2) := by
  have cf := fc hf
  have H : ∀ x ∈ Icc a b, (f x-f c)^2 ≤ (b-a)*(∫ t in a..b, (d t)^2) := by
    intro x hx
    have hp : 0 < b-a := sub_pos.mpr hab
    rcases hc with ha | hb
    · rw [ha]
      refine (sqDiff f d hf cd hx.1 hp (by linarith [hx.2])).trans ?_
      exact mul_le_mul_of_nonneg_left (integral_mono_interval le_rfl hx.1 hx.2
        (Filter.Eventually.of_forall fun t => sq_nonneg (d t)) ((cd.pow 2).intervalIntegrable _ _)) hp.le
    · rw [hb, show (f x-f b)^2 = (f b-f x)^2 by ring]
      refine (sqDiff f d hf cd hx.2 hp (by linarith [hx.1])).trans ?_
      exact mul_le_mul_of_nonneg_left (integral_mono_interval hx.1 hx.2 le_rfl
        (Filter.Eventually.of_forall fun t => sq_nonneg (d t)) ((cd.pow 2).intervalIntegrable _ _)) hp.le
  have hh := monoC hab.le (f := fun x => (f x-f c)^2) (by fun_prop) continuous_const H
  rw [intervalIntegral.integral_const, smul_eq_mul] at hh
  convert hh using 1 <;> ring

lemma gap (h : ℝ) (hh : 0 ≤ h) (f d : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (d x) x) (cd : Continuous d)
    (hz : (∫ x in (-π)..π, f x * slWeight h x) = 0) :
    (exp (-2*h)/π^2)*(∫ x in (-π)..π, (f x)^2*slWeight h x) ≤
      ∫ x in (-π)..π, (d x)^2*slWeight h x := by
  have cf := fc hf
  have cw : Continuous (slWeight h) := fc (ed h)
  have pp := Real.pi_pos
  have ab : -π ≤ π := by linarith
  have lo : ∀ x, exp (-h) ≤ slWeight h x := fun x => Real.exp_le_exp.mpr (by
    simpa using mul_le_mul_of_nonneg_left (Real.neg_one_le_cos x) hh)
  have hi : ∀ x, slWeight h x ≤ exp h := fun x => Real.exp_le_exp.mpr (by
    simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one x) hh)
  have wp : ∀ x, 0 ≤ slWeight h x := fun x => (Real.exp_pos _).le
  let c := f 0
  have hshift : (∫ x in (-π)..π, (f x)^2*slWeight h x) ≤
      ∫ x in (-π)..π, (f x-c)^2*slWeight h x := by
    have E : (∫ x in (-π)..π, (f x-c)^2*slWeight h x) =
        ∫ x in (-π)..π, ((f x)^2*slWeight h x - (2*c)*(f x*slWeight h x)) + c^2*slWeight h x := by
      apply intervalIntegral.integral_congr; intro x _; ring
    rw [E, intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, hz, mul_zero, sub_zero]
    have H := integral_nonneg_of_forall (μ := volume) ab (fun x => mul_nonneg (sq_nonneg c) (wp x))
    linarith
  have hupper := monoC ab (f := fun x => (f x-c)^2*slWeight h x)
    (g := fun x => exp h*(f x-c)^2) (by fun_prop) (by fun_prop)
    (fun x _ => by rw [mul_comm ((f x-c)^2)]; exact mul_le_mul_of_nonneg_right (hi x) (sq_nonneg _))
  rw [intervalIntegral.integral_const_mul] at hupper
  have l := halfBound f d hf cd (a := -π) (b := 0) (c := 0) (by linarith) (Or.inr rfl)
  have r := halfBound f d hf cd (a := 0) (b := π) (c := 0) pp (Or.inl rfl)
  simp only [sub_neg_eq_add, zero_add, sub_zero] at l r
  have hpoin : (∫ x in (-π)..π, (f x-c)^2) ≤ π^2*(∫ x in (-π)..π, (d x)^2) := by
    have cd2 : Continuous (fun x => (d x)^2) := by fun_prop
    change (∫ x in (-π)..π, (f x-f 0)^2) ≤ _
    rw [← integral_add_adjacent_intervals ((show Continuous (fun x => (f x-f 0)^2) by fun_prop).intervalIntegrable (-π) 0) ((show Continuous (fun x => (f x-f 0)^2) by fun_prop).intervalIntegrable 0 π),
      ← integral_add_adjacent_intervals (cd2.intervalIntegrable (-π) 0) (cd2.intervalIntegrable 0 π), mul_add]
    linarith
  have hlower := monoC ab (f := fun x => exp (-h)*(d x)^2)
    (g := fun x => (d x)^2*slWeight h x) (by fun_prop) (by fun_prop)
    (fun x _ => by rw [mul_comm ((d x)^2)]; exact mul_le_mul_of_nonneg_right (lo x) (sq_nonneg _))
  rw [intervalIntegral.integral_const_mul] at hlower
  have H := hshift.trans (hupper.trans (mul_le_mul_of_nonneg_left hpoin (Real.exp_pos h).le))
  have H' := mul_le_mul_of_nonneg_left H (show 0 ≤ exp (-2*h)/π^2 by positivity)
  have EE : exp (-2*h)/π^2*(exp h*(π^2*(∫ x in (-π)..π, (d x)^2))) =
      exp (-h)*(∫ x in (-π)..π, (d x)^2) := by
    calc
      _ = (exp (-2*h)*exp h)*(∫ x in (-π)..π, (d x)^2) := by
        field_simp [show π ≠ 0 by positivity]
        <;> ring
      _ = _ := by rw [← Real.exp_add, show -2*h+h = -h by ring]
  rw [EE] at H'
  exact H'.trans hlower

end OMA.P_mo_324278

open OMA.P_mo_324278

theorem OMA.solution : type_of% @OMA.S_mo_324278.main := by
  intro h
  refine ⟨ibp h, ?_, rescale h, ?_, ?_, ?_⟩
  · intro f d e hf hd
    refine ⟨intertwine h f d e hf hd, fun _ => ?_⟩
    apply intervalIntegral.integral_congr
    intro x _
    simp only [liouvilleMap, slWeight, mul_pow, ← Real.exp_nat_mul]
    rw [show (2 : ℕ) * ((h / 2) * cos x) = h * cos x by push_cast; ring]
    ring
  · have hc : ∀ x, HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := fun x => hasDerivAt_const x 1
    have hz : ∀ x, HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := fun x => hasDerivAt_const x 0
    have sl0 : ∀ x, slOp h (fun _ => 1) x = 0 := by
      intro x
      simp [slOp]
    have sc0 : ∀ x, schrodingerOp h (fun t => exp ((h/2)*cos t)) x = 0 := by
      intro x
      have eq : liouvilleMap h (fun _ => 1) = (fun t => exp ((h/2)*cos t)) := by
        funext t; simp [liouvilleMap]
      rw [← eq]
      rw [intertwine h _ _ _ hc hz, sl0, mul_zero]
    refine ⟨sl0, sc0, fun y => ?_⟩
    have E : ∀ t, HasDerivAt (fun u => -(h/2) * sin u * exp ((h/2)*cos u))
      ((-(h/2) * cos t) * exp ((h/2)*cos t) +
        (-(h/2)*sin t) * (-(h/2)*sin t*exp ((h/2)*cos t))) t :=
      fun t => ((Real.hasDerivAt_sin t).const_mul (-(h/2))).mul (ed (h/2) t)
    have H := rescale h _ _ _ (ed (h/2)) E y
    rw [sc0] at H
    linarith
  · intro hh
    refine ⟨by positivity, ?_⟩
    intro f d e hf hd he hl hr hz
    have G := gap h hh f d hf (fc hd) hz
    simp only [pow_two] at G ⊢
    rw [← ibp h f d e f d hf hd hf he (fc hd) hl hr] at G
    refine ⟨G, fun lam hlam hp => ?_⟩
    rw [show (fun x => slOp h f x * f x * slWeight h x) =
        (fun x => lam*(f x*f x*slWeight h x)) by ext x; rw [hlam]; ring,
        intervalIntegral.integral_const_mul] at G
    exact (mul_le_mul_iff_left₀ hp).mp G
  · have cw : Continuous (slWeight h) := fc (ed h)
    refine ⟨intervalIntegral_pos_of_pos (cw.intervalIntegrable _ _)
      (fun _ => Real.exp_pos _) (by linarith [Real.pi_pos]), ?_⟩
    have D : ∀ x, HasDerivAt (fun t => sin t*slWeight h t)
        (cos x*slWeight h x - h*((sin x)^2*slWeight h x)) x := by
      intro x
      unfold slWeight
      rw [show cos x * exp (h*cos x) - h*(sin x^2*exp (h*cos x)) =
        cos x * exp (h*cos x) + sin x * (-h*sin x*exp (h*cos x)) by ring]
      exact (Real.hasDerivAt_sin x).mul (ed h x)
    have H := ft D (by fun_prop) (-π) π
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul] at H
    simp at H
    linarith
