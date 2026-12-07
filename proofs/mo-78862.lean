import OMAStatements.S_mo_78862
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open OMA.S_mo_78862
open MeasureTheory

namespace OMA.S_mo_78862

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma continuous_of_solves {A : ℝ → E → E} {v : ℝ → E}
    (hv : Solves A v) : Continuous v := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (hv t).continuousAt

private lemma hasDerivAt_integral_const_add (f : ℝ → ℂ) (c : ℂ)
    (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun x : ℝ => c + ∫ s in (0 : ℝ)..x, f s) (f t) t := by
  have hInt : HasDerivAt (fun x : ℝ => ∫ s in (0 : ℝ)..x, f s) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (a := (0 : ℝ)) (b := t) (f := f)
      (hf.intervalIntegrable 0 t)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter
      hf.continuousAt
  simpa using hInt.const_add c

private lemma eq_const_of_hasDerivAt_zero {v : ℝ → ℂ}
    (hv : ∀ t, HasDerivAt v 0 t) (t : ℝ) : v t = v 0 := by
  have hInt : IntervalIntegrable (fun _ : ℝ => (0 : ℂ)) volume 0 t :=
    continuous_const.intervalIntegrable 0 t
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := t) (f := v) (f' := fun _ : ℝ => (0 : ℂ))
    (fun s _ => hv s) hInt
  have h : v t - v 0 = 0 := by simpa using hFTC.symm
  exact sub_eq_zero.mp h

private lemma hasDerivAt_cexp_real_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)))
      (c * Complex.exp (c * (t : ℂ))) t := by
  have hlinC : HasDerivAt (fun z : ℂ => c * z) c (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).const_mul c
  have hexpC : HasDerivAt (fun z : ℂ => Complex.exp (c * z))
      (Complex.exp (c * (t : ℂ)) * c) (t : ℂ) := by
    have h := (Complex.hasDerivAt_exp (c * (t : ℂ))).comp (t : ℂ) hlinC
    exact h
  have hreal := hexpC.comp_ofReal
  simpa [mul_comm] using hreal

private lemma exp_period : Complex.exp period = 1 := by
  simpa [period] using Complex.exp_two_pi_mul_I

private lemma exp_neg_period : Complex.exp (-period) = 1 := by
  rw [Complex.exp_neg, exp_period, inv_one]

private lemma hasDerivAt_period_solution (x : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x * Complex.exp (period * (s : ℂ)))
      (period * (x * Complex.exp (period * (t : ℂ)))) t := by
  have h := (hasDerivAt_cexp_real_mul period t).const_mul x
  have heq : x * (period * Complex.exp (period * (t : ℂ))) =
      period * (x * Complex.exp (period * (t : ℂ))) := by ring
  rw [heq] at h
  exact h

private lemma transport_scalar_zero_iff {x y : ℂ} :
    Transport (scalar 0) x y ↔ x = y := by
  constructor
  · rintro ⟨v, hv, hv0, hv1⟩
    have hv' : ∀ t, HasDerivAt v 0 t := by
      intro t
      simpa [scalar] using hv t
    have hconst : v 1 = v 0 := eq_const_of_hasDerivAt_zero hv' 1
    calc
      x = v 0 := hv0.symm
      _ = v 1 := hconst.symm
      _ = y := hv1
  · rintro rfl
    refine ⟨fun _ : ℝ => x, ?_, rfl, rfl⟩
    intro t
    simpa [scalar] using (hasDerivAt_const (x := t) (c := x))

private lemma transport_scalar_period_iff {x y : ℂ} :
    Transport (scalar period) x y ↔ x = y := by
  constructor
  · rintro ⟨v, hv, hv0, hv1⟩
    have hv' : ∀ t, HasDerivAt v (period * v t) t := by
      intro t
      simpa [scalar] using hv t
    let w : ℝ → ℂ := fun t => Complex.exp ((-period) * (t : ℂ)) * v t
    have hwderiv : ∀ t, HasDerivAt w 0 t := by
      intro t
      have hexp := hasDerivAt_cexp_real_mul (-period) t
      have hprod := hexp.mul (hv' t)
      have h0 : ((-period) * Complex.exp ((-period) * (t:ℂ))) * v t +
          Complex.exp ((-period) * (t:ℂ)) * (period * v t) = 0 := by ring
      rw [h0] at hprod
      exact hprod
    have hw_eq : w 1 = w 0 := eq_const_of_hasDerivAt_zero hwderiv 1
    have hv_eq : v 1 = v 0 := by
      calc
        v 1 = 1 * v 1 := by rw [one_mul]
        _ = Complex.exp (-period) * v 1 := by rw [exp_neg_period]
        _ = w 1 := by simp [w]
        _ = w 0 := hw_eq
        _ = v 0 := by simp [w]
    calc
      x = v 0 := hv0.symm
      _ = v 1 := hv_eq.symm
      _ = y := hv1
  · rintro rfl
    let v : ℝ → ℂ := fun t => x * Complex.exp (period * (t : ℂ))
    refine ⟨v, ?_, ?_, ?_⟩
    · intro t
      simpa [v, scalar] using hasDerivAt_period_solution x t
    · simp [v]
    · simp [v, exp_period]

private lemma lifted_transport_iff
    (n : ℕ) (α : ℝ → ℂ) (hα : Continuous α)
    (coeff : ℝ → Fin (n + 1) → ℂ)
    (x y : ℂ × (Fin (n + 1) → ℂ)) :
    LiftedTransport α (fun v => v 0)
      (fun t v => α t • companion coeff t v) x y ↔
      ∃ v, Solves (fun t v => α t • companion coeff t v) v ∧
        v 0 = x.2 ∧ v 1 = y.2 ∧
        y.1 = x.1 + ∫ t in (0 : ℝ)..1, α t * v t 0 := by
  constructor
  · rintro ⟨u, v, hdu, hv, hx, hy⟩
    refine ⟨v, hv, ?_, ?_, ?_⟩
    · exact congrArg Prod.snd hx
    · exact congrArg Prod.snd hy
    · have hv_cont : Continuous v := continuous_of_solves hv
      have hcont : Continuous (fun t : ℝ => α t * v t 0) :=
        hα.mul ((continuous_apply (0 : Fin (n + 1))).comp hv_cont)
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (0 : ℝ)) (b := 1) (f := u)
        (f' := fun t : ℝ => α t * v t 0)
        (fun t _ => by simpa using hdu t) (hcont.intervalIntegrable 0 1)
      have hx1 : u 0 = x.1 := congrArg Prod.fst hx
      have hy1 : u 1 = y.1 := congrArg Prod.fst hy
      have hu1 : u 1 = u 0 + ∫ t in (0 : ℝ)..1, α t * v t 0 := by
        rw [hFTC]
        ring
      calc
        y.1 = u 1 := hy1.symm
        _ = u 0 + ∫ t in (0 : ℝ)..1, α t * v t 0 := hu1
        _ = x.1 + ∫ t in (0 : ℝ)..1, α t * v t 0 := by rw [hx1]
  · rintro ⟨v, hv, hv0, hv1, hy1⟩
    let f : ℝ → ℂ := fun t => α t * v t 0
    have hv_cont : Continuous v := continuous_of_solves hv
    have hf : Continuous f :=
      hα.mul ((continuous_apply (0 : Fin (n + 1))).comp hv_cont)
    let u : ℝ → ℂ := fun t => x.1 + ∫ s in (0 : ℝ)..t, f s
    refine ⟨u, v, ?_, hv, ?_, ?_⟩
    · intro t
      have h := hasDerivAt_integral_const_add f x.1 hf t
      simpa [u, f] using h
    · apply Prod.ext
      · simp [u]
      · exact hv0
    · apply Prod.ext
      · have hu1 : u 1 = x.1 + ∫ s in (0 : ℝ)..1, α s * v s 0 := by
          simp [u, f]
        exact hu1.trans hy1.symm
      · exact hv1

private lemma lifted_transport_scalar_zero (x y : ℂ × ℂ) :
    LiftedTransport (fun _ => period) id (scalar 0) x y ↔
      y = (x.1 + period * x.2, x.2) := by
  constructor
  · rintro ⟨u, v, hdu, hv, hx, hy⟩
    have hv' : ∀ t, HasDerivAt v 0 t := by
      intro t
      simpa [scalar] using hv t
    have hvconst : ∀ t, v t = v 0 := eq_const_of_hasDerivAt_zero hv'
    have hdu' : ∀ t, HasDerivAt u (period * v t) t := by
      intro t
      simpa using hdu t
    have hv_cont : Continuous v := continuous_of_solves hv
    have hcont : Continuous (fun t : ℝ => period * v t) :=
      continuous_const.mul hv_cont
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) (f := u) (f' := fun t : ℝ => period * v t)
      (fun t _ => hdu' t) (hcont.intervalIntegrable 0 1)
    have hInt : period * v 0 = u 1 - u 0 := by
      simpa [hvconst] using hFTC
    have hu1 : u 1 = u 0 + period * v 0 := by
      rw [hInt]
      ring
    have hu0 : u 0 = x.1 := congrArg Prod.fst hx
    have hv0 : v 0 = x.2 := congrArg Prod.snd hx
    have hu1x : u 1 = x.1 + period * x.2 := by
      rw [hu1, hu0, hv0]
    have hy_eq : y = (x.1 + period * x.2, x.2) := by
      rw [← hy]
      apply Prod.ext
      · exact hu1x
      · rw [hvconst 1, hv0]
    exact hy_eq
  · intro hy
    let v : ℝ → ℂ := fun _ => x.2
    let f : ℝ → ℂ := fun _ => period * x.2
    let u : ℝ → ℂ := fun t => x.1 + ∫ s in (0 : ℝ)..t, f s
    have hv : Solves (scalar 0) v := by
      intro t
      simpa [v, scalar] using (hasDerivAt_const (x := t) (c := x.2))
    have hf : Continuous f := continuous_const
    refine ⟨u, v, ?_, hv, ?_, ?_⟩
    · intro t
      have h := hasDerivAt_integral_const_add f x.1 hf t
      simpa [u, f, v] using h
    · apply Prod.ext
      · simp [u]
      · simp [v]
    · rw [hy]
      apply Prod.ext
      · simp [u, f]
      · simp [v]

private lemma lifted_transport_scalar_period (x y : ℂ × ℂ) :
    LiftedTransport (fun _ => period) id (scalar period) x y ↔ y = x := by
  constructor
  · rintro ⟨u, v, hdu, hv, hx, hy⟩
    have hv' : ∀ t, HasDerivAt v (period * v t) t := by
      intro t
      simpa [scalar] using hv t
    have hdu' : ∀ t, HasDerivAt u (period * v t) t := by
      intro t
      simpa using hdu t
    have hv_cont : Continuous v := continuous_of_solves hv
    have hcont : Continuous (fun t : ℝ => period * v t) :=
      continuous_const.mul hv_cont
    have hIntV := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) (f := v) (f' := fun t : ℝ => period * v t)
      (fun t _ => hv' t) (hcont.intervalIntegrable 0 1)
    have hIntU := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) (f := u) (f' := fun t : ℝ => period * v t)
      (fun t _ => hdu' t) (hcont.intervalIntegrable 0 1)
    have huv : u 1 - u 0 = v 1 - v 0 := by
      calc
        u 1 - u 0 = ∫ t in (0 : ℝ)..1, period * v t := hIntU.symm
        _ = v 1 - v 0 := hIntV
    have htrans : Transport (scalar period) (v 0) (v 1) := ⟨v, hv, rfl, rfl⟩
    have hv0_eq_v1 : v 0 = v 1 := transport_scalar_period_iff.mp htrans
    have hv1_eq : v 1 = v 0 := hv0_eq_v1.symm
    have hu_eq : u 1 = u 0 := by
      have hzero : u 1 - u 0 = 0 := by
        rw [huv, hv1_eq]
        ring
      exact sub_eq_zero.mp hzero
    have hyx : y = x := by
      rw [← hy, ← hx]
      apply Prod.ext
      · exact hu_eq
      · exact hv1_eq
    exact hyx
  · intro hxy
    rw [hxy]
    let v : ℝ → ℂ := fun t => x.2 * Complex.exp (period * (t : ℂ))
    have hv : Solves (scalar period) v := by
      intro t
      simpa [v, scalar] using hasDerivAt_period_solution x.2 t
    have hv0 : v 0 = x.2 := by simp [v]
    have hv1 : v 1 = x.2 := by simp [v, exp_period]
    have hv1_eq : v 1 = v 0 := by rw [hv1, hv0]
    have hv_cont : Continuous v := continuous_of_solves hv
    let f : ℝ → ℂ := fun t => period * v t
    have hf : Continuous f := continuous_const.mul hv_cont
    let u : ℝ → ℂ := fun t => x.1 + ∫ s in (0 : ℝ)..t, f s
    refine ⟨u, v, ?_, hv, ?_, ?_⟩
    · intro t
      have h := hasDerivAt_integral_const_add f x.1 hf t
      simpa [u, f] using h
    · apply Prod.ext
      · simp [u]
      · simp [v]
    · apply Prod.ext
      · have hIntV := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := (0 : ℝ)) (b := 1) (f := v) (f' := f)
          (fun t _ => by simpa [f, scalar] using hv t) (hf.intervalIntegrable 0 1)
        have hInt0 : ∫ s in (0 : ℝ)..1, f s = 0 := by
          have hsub : v 1 - v 0 = 0 := by
            rw [hv1_eq]
            ring
          simpa [hsub] using hIntV
        have hu1 : u 1 = x.1 := by simp [u, hInt0]
        exact hu1
      · exact hv1

end OMA.S_mo_78862

theorem OMA.solution : type_of% @OMA.S_mo_78862.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n α hα coeff x y
    exact OMA.S_mo_78862.lifted_transport_iff n α hα coeff x y
  · intro x y
    rw [OMA.S_mo_78862.transport_scalar_zero_iff,
        OMA.S_mo_78862.transport_scalar_period_iff]
  · intro x y
    exact OMA.S_mo_78862.lifted_transport_scalar_zero x y
  · intro x y
    exact OMA.S_mo_78862.lifted_transport_scalar_period x y
  · refine ⟨(0, 1), (OMA.S_mo_78862.period, 1), ?_, ?_⟩
    · rw [OMA.S_mo_78862.lifted_transport_scalar_zero]
      simp
    · rw [OMA.S_mo_78862.lifted_transport_scalar_period]
      intro h
      have hp0 : OMA.S_mo_78862.period = 0 := by
        simpa using congrArg Prod.fst h
      have hpi : (Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast Real.pi_ne_zero
      have hperiod : OMA.S_mo_78862.period ≠ 0 := by
        unfold OMA.S_mo_78862.period
        exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
      exact hperiod hp0
