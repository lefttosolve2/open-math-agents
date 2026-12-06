import OMAStatements.S_mo_443004

open OMA.S_mo_443004
open scoped ContDiff

private def argument (p : Plane) : ℝ := (1 + p.1 ^ 2) * p.2

private noncomputable def boundedHamiltonian (p : Plane) : ℝ :=
  Real.arctan (argument p)

private theorem smooth_hamiltonian : ContDiff ℝ ∞ boundedHamiltonian := by
  change ContDiff ℝ ∞ (fun p : Plane => Real.arctan ((1 + p.1 ^ 2) * p.2))
  exact ((contDiff_const.add (contDiff_fst.pow 2)).mul contDiff_snd).arctan

private theorem field_formula (p : Plane) :
    hamiltonianField boundedHamiltonian p =
      (1 / (1 + argument p ^ 2) * (1 + p.1 ^ 2),
       -(1 / (1 + argument p ^ 2) * (2 * p.1 * p.2))) := by
  apply Prod.ext
  · change deriv (fun y : ℝ => Real.arctan ((1 + p.1 ^ 2) * y)) p.2 = _
    have h := ((hasDerivAt_id p.2).const_mul (1 + p.1 ^ 2)).arctan
    simpa [argument] using h.deriv
  · change -deriv (fun x : ℝ => Real.arctan ((1 + x ^ 2) * p.2)) p.1 = _
    have h := ((((hasDerivAt_id p.1).pow 2).const_add 1).mul_const p.2).arctan
    have hp : deriv (fun x : ℝ => Real.arctan ((1 + x ^ 2) * p.2)) p.1 =
        1 / (1 + argument p ^ 2) * (2 * p.1 * p.2) := by
      simpa [argument, id] using h.deriv
    rw [hp]

private theorem shift_derivative (F : ℝ → Plane → Plane) (hF : OneParameterSymplecticAction F)
    (p : Plane) (projection rate : Plane → ℝ)
    (h : ∀ z, HasDerivAt (fun t => projection (F t z)) (rate z) 0) (s : ℝ) :
    HasDerivAt (fun t => projection (F t p)) (rate (F s p)) s := by
  have htime : HasDerivAt (fun t : ℝ => t - s) 1 s := (hasDerivAt_id s).sub_const s
  have hc := (h (F s p)).comp_of_eq s htime (sub_self s).symm
  have heq : (fun t => projection (F (t - s) (F s p))) = fun t => projection (F t p) := by
    funext t
    rw [← hF.add, sub_add_cancel]
  simpa only [Function.comp_def, id_eq, mul_one, heq] using hc

theorem OMA.solution : type_of% @OMA.S_mo_443004.main := by
  refine ⟨boundedHamiltonian, smooth_hamiltonian, ?_, ?_⟩
  · intro p
    exact abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  · rintro ⟨F, hF, hgen⟩
    let origin : Plane := (0, 0)
    let u (t : ℝ) := (F t origin).1
    let v (t : ℝ) := (F t origin).2
    let z (t : ℝ) := (1 + u t ^ 2) * v t
    have hu (t : ℝ) : HasDerivAt u (1 / (1 + z t ^ 2) * (1 + u t ^ 2)) t := by
      have h := shift_derivative F hF origin Prod.fst
        (fun p => (hamiltonianField boundedHamiltonian p).1) (fun p => (hgen p).1) t
      simpa only [field_formula, argument, u, v, z] using h
    have hv (t : ℝ) : HasDerivAt v (-(1 / (1 + z t ^ 2) * (2 * u t * v t))) t := by
      have h := shift_derivative F hF origin Prod.snd
        (fun p => (hamiltonianField boundedHamiltonian p).2) (fun p => (hgen p).2) t
      simpa only [field_formula, argument, u, v, z] using h
    have hz (t : ℝ) : HasDerivAt z 0 t := by
      have hh := (((hu t).pow 2).const_add 1).mul (hv t)
      let d : ℝ := 1 / (1 + z t ^ 2)
      change HasDerivAt z
        (2 * u t ^ (2 - 1) * (d * (1 + u t ^ 2)) * v t +
          (1 + u t ^ 2) * (-(d * (2 * u t * v t)))) t at hh
      have hr : 2 * u t ^ (2 - 1) * (d * (1 + u t ^ 2)) * v t +
          (1 + u t ^ 2) * (-(d * (2 * u t * v t))) = 0 := by
        norm_num <;> ring
      rw [hr] at hh
      exact hh
    have hzero (t : ℝ) : z t = 0 := by
      have h := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
        (fun s => (hz s).deriv) t 0
      simpa [z, u, v, origin, hF.identity] using h
    have hu' (t : ℝ) : HasDerivAt u (1 + u t ^ 2) t := by
      simpa [hzero t] using hu t
    have hangle (t : ℝ) : HasDerivAt (fun s => Real.arctan (u s) - s) 0 t := by
      have h := (hu' t).arctan.fun_sub
        ((hasDerivAt_id t) : HasDerivAt (fun s : ℝ => s) 1 t)
      have hne : 1 + u t ^ 2 ≠ 0 := by positivity
      simpa [one_div, hne] using h
    have heq := is_const_of_deriv_eq_zero (fun s => (hangle s).differentiableAt)
      (fun s => (hangle s).deriv) Real.pi 0
    have hcontr : Real.arctan (u Real.pi) = Real.pi := by
      apply sub_eq_zero.mp
      simpa only [u, hF.identity, origin, Real.arctan_zero, sub_zero] using heq
    have hbound := Real.arctan_lt_pi_div_two (u Real.pi)
    rw [hcontr] at hbound
    linarith [Real.pi_pos]
