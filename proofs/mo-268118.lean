import OMAStatements.S_mo_268118

open Filter Topology

theorem OMA.key (a b c d p q x α : ℂ) (f : ℂ → ℂ) (hp : p ≠ 0) (hq : q ≠ 0)
    (hx : x ∈ Complex.slitPlane) (hf : ContDiffAt ℂ 2 f (x ^ q)) (hα : α = (1 - a) / 2) :
    x ^ 2 * deriv (deriv (fun t : ℂ => t ^ α * Complex.exp (-(b * t ^ p / p)) * f (t ^ q))) x
      + x * (a + 2 * b * x ^ p) * deriv (fun t : ℂ => t ^ α * Complex.exp (-(b * t ^ p / p)) * f (t ^ q)) x
      + (c + d * x ^ (2 * q) + b * (a + p - 1) * x ^ p + b ^ 2 * x ^ (2 * p))
        * (x ^ α * Complex.exp (-(b * x ^ p / p)) * f (x ^ q))
    = x ^ α * Complex.exp (-(b * x ^ p / p)) * (q ^ 2 * ((x ^ q) ^ 2 * deriv (deriv f) (x ^ q)
        + x ^ q * deriv f (x ^ q)) + (d * (x ^ q) ^ 2 + c - α ^ 2) * f (x ^ q)) := by
  have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hx
  have hfev : ∀ᶠ w in 𝓝 (x ^ q), DifferentiableAt ℂ f w :=
    (hf.eventually (by simp)).mono fun w hw => hw.differentiableAt (by simp)
  have hdf : DifferentiableAt ℂ (deriv f) (x ^ q) :=
    (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have hpow : ∀ (s t : ℂ), t ∈ Complex.slitPlane →
      HasDerivAt (fun t : ℂ => t ^ s) (s * t ^ (s - 1)) t :=
    fun s t ht => (Complex.hasStrictDerivAt_cpow_const ht).hasDerivAt
  have hEd : ∀ t ∈ Complex.slitPlane, HasDerivAt (fun t : ℂ => Complex.exp (-(b * t ^ p / p)))
      (Complex.exp (-(b * t ^ p / p)) * (-(b * (p * t ^ (p - 1)) / p))) t := fun t ht =>
    (((hpow p t ht).const_mul b).div_const p).neg.cexp
  have hy1 : ∀ t ∈ Complex.slitPlane, DifferentiableAt ℂ f (t ^ q) →
      HasDerivAt (fun t : ℂ => t ^ α * Complex.exp (-(b * t ^ p / p)) * f (t ^ q))
        ((α * t ^ (α - 1) * Complex.exp (-(b * t ^ p / p)) + t ^ α *
          (Complex.exp (-(b * t ^ p / p)) * (-(b * (p * t ^ (p - 1)) / p)))) * f (t ^ q)
          + t ^ α * Complex.exp (-(b * t ^ p / p)) * (deriv f (t ^ q) * (q * t ^ (q - 1)))) t := by
    intro t ht hft
    exact ((hpow α t ht).mul (hEd t ht)).mul (hft.hasDerivAt.comp t (hpow q t ht))
  have hev : ∀ᶠ t in 𝓝 x, t ∈ Complex.slitPlane ∧ DifferentiableAt ℂ f (t ^ q) :=
    Filter.Eventually.and (Complex.isOpen_slitPlane.mem_nhds hx) ((hpow q x hx).continuousAt.tendsto.eventually hfev)
  have hEq : deriv (fun t : ℂ => t ^ α * Complex.exp (-(b * t ^ p / p)) * f (t ^ q)) =ᶠ[𝓝 x]
      (fun t => (α * t ^ (α - 1) * Complex.exp (-(b * t ^ p / p)) + t ^ α *
          (Complex.exp (-(b * t ^ p / p)) * (-(b * (p * t ^ (p - 1)) / p)))) * f (t ^ q)
          + t ^ α * Complex.exp (-(b * t ^ p / p)) * (deriv f (t ^ q) * (q * t ^ (q - 1)))) := by
    filter_upwards [hev] with t ht
    exact (hy1 t ht.1 ht.2).deriv
  have h2 := ((((hpow (α - 1) x hx).const_mul α).mul (hEd x hx)).add
      ((hpow α x hx).mul ((hEd x hx).mul (((hpow (p - 1) x hx).const_mul p).const_mul b
        |>.div_const p |>.neg)))).mul (hfev.self_of_nhds.hasDerivAt.comp x (hpow q x hx))
      |>.add (((hpow α x hx).mul (hEd x hx)).mul
        ((hdf.hasDerivAt.comp x (hpow q x hx)).mul ((hpow (q - 1) x hx).const_mul q)))
  have h2' : deriv (fun t => (α * t ^ (α - 1) * Complex.exp (-(b * t ^ p / p)) + t ^ α *
          (Complex.exp (-(b * t ^ p / p)) * (-(b * (p * t ^ (p - 1)) / p)))) * f (t ^ q)
          + t ^ α * Complex.exp (-(b * t ^ p / p)) * (deriv f (t ^ q) * (q * t ^ (q - 1)))) x
      = _ := h2.deriv
  simp only [Function.comp_apply, Pi.mul_apply, Pi.add_apply, Pi.neg_apply] at h2'
  rw [hEq.deriv_eq, h2', (hy1 x hx hfev.self_of_nhds).deriv]
  have e1 : x ^ (α - 1) = x ^ α / x := by rw [Complex.cpow_sub _ _ hx0, Complex.cpow_one]
  have e2 : x ^ (α - 1 - 1) = x ^ α / x / x := by
    rw [Complex.cpow_sub _ _ hx0, Complex.cpow_one, e1]
  have e3 : x ^ (p - 1) = x ^ p / x := by rw [Complex.cpow_sub _ _ hx0, Complex.cpow_one]
  have e4 : x ^ (p - 1 - 1) = x ^ p / x / x := by
    rw [Complex.cpow_sub _ _ hx0, Complex.cpow_one, e3]
  have e5 : x ^ (q - 1) = x ^ q / x := by rw [Complex.cpow_sub _ _ hx0, Complex.cpow_one]
  have e6 : x ^ (q - 1 - 1) = x ^ q / x / x := by
    rw [Complex.cpow_sub _ _ hx0, Complex.cpow_one, e5]
  have e7 : x ^ (2 * q) = (x ^ q) ^ 2 := by
    rw [show (2 : ℂ) * q = ((2 : ℕ) : ℂ) * q by norm_num, Complex.cpow_nat_mul]
  have e8 : x ^ (2 * p) = (x ^ p) ^ 2 := by
    rw [show (2 : ℂ) * p = ((2 : ℕ) : ℂ) * p by norm_num, Complex.cpow_nat_mul]
  have ha : a = 1 - 2 * α := by rw [hα]; ring
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, ha]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_268118.main := by
  intro a b c d p q x f hp hq hx hf
  dsimp only
  rw [OMA.key a b c d p q x _ f hp hq hx hf rfl]
  have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hx
  have hne : x ^ ((1 - a) / 2) * Complex.exp (-(b * x ^ p / p)) ≠ 0 :=
    mul_ne_zero (by rw [Ne, Complex.cpow_eq_zero_iff]; tauto) (Complex.exp_ne_zero _)
  rw [mul_eq_zero, or_iff_right hne]
  have key : q ^ 2 * ((x ^ q) ^ 2 * deriv (deriv f) (x ^ q) + x ^ q * deriv f (x ^ q))
      + (d * (x ^ q) ^ 2 + c - ((1 - a) / 2) ^ 2) * f (x ^ q)
      = q ^ 2 * ((x ^ q) ^ 2 * deriv (deriv f) (x ^ q) + x ^ q * deriv f (x ^ q)
      + ((d * (x ^ q) ^ 2 + c - ((1 - a) / 2) ^ 2) / q ^ 2) * f (x ^ q)) := by
    field_simp
  rw [key, mul_eq_zero, or_iff_right (pow_ne_zero 2 hq)]
