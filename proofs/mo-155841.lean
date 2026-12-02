import OMAStatements.S_mo_155841

open Set Filter Topology
open scoped Nat

namespace OMA.X_mo_155841

theorem vanishing_factor {f : ℂ → ℂ} {x : ℂ} (h : AnalyticAt ℂ f x) (h₀ : f x = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧ deriv f x = g x ∧
      (∀ᶠ y in 𝓝 x, f y = (y - x) * g y) := by
  have h1 : (1 : ℕ∞) ≤ analyticOrderAt f x :=
    Order.one_le_iff_ne_zero.mpr (by simpa [h.analyticOrderAt_eq_zero] using h₀)
  obtain ⟨g, hg, heq⟩ := (natCast_le_analyticOrderAt h (n := 1)).mp (by simpa using h1)
  have he : f =ᶠ[𝓝 x] fun y => (y - x) * g y :=
    heq.mono fun y hy => by simpa only [pow_one, smul_eq_mul] using hy
  have hd : HasDerivAt (fun y : ℂ => (y - x) * g y) (g x) x := by
    have hh := ((hasDerivAt_id x).sub_const x).mul hg.differentiableAt.hasDerivAt
    simpa [id] using! hh
  exact ⟨g, hg, (hd.congr_of_eventuallyEq he).deriv, he⟩

theorem deriv_real {f : ℂ → ℂ} {x : ℝ} (h : DifferentiableAt ℂ f (x : ℂ))
    (hf : ∀ y : ℝ, (f (y : ℂ)).im = 0) :
    ((deriv f (x : ℂ)).re : ℂ) = deriv f (x : ℂ) := by
  have hder := h.hasDerivAt
  have h₁ := hder.comp_ofReal
  have h₂ := hder.real_of_complex.ofReal_comp
  have he : (fun y : ℝ => ((f (y : ℂ)).re : ℂ)) = fun y : ℝ => f (y : ℂ) := by
    funext y
    exact Complex.ext (by simp) (by simp [hf])
  rw [he] at h₂
  exact h₂.unique h₁

end OMA.X_mo_155841

open OMA.X_mo_155841 OMA.S_mo_155841

theorem OMA.solution : type_of% @OMA.S_mo_155841.main := by
  intro p hp
  let f (z : ℂ) := Complex.sin ((Real.pi : ℂ) * z)
  let g (z : ℂ) := Complex.sin ((Real.pi : ℂ) * (Complex.Gamma z + 1) / z)
  let x : ℂ := p
  have hx : x ≠ 0 := by
    dsimp [x]
    exact_mod_cast hp.ne_zero
  have hxp : 0 < x.re := by simpa [x] using (show (0 : ℝ) < p by exact_mod_cast hp.pos)
  have hga : AnalyticAt ℂ Complex.Gamma x := by
    apply DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.re}) _
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hxp)
    intro z hz
    refine (Complex.differentiableAt_Gamma z fun n he => ?_).differentiableWithinAt
    have hz' : 0 < z.re := hz
    rw [he] at hz'
    simp only [Complex.neg_re, Complex.natCast_re] at hz'
    linarith [show (0 : ℝ) ≤ n by positivity]
  have hf : AnalyticAt ℂ f x := by dsimp [f]; fun_prop
  have hg : AnalyticAt ℂ g x := by
    have hi : AnalyticAt ℂ (fun z => (Real.pi : ℂ) * (Complex.Gamma z + 1) / z) x :=
      ((analyticAt_const.mul (hga.add analyticAt_const)).div analyticAt_id hx)
    exact (Complex.differentiable_sin.analyticAt (z := _)).comp hi
  have hfz : f x = 0 := by
    simpa [f, x, mul_comm] using Complex.sin_nat_mul_pi p
  have hgz : g x = 0 := by
    have hw : ((p - 1)! : ZMod p) = -1 := (Nat.prime_iff_fac_equiv_neg_one hp.ne_one).mp hp
    have hd : p ∣ (p - 1)! + 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, hw, neg_add_cancel]
    obtain ⟨k, hk⟩ := hd
    have hGamma : Complex.Gamma x = ((p-1)! : ℂ) := by
      have he : ((p-1 : ℕ) : ℂ) + 1 = x := by
        dsimp [x]
        exact_mod_cast (show p - 1 + 1 = p by have := hp.pos; omega)
      rw [← he, Complex.Gamma_nat_eq_factorial]
    have hk' : (((p - 1)! : ℕ) : ℂ) + 1 = x * k := by
      dsimp [x]
      exact_mod_cast hk
    unfold g
    rw [hGamma, hk', show (Real.pi : ℂ) * (x * k) / x = k * Real.pi by field_simp,
      Complex.sin_nat_mul_pi]
  have hfd : deriv f x ≠ 0 := by
    have hin : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * z) (Real.pi : ℂ) x := by
      simpa [id] using (hasDerivAt_id x).const_mul (Real.pi : ℂ)
    have hd := (Complex.hasDerivAt_sin ((Real.pi : ℂ) * x)).comp x hin
    have hde : deriv f x = Complex.cos ((Real.pi : ℂ) * x) * Real.pi := hd.deriv
    rw [hde]
    have hcos : Complex.cos ((Real.pi : ℂ) * x) = ((-1 : ℂ) ^ p) := by
      have ha := congrArg Complex.ofReal (Real.cos_nat_mul_pi p)
      simpa [x, mul_comm, Complex.ofReal_cos] using ha
    rw [hcos]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (by exact_mod_cast Real.pi_ne_zero)
  have hfreal : ((deriv f x).re : ℂ) = deriv f x := by
    apply deriv_real (x := (p : ℝ)) (by simpa [x] using hf.differentiableAt)
    intro y
    simp [f, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
  have hgreal : ((deriv g x).re : ℂ) = deriv g x := by
    apply deriv_real (x := (p : ℝ)) (by simpa [x] using hg.differentiableAt)
    intro y
    simp only [g, Complex.Gamma_ofReal, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_sin, Complex.ofReal_im]
  obtain ⟨a, ha, had, hfa⟩ := vanishing_factor hf hfz
  obtain ⟨b, hb, hbd, hgb⟩ := vanishing_factor hg hgz
  let c (z : ℂ) := a z ^ 2 + b z ^ 2
  have hca : AnalyticAt ℂ c x := (ha.pow 2).add (hb.pow 2)
  have hcn : c x ≠ 0 := by
    intro he
    change a x ^ 2 + b x ^ 2 = 0 at he
    rw [← had, ← hbd, ← hfreal, ← hgreal, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_add, Complex.ofReal_eq_zero] at he
    have hfne : (deriv f x).re ≠ 0 := by
      intro hh
      exact hfd (by rw [← hfreal, hh, Complex.ofReal_zero])
    nlinarith [sq_pos_of_ne_zero hfne, sq_nonneg (deriv g x).re]
  have hPa : AnalyticAt ℂ P x := (hf.pow 2).add (hg.pow 2)
  apply (hPa.analyticOrderAt_eq_natCast (n := 2)).mpr
  refine ⟨c, hca, hcn, ?_⟩
  filter_upwards [hfa, hgb] with z hz₁ hz₂
  change f z ^ 2 + g z ^ 2 = _
  rw [hz₁, hz₂, smul_eq_mul]
  dsimp [c]
  ring
