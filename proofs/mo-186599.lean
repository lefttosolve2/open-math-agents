import OMAStatements.S_mo_186599
import Mathlib
open Filter Topology OMA.S_mo_186599
noncomputable def lineC : ℂ →L[ℂ] V := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ
noncomputable def evC : V →L[ℂ] ℂ := ContinuousLinearMap.proj 0
 theorem OMA.solution : type_of% @OMA.S_mo_186599.main := by
  rintro ⟨g,hg,he⟩
  let k : ℂ → ℂ := fun z => g (lineC z) 0
  have hk : DifferentiableAt ℂ k 0 := by
    apply evC.differentiableAt.comp
    · exact hg.comp 0 lineC.differentiableAt
  have H : ∀ᶠ z : ℂ in 𝓝 0,
      cover (g (lineC z)) = flip (cover (bar (lineC z))) := by
    exact (show Tendsto lineC (𝓝 0) (𝓝 0) by
      simpa only [map_zero] using (lineC.continuous.continuousAt (x := 0)).tendsto).eventually he
  have hr : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), (k z).re = -z.re := by
    filter_upwards [H] with z hz
    have q := congrArg (fun x : Cot => x.2 0) hz
    simpa [k, cover, OMA.S_mo_186599.flip, bar, lineC] using q
  have ha : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ),
      (↑((k z).im - (k z).re) : AddCircle (2 * Real.pi)) =
        ↑(-z.im-z.re) := by
    filter_upwards [H] with z hz
    have q := congrArg (fun x : Cot => x.1 0) hz
    simpa [k, cover, OMA.S_mo_186599.flip, bar, lineC] using q
  let a : ℂ → ℝ := fun z => (k z).im - (k z).re - (-z.im-z.re)
  have hac : ContinuousAt a 0 := by
    have h := hk.continuousAt
    change ContinuousAt (fun z => (k z).im - (k z).re - (-z.im-z.re)) 0
    fun_prop
  have hd : ∀ᶠ z in 𝓝 (0 : ℂ), a z ∈ AddSubgroup.zmultiples (2 * Real.pi) := by
    filter_upwards [ha] with z hz
    exact QuotientAddGroup.eq_iff_sub_mem.mp hz
  have hc : ∀ᶠ z in 𝓝 (0 : ℂ), a z = a 0 := by
    have hn := (Metric.tendsto_nhds.mp hac (Real.pi) (by positivity))
    filter_upwards [hd, hn] with z hz hnear
    have hz0 : a z - a 0 ∈ AddSubgroup.zmultiples (2 * Real.pi) := by
      exact (AddSubgroup.zmultiples (2 * Real.pi)).sub_mem hz hd.self_of_nhds
    rw [Real.dist_eq] at hnear
    obtain ⟨n, hn'⟩ := AddSubgroup.mem_zmultiples_iff.mp hz0
    rw [← hn', zsmul_eq_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hnear
    have hn0 : n = 0 := by
      have : |(n : ℝ)| < 1 := by nlinarith [Real.pi_pos]
      rw [abs_lt] at this
      have h₁ : (-1 : ℤ) < n := by exact_mod_cast this.1
      have h₂ : n < (1 : ℤ) := by exact_mod_cast this.2
      omega
    subst n
    simp at hn'
    linarith
  let D := deriv k 0
  have axis (u : ℂ) : HasDerivAt (fun t : ℝ => k ((t:ℂ)*u)) (D*u) 0 := by
    apply HasDerivAt.comp_ofReal (e := fun z : ℂ => k (z*u))
    rw [Complex.ofReal_zero] 
    simpa [Function.comp_def, D] using (show HasDerivAt k (deriv k 0) ((0:ℂ)*u) by simpa using hk.hasDerivAt).comp 0 ((hasDerivAt_id (0:ℂ)).mul_const u)
  have along (u : ℂ) : Tendsto (fun t : ℝ => (t:ℂ)*u) (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.mul continuous_const).continuousAt (x := (0:ℝ)) |>.tendsto (f := fun t : ℝ => (t:ℂ)*u)
  have eqn (u : ℂ) : ∀ᶠ t : ℝ in 𝓝 0, k ((t:ℂ)*u) = k 0 + (t:ℂ)* ⟨-u.re, -u.im-2*u.re⟩ := by
    have h0 := hr.self_of_nhds
    simp at h0
    filter_upwards [(along u).eventually hr,(along u).eventually hc] with t h1 h2
    dsimp [a] at h2
    simp [Complex.mul_re, Complex.mul_im] at h1 h2
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> linarith
  have val (u : ℂ) : D*u = ⟨-u.re,-u.im-2*u.re⟩ := by
    let b : ℂ := ⟨-u.re,-u.im-2*u.re⟩
    have hd' : HasDerivAt (fun t : ℝ => k 0 + (t:ℂ)*b) b 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).ofReal_comp.mul_const b).const_add (k 0))
    exact (axis u).unique (hd'.congr_of_eventuallyEq (eqn u))
  have h1 := congrArg Complex.im (val 1)
  have hI := congrArg Complex.re (val Complex.I)
  simp [Complex.mul_re] at h1 hI
  linarith
