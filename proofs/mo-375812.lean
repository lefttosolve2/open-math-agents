import OMAStatements.S_mo_375812
import Mathlib

namespace OMA.Aux375812

noncomputable def g (z : ℂ) : ℂ := (z.re : ℂ) + ((2 * Real.arctan z.im : ℝ) : ℂ) * Complex.I

noncomputable def f (z : ℂ) : ℂ := Complex.exp (g z)

lemma g_re (z : ℂ) : (g z).re = z.re := by
  unfold g
  rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

lemma g_im (z : ℂ) : (g z).im = 2 * Real.arctan z.im := by
  unfold g
  rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]

lemma g_im_gt (z : ℂ) : -Real.pi < (g z).im := by
  rw [g_im]
  linarith [Real.neg_pi_div_two_lt_arctan z.im]

lemma g_im_lt (z : ℂ) : (g z).im < Real.pi := by
  rw [g_im]
  linarith [Real.arctan_lt_pi_div_two z.im]

lemma cont_f : Continuous f := by
  unfold f g
  fun_prop

lemma inj_f : Function.Injective f := by
  intro z w h
  have h1 : g z = g w :=
    Complex.exp_inj_of_neg_pi_lt_of_le_pi (g_im_gt z) (g_im_lt z).le (g_im_gt w) (g_im_lt w).le h
  have hre : z.re = w.re := by
    have h2 := congrArg Complex.re h1
    rwa [g_re, g_re] at h2
  have him : z.im = w.im := by
    have h2 := congrArg Complex.im h1
    rw [g_im, g_im] at h2
    exact Real.arctan_injective (by linarith)
  exact Complex.ext hre him

lemma range_f : Set.range f = Complex.slitPlane := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨?_, Complex.exp_ne_zero _⟩
    have h1 : (Complex.log (f z)).im = (g z).im := by
      unfold f
      rw [Complex.log_exp (g_im_gt z) (g_im_lt z).le]
    rw [Complex.log_im] at h1
    rw [h1]
    exact (g_im_lt z).ne
  · intro hw
    rw [Complex.mem_slitPlane_iff_arg] at hw
    obtain ⟨harg, hw0⟩ := hw
    have h1 : -Real.pi < w.arg := Complex.neg_pi_lt_arg w
    have h2 : w.arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi w) harg
    refine ⟨⟨Real.log ‖w‖, Real.tan (w.arg / 2)⟩, ?_⟩
    have h3 : g ⟨Real.log ‖w‖, Real.tan (w.arg / 2)⟩ = Complex.log w := by
      apply Complex.ext
      · rw [g_re, Complex.log_re]
      · rw [g_im, Complex.log_im]
        show 2 * Real.arctan (Real.tan (w.arg / 2)) = w.arg
        rw [Real.arctan_tan (by linarith) (by linarith)]
        ring
    show Complex.exp (g ⟨Real.log ‖w‖, Real.tan (w.arg / 2)⟩) = w
    rw [h3, Complex.exp_log hw0]

lemma dense_slit : Dense Complex.slitPlane := by
  intro z
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hz : z.im = 0
  · refine ⟨z + ((ε / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · rw [Complex.mem_slitPlane_iff]
      right
      have h1 : (z + ((ε / 2 : ℝ) : ℂ) * Complex.I).im = ε / 2 := by simp [hz]
      rw [h1]
      positivity
    · have h1 : dist z (z + ((ε / 2 : ℝ) : ℂ) * Complex.I) = ε / 2 := by
        rw [dist_eq_norm]
        have h2 : z - (z + ((ε / 2 : ℝ) : ℂ) * Complex.I) =
            -(((ε / 2 : ℝ) : ℂ) * Complex.I) := by ring
        rw [h2, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      rw [h1]
      linarith
  · exact ⟨z, Complex.mem_slitPlane_iff.mpr (Or.inr hz), by rw [dist_self]; exact hε⟩

end OMA.Aux375812

theorem OMA.solution : type_of% @OMA.S_mo_375812.main := by
  refine ⟨OMA.Aux375812.f, OMA.Aux375812.cont_f, OMA.Aux375812.inj_f, ?_,
    OMA.Aux375812.range_f, ?_⟩
  · show Dense (Set.range OMA.Aux375812.f)
    rw [OMA.Aux375812.range_f]
    exact OMA.Aux375812.dense_slit
  · intro hproper
    have hcl : IsClosed (Set.range OMA.Aux375812.f) := hproper.isClosedMap.isClosed_range
    rw [OMA.Aux375812.range_f] at hcl
    have h1 : Complex.slitPlane = Set.univ := by
      rw [← hcl.closure_eq]
      exact OMA.Aux375812.dense_slit.closure_eq
    have h0 : (0 : ℂ) ∈ Complex.slitPlane := by
      rw [h1]
      trivial
    exact Complex.zero_notMem_slitPlane h0
