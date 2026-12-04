import OMAStatements.S_mo_21598
namespace OMA.X_mo_21598
open OMA.S_mo_21598

theorem re_sq_add (v : UnitCircle) : v.1.re ^ 2 + v.1.im ^ 2 = 1 := by
  have h := v.2
  have : ‖v.1‖ ^ 2 = 1 := by rw [h]; norm_num
  rw [Complex.sq_norm, Complex.normSq_apply] at this
  nlinarith

theorem one_add_re_nonneg (v : UnitCircle) : 0 ≤ 1 + v.1.re := by
  have := Complex.abs_re_le_norm v.1
  rw [v.2] at this
  have := neg_abs_le v.1.re
  linarith

theorem norm_mul_circ (v u : UnitCircle) : ‖((1 + v.1.re : ℝ) : ℂ) * u.1‖ = 1 + v.1.re := by
  rw [norm_mul, u.2, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (one_add_re_nonneg v)]

def f (p : UnitCircle × UnitCircle) : Horn :=
  ⟨(((1 + p.1.1.re : ℝ) : ℂ) * p.2.1, p.1.1.im), by
    simp only
    rw [norm_mul_circ]
    have := re_sq_add p.1
    nlinarith⟩

theorem f_cont : Continuous f := by
  unfold f
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply Continuous.mul
    · exact Complex.continuous_ofReal.comp
        (continuous_const.add (Complex.continuous_re.comp
          (continuous_subtype_val.comp continuous_fst)))
    · exact continuous_subtype_val.comp continuous_snd
  · exact Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)

theorem f_iff (p q : UnitCircle × UnitCircle) : f p = f q ↔ collapse p q := by
  constructor
  · intro h
    have h1 := congrArg (fun x : Horn => x.1.1) h
    have h2 := congrArg (fun x : Horn => x.1.2) h
    simp only [f] at h1 h2
    have hn := congrArg norm h1
    rw [norm_mul_circ, norm_mul_circ] at hn
    have hre : p.1.1.re = q.1.1.re := by linarith
    have hv : p.1 = q.1 := Subtype.ext (Complex.ext hre h2)
    refine ⟨hv, ?_⟩
    by_cases hr : p.1.1.re = -1
    · exact Or.inl hr
    · right
      apply Subtype.ext
      rw [← hre] at h1
      have hne : ((1 + p.1.1.re : ℝ) : ℂ) ≠ 0 := by
        intro h0
        apply hr
        have := congrArg Complex.re h0
        simp at this
        linarith
      exact mul_left_cancel₀ hne h1
  · rintro ⟨hv, hr | hu⟩
    · apply Subtype.ext
      simp only [f, ← hv, hr]
      norm_num
    · apply Subtype.ext
      simp only [f, ← hv, hu]

theorem f_surj : Function.Surjective f := by
  rintro ⟨⟨w, z⟩, h⟩
  have hv : ‖(⟨‖w‖ - 1, z⟩ : ℂ)‖ = 1 := by
    simp only at h
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only
    rw [show (‖w‖ - 1) * (‖w‖ - 1) + z * z = 1 by nlinarith [h]]
    exact Real.sqrt_one
  by_cases hw : w = 0
  · refine ⟨(⟨⟨‖w‖ - 1, z⟩, hv⟩, ⟨1, by simp⟩), ?_⟩
    apply Subtype.ext
    simp [f, hw]
  · refine ⟨(⟨⟨‖w‖ - 1, z⟩, hv⟩, ⟨w / (‖w‖ : ℂ), by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr hw)]⟩), ?_⟩
    apply Subtype.ext
    simp only [f]
    have : ((‖w‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hw
    ext
    · simp only
      rw [show (1 + (‖w‖ - 1) : ℝ) = ‖w‖ by ring, mul_div_cancel₀ _ this]
    · rfl

instance : CompactSpace UnitCircle := by
  have : IsCompact (Metric.sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  rw [isCompact_iff_compactSpace] at this
  have e : Metric.sphere (0 : ℂ) 1 = {z : ℂ | ‖z‖ = 1} := by
    ext z; simp
  rw [e] at this
  exact this

end OMA.X_mo_21598

open OMA.X_mo_21598 in
theorem OMA.solution : type_of% @OMA.S_mo_21598.main := by
  let F : Quotient OMA.S_mo_21598.collapse → OMA.S_mo_21598.Horn :=
    Quotient.lift f (fun p q h => (f_iff p q).mpr h)
  have hF : Continuous F := f_cont.quotient_lift _
  have hbij : Function.Bijective F := by
    constructor
    · intro a b hab
      induction a using Quotient.ind
      induction b using Quotient.ind
      exact Quotient.sound ((f_iff _ _).mp hab)
    · intro y
      obtain ⟨p, hp⟩ := f_surj y
      exact ⟨Quotient.mk _ p, hp⟩
  exact ⟨(Equiv.ofBijective F hbij).toHomeomorphOfContinuousClosed hF
    (hF.isClosedMap)⟩
