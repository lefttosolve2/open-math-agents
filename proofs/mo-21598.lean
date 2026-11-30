import OMAStatements.S_mo_21598
import Mathlib

open OMA.S_mo_21598

namespace OMA.P21598

private lemma re_lb (p : UnitCircle) : 0 ≤ 1 + p.1.re := by
  have h := Complex.abs_re_le_norm p.1
  rw [p.2] at h
  linarith [neg_abs_le p.1.re]

private lemma circle_eq (p : UnitCircle) : p.1.re ^ 2 + p.1.im ^ 2 = 1 := by
  rw [pow_two, pow_two, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, p.2]
  norm_num

private def point (p : UnitCircle × UnitCircle) : Horn :=
  ⟨(((1 + p.1.1.re : ℝ) : ℂ) * p.2.1, p.1.1.im), by
    change (‖((1 + p.1.1.re : ℝ) : ℂ) * p.2.1‖ - 1) ^ 2 + p.1.1.im ^ 2 = 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (re_lb p.1), p.2.2,
      mul_one]
    nlinarith [circle_eq p.1]⟩

private lemma continuous_point : Continuous point := by
  refine Continuous.subtype_mk ?_ _
  change Continuous (fun p : UnitCircle × UnitCircle => (((1 + p.1.1.re : ℝ) : ℂ) * p.2.1, p.1.1.im))
  have hl : Continuous (fun p : UnitCircle × UnitCircle => p.1.1) := continuous_subtype_val.comp continuous_fst
  have hr : Continuous (fun p : UnitCircle × UnitCircle => p.2.1) := continuous_subtype_val.comp continuous_snd
  exact (Complex.continuous_ofReal.comp (continuous_const.add (Complex.continuous_re.comp hl))).mul hr
    |>.prodMk (Complex.continuous_im.comp hl)

private lemma point_eq (p q : UnitCircle × UnitCircle) : point p = point q ↔ collapse.r p q := by
  change point p = point q ↔ p.1 = q.1 ∧ (p.1.1.re = -1 ∨ p.2 = q.2)
  constructor
  · intro h
    have hr (a : UnitCircle × UnitCircle) : ‖(point a).1.1‖ = 1 + a.1.1.re := by
      change ‖((1 + a.1.1.re : ℝ) : ℂ) * a.2.1‖ = _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (re_lb a.1), a.2.2, mul_one]
    have hrad := congrArg (fun a : Horn => ‖a.1.1‖) h
    rw [hr, hr] at hrad
    have him := congrArg (fun a : Horn => a.1.2) h
    have hp : p.1 = q.1 := Subtype.ext (Complex.ext (by linarith) him)
    refine ⟨hp, ?_⟩
    by_cases hzero : p.1.1.re = -1
    · exact Or.inl hzero
    · right
      apply Subtype.ext
      have hmul := congrArg (fun a : Horn => a.1.1) h
      change ((1 + p.1.1.re : ℝ) : ℂ) * p.2.1 = ((1 + q.1.1.re : ℝ) : ℂ) * q.2.1 at hmul
      rw [← hp] at hmul
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by intro hz; apply hzero; linarith)) hmul
  · rcases p with ⟨p, u⟩
    rcases q with ⟨q, v⟩
    rintro ⟨rfl, h | rfl⟩
    · apply Subtype.ext
      change p.1.re = -1 at h
      change (((1 + p.1.re : ℝ) : ℂ) * u.1, p.1.im) =
        (((1 + p.1.re : ℝ) : ℂ) * v.1, p.1.im)
      simp [h]
    · rfl

private lemma point_surjective : Function.Surjective point := by
  rintro ⟨⟨w, z⟩, hz⟩
  let p : ℂ := ⟨‖w‖ - 1, z⟩
  have hp : ‖p‖ = 1 := by
    have hsq : ‖p‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simpa [p, pow_two] using hz
    nlinarith [norm_nonneg p]
  let q : ℂ := if hw : w = 0 then 1 else w / (‖w‖ : ℂ)
  have hq : ‖q‖ = 1 := by
    by_cases hw : w = 0
    · simp [q, hw]
    · simp [q, hw, Complex.norm_real,
        norm_ne_zero_iff.mpr hw]
  refine ⟨(⟨p, hp⟩, ⟨q, hq⟩), Subtype.ext (Prod.ext ?_ rfl)⟩
  change ((1 + (‖w‖ - 1) : ℝ) : ℂ) * q = w
  have h : 1 + (‖w‖ - 1) = ‖w‖ := by ring
  rw [h]
  by_cases hw : w = 0
  · simp [hw]
  · rw [show q = w / (‖w‖ : ℂ) by simp [q, hw]]
    field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)]

end OMA.P21598

open OMA.P21598 in
theorem OMA.solution : type_of% @OMA.S_mo_21598.main := by
  let : CompactSpace UnitCircle := by
    apply isCompact_iff_compactSpace.mp
    change IsCompact ({z : ℂ | ‖z‖ = 1} : Set ℂ)
    simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : ℂ) 1
  let : Setoid (UnitCircle × UnitCircle) := collapse
  let f : Quotient collapse → Horn := Quotient.lift point (fun p q h => (point_eq p q).mpr h)
  have hcont : Continuous f := continuous_point.quotient_lift _
  have hb : Function.Bijective f := by
    constructor
    · intro x y
      refine Quotient.inductionOn₂ x y (fun p q h => Quotient.sound ((point_eq p q).mp h))
    · intro x
      obtain ⟨p, hp⟩ := point_surjective x
      exact ⟨Quotient.mk _ p, hp⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hcont⟩
