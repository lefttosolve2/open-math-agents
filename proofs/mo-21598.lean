import OMAStatements.S_mo_21598
import Mathlib

theorem OMA.m21598_sq (w : ℂ) (hw : ‖w‖ = 1) : w.re ^ 2 + w.im ^ 2 = 1 := by
  have h := Complex.sq_norm w
  rw [hw, Complex.normSq_apply] at h
  nlinarith [h]

theorem OMA.m21598_re (w : ℂ) (hw : ‖w‖ = 1) : -1 ≤ w.re := by
  have := OMA.m21598_sq w hw
  nlinarith [sq_nonneg w.im, sq_nonneg (w.re + 1)]

theorem OMA.m21598_mem (p : OMA.S_mo_21598.UnitCircle × OMA.S_mo_21598.UnitCircle) :
    (‖(((1 + p.1.1.re : ℝ) : ℂ) * p.2.1)‖ - 1) ^ 2 + p.1.1.im ^ 2 = 1 := by
  obtain ⟨⟨w, hw⟩, ⟨z, hz⟩⟩ := p
  simp only
  have hre := OMA.m21598_re w hw
  rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have := OMA.m21598_sq w hw
  nlinarith [this]

noncomputable def OMA.m21598_map (p : OMA.S_mo_21598.UnitCircle × OMA.S_mo_21598.UnitCircle) :
    OMA.S_mo_21598.Horn :=
  ⟨(((1 + p.1.1.re : ℝ) : ℂ) * p.2.1, p.1.1.im), OMA.m21598_mem p⟩

theorem OMA.m21598_cont : Continuous OMA.m21598_map := by
  unfold OMA.m21598_map
  apply Continuous.subtype_mk
  fun_prop

theorem OMA.m21598_resp (a b : OMA.S_mo_21598.UnitCircle × OMA.S_mo_21598.UnitCircle)
    (hab : OMA.S_mo_21598.collapse.r a b) : OMA.m21598_map a = OMA.m21598_map b := by
  obtain ⟨h1, h2⟩ := hab
  obtain ⟨⟨w, hw⟩, ⟨z, hz⟩⟩ := a
  obtain ⟨⟨w', hw'⟩, ⟨z', hz'⟩⟩ := b
  simp only [Subtype.mk.injEq] at h1
  subst h1
  rcases h2 with h2 | h2
  · apply Subtype.ext
    simp only [OMA.m21598_map] at h2 ⊢
    rw [h2]
    simp
  · simp only [Subtype.mk.injEq] at h2
    subst h2
    rfl

theorem OMA.m21598_inj (p q : OMA.S_mo_21598.UnitCircle × OMA.S_mo_21598.UnitCircle)
    (h : OMA.m21598_map p = OMA.m21598_map q) : OMA.S_mo_21598.collapse.r p q := by
  obtain ⟨⟨w, hw⟩, ⟨z, hz⟩⟩ := p
  obtain ⟨⟨w', hw'⟩, ⟨z', hz'⟩⟩ := q
  have h' := congrArg Subtype.val h
  simp only [OMA.m21598_map, Prod.mk.injEq] at h'
  obtain ⟨h1, h2⟩ := h'
  have hr := OMA.m21598_re w hw
  have hr' := OMA.m21598_re w' hw'
  have hn := congrArg norm h1
  rw [norm_mul, norm_mul, hz, hz', mul_one, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)] at hn
  have hre : w.re = w'.re := by linarith
  have hww : w = w' := Complex.ext hre h2
  subst hww
  refine ⟨rfl, ?_⟩
  by_cases hc : w.re = -1
  · left; exact hc
  · right
    have hne : ((1 + w.re : ℝ) : ℂ) ≠ 0 := by
      have : (1 + w.re) ≠ 0 := by intro h0; apply hc; linarith
      exact_mod_cast this
    exact Subtype.ext (mul_left_cancel₀ hne h1)

theorem OMA.m21598_surj : Function.Surjective OMA.m21598_map := by
  rintro ⟨⟨y, h⟩, hy⟩
  have hw2 : ‖((‖y‖ - 1 : ℝ) : ℂ) + (h : ℂ) * Complex.I‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]; linarith [hy]
  have hw : ‖((‖y‖ - 1 : ℝ) : ℂ) + (h : ℂ) * Complex.I‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp hw2
  have hre : (((‖y‖ - 1 : ℝ) : ℂ) + (h : ℂ) * Complex.I).re = ‖y‖ - 1 := by simp
  have him : (((‖y‖ - 1 : ℝ) : ℂ) + (h : ℂ) * Complex.I).im = h := by simp
  by_cases hy0 : y = 0
  · subst hy0
    refine ⟨(⟨_, hw⟩, ⟨1, by simp⟩), ?_⟩
    apply Subtype.ext
    simp only [OMA.m21598_map]
    rw [hre, him]
    simp
  · have hs : ((‖y‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hy0
    have hz : ‖y / ((‖y‖ : ℝ) : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr hy0)
    refine ⟨(⟨_, hw⟩, ⟨_, hz⟩), ?_⟩
    apply Subtype.ext
    simp only [OMA.m21598_map]
    rw [hre, him, show (1 + (‖y‖ - 1)) = ‖y‖ by ring]
    congr 1
    field_simp

theorem OMA.solution : type_of% @OMA.S_mo_21598.main := by
  have hc : IsCompact {z : ℂ | ‖z‖ = 1} := by
    simpa [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : ℂ) 1
  haveI : CompactSpace OMA.S_mo_21598.UnitCircle := isCompact_iff_compactSpace.mp hc
  let F : Quotient OMA.S_mo_21598.collapse → OMA.S_mo_21598.Horn :=
    Quotient.lift OMA.m21598_map OMA.m21598_resp
  have hF : Continuous F := OMA.m21598_cont.quotient_lift _
  have hinj : Function.Injective F := by
    intro x y
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    intro hxy
    exact Quotient.sound (OMA.m21598_inj _ _ hxy)
  have hsurj : Function.Surjective F := by
    intro y
    obtain ⟨p, hp⟩ := OMA.m21598_surj y
    exact ⟨Quotient.mk _ p, hp⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩) hF⟩
