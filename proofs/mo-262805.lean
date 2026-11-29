import OMAStatements.S_mo_262805
import Mathlib

open OMA.S_mo_262805
open scoped LaurentPolynomial

private noncomputable def radialEq (c r : ℝ) : ℝ :=
  r ^ 2 - 1 + (8 * c ^ 3 - 4 * c) * r ^ 5 / 10000 - 4 * c * r ^ 3 / 10000

private theorem factorBound {c : ℝ} (hc : |c| ≤ 1) : |8 * c ^ 3 - 4 * c| ≤ 12 := by
  have hc' : |c| ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg c) hc 3
  calc
    |8 * c ^ 3 - 4 * c| ≤ |8 * c ^ 3| + |4 * c| := abs_sub _ _
    _ = 8 * |c| ^ 3 + 4 * |c| := by simp [abs_mul, abs_pow]
    _ ≤ 12 := by linarith

private theorem smallPerturbation {c r : ℝ} (hc : |c| ≤ 1) (hr : |r| ≤ 2) :
    |(8 * c ^ 3 - 4 * c) * r ^ 5 / 10000 - 4 * c * r ^ 3 / 10000| ≤ 1 / 20 := by
  calc
    _ ≤ |(8 * c ^ 3 - 4 * c) * r ^ 5 / 10000| + |4 * c * r ^ 3 / 10000| := abs_sub _ _
    _ = (|8 * c ^ 3 - 4 * c| * |r| ^ 5 + 4 * |c| * |r| ^ 3) / 10000 := by
      norm_num [abs_div, abs_mul, abs_pow]
      ring
    _ ≤ (12 * (2 : ℝ) ^ 5 + 4 * 1 * (2 : ℝ) ^ 3) / 10000 := by
      gcongr; exact factorBound hc
    _ ≤ _ := by norm_num

private theorem radialIncreasing {c : ℝ} (hc : |c| ≤ 1) :
    StrictMonoOn (radialEq c) (Set.Icc (1 / 2) (3 / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold radialEq; fun_prop)
  intro r hr
  rw [interior_Icc] at hr
  have hr2 : |r| ≤ 2 := by rw [abs_of_pos (by linarith [hr.1])]; linarith [hr.2]
  have hderiv : HasDerivAt (radialEq c)
      (2 * r + (8 * c ^ 3 - 4 * c) * (5 * r ^ 4) / 10000 - 4 * c * (3 * r ^ 2) / 10000) r := by
    unfold radialEq
    convert (((((hasDerivAt_id r).pow 2).sub_const 1).add
      ((((hasDerivAt_id r).pow 5).const_mul (8 * c ^ 3 - 4 * c)).div_const 10000)).sub
      ((((hasDerivAt_id r).pow 3).const_mul (4 * c)).div_const 10000)) using 1 <;> first | rfl | (simp only [id_eq]; ring)
  rw [hderiv.deriv]
  have hbound :
      |(8 * c ^ 3 - 4 * c) * (5 * r ^ 4) / 10000 - 4 * c * (3 * r ^ 2) / 10000| ≤ 1 / 5 := by
    calc
      _ ≤ |(8 * c ^ 3 - 4 * c) * (5 * r ^ 4) / 10000| + |4 * c * (3 * r ^ 2) / 10000| := abs_sub _ _
      _ = (|8 * c ^ 3 - 4 * c| * (5 * |r| ^ 4) + 4 * |c| * (3 * |r| ^ 2)) / 10000 := by
        norm_num [abs_div, abs_mul, abs_pow]
        ring
      _ ≤ (12 * (5 * (2 : ℝ) ^ 4) + 4 * 1 * (3 * (2 : ℝ) ^ 2)) / 10000 := by
        gcongr; exact factorBound hc
      _ ≤ _ := by norm_num
  have hlo := (abs_le.mp hbound).1
  linarith [hr.1]

private abbrev Cosines := Set.Icc (-1 : ℝ) 1
private abbrev Radii := Set.Icc (1 / 2 : ℝ) (3 / 2)
private def RootPairs : Set (Cosines × Radii) := {p | radialEq p.1 p.2 = 0}

private theorem rootUnique (c : Cosines) :
    ∃! r : Radii, radialEq c r = 0 := by
  have hc := abs_le.mpr c.property
  have h₀ := smallPerturbation (r := (1 / 2 : ℝ)) hc (by norm_num)
  have h₁ := smallPerturbation (r := (3 / 2 : ℝ)) hc (by norm_num)
  have ha : radialEq c (1 / 2) ≤ 0 := by
    unfold radialEq
    norm_num at h₀ ⊢
    linarith [(abs_le.mp h₀).2]
  have hb : 0 ≤ radialEq c (3 / 2) := by
    unfold radialEq
    norm_num at h₁ ⊢
    linarith [(abs_le.mp h₁).1]
  have hcont : Continuous (radialEq c) := by unfold radialEq; fun_prop
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)
    hcont.continuousOn (show (0 : ℝ) ∈ _ from ⟨ha, hb⟩)
  refine ⟨⟨r, hr⟩, he, ?_⟩
  intro s hs
  apply Subtype.ext
  exact (radialIncreasing hc).injOn s.property hr (hs.trans he.symm)

private noncomputable def rootEquiv : RootPairs ≃ Cosines :=
  Equiv.ofBijective (fun p => p.val.1) (by
    constructor
    · intro a b h
      change a.val.1 = b.val.1 at h
      apply Subtype.ext
      apply Prod.ext h
      obtain ⟨r, _, hu⟩ := rootUnique a.val.1
      have ha : radialEq a.val.1 a.val.2 = 0 := a.property
      have hb : radialEq a.val.1 b.val.2 = 0 := by
        rw [h]
        exact b.property
      exact (hu _ ha).trans (hu _ hb).symm
    · intro c
      obtain ⟨r, hr, _⟩ := rootUnique c
      exact ⟨⟨(c, r), hr⟩, rfl⟩)

private noncomputable def rootHomeo : RootPairs ≃ₜ Cosines := by
  have hclosed : IsClosed RootPairs := by
    apply isClosed_eq _ continuous_const
    unfold radialEq
    fun_prop
  letI : CompactSpace RootPairs := isCompact_iff_compactSpace.mp hclosed.isCompact
  exact Continuous.homeoOfEquivCompactToT2 (f := rootEquiv)
    (continuous_fst.comp continuous_subtype_val)

private noncomputable def radius (c : Cosines) : ℝ := (rootHomeo.symm c).val.2

private theorem radius_continuous : Continuous radius :=
  continuous_subtype_val.comp (continuous_snd.comp
    (continuous_subtype_val.comp rootHomeo.symm.continuous))

private theorem radius_ok (c : Cosines) : radius c ∈ Radii ∧ radialEq c (radius c) = 0 := by
  have h := (rootHomeo.symm c).property
  have hc : (rootHomeo.symm c).val.1 = c := by
    change rootHomeo (rootHomeo.symm c) = c
    exact rootHomeo.apply_symm_apply c
  exact ⟨(rootHomeo.symm c).val.2.property, by
    change radialEq (↑(rootHomeo.symm c).val.1) (radius c) = 0 at h
    simpa only [hc] using h⟩

private noncomputable def cosineOf (w : Circle) : Cosines :=
  ⟨(w : ℂ).re, abs_le.mp (Complex.abs_re_le_norm _ |>.trans (by simp [Circle.norm_coe]))⟩

private noncomputable def oval (w : Circle) : ℂ := (radius (cosineOf w) : ℂ) * w

private theorem oval_continuous : Continuous oval := by
  have hc : Continuous cosineOf :=
    (Complex.continuous_re.comp continuous_subtype_val).subtype_mk _
  exact (Complex.continuous_ofReal.comp (radius_continuous.comp hc)).mul continuous_subtype_val

private theorem radius_pos (c : Cosines) : 0 < radius c :=
  lt_of_lt_of_le (by norm_num) (radius_ok c).1.1

private theorem oval_norm (w : Circle) : ‖oval w‖ = radius (cosineOf w) := by
  simp [oval, Circle.norm_coe, Complex.norm_real, abs_of_pos (radius_pos _)]

private theorem oval_injective : Function.Injective oval := by
  intro w v h
  have hr : radius (cosineOf w) = radius (cosineOf v) := by
    simpa only [oval_norm] using congrArg norm h
  apply Circle.coe_injective
  unfold oval at h
  rw [hr] at h
  exact mul_left_cancel₀ (by exact_mod_cast (radius_pos (cosineOf v)).ne') h

private noncomputable def baseLaw : ℝ[T;T⁻¹] :=
  LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) +
    LaurentPolynomial.C (1 / 10000) * (LaurentPolynomial.T 4 - 2 * LaurentPolynomial.T 2)

private theorem evaluate_base {z : ℂ} (hz : z ≠ 0) :
    evaluate baseLaw z = z + z⁻¹ + (1 / 10000 : ℂ) * (z ^ 4 - 2 * z ^ 2) := by
  simp [evaluate, hz, baseLaw, map_ofNat]

private theorem evaluate_square {z : ℂ} (hz : z ≠ 0) :
    evaluate (baseLaw ^ 2) z = evaluate baseLaw z ^ 2 := by simp [evaluate, hz]

private theorem baseReal (w : Circle) : (evaluate baseLaw (oval w)).im = 0 := by
  let r := radius (cosineOf w)
  let z : ℂ := w
  have hr : 0 < r := radius_pos _
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hz0 : z ≠ 0 := Circle.coe_ne_zero w
  have hzsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Circle.normSq_coe w
    simpa [z, Complex.normSq_apply, sq] using h
  have hinv : z⁻¹.im = -z.im := by rw [Complex.inv_im, show Complex.normSq z = 1 from Circle.normSq_coe w, div_one]
  have hrad : radialEq z.re r = 0 := (radius_ok (cosineOf w)).2
  have hmain : r * (evaluate baseLaw (oval w)).im = z.im * radialEq z.re r := by
    change r * (evaluate baseLaw ((r : ℂ) * z)).im = _
    rw [evaluate_base (mul_ne_zero hr0 hz0), mul_inv_rev, mul_comm z⁻¹, ← Complex.ofReal_inv]
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.div_im, Complex.div_re, Complex.normSq_ofNat]
    rw [hinv]
    unfold radialEq
    simp only [pow_succ, pow_zero, one_mul, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero]
    norm_num
    field_simp [hr.ne']
    linear_combination (-4 : ℝ) * r ^ 5 * z.re * z.im * hzsq
  rw [hrad, mul_zero] at hmain
  exact (mul_eq_zero.mp hmain).resolve_left hr.ne'

private theorem oval_ne_zero (w : Circle) : oval w ≠ 0 := by
  intro hw
  have he := oval_norm w
  rw [hw, norm_zero] at he
  exact (radius_pos _).ne' he.symm

private theorem circleCos (t : ℝ) : ((Circle.exp t : Circle) : ℂ).re = Real.cos t := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

private theorem radiusOne (c : Cosines) : radius c = 1 ↔ (c.val = -1 ∨ c.val = 0 ∨ c.val = 1) := by
  have hex : radialEq c 1 = (8 / 10000 : ℝ) * c.val * (c.val - 1) * (c.val + 1) := by
    unfold radialEq
    ring
  have hroot : radialEq c 1 = 0 ↔ (c.val = -1 ∨ c.val = 0 ∨ c.val = 1) := by
    rw [hex]
    simp only [mul_eq_zero, show (8 / 10000 : ℝ) ≠ 0 by norm_num, false_or,
      sub_eq_zero, add_eq_zero_iff_eq_neg]
    tauto
  rw [← hroot]
  constructor
  · intro h
    simpa [h] using (radius_ok c).2
  · intro h
    exact (radialIncreasing (abs_le.mpr c.property)).injOn (radius_ok c).1
      (by norm_num [Radii]) ((radius_ok c).2.trans h.symm)

private theorem mem_arc_of (t : ℝ) (ht : t ∈ Set.Icc 0 Real.pi)
    (hcos : Real.cos t = -1 ∨ Real.cos t = 0 ∨ Real.cos t = 1) :
    t ∈ intersectionAngles oval 1 := by
  have hr : radius (cosineOf (Circle.exp t)) = 1 := by
    apply (radiusOne _).2
    simpa only [cosineOf, circleCos] using hcos
  exact ⟨ht, ⟨Circle.exp t, by simp only [oval, hr]⟩⟩

private theorem finite_arc : (intersectionAngles oval 1).Finite := by
  have hs : (Real.cos '' intersectionAngles oval 1) ⊆ ({-1, 0, 1} : Set ℝ) := by
    rintro _ ⟨t, ⟨ht, w, hw⟩, rfl⟩
    have hr : radius (cosineOf w) = 1 := by
      rw [← oval_norm, hw]
      simp
    have he : (w : ℂ) = (Circle.exp t : ℂ) := by simpa [oval, hr] using hw
    have hval := (radiusOne _).mp hr
    change (w : ℂ).re = -1 ∨ (w : ℂ).re = 0 ∨ (w : ℂ).re = 1 at hval
    rw [he, circleCos] at hval
    simpa using hval
  exact ((Set.Finite.subset (by simp) hs).of_finite_image
    (Real.strictAntiOn_cos.injOn.mono (fun _ ht => ht.1)))

private theorem below_one : ∃ w, ‖oval w‖ < 1 := by
  let w := Circle.exp (Real.pi - Real.pi / 3)
  refine ⟨w, ?_⟩
  rw [oval_norm]
  let c := cosineOf w
  have hc : c.val = -(1 / 2 : ℝ) := by
    change ((w : ℂ)).re = _
    rw [circleCos, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hp : 0 < radialEq c 1 := by
    unfold radialEq
    rw [hc]
    norm_num
  by_contra! ht
  have hh := (radialIncreasing (abs_le.mpr c.property)).monotoneOn
    (show (1 : ℝ) ∈ Radii by norm_num [Radii]) (radius_ok c).1 ht
  rw [(radius_ok c).2] at hh
  exact (not_le_of_gt hp) hh

private theorem above_one : ∃ w, 1 < ‖oval w‖ := by
  let w := Circle.exp (Real.pi / 3)
  refine ⟨w, ?_⟩
  rw [oval_norm]
  let c := cosineOf w
  have hc : c.val = (1 / 2 : ℝ) := by
    change ((w : ℂ)).re = _
    rw [circleCos, Real.cos_pi_div_three]
  have hp : radialEq c 1 < 0 := by
    unfold radialEq
    rw [hc]
    norm_num
  by_contra! ht
  have hh := (radialIncreasing (abs_le.mpr c.property)).monotoneOn
    (radius_ok c).1 (show (1 : ℝ) ∈ Radii by norm_num [Radii]) ht
  rw [(radius_ok c).2] at hh
  exact (not_le_of_gt hp) hh

private theorem value_left :
    (evaluate (baseLaw ^ 2) ((1 : ℂ) * (Circle.exp 0 : ℂ))).re =
      (2 - 1 / 10000 : ℝ) ^ 2 := by
  simp only [one_mul, Circle.exp_zero, Circle.coe_one]
  rw [evaluate_square one_ne_zero, evaluate_base one_ne_zero]
  norm_num [pow_two, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.normSq_ofNat]

private theorem value_middle :
    (evaluate (baseLaw ^ 2) ((1 : ℂ) * (Circle.exp (Real.pi / 2) : ℂ))).re =
      (3 / 10000 : ℝ) ^ 2 := by
  have hc : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  simp only [one_mul, hc]
  rw [evaluate_square Complex.I_ne_zero, evaluate_base Complex.I_ne_zero, Complex.inv_I,
    show Complex.I ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq]; norm_num,
    Complex.I_sq]
  norm_num [pow_two, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.normSq_ofNat]

private theorem value_right :
    (evaluate (baseLaw ^ 2) ((1 : ℂ) * (Circle.exp Real.pi : ℂ))).re =
      (-2 - 1 / 10000 : ℝ) ^ 2 := by
  simp only [one_mul, Circle.coe_exp, Complex.exp_pi_mul_I]
  have hne : (-1 : ℂ) ≠ 0 := by norm_num
  rw [evaluate_square hne, evaluate_base hne]
  norm_num [pow_two, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.normSq_ofNat]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262805.main) := by
  intro h
  have hreal (w : Circle) : oval w ≠ 0 ∧ (evaluate (baseLaw ^ 2) (oval w)).im = 0 := by
    refine ⟨oval_ne_zero w, ?_⟩
    rw [evaluate_square (oval_ne_zero w), pow_two, Complex.mul_im, baseReal w]
    ring
  have hm0 : 0 ∈ intersectionAngles oval 1 :=
    mem_arc_of 0 ⟨le_rfl, Real.pi_pos.le⟩ (by simp)
  have hm1 : Real.pi / 2 ∈ intersectionAngles oval 1 :=
    mem_arc_of _ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by simp)
  have hm2 : Real.pi ∈ intersectionAngles oval 1 :=
    mem_arc_of _ ⟨Real.pi_pos.le, le_rfl⟩ (by simp)
  rcases h (baseLaw ^ 2) oval 1 oval_continuous oval_injective hreal zero_lt_one
    below_one above_one hm0 hm2 finite_arc with mono | anti
  · have hc := mono hm0 hm1 (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2)
    change (evaluate (baseLaw ^ 2) ((1 : ℂ) * (Circle.exp 0 : ℂ))).re <
      (evaluate (baseLaw ^ 2) ((1 : ℂ) * (Circle.exp (Real.pi / 2) : ℂ))).re at hc
    rw [value_left, value_middle] at hc
    norm_num at hc
  · have hc := anti hm1 hm2 (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi)
    change (evaluate (baseLaw ^ 2) ((1 : ℂ) * (Circle.exp Real.pi : ℂ))).re <
      (evaluate (baseLaw ^ 2) ((1 : ℂ) * (Circle.exp (Real.pi / 2) : ℂ))).re at hc
    rw [value_right, value_middle] at hc
    norm_num at hc
