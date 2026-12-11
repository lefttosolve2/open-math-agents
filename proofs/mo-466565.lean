import OMAStatements.S_mo_466565

namespace OMA.S_mo_466565

open MeasureTheory
open scoped ENNReal NNReal

private theorem mean_dirac (r : ℝ) : mean (dirac r) = r := by
  exact integral_dirac (fun t : ℝ => t) r

private theorem mean_sum (x y : Law) : mean (sum x y) = mean x + mean y :=
  laws.grade_add x y

private theorem law_ext {x y : Law} (h : x.μ = y.μ) : x = y := by
  cases x
  cases y
  cases h
  rfl

private theorem hom_ext {A B : OverReal} {f g : Hom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  have hfun : f.toFun = g.toFun := funext h
  cases f
  cases g
  cases hfun
  rfl

private theorem dirac_sum (r s : ℝ) : sum (dirac r) (dirac s) = dirac (r + s) := by
  apply law_ext
  exact Measure.dirac_conv_dirac r s

private theorem sum_assoc (x y z : Law) : sum (sum x y) z = sum x (sum y z) := by
  apply law_ext
  exact Measure.conv_assoc x.μ y.μ z.μ

private theorem sum_zero (x : Law) : sum x (dirac 0) = x := by
  apply law_ext
  exact Measure.conv_dirac_zero x.μ

private theorem zero_sum (x : Law) : sum (dirac 0) x = x := by
  apply law_ext
  exact Measure.dirac_zero_conv x.μ

private theorem dilate_dirac (r s : ℝ) : dilate r (dirac s) = dirac (r * s) := by
  apply law_ext
  exact Measure.map_dirac' (by fun_prop) s

private theorem one_dilate (x : Law) : dilate 1 x = x := by
  apply law_ext
  change x.μ.map (fun t : ℝ => 1 * t) = x.μ
  simp

private theorem zero_dilate (x : Law) : dilate 0 x = dirac 0 := by
  apply law_ext
  change x.μ.map (fun t : ℝ => 0 * t) = Measure.dirac 0
  simp [Measure.map_const]

private noncomputable def diracHom : Hom unit laws where
  toFun := dirac
  map_grade := mean_dirac
  map_add r s := (dirac_sum r s).symm
  map_scale r s := (dilate_dirac r s).symm

private theorem product_property (A B : OverReal) : IsProduct A B := by
  intro C f g
  refine ⟨pair f g, ⟨rfl, rfl⟩, ?_⟩
  intro h hh
  apply hom_ext
  intro x
  apply Subtype.ext
  exact Prod.ext (congrArg (fun k : Hom C A => k.toFun x) hh.1)
    (congrArg (fun k : Hom C B => k.toFun x) hh.2)

private theorem pure_natural (A B C D : OverReal) (f : Hom A C) (g : Hom B D)
    (x : A.carrier) (y : B.carrier) :
    (tensorMap f g).toFun (purePair A B x y) = purePair C D (f.toFun x) (g.toFun y) := by
  apply Subtype.ext
  change (f.toFun (A.scale (B.grade y) x), g.toFun (B.scale (A.grade x) y)) =
    (C.scale (D.grade (g.toFun y)) (f.toFun x), D.scale (C.grade (f.toFun x)) (g.toFun y))
  rw [f.map_scale, g.map_scale, f.map_grade, g.map_grade]

private theorem center_unique (x : Law) :
    ∃! p : Law × ℝ, mean p.1 = 0 ∧ x = sum p.1 (dirac p.2) := by
  let z := sum x (dirac (-mean x))
  have reconstruct (y : Law) (r : ℝ) : sum (sum y (dirac r)) (dirac (-r)) = y := by
    rw [sum_assoc, dirac_sum, add_neg_cancel, sum_zero]
  refine ⟨(z, mean x), ⟨by simp [z, mean_sum, mean_dirac], ?_⟩, ?_⟩
  · change x = sum (sum x (dirac (-mean x))) (dirac (mean x))
    simpa using (reconstruct x (-mean x)).symm
  · rintro ⟨y, r⟩ ⟨hy, he⟩
    change x = sum y (dirac r) at he
    have hr : mean x = r := by rw [he, mean_sum, mean_dirac, hy, zero_add]
    apply Prod.ext
    · change y = z
      unfold z
      rw [hr, he, reconstruct]
    · exact hr.symm

private theorem primitive (x : Law) (hx : mean x = 0) :
    (diagonal laws).toFun x =
      (tensor laws laws).add (purePair laws laws (dirac 1) x)
        (purePair laws laws x (dirac 1)) := by
  apply Subtype.ext
  change (x, x) =
    (sum (dilate (mean x) (dirac 1)) (dilate (mean (dirac 1)) x),
      sum (dilate (mean (dirac 1)) x) (dilate (mean x) (dirac 1)))
  rw [hx, mean_dirac, zero_dilate, one_dilate, zero_sum, sum_zero]

private theorem group_like :
    (diagonal laws).toFun (dirac 1) = purePair laws laws (dirac 1) (dirac 1) := by
  apply Subtype.ext
  change (dirac 1, dirac 1) =
    (dilate (mean (dirac 1)) (dirac 1), dilate (mean (dirac 1)) (dirac 1))
  rw [mean_dirac, one_dilate]

private noncomputable def half : ℝ≥0∞ := ((1 / 2 : ℝ≥0) : ℝ≥0∞)

private noncomputable def coin : Law where
  μ := half • (Measure.dirac 0 + Measure.dirac 1)
  probability := ⟨by
    simp only [Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
    have h : (1 / 2 : ℝ≥0) * (1 + 1) = 1 := by
      apply NNReal.coe_injective
      push_cast
      norm_num
    unfold half
    exact_mod_cast h⟩
  integrable := by
    apply Integrable.smul_measure _ (by simp [half])
    exact (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))

private theorem coin_obstruction : dilate 2 coin ≠ sum coin coin := by
  intro h
  have hmass := congrArg (fun x : Law => x.μ ({1} : Set ℝ)) h
  change ((half • (Measure.dirac (0 : ℝ) + Measure.dirac 1)).map (fun t : ℝ => 2 * t))
      ({1} : Set ℝ) =
    ((half • (Measure.dirac (0 : ℝ) + Measure.dirac 1)).conv
      (half • (Measure.dirac 0 + Measure.dirac 1))) ({1} : Set ℝ) at hmass
  have hm : Measurable (fun t : ℝ => 2 * t) := by fun_prop
  have hevent : MeasurableSet ((fun t : ℝ => 2 * t) ⁻¹' ({1} : Set ℝ)) :=
    hm (measurableSet_singleton _)
  rw [Measure.map_apply hm (measurableSet_singleton _)] at hmass
  simp only [Measure.conv_smul_right, Measure.conv_smul_left, Measure.add_conv,
    Measure.conv_add, Measure.dirac_conv_dirac] at hmass
  have hhalf : 0 < half := by unfold half; positivity
  norm_num [Measure.smul_apply, smul_eq_mul, Measure.add_apply, Measure.dirac_apply',
    hevent, Set.indicator_apply, hhalf.ne'] at hmass
  have hpos : 0 < half * half + half * half := by positivity
  exact (ne_of_gt hpos) hmass.symm

end OMA.S_mo_466565

open OMA.S_mo_466565 in
theorem OMA.solution : type_of% @OMA.S_mo_466565.main := by
  refine ⟨?_, product_property, pure_natural, diracHom, fun _ => rfl, ?_, center_unique,
    ?_, primitive, group_like, ?_, fun _ _ => rfl, ?_⟩
  · intro A
    refine ⟨toUnit A, trivial, fun f _ => hom_ext f.map_grade⟩
  · refine ⟨hom_ext mean_dirac, rfl, rfl, rfl, rfl⟩
  · intro x
    have h : dilate (mean x) (dirac 1) = dirac (mean x) := by rw [dilate_dirac, mul_one]
    constructor <;> apply Subtype.ext
    · change (dirac (mean x), x) = (dilate (mean x) (dirac 1), dilate (mean (dirac 1)) x)
      rw [h, mean_dirac, one_dilate]
    · change (x, dirac (mean x)) = (dilate (mean (dirac 1)) x, dilate (mean x) (dirac 1))
      rw [h, mean_dirac, one_dilate]
  · intro z r hz
    have h : laws.scale r (dirac 1) = dirac r := by
      change dilate r (dirac 1) = dirac r
      rw [dilate_dirac, mul_one]
    change (diagonal laws).toFun (laws.add z (dirac r)) = _
    rw [← h, (diagonal laws).map_add, (diagonal laws).map_scale, primitive z hz, group_like]
  · rintro ⟨t, ht, hadd⟩
    have h := hadd coin 1 1
    rw [ht, ht] at h
    apply coin_obstruction
    norm_num [one_dilate] at h
    exact h
