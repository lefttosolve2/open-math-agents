import OMAStatements.S_mo_466565
import Mathlib

-- Problem: mo-466565
-- Upstream: https://mathoverflow.net/questions/466565
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory OMA.S_mo_466565

theorem OMA.law_ext {x y : Law} (h : x.μ = y.μ) : x = y := by
  cases x; cases y
  simp only [Law.mk.injEq]
  exact h

theorem OMA.hom_ext {A B : OverReal} {f g : Hom A B} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g
  simp only [Hom.mk.injEq]
  exact h

theorem OMA.mean_dirac (r : ℝ) : mean (dirac r) = r := by
  simp [mean, dirac]

theorem OMA.mean_sum (x y : Law) : mean (sum x y) = mean x + mean y :=
  laws.grade_add x y

theorem OMA.conv_dirac' (μ : Measure ℝ) [SFinite μ] (a : ℝ) :
    μ.conv (Measure.dirac a) = μ.map (fun t => t + a) := by
  unfold Measure.conv
  rw [Measure.prod_dirac, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem OMA.dirac_conv' (μ : Measure ℝ) [SFinite μ] (a : ℝ) :
    (Measure.dirac a).conv μ = μ.map (fun t => a + t) := by
  unfold Measure.conv
  rw [Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem OMA.sum_zero (x : Law) : sum x (dirac 0) = x := by
  apply OMA.law_ext
  change x.μ.conv (Measure.dirac 0) = x.μ
  rw [OMA.conv_dirac']
  simp

theorem OMA.zero_sum (x : Law) : sum (dirac 0) x = x := by
  apply OMA.law_ext
  change (Measure.dirac 0).conv x.μ = x.μ
  rw [OMA.dirac_conv']
  simp

theorem OMA.sum_dirac_dirac (a b : ℝ) : sum (dirac a) (dirac b) = dirac (a + b) := by
  apply OMA.law_ext
  change (Measure.dirac a).conv (Measure.dirac b) = Measure.dirac (a + b)
  rw [OMA.conv_dirac', Measure.map_dirac' (by fun_prop)]

theorem OMA.sum_assoc_dirac (z : Law) (a b : ℝ) :
    sum (sum z (dirac a)) (dirac b) = sum z (dirac (a + b)) := by
  apply OMA.law_ext
  change (z.μ.conv (Measure.dirac a)).conv (Measure.dirac b) = z.μ.conv (Measure.dirac (a + b))
  rw [OMA.conv_dirac', OMA.conv_dirac', OMA.conv_dirac',
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext t
  simp [add_assoc]

theorem OMA.dilate_dirac (r s : ℝ) : dilate r (dirac s) = dirac (r * s) := by
  apply OMA.law_ext
  change (Measure.dirac s).map (fun t => r * t) = Measure.dirac (r * s)
  rw [Measure.map_dirac' (by fun_prop)]

theorem OMA.dilate_one (x : Law) : dilate 1 x = x := by
  apply OMA.law_ext
  change x.μ.map (fun t => 1 * t) = x.μ
  simp

theorem OMA.uniq_aux (z x : Law) (m : ℝ) (hx : x = sum z (dirac m)) :
    z = sum x (dirac (-m)) := by
  rw [hx, OMA.sum_assoc_dirac, add_neg_cancel, OMA.sum_zero]

theorem OMA.ppL (x : Law) : (purePair laws laws (dirac 1) x).1 = (dirac (mean x), x) := by
  apply Prod.ext
  · change dilate (mean x) (dirac 1) = dirac (mean x)
    rw [OMA.dilate_dirac, mul_one]
  · change dilate (mean (dirac 1)) x = x
    rw [OMA.mean_dirac, OMA.dilate_one]

theorem OMA.ppR (x : Law) : (purePair laws laws x (dirac 1)).1 = (x, dirac (mean x)) := by
  apply Prod.ext
  · change dilate (mean (dirac 1)) x = x
    rw [OMA.mean_dirac, OMA.dilate_one]
  · change dilate (mean x) (dirac 1) = dirac (mean x)
    rw [OMA.dilate_dirac, mul_one]

theorem OMA.ppD : (purePair laws laws (dirac 1) (dirac 1)).1 = (dirac 1, dirac 1) := by
  rw [OMA.ppL, OMA.mean_dirac]

noncomputable def OMA.u0 : Hom unit laws :=
  ⟨dirac, fun r => OMA.mean_dirac r, fun x y => (OMA.sum_dirac_dirac x y).symm,
    fun r x => (OMA.dilate_dirac r x).symm⟩

noncomputable def OMA.bern : Law where
  μ := (2⁻¹ : ENNReal) • (Measure.dirac 0 + Measure.dirac 1)
  probability := ⟨by
    simp only [Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  integrable := Integrable.smul_measure
    (Integrable.add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))) (by simp)

theorem OMA.solution : type_of% @OMA.S_mo_466565.main := by
  refine ⟨?_, ?_, ?_, OMA.u0, fun r => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A
    exact ⟨toUnit A, trivial, fun f _ => OMA.hom_ext (funext fun x => f.map_grade x)⟩
  · intro A B C f g
    refine ⟨pair f g, ⟨OMA.hom_ext rfl, OMA.hom_ext rfl⟩, ?_⟩
    rintro h ⟨rfl, rfl⟩
    exact OMA.hom_ext (funext fun x => Subtype.ext rfl)
  · intro A B C D f g x y
    apply Subtype.ext
    apply Prod.ext
    · change f.toFun (A.scale (B.grade y) x) = C.scale (D.grade (g.toFun y)) (f.toFun x)
      rw [f.map_scale, g.map_grade]
    · change g.toFun (B.scale (A.grade x) y) = D.scale (C.grade (f.toFun x)) (g.toFun y)
      rw [g.map_scale, f.map_grade]
  · exact ⟨OMA.hom_ext (funext fun r => OMA.mean_dirac r), OMA.hom_ext rfl, OMA.hom_ext rfl,
      OMA.hom_ext rfl, OMA.hom_ext rfl⟩
  · intro x
    refine ⟨(sum x (dirac (-mean x)), mean x), ⟨?_, ?_⟩, ?_⟩
    · change mean (sum x (dirac (-mean x))) = 0
      rw [OMA.mean_sum, OMA.mean_dirac]
      ring
    · change x = sum (sum x (dirac (-mean x))) (dirac (mean x))
      rw [OMA.sum_assoc_dirac, neg_add_cancel, OMA.sum_zero]
    · rintro ⟨z, r⟩ ⟨hz, hx⟩
      dsimp only at hz hx
      have hr : mean x = r := by
        rw [hx, OMA.mean_sum, hz, OMA.mean_dirac, zero_add]
      refine Prod.ext ?_ hr.symm
      exact OMA.uniq_aux z x (mean x) (by rw [hr]; exact hx)
  · intro x
    exact ⟨Subtype.ext (OMA.ppL x).symm, Subtype.ext (OMA.ppR x).symm⟩
  · intro x hx
    apply Subtype.ext
    apply Prod.ext
    · change x = sum (purePair laws laws (dirac 1) x).1.1 (purePair laws laws x (dirac 1)).1.1
      simp only [OMA.ppL, OMA.ppR, hx, OMA.zero_sum]
    · change x = sum (purePair laws laws (dirac 1) x).1.2 (purePair laws laws x (dirac 1)).1.2
      simp only [OMA.ppL, OMA.ppR, hx, OMA.sum_zero]
  · exact Subtype.ext OMA.ppD.symm
  · intro z r hz
    apply Subtype.ext
    apply Prod.ext
    · change sum z (dirac r) = sum (sum (purePair laws laws (dirac 1) z).1.1
        (purePair laws laws z (dirac 1)).1.1)
        (dilate r (purePair laws laws (dirac 1) (dirac 1)).1.1)
      simp only [OMA.ppL, OMA.ppR, hz, OMA.zero_sum, OMA.dilate_dirac, mul_one]
    · change sum z (dirac r) = sum (sum (purePair laws laws (dirac 1) z).1.2
        (purePair laws laws z (dirac 1)).1.2)
        (dilate r (purePair laws laws (dirac 1) (dirac 1)).1.2)
      simp only [OMA.ppL, OMA.ppR, hz, OMA.sum_zero, OMA.dilate_dirac, OMA.mean_dirac, mul_one]
  · intro x r
    rfl
  · rintro ⟨t, ht, hadd⟩
    have h := hadd OMA.bern 1 1
    rw [ht, ht, OMA.dilate_one] at h
    have h2 := congrArg (fun l : Law => l.μ {(1:ℝ)}) h
    change (OMA.bern.μ.map (fun t => (1+1)*t)) {(1:ℝ)} = (OMA.bern.μ.conv OMA.bern.μ) {(1:ℝ)} at h2
    have hL : (OMA.bern.μ.map (fun t : ℝ => (1+1)*t)) {(1:ℝ)} = 0 := by
      have hm : MeasurableSet ((fun t : ℝ => (1+1)*t) ⁻¹' {(1:ℝ)}) :=
        (by fun_prop : Measurable (fun t : ℝ => (1+1)*t)) (measurableSet_singleton _)
      rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
      change ((2⁻¹ : ENNReal) • (Measure.dirac (0:ℝ) + Measure.dirac (1:ℝ))) _ = 0
      rw [Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ hm,
        Measure.dirac_apply' _ hm]
      simp [Set.indicator]
    have hR : (OMA.bern.μ.conv OMA.bern.μ) {(1:ℝ)} ≠ 0 := by
      unfold Measure.conv
      rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
      have hsub : ({(0:ℝ)} ×ˢ {(1:ℝ)} : Set (ℝ × ℝ)) ⊆
          (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' {(1:ℝ)} := by
        rintro ⟨a, b⟩ ⟨ha, hb⟩
        simp only [Set.mem_singleton_iff] at ha hb
        simp [ha, hb]
      have hpos : (OMA.bern.μ.prod OMA.bern.μ) ({(0:ℝ)} ×ˢ {(1:ℝ)}) ≠ 0 := by
        rw [Measure.prod_prod]
        simp [OMA.bern]
      exact fun h0 => hpos (measure_mono_null hsub h0)
    exact hR (h2.symm.trans hL)
