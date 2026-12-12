import OMAReductions.R_mo_168550_R1

/-! The strong stable fibers reduce the area-contracting Kopell case to two geometric
inputs. First, the surrounding fixed curve supplies a point on the same strong stable
fiber. Second, pairs on such fibers have uniformly bounded total orbit separation.

Credit: @para1lel. The planar trapping and relative Jacobian argument is adapted from
@UlteriorAI and fleet worker 4 in the parent reduction, PR #193973.
-/

open Set Filter Function MeasureTheory OMA.S_mo_168550
open scoped Topology NNReal Matrix.Norms.Elementwise

namespace OMA.R_mo_168550_R1_H1_R1

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Find fixed-curve anchors along exponentially contracting fibers. -/
def H1 : Prop := ∀ f : Plane ≃ₜ Plane,
    ContDiff ℝ 2 f → ContDiff ℝ 2 f.symm → f 0 = 0 →
    |(fderiv ℝ (⇑f) 0).det| < 1 → (∀ k : ℕ, 1 ≤ ‖fderiv ℝ ((⇑f)^[k]) 0‖) →
    ∀ S : Set Plane, IsSimpleClosedCurve S → 0 ∈ inside S → f '' S ⊆ inside S →
      (∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (⇑f)^[n] '' S ⊆ Metric.ball 0 ε) →
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ x ∈ S ∪ inside S,
      ∃ y ∈ S, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, dist ((⇑f)^[n] x) ((⇑f)^[n] y) ≤ C * q ^ n

/-- Uniform total separation for the pairs that approach each other geometrically. -/
def H2 : Prop := ∀ f : Plane ≃ₜ Plane,
    ContDiff ℝ 2 f → ContDiff ℝ 2 f.symm → f 0 = 0 →
    |(fderiv ℝ (⇑f) 0).det| < 1 → (∀ k : ℕ, 1 ≤ ‖fderiv ℝ ((⇑f)^[k]) 0‖) →
    ∀ S : Set Plane, IsSimpleClosedCurve S → 0 ∈ inside S → f '' S ⊆ inside S →
      (∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (⇑f)^[n] '' S ⊆ Metric.ball 0 ε) →
    ∀ q : ℝ, 0 < q → q < 1 → ∃ A : ℝ, ∀ x ∈ S ∪ inside S, ∀ y ∈ S ∪ inside S,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, dist ((⇑f)^[n] x) ((⇑f)^[n] y) ≤ C * q ^ n) →
      (∑' n : ℕ, dist ((⇑f)^[n] x) ((⇑f)^[n] y)) ≤ A

section

private theorem outwardRay (p : Plane) (hp : p ≠ 0) (a : ℝ) :
    IsPreconnected ((fun t : ℝ => t • p) '' Ici a) ∧
      ¬ Bornology.IsBounded ((fun t : ℝ => t • p) '' Ici a) := by
  constructor
  · exact (convex_Ici a).isPreconnected.image _ (by fun_prop)
  · intro h
    obtain ⟨M, hM⟩ := h.exists_norm_le
    let t : ℝ := max (max a 0) (M / ‖p‖ + 1)
    have ha : a ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
    have ht : 0 ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
    have hpos : 0 < ‖p‖ := norm_pos_iff.2 hp
    have hh := hM (t • p) (mem_image_of_mem _ ha)
    rw [norm_smul, Real.norm_of_nonneg ht] at hh
    have hle : M / ‖p‖ + 1 ≤ t := le_max_right _ _
    have hh' := mul_le_mul_of_nonneg_right hle hpos.le
    rw [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at hh'
    linarith

private theorem outside_of_norm_max {S : Set Plane} {p : Plane} (hp : p ≠ 0)
    (hmax : ∀ w ∈ S, ‖w‖ ≤ ‖p‖) {a : ℝ} (ha : 1 < a) : a • p ∉ inside S := by
  have hsubset : (fun t : ℝ => t • p) '' Ici a ⊆ Sᶜ := by
    rintro _ ⟨t, ht, rfl⟩ htS
    have hpos : 0 < ‖p‖ := norm_pos_iff.2 hp
    have ht1 : 1 < t := ha.trans_le ht
    have hlt := mul_lt_mul_of_pos_right ht1 hpos
    rw [one_mul] at hlt
    have h := hmax _ htS
    rw [norm_smul, Real.norm_of_nonneg (by linarith)] at h
    exact hlt.not_ge h
  have hconn := outwardRay p hp a
  intro hx
  exact hconn.2 <| hx.2.subset <|
    hconn.1.subset_connectedComponentIn (mem_image_of_mem _ (mem_Ici.2 le_rfl)) hsubset

private theorem trapping_of_image_subset_component {S : Set Plane} (hS : IsCompact S)
    (hconn : IsConnected S) (e : Plane ≃ₜ Plane) (he : e 0 = 0)
    (hzero : 0 ∈ inside S)
    (himage : e '' S ⊆ inside S) :
    e '' closure (connectedComponentIn Sᶜ 0) ⊆ connectedComponentIn Sᶜ 0 := by
  let D := connectedComponentIn Sᶜ (0 : Plane)
  have hDb : Bornology.IsBounded D := hzero.2
  have h0D : 0 ∈ D := mem_connectedComponentIn hzero.1
  have hDS : D ⊆ Sᶜ := connectedComponentIn_subset _ _
  obtain ⟨p, hpS, hpmax⟩ := hS.exists_isMaxOn hconn.1 continuous_norm.continuousOn
  have hp : p ≠ 0 := fun h => hzero.1 (h ▸ hpS)
  let R := (fun t : ℝ => t • p) '' Ici 1
  have hpR : p ∈ R := ⟨1, mem_Ici.2 le_rfl, one_smul ℝ p⟩
  have hR := outwardRay p hp 1
  have hbarrier : S ∪ R ⊆ (e '' S)ᶜ := by
    rintro y (hy | ⟨t, ht, rfl⟩) hy'
    · exact (himage hy').1 hy
    rcases eq_or_lt_of_le (mem_Ici.1 ht) with rfl | ht'
    · have hy' : p ∈ e '' S := by simpa only [one_smul] using hy'
      exact (himage hy').1 hpS
    · exact outside_of_norm_max hp (fun w hw => hpmax hw) ht' (himage hy')
  have hbarrierConn : IsPreconnected (S ∪ R) :=
    hconn.2.union (x := p) hpS hpR hR.1
  have houtside : ∀ y ∈ S, ¬ Bornology.IsBounded (connectedComponentIn (e '' S)ᶜ y) := by
    intro y hy hb
    exact hR.2 (hb.subset ((subset_union_right (s := S)).trans
      (hbarrierConn.subset_connectedComponentIn (Or.inl hy) hbarrier)))
  have hmap : e '' D = connectedComponentIn (e '' S)ᶜ 0 := by
    simpa [image_compl_eq e.bijective, he] using e.image_connectedComponentIn (s := Sᶜ) hzero.1
  have hmapb : Bornology.IsBounded (e '' D) :=
    ((hDb.isCompact_closure.image e.continuous).isBounded).subset
      (image_mono subset_closure)
  have hmaps : e '' D ⊆ Sᶜ := by
    intro y hy hyS
    rw [hmap] at hy hmapb
    exact houtside y hyS (connectedComponentIn_eq hy ▸ hmapb)
  have hcl : closure (e '' D) ⊆ e '' D ∪ (e '' S) := by
    intro y hy
    by_cases hyS : y ∈ e '' S
    · exact Or.inr hyS
    · left
      rw [hmap]
      have h0 : 0 ∈ (e '' S)ᶜ := by
        rw [← image_compl_eq e.bijective, ← he]
        exact mem_image_of_mem e hzero.1
      rw [connectedComponentIn_eq_image h0]
      refine ⟨⟨y, hyS⟩, ?_, rfl⟩
      rw [← isClosed_connectedComponent.closure_eq,
        Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
      rwa [← connectedComponentIn_eq_image h0, ← hmap]
  rw [e.image_closure]
  have hconnCl : IsPreconnected (closure (e '' D)) :=
    (isPreconnected_connectedComponentIn.image e e.continuous.continuousOn).closure
  apply hconnCl.subset_connectedComponentIn
  · exact subset_closure ⟨0, h0D, he⟩
  · exact hcl.trans (union_subset hmaps (fun _ hy => (himage hy).1))

private theorem inward_curve_has_wandering_open_set {S : Set Plane} (hS : IsCompact S)
    (hconn : IsConnected S) (e : Plane ≃ₜ Plane) (he : e 0 = 0)
    (hzero : 0 ∈ inside S) (himage : e '' S ⊆ inside S) :
    ∃ B : Set Plane, IsOpen B ∧ B.Nonempty ∧
      (∀ n : ℕ, ((e : Plane → Plane)^[n]) '' B ⊆ closure (connectedComponentIn Sᶜ 0)) ∧
      Pairwise (Disjoint on fun n : ℕ => ((e : Plane → Plane)^[n]) '' B) := by
  let D := connectedComponentIn Sᶜ (0 : Plane)
  let K := closure D
  let B := D \ (e '' K)
  have htrap : e '' K ⊆ D := trapping_of_image_subset_component hS hconn e he hzero himage
  have hD : IsOpen D := hS.isClosed.isOpen_compl.connectedComponentIn
  have hK : IsCompact K := hzero.2.isCompact_closure
  have hclosed : IsClosed (e '' K) := (hK.image e.continuous).isClosed
  have hB : IsOpen B := hD.sdiff hclosed
  have hBne : B.Nonempty := by
    by_contra! h
    have hsub : D ⊆ e '' K := by
      intro x hx
      by_contra hxe
      have hxB : x ∈ B := ⟨hx, hxe⟩
      simp [h] at hxB
    have heq := hsub.antisymm htrap
    have hclopen : IsClopen D := ⟨heq ▸ hclosed, hD⟩
    have huniv := hclopen.eq_univ ⟨0, mem_connectedComponentIn hzero.1⟩
    obtain ⟨p, hp⟩ := hconn.1
    have hnot := connectedComponentIn_subset Sᶜ (0 : Plane) (show p ∈ D by simp [huniv])
    exact hnot hp
  let A (n : ℕ) := ((e : Plane → Plane)^[n]) '' K
  have hnext (n : ℕ) : A (n + 1) = ((e : Plane → Plane)^[n]) '' (e '' K) :=
    (image_image ((e : Plane → Plane)^[n]) e K).symm
  have hAstep : ∀ n, A (n + 1) ⊆ A n := by
    intro n
    rw [hnext]
    exact image_mono (htrap.trans subset_closure)
  have hA : Antitone A := antitone_nat_of_succ_le hAstep
  have hi (n : ℕ) : ((e : Plane → Plane)^[n]) '' B ⊆ A n \ A (n + 1) := by
    rintro y ⟨x, hx, rfl⟩
    refine ⟨mem_image_of_mem _ (subset_closure hx.1), ?_⟩
    rw [hnext]
    rintro ⟨z, hz, hz'⟩
    exact hx.2 ((e.injective.iterate n hz') ▸ hz)
  have hA0 : A 0 = closure (connectedComponentIn Sᶜ 0) := by simp [A, K, D]
  refine ⟨B, hB, hBne, fun n => (hi n).trans (sdiff_subset.trans (hA0 ▸ hA (Nat.zero_le n))), ?_⟩
  have hd {m n : ℕ} (hmn : m < n) :
      Disjoint (((e : Plane → Plane)^[m]) '' B) (((e : Plane → Plane)^[n]) '' B) := by
    refine disjoint_left.2 fun x hxm hxn => (hi m hxm).2 ?_
    exact hA (Nat.succ_le_of_lt hmn) (hi n hxn).1
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with h | h
  · exact hd h
  · exact (hd h).symm

/-- Strictly moving a Jordan curve inward produces an open set whose forward images
have areas tending to zero. Any uniform positive lower area bound on that orbit
therefore rules out strict inward motion. -/
private theorem inward_jordan_curve_forces_area_decay {S : Set Plane} (hS : IsSimpleClosedCurve S)
    (e : Plane ≃ₜ Plane) (he : e 0 = 0) (hzero : 0 ∈ inside S)
    (himage : e '' S ⊆ inside S) :
    ∃ B : Set Plane, IsOpen B ∧ B.Nonempty ∧
      B ⊆ closure (connectedComponentIn Sᶜ 0) ∧
      Tendsto (fun n : ℕ => volume (((e : Plane → Plane)^[n]) '' B)) atTop (𝓝 0) := by
  obtain ⟨γ, hγ, _, rfl⟩ := hS
  obtain ⟨B, hB, hBne, hsub, hdisj⟩ :=
    inward_curve_has_wandering_open_set (isCompact_range hγ) (isConnected_range hγ)
      e he hzero himage
  have hO (n : ℕ) : IsOpen (((e : Plane → Plane)^[n]) '' B) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      have heq : ((e : Plane → Plane)^[n+1]) '' B =
          e '' (((e : Plane → Plane)^[n]) '' B) := by
        rw [Function.iterate_succ']
        exact (image_image e ((e : Plane → Plane)^[n]) B).symm
      rw [heq]
      exact e.isOpenMap _ ih
  have hK : IsCompact (closure (connectedComponentIn (range γ)ᶜ (0 : Plane))) :=
    hzero.2.isCompact_closure
  refine ⟨B, hB, hBne, ?_, ENNReal.tendsto_atTop_zero_of_tsum_ne_top ?_⟩
  · simpa using hsub 0
  · rw [← measure_iUnion hdisj (fun n => (hO n).measurableSet)]
    exact ((measure_mono (iUnion_subset hsub)).trans_lt hK.measure_lt_top).ne

private theorem no_inward_jordan_curve_of_jacobian_lower_bound {S : Set Plane}
    (hS : IsSimpleClosedCurve S) (e : Plane ≃ₜ Plane) (he : e 0 = 0)
    (hzero : 0 ∈ inside S) (hdiff : Differentiable ℝ (e : Plane → Plane))
    {ε : ℝ} (hε : 0 < ε)
    (hbound : ∀ (n : ℕ) (x : Plane), x ∈ closure (connectedComponentIn Sᶜ 0) →
      ε ≤ |(fderiv ℝ ((e : Plane → Plane)^[n]) x).det|) :
    ¬ e '' S ⊆ inside S := by
  intro himage
  obtain ⟨B, hB, hBne, hsub, hlim⟩ :=
    inward_jordan_curve_forces_area_decay hS e he hzero himage
  have hmeas (n : ℕ) : ENNReal.ofReal ε * volume B ≤
      volume (((e : Plane → Plane)^[n]) '' B) := by
    rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hB.measurableSet
      (fun x _ => ((hdiff.iterate n x).hasFDerivAt).hasFDerivWithinAt)
      (e.injective.iterate n).injOn, ← setLIntegral_const]
    exact setLIntegral_mono' hB.measurableSet
      (fun x hx => ENNReal.ofReal_le_ofReal (hbound n x (hsub hx)))
  have hpos : 0 < ENNReal.ofReal ε * volume B :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.2 hε).ne' (hB.measure_pos volume hBne).ne'
  exact hpos.not_ge (ge_of_tendsto' hlim hmeas)

private noncomputable def absJac (e : Plane → Plane) (x : Plane) : ℝ := |(fderiv ℝ e x).det|

private theorem absJac_comp {u v : Plane → Plane} {x : Plane}
    (hu : DifferentiableAt ℝ u (v x)) (hv : DifferentiableAt ℝ v x) :
    absJac (u ∘ v) x = absJac u (v x) * absJac v x := by
  unfold absJac
  rw [fderiv_comp x hu hv]
  change |LinearMap.det ((fderiv ℝ u (v x)).toLinearMap.comp
    (fderiv ℝ v x).toLinearMap)| = _
  rw [LinearMap.det_comp, abs_mul]

/-- A lower bound on the relative Jacobians of the contracting iterates
gives a lower bound on every iterate of the commuting map. -/
private theorem no_inward_jordan_curve_of_bounded_distortion {S : Set Plane}
    (hS : IsSimpleClosedCurve S) (f g : Plane ≃ₜ Plane) (hg0 : g 0 = 0)
    (hcomm : Function.Commute (f : Plane → Plane) g) (hzero : 0 ∈ inside S)
    (hf : Differentiable ℝ (f : Plane → Plane)) (hg : ContDiff ℝ 1 (g : Plane → Plane))
    (hunit : absJac g 0 = 1)
    (hcontract : ∀ x ∈ closure (connectedComponentIn Sᶜ (0 : Plane)),
      Tendsto (fun n : ℕ => ((f : Plane → Plane)^[n]) x) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε)
    (hpos : ∀ (n : ℕ) (x : Plane), 0 < absJac ((f : Plane → Plane)^[n]) x)
    (hdist : ∀ (n m : ℕ) (x : Plane), x ∈ closure (connectedComponentIn Sᶜ 0) →
      ε * absJac ((f : Plane → Plane)^[n]) (((g : Plane → Plane)^[m]) x) ≤
        absJac ((f : Plane → Plane)^[n]) x) :
    ¬ g '' S ⊆ inside S := by
  refine no_inward_jordan_curve_of_jacobian_lower_bound hS
    g hg0 hzero (hg.differentiable one_ne_zero) hε ?_
  intro m x hx
  let G := (g : Plane → Plane)^[m]
  have hG' (k : ℕ) : ContDiff ℝ 1 ((g : Plane → Plane)^[k]) := by
    induction k with
    | zero => exact contDiff_id
    | succ k ih => exact ih.comp hg
  have hG : ContDiff ℝ 1 G := hG' m
  have hGunit (k : ℕ) : absJac ((g : Plane → Plane)^[k]) 0 = 1 := by
    induction k with
    | zero =>
      rw [Function.iterate_zero, absJac, fderiv_id]
      change |LinearMap.det (LinearMap.id : Plane →ₗ[ℝ] Plane)| = 1
      rw [LinearMap.det_id, abs_one]
    | succ k ih =>
      rw [Function.iterate_succ, absJac_comp ((hg.differentiable one_ne_zero).iterate k _)
        (hg.differentiable one_ne_zero _), hg0, hunit, ih, mul_one]
  have hcont : Continuous (absJac G) :=
    (ContinuousLinearMap.continuous_det.comp (hG.continuous_fderiv one_ne_zero)).abs
  have hlim : Tendsto (fun n : ℕ => ε * absJac G (((f : Plane → Plane)^[n]) x))
      atTop (𝓝 ε) := by
    have hlim' := (hcont.continuousAt (x := 0)).tendsto.comp (hcontract x hx)
    simpa [hGunit m, G, Function.comp_def] using
      (tendsto_const_nhds (x := ε)).mul hlim'
  change ε ≤ absJac G x
  apply le_of_tendsto' hlim
  intro n
  let F := (f : Plane → Plane)^[n]
  have hF := hf.iterate n
  have hDG := hG.differentiable one_ne_zero
  have hEQ : absJac G (F x) * absJac F x = absJac F (G x) * absJac G x := by
    rw [← absJac_comp (hDG _) (hF _), ← absJac_comp (hF _) (hDG _)]
    exact congrArg (fun H : Plane → Plane => absJac H x) (hcomm.iterate_iterate n m).comp_eq.symm
  have hle := mul_le_mul_of_nonneg_left (hdist n m x hx)
    (abs_nonneg (fderiv ℝ G (F x)).det)
  change absJac G (F x) * (ε * absJac F (G x)) ≤ absJac G (F x) * absJac F x at hle
  rw [hEQ] at hle
  refine le_of_mul_le_mul_left ?_ (hpos n (G x))
  calc
    absJac F (G x) * (ε * absJac G (F x)) =
        absJac G (F x) * (ε * absJac F (G x)) := by ring
    _ ≤ absJac F (G x) * absJac G x := hle

private theorem mapped_mem_inside (e : Plane ≃ₜ Plane) {S : Set Plane} {x : Plane}
    (hx : x ∈ inside S) : e x ∈ inside (e '' S) := by
  refine ⟨fun ⟨y, hy, hey⟩ => hx.1 (e.injective hey ▸ hy), ?_⟩
  rw [← image_compl_eq e.bijective, ← e.image_connectedComponentIn hx.1]
  exact ((hx.2.isCompact_closure.image e.continuous).isBounded).subset
    (image_mono subset_closure)

private theorem inside_subset_closedBall {S : Set Plane} {r : ℝ}
    (hr : 0 ≤ r) (hS : S ⊆ Metric.closedBall 0 r) : inside S ⊆ Metric.closedBall 0 r := by
  intro x hx
  by_contra h
  have hx' : r < ‖x‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_zero_right] using h)
  have h0 : x ≠ 0 := norm_pos_iff.1 (hr.trans_lt hx')
  have hray := outwardRay x h0 1
  apply hray.2
  apply hx.2.subset
  refine hray.1.subset_connectedComponentIn ⟨1, mem_Ici.2 le_rfl, one_smul ℝ x⟩ ?_
  rintro _ ⟨t, ht, rfl⟩ htS
  have hb := hS htS
  simp only [Metric.mem_closedBall, dist_zero_right, norm_smul] at hb
  have ht' : 1 ≤ t := ht
  rw [Real.norm_of_nonneg (by linarith)] at hb
  linarith [mul_le_mul_of_nonneg_right ht' (norm_nonneg x)]


private theorem coe_homeomorph_pow (f : Plane ≃ₜ Plane) (n : ℕ) :
    ⇑(f ^ n) = (⇑f)^[n] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [pow_succ, Homeomorph.mul_apply, Function.iterate_succ_apply]
    exact congrFun ih (f x)

private theorem absJac_pos_of_inverse (f : Plane ≃ₜ Plane)
    (hf : Differentiable ℝ (f : Plane → Plane))
    (hfi : Differentiable ℝ (f.symm : Plane → Plane)) (x : Plane) :
    0 < absJac f x := by
  have heq := absJac_comp (hfi (f x)) (hf x)
  rw [f.symm_comp_self] at heq
  have hid : absJac (id : Plane → Plane) x = 1 := by
    unfold absJac
    rw [fderiv_id]
    change |LinearMap.det (LinearMap.id : Plane →ₗ[ℝ] Plane)| = 1
    rw [LinearMap.det_id, abs_one]
  rw [hid] at heq
  apply abs_pos.2
  intro h
  change (fderiv ℝ (f : Plane → Plane) x).det = 0 at h
  simp [absJac, h] at heq

private theorem absJac_iterate_pos (f : Plane ≃ₜ Plane)
    (hf : Differentiable ℝ (f : Plane → Plane))
    (hfi : Differentiable ℝ (f.symm : Plane → Plane)) (n : ℕ) (x : Plane) :
    0 < absJac ((⇑f)^[n]) x := by
  induction n generalizing x with
  | zero =>
    change 0 < absJac (Homeomorph.refl Plane) x
    exact absJac_pos_of_inverse (Homeomorph.refl Plane) differentiable_id differentiable_id x
  | succ n ih =>
    rw [Function.iterate_succ, absJac_comp ((hf.iterate n) _) (hf x)]
    exact mul_pos (ih _) (absJac_pos_of_inverse f hf hfi x)

/-- A fixed anchor remains on the same exponentially contracting fiber after
any finite number of applications of a commuting Lipschitz map. -/
private theorem common_anchor {X : Type*} [MetricSpace X] {f g : X → X} {K : Set X}
    (comm : Function.Commute f g)
    {L : ℝ≥0} (lip : LipschitzOnWith L g K) {q : ℝ}
    {x y : X} (hx : ∀ n m : ℕ, f^[n] (g^[m] x) ∈ K) (hy : ∀ n : ℕ, f^[n] y ∈ K)
    (fixed : g y = y)
    {C : ℝ} (hC : 0 ≤ C) (close : ∀ n : ℕ, dist (f^[n] x) (f^[n] y) ≤ C * q ^ n)
    (m : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      dist (f^[n] x) (f^[n] (g^[m] x)) ≤ B * q ^ n := by
  have step (m : ℕ) : ∀ n : ℕ,
      dist (f^[n] (g^[m] x)) (f^[n] y) ≤ ((L : ℝ) ^ m * C) * q ^ n := by
    induction m with
    | zero => simpa using close
    | succ m ih =>
      intro n
      have hc : f^[n] (g (g^[m] x)) = g (f^[n] (g^[m] x)) := (comm.iterate_left n) _
      have hyfix : g (f^[n] y) = f^[n] y := by
        calc
          _ = f^[n] (g y) := ((comm.iterate_left n) y).symm
          _ = _ := by rw [fixed]
      rw [iterate_succ_apply', hc, ← hyfix]
      calc
        _ ≤ (L : ℝ) * dist (f^[n] (g^[m] x)) (f^[n] y) :=
          lip.dist_le_mul _ (hx n m) _ (hy n)
        _ ≤ (L : ℝ) * (((L : ℝ) ^ m * C) * q ^ n) :=
          mul_le_mul_of_nonneg_left (ih n) L.coe_nonneg
        _ = _ := by rw [pow_succ]; ring
  refine ⟨C + (L : ℝ) ^ m * C, add_nonneg hC (mul_nonneg (pow_nonneg L.coe_nonneg _) hC), fun n => ?_⟩
  calc
    _ ≤ dist (f^[n] x) (f^[n] y) + dist (f^[n] y) (f^[n] (g^[m] x)) := dist_triangle _ _ _
    _ ≤ C * q ^ n + (((L : ℝ) ^ m) * C) * q ^ n :=
      add_le_add (close n) (by rw [dist_comm]; exact step m n)
    _ = _ := (add_mul _ _ _).symm

/-- Bounded total relative logarithmic error controls the entire multiplicative cocycle. -/
private theorem relative_cocycle {X : Type*} {f : X → X} {j : X → ℝ} {J : ℕ → X → ℝ}
    (pos : ∀ x, 0 < j x) (initial : ∀ x, J 0 x = 1)
    (step : ∀ n x, J (n + 1) x = j (f^[n] x) * J n x) {x y : X} {A : ℝ}
    (bound : ∀ n : ℕ, (∑ i ∈ Finset.range n,
      |Real.log (j (f^[i] x)) - Real.log (j (f^[i] y))|) ≤ A) :
    ∀ n : ℕ, Real.exp (-A) * J n y ≤ J n x := by
  have Jpos (n : ℕ) (z : X) : 0 < J n z := by
    induction n with
    | zero => rw [initial]; exact zero_lt_one
    | succ n ih => rw [step]; exact mul_pos (pos _) ih
  have hs (n : ℕ) : Real.log (J n y) - Real.log (J n x) ≤
      ∑ i ∈ Finset.range n, |Real.log (j (f^[i] x)) - Real.log (j (f^[i] y))| := by
    induction n with
    | zero => simp only [initial, sub_self, Finset.sum_range_zero, le_refl]
    | succ n ih =>
      rw [step n y, step n x, Real.log_mul (pos _).ne' (Jpos _ _).ne',
        Real.log_mul (pos _).ne' (Jpos _ _).ne', Finset.sum_range_succ]
      linarith [neg_abs_le (Real.log (j (f^[n] x)) - Real.log (j (f^[n] y)))]
  intro n
  have hlog : -A + Real.log (J n y) ≤ Real.log (J n x) := by linarith [(hs n).trans (bound n)]
  simpa only [Real.exp_add, Real.exp_log (Jpos _ _)] using Real.exp_le_exp.mpr hlog

/-- A uniform bound on total orbit separation gives a uniform lower bound
for relative cocycle values on the same exponentially contracting fiber. -/
private theorem distortion_of_fiber {X : Type*} [MetricSpace X] {f : X → X} {K : Set X}
    {j : X → ℝ} {J : ℕ → X → ℝ}
    (pos : ∀ x, 0 < j x) (initial : ∀ x, J 0 x = 1)
    (step : ∀ n x, J (n + 1) x = j (f^[n] x) * J n x)
    {L : ℝ≥0} (lip : LipschitzOnWith L (fun x => Real.log (j x)) K)
    {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1) {A : ℝ} {x y : X}
    (hx : ∀ n : ℕ, f^[n] x ∈ K) (hy : ∀ n : ℕ, f^[n] y ∈ K)
    (total : (∑' n : ℕ, dist (f^[n] x) (f^[n] y)) ≤ A)
    (fiber : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      dist (f^[n] x) (f^[n] y) ≤ B * q ^ n) :
    ∀ n : ℕ, Real.exp (-(L : ℝ) * A) * J n y ≤ J n x := by
  obtain ⟨B, _, hB⟩ := fiber
  have hs : Summable (fun n : ℕ => dist (f^[n] x) (f^[n] y)) :=
    ((summable_geometric_of_lt_one hq hq₁).mul_left B).of_nonneg_of_le (fun _ => dist_nonneg) hB
  rw [neg_mul]
  apply relative_cocycle pos initial step
  intro n
  calc
    _ ≤ ∑ i ∈ Finset.range n, (L : ℝ) * dist (f^[i] x) (f^[i] y) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Real.dist_eq]
      exact lip.dist_le_mul _ (hx i) _ (hy i)
    _ = (L : ℝ) * ∑ i ∈ Finset.range n, dist (f^[i] x) (f^[i] y) := (Finset.mul_sum _ _ _).symm
    _ ≤ (L : ℝ) * A := mul_le_mul_of_nonneg_left
      ((hs.sum_le_tsum (Finset.range n) (fun _ _ => dist_nonneg)).trans total) L.coe_nonneg


private theorem smooth_det : ContDiff ℝ 1 (fun f : Plane →L[ℝ] Plane => f.det) := by
  classical
  let b := Module.finBasis ℝ Plane
  let L : (Plane →L[ℝ] Plane) →ₗ[ℝ] Matrix _ _ ℝ :=
    (LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)
  have hL : ContDiff ℝ 1 L := L.toContinuousLinearMap.contDiff
  have hEntry (i j) : ContDiff ℝ 1 (fun f : Plane →L[ℝ] Plane => L f i j) := by
    let ev : Matrix _ _ ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun a => a i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact ev.toContinuousLinearMap.contDiff.comp hL
  have hdet (f : Plane →L[ℝ] Plane) : f.det = Matrix.det (L f) :=
    (LinearMap.det_toMatrix b _).symm
  simp_rw [hdet, Matrix.det_apply']
  refine ContDiff.sum fun σ _ => ?_
  apply contDiff_const.mul
  have hprod (I : Finset (Fin (Module.finrank ℝ Plane))) :
      ContDiff ℝ 1 (fun f : Plane →L[ℝ] Plane => ∏ i ∈ I, L f (σ i) i) := by
    induction I using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (contDiff_const : ContDiff ℝ 1 (fun _ : Plane →L[ℝ] Plane => (1 : ℝ)))
    | insert i I hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hEntry (σ i) i).mul ih
  exact hprod Finset.univ

private theorem image_region_in_ball {S : Set Plane} (f : Plane ≃ₜ Plane)
    {r : ℝ} (hr : 0 ≤ r) (hS : f '' S ⊆ Metric.closedBall 0 r) {x : Plane}
    (hx : x ∈ S ∪ inside S) : f x ∈ Metric.closedBall 0 r := by
  rcases hx with hs | hi
  · exact hS (mem_image_of_mem _ hs)
  · exact inside_subset_closedBall hr hS (mapped_mem_inside f hi)

private theorem iterate_region_in_ball {S : Set Plane} (f : Plane ≃ₜ Plane)
    {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hS : (⇑f)^[n] '' S ⊆ Metric.closedBall 0 r) {x : Plane}
    (hx : x ∈ S ∪ inside S) : (⇑f)^[n] x ∈ Metric.closedBall 0 r := by
  rw [← coe_homeomorph_pow] at hS ⊢
  exact image_region_in_ball (f ^ n) hr hS hx

private theorem outer_region {S c : Set Plane} (hS : IsCompact S) (hc : c ⊆ S ∪ inside S)
    (hc0 : (0 : Plane) ∈ inside c) : closure (connectedComponentIn cᶜ (0 : Plane)) ⊆ S ∪ inside S := by
  have hclosed : IsClosed (S ∪ inside S) := by
    rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hxS : x ∈ Sᶜ := fun h => hx (Or.inl h)
    have hnot : ¬ Bornology.IsBounded (connectedComponentIn Sᶜ x) :=
      fun h => hx (Or.inr ⟨hxS,h⟩)
    have hopen := hS.isClosed.isOpen_compl.connectedComponentIn (x := x)
    apply Filter.mem_of_superset (hopen.mem_nhds (mem_connectedComponentIn hxS))
    intro y hy hyinside
    have hyS := connectedComponentIn_subset Sᶜ x hy
    rcases hyinside with hy' | hy'
    · exact hyS hy'
    · exact hnot ((connectedComponentIn_eq hy).symm ▸ hy'.2)
  apply closure_minimal _ hclosed
  intro x hx
  by_contra h
  have hxS : x ∈ Sᶜ := fun hxS => h (Or.inl hxS)
  have hu : ¬ Bornology.IsBounded (connectedComponentIn Sᶜ x) := fun hu => h (Or.inr ⟨hxS,hu⟩)
  have hsub : Sᶜ ∩ (inside S)ᶜ ⊆ cᶜ := by
    intro z hz hzc
    exact (hc hzc).elim hz.1 hz.2
  apply hu
  apply hc0.2.subset
  rw [connectedComponentIn_eq hx]
  apply IsPreconnected.subset_connectedComponentIn isPreconnected_connectedComponentIn
    (mem_connectedComponentIn hxS)
  apply Subset.trans _ hsub
  intro y hy
  refine ⟨connectedComponentIn_subset Sᶜ x hy, fun he => ?_⟩
  exact hu ((connectedComponentIn_eq hy).symm ▸ he.2)

private theorem uniformly_bounded {S : Set Plane} (hS : IsCompact S) (f : Plane ≃ₜ Plane)
    (shrink : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (⇑f)^[n] '' S ⊆ Metric.ball 0 ε) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ n : ℕ, (⇑f)^[n] '' S ⊆ Metric.closedBall 0 r := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (shrink 1 zero_lt_one)
  have bounded : ∀ n : ℕ, ∃ R : ℝ, ∀ x ∈ (⇑f)^[n] '' S, ‖x‖ ≤ R := fun n =>
    (hS.image (f.continuous.iterate n)).isBounded.exists_norm_le
  choose R hR using bounded
  let r := 1 + ∑ n ∈ Finset.range N, |R n|
  have hr : 1 ≤ r := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨r, zero_le_one.trans hr, ?_⟩
  intro n x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hn : N ≤ n
  · have := hN n hn hx
    exact ((by simpa only [Metric.mem_ball, dist_zero_right] using this : ‖x‖ < 1).le.trans hr)
  · exact (hR n x hx).trans ((le_abs_self _).trans ((Finset.single_le_sum
      (fun i _ => abs_nonneg (R i)) (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))).trans
      (le_add_of_nonneg_left zero_le_one)))

theorem main : H1 → H2 → OMA.R_mo_168550_R1.H1 := by
  intro anchors separation f g hf hfi hg _ hcomm hf0 hg0 hgid hdet hlinear
    S hS hS0 hfixed hnest hshrink c hc hc0 hcsub inward
  have hSc : IsCompact S := by
    obtain ⟨γ,hγ,_,rfl⟩ := hS
    exact isCompact_range hγ
  have hcc : IsCompact c := by
    obtain ⟨γ,hγ,_,rfl⟩ := hc
    exact isCompact_range hγ
  have hcconn : IsConnected c := by
    obtain ⟨γ,hγ,_,rfl⟩ := hc
    exact isConnected_range hγ
  let D := closure (connectedComponentIn cᶜ (0 : Plane))
  have hD : D ⊆ S ∪ inside S := outer_region hSc (hcsub.trans sdiff_subset) hc0
  have hgD : MapsTo g D D := fun x hx =>
    subset_closure (trapping_of_image_subset_component hcc hcconn g hg0 hc0 inward (mem_image_of_mem _ hx))
  obtain ⟨r,hr,ball⟩ := uniformly_bounded hSc f hshrink
  have hball {x : Plane} (hx : x ∈ S ∪ inside S) (n : ℕ) : (⇑f)^[n] x ∈ Metric.closedBall 0 r :=
    iterate_region_in_ball f hr (ball n) hx
  have hcontract (x : Plane) (hx : x ∈ D) : Tendsto (fun n : ℕ => (⇑f)^[n] x) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hshrink (ε / 2) (half_pos hε)] with n hn
    have hb := iterate_region_in_ball f (half_pos hε).le (hn.trans Metric.ball_subset_closedBall) (hD hx)
    exact (Metric.mem_closedBall.mp hb).trans_lt (half_lt_self hε)
  obtain ⟨q,hq,hq₁,anchor⟩ := anchors f hf hfi hf0 hdet hlinear S hS hS0 hnest hshrink
  obtain ⟨A,hA⟩ := separation f hf hfi hf0 hdet hlinear S hS hS0 hnest hshrink q hq hq₁
  have hfd := hf.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have hfid := hfi.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have hg₁ := hg.of_le (show (1 : WithTop ℕ∞) ≤ 2 by decide)
  obtain ⟨L, hL⟩ := hg₁.contDiffOn.exists_lipschitzOnWith (by decide) (convex_closedBall _ _)
    (isCompact_closedBall (0 : Plane) r)
  have hj := absJac_pos_of_inverse f hfd hfid
  have hdet₁ : ContDiff ℝ 1 (fun x => (fderiv ℝ (⇑f) x).det) :=
    smooth_det.comp (hf.fderiv_right (m := 1) (by decide))
  have hlog : ContDiff ℝ 1 (fun x => Real.log (absJac f x)) := by
    simp only [absJac, Real.log_abs]
    exact hdet₁.log (fun x => abs_pos.mp (hj x))
  obtain ⟨M, hM⟩ := hlog.contDiffOn.exists_lipschitzOnWith (by decide) (convex_closedBall _ _)
    (isCompact_closedBall (0 : Plane) r)
  have hunit : absJac g 0 = 1 := by
    rw [absJac, hgid]
    change |LinearMap.det (LinearMap.id : Plane →ₗ[ℝ] Plane)| = 1
    rw [LinearMap.det_id, abs_one]
  refine no_inward_jordan_curve_of_bounded_distortion hc f g hg0 hcomm hc0 hfd hg₁
    hunit hcontract (Real.exp_pos (-(M : ℝ) * A)) (absJac_iterate_pos f hfd hfid) ?_ inward
  intro n m x hx
  obtain ⟨y,hy,C,hC,close⟩ := anchor x (hD hx)
  have horb (i k : ℕ) : (⇑f)^[i] ((⇑g)^[k] x) ∈ Metric.closedBall 0 r :=
    hball (hD (hgD.iterate k hx)) i
  have fiber := common_anchor hcomm hL horb (hball (Or.inl hy)) (hfixed y hy) hC close m
  have total := hA x (hD hx) ((⇑g)^[m] x) (hD (hgD.iterate m hx)) fiber
  have initial (z : Plane) : absJac ((⇑f)^[0]) z = 1 := by
    rw [Function.iterate_zero, absJac, fderiv_id]
    change |LinearMap.det (LinearMap.id : Plane →ₗ[ℝ] Plane)| = 1
    rw [LinearMap.det_id, abs_one]
  have step (i : ℕ) (z : Plane) : absJac ((⇑f)^[i+1]) z = absJac f ((⇑f)^[i] z) * absJac ((⇑f)^[i]) z := by
    rw [Function.iterate_succ', absJac_comp (hfd _) (hfd.iterate i _)]
  exact distortion_of_fiber (J := fun i => absJac ((⇑f)^[i])) hj initial step hM hq.le hq₁ (hball (hD hx))
    (fun i => horb i m) total fiber n

end

end OMA.R_mo_168550_R1_H1_R1
