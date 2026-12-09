import OMAStatements.S_mo_382825

/- Crux: For every compact metrizable abelian topological group G of exponent zero,
every open set U containing 1 and every real ε > 0, there exists a continuous
homomorphism χ : G →* Circle such that for every z : Circle there exists u ∈ U
with dist z (χ u) < ε. -/

open Set Filter TopologicalSpace
open scoped Pointwise Topology ENNReal InnerProductSpace

namespace OMA

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace.MetrizableSpace G]

private theorem exponentZero_ne_discrete (hexp : Monoid.exponent G = 0) :
    ¬ DiscreteTopology G := by
  intro h
  letI := h
  letI : Finite G := finite_of_compact_of_discrete
  have hd := Group.exponent_dvd_nat_card (G := G)
  rw [hexp, zero_dvd_iff] at hd
  exact Nat.card_pos.ne' hd

private theorem open_preperfect (hexp : Monoid.exponent G = 0) {U : Set G}
    (hU : IsOpen U) : Preperfect U := by
  intro x hx
  change AccPt x (𝓟 U)
  rw [accPt_principal_iff_clusterPt, clusterPt_principal_iff]
  intro W hW
  have hxW : x ∈ interior W := mem_interior_iff_mem_nhds.mpr hW
  suffices hh : (interior W ∩ (U \ {x})).Nonempty by
    exact hh.mono (inter_subset_inter_left _ interior_subset)
  by_contra! h
  have heq : U ∩ interior W = {x} := by
    ext y
    constructor
    · rintro ⟨hyU, hyW⟩
      by_contra hne
      have hy : y ∈ interior W ∩ (U \ {x}) := ⟨hyW, hyU, hne⟩
      simpa [h] using hy
    · rintro (rfl : y = x)
      exact ⟨hx, hxW⟩
  have hs : IsOpen ({x} : Set G) := heq ▸ hU.inter isOpen_interior
  apply exponentZero_ne_discrete hexp
  rw [discreteTopology_iff_isOpen_singleton]
  intro y
  simpa using isOpenMap_mul_left (y * x⁻¹) _ hs

private def core (G : Type) [CommGroup G] [TopologicalSpace G] :
    Set (NonemptyCompacts G) :=
  {K | (∃ U : Set G, IsOpen U ∧ (K : Set G) = closure U ∧ Subgroup.closure U = ⊤)}

private theorem open_inside {X : Type} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) : IsOpen {K : NonemptyCompacts X | (K : Set X) ⊆ U} := by
  have hb := NonemptyCompacts.isTopologicalBasis (α := X)
  apply hb.isOpen
  refine ⟨{U}, ⟨Set.finite_singleton U, singleton_nonempty U, ?_⟩, ?_⟩
  · simpa
  ext K
  simp only [mem_setOf_eq, sUnion_singleton, mem_singleton_iff, forall_eq]
  exact ⟨fun h => h.1, fun h => ⟨h, by simpa [inter_eq_left.mpr h] using K.nonempty⟩⟩

private theorem open_hits {X : Type} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) : IsOpen {K : NonemptyCompacts X | ((K : Set X) ∩ U).Nonempty} := by
  have hb := NonemptyCompacts.isTopologicalBasis (α := X)
  apply hb.isOpen
  refine ⟨{U, univ}, ⟨(Set.finite_singleton _).insert _, ⟨U, by simp⟩, ?_⟩, ?_⟩
  · intro V hV
    rcases (show V = U ∨ V = univ by simpa using hV) with rfl | rfl
    · exact hU
    · exact isOpen_univ
  ext K
  simp [K.nonempty]

private theorem span_hits_open {U : Set G} (hU : IsOpen U) :
    IsOpen {K : NonemptyCompacts G |
      (((Subgroup.closure (K : Set G) : Subgroup G) : Set G) ∩ U).Nonempty} := by
  rw [isOpen_iff_mem_nhds]
  rintro K ⟨x, hx, hxU⟩
  suffices hh : ∀ (V : Set G), IsOpen V → x ∈ V →
      ∀ᶠ L : NonemptyCompacts G in 𝓝 K,
        (((Subgroup.closure (L : Set G) : Subgroup G) : Set G) ∩ V).Nonempty by
    exact hh U hU hxU
  clear hxU hU U
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
      intro V hV hxV
      filter_upwards [(open_hits hV).mem_nhds (show ((K : Set G) ∩ V).Nonempty from
        ⟨x, hx, hxV⟩)] with L hL
      obtain ⟨y, hy, hyV⟩ := hL
      exact ⟨y, Subgroup.subset_closure hy, hyV⟩
  | one =>
      intro V hV h1
      exact Eventually.of_forall fun L => ⟨1, (Subgroup.closure (L : Set G)).one_mem, h1⟩
  | mul x y hx hy ihx ihy =>
      intro V hV hxy
      obtain ⟨A, hA, B, hB, hab⟩ := mem_nhds_prod_iff.mp
        (continuous_mul.continuousAt.preimage_mem_nhds (hV.mem_nhds hxy))
      filter_upwards [ihx (interior A) isOpen_interior (mem_interior_iff_mem_nhds.mpr hA),
        ihy (interior B) isOpen_interior (mem_interior_iff_mem_nhds.mpr hB)] with L hL hL'
      obtain ⟨a, ha, haA⟩ := hL
      obtain ⟨b, hb, hbB⟩ := hL'
      have hmem : (a, b) ∈ (fun p : G × G => p.1 * p.2) ⁻¹' V :=
        hab (show (a, b) ∈ A ×ˢ B from ⟨interior_subset haA, interior_subset hbB⟩)
      exact ⟨a * b, Subgroup.mul_mem _ ha hb, hmem⟩
  | inv x hx ih =>
      intro V hV hxV
      filter_upwards [ih ((fun g : G => g⁻¹) ⁻¹' V) (hV.preimage continuous_inv) hxV] with L hL
      obtain ⟨a, ha, haV⟩ := hL
      exact ⟨a⁻¹, Subgroup.inv_mem _ ha, haV⟩

private theorem finite_coset_cover (H : Subgroup G) (hH : IsOpen (H : Set G))
    (U : Set G) :
    ∃ F : Finset U, closure U ⊆ ⋃ a ∈ F, (fun x => (a : G) * x) '' (H : Set G) := by
  apply isClosed_closure.isCompact.elim_finite_subcover
  · intro a
    exact isOpenMap_mul_left (a : G) _ hH
  · intro x hx
    have hxo : IsOpen ((fun y => x * y) '' (H : Set G)) := isOpenMap_mul_left x _ hH
    obtain ⟨a, ⟨⟨b, hb, rfl⟩, ha⟩⟩ := mem_closure_iff.mp hx _ hxo
      ⟨1, H.one_mem, mul_one x⟩
    exact mem_iUnion.mpr ⟨⟨x * b, ha⟩, b⁻¹, H.inv_mem hb, by simp⟩

private theorem span_top_of_cosets {H : Subgroup G} {U S : Set G}
    (hU : Subgroup.closure U = ⊤) (hH : H ≤ Subgroup.closure S)
    {F : Finset U}
    (hcover : closure U ⊆ ⋃ a ∈ F, (fun x => (a : G) * x) '' (H : Set G))
    (hhit : ∀ a ∈ F, ((fun x => (a : G) * x) '' (H : Set G) ∩ S).Nonempty) :
    Subgroup.closure S = ⊤ := by
  apply top_unique
  rw [← hU, Subgroup.closure_le]
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_iUnion₂.mp (hcover (subset_closure hx))
  obtain ⟨_, ⟨c, hc, rfl⟩, hac⟩ := hhit a ha
  have ham : (a : G) ∈ Subgroup.closure S := by
    simpa using (Subgroup.closure S).mul_mem (Subgroup.subset_closure hac)
      ((Subgroup.closure S).inv_mem (hH hc))
  exact (Subgroup.closure S).mul_mem ham (hH hb)

private theorem shrink_generating {S : Set G} (hS : IsOpen S) (hne : S.Nonempty)
    (hgen : Subgroup.closure S = ⊤) {B : Set G} (hB : B.Finite) (hBS : B ⊆ S) :
    ∃ T : Set G, IsOpen T ∧ B ⊆ T ∧ closure T ⊆ S ∧ Subgroup.closure T = ⊤ := by
  classical
  obtain ⟨b, hb⟩ := hne
  obtain ⟨P, hP, hbP, hPS⟩ := (isCompact_singleton (x := b)).exists_isOpen_closure_subset
    (hS.mem_nhdsSet.mpr (singleton_subset_iff.mpr hb))
  let H := Subgroup.closure P
  have hH : IsOpen (H : Set G) := H.isOpen_of_mem_nhds
    (mem_of_superset (hP.mem_nhds (hbP (mem_singleton b))) Subgroup.subset_closure)
  obtain ⟨F, hF⟩ := finite_coset_cover H hH S
  let E : Set G := (fun a : S => (a : G)) '' (F : Set S) ∪ B
  have hES : E ⊆ S := union_subset
    (by rintro _ ⟨a, _, rfl⟩; exact a.property) hBS
  have hEc : IsCompact E := ((F.finite_toSet.image _).union hB).isCompact
  obtain ⟨T, hT, hET, hTS⟩ := (isClosed_closure.isCompact.union hEc :
    IsCompact (closure P ∪ E)).exists_isOpen_closure_subset
      (hS.mem_nhdsSet.mpr (union_subset hPS hES))
  refine ⟨T, hT, fun x hx => hET (Or.inr (Or.inr hx)), hTS, ?_⟩
  refine span_top_of_cosets hgen (Subgroup.closure_mono
    (fun x hx => hET (Or.inl (subset_closure hx)))) hF ?_
  intro a ha
  refine ⟨a, ⟨1, H.one_mem, mul_one _⟩, hET (Or.inr (Or.inl ?_))⟩
  exact ⟨a, ha, rfl⟩

private theorem circle_dist_mul (a b c : Circle) : dist (a * c) (b * c) = dist a b := by
  change dist ((a * c : Circle) : ℂ) ((b * c : Circle) : ℂ) = dist (a : ℂ) (b : ℂ)
  simp only [Complex.dist_eq, Circle.coe_mul, ← sub_mul, norm_mul, Circle.norm_coe, mul_one]

open MeasureTheory InnerProductSpace in
set_option maxHeartbeats 800000 in
private theorem character_separates_one {g : G} (hg : g ≠ 1) :
    ∃ χ : G →* Circle, Continuous χ ∧ χ g ≠ 1 := by
  classical
  letI : MetricSpace G := metrizableSpaceMetric G
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  letI : μ.IsHaarMeasure := by dsimp [μ]; infer_instance
  let E := Lp ℂ 2 μ
  let A := E →L[ℂ] E
  let mp (x : G) := measurePreserving_mul_right μ x
  let L (x : G) : E →ₗᵢ[ℂ] E := Lp.compMeasurePreservingₗᵢ ℂ (fun y => y * x) (mp x)
  let ρ : G →* A :=
    { toFun := fun x => (L x).toContinuousLinearMap
      map_one' := by
        apply ContinuousLinearMap.ext
        intro v
        change Lp.compMeasurePreserving (fun y : G => y * 1) (mp 1) v = v
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving v (mp 1)] with y hy
        simpa only [Function.comp_apply, mul_one] using hy
      map_mul' := by
        intro x y
        apply ContinuousLinearMap.ext
        intro v
        change Lp.compMeasurePreserving (fun z => z * (x * y)) (mp (x * y)) v =
          Lp.compMeasurePreserving (fun z => z * x) (mp x)
            (Lp.compMeasurePreserving (fun z => z * y) (mp y) v)
        simpa only [Function.comp_def, mul_assoc] using
          (Lp.compMeasurePreserving_comp_apply v (mp y) (mp x)) }
  have hρ (v : E) : Continuous fun x : G => ρ x v := by
    let F (x : G) : C(G, G) := ⟨fun y => y * x, continuous_mul_right x⟩
    have hF : Continuous F := ContinuousMap.continuous_of_continuous_uncurry F
      (continuous_snd.mul continuous_fst)
    exact continuous_const.compMeasurePreservingLp hF mp (by norm_num)
  have hstar (x : G) : star (ρ x) = ρ x⁻¹ := by
    apply ContinuousLinearMap.ext
    intro u
    apply ext_inner_right ℂ
    intro v
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    have h := (L x).inner_map_map (ρ x⁻¹ u) v
    change ⟪ρ x (ρ x⁻¹ u), ρ x v⟫_ℂ = _ at h
    rw [← ContinuousLinearMap.mul_apply, ← map_mul, mul_inv_cancel, map_one] at h
    exact h
  let f : C(G, ℂ) := ⟨fun x => (dist x 1 : ℂ), Complex.continuous_ofReal.comp
    (continuous_id.dist continuous_const)⟩
  let v : E := ContinuousMap.toLp 2 μ ℂ f
  -- This vector detects the displacement by g.
  let w : E := ρ g⁻¹ v - v
  have hw : w ≠ 0 := by
    intro hw
    have he : ρ g⁻¹ v = v := sub_eq_zero.mp hw
    let F : C(G, G) := ⟨fun x => x * g⁻¹, continuous_mul_right _⟩
    have htrans : ρ g⁻¹ v = ContinuousMap.toLp 2 μ ℂ (f.comp F) := by
      apply Lp.ext
      exact (Lp.coeFn_compMeasurePreserving v (mp g⁻¹)).trans
        (((mp g⁻¹).quasiMeasurePreserving.ae_eq (ContinuousMap.coeFn_toLp μ f)).trans
          (ContinuousMap.coeFn_toLp μ (f.comp F)).symm)
    rw [htrans] at he
    have he' := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ he
    have h := DFunLike.congr_fun he' 1
    change ((dist (1 * g⁻¹) 1 : ℝ) : ℂ) = ((dist (1 : G) 1 : ℝ) : ℂ) at h
    have h' := Complex.ofReal_injective h
    simp only [one_mul, dist_self, dist_eq_zero, inv_eq_one] at h'
    exact hg h'
  let R (u v : E) : A := rankOne ℂ u v
  have hR {X : Type} [TopologicalSpace X] {a b : X → E}
      (ha : Continuous a) (hb : Continuous b) : Continuous fun x => R (a x) (b x) := by
    change Continuous fun x => ContinuousLinearMap.smulRightL ℂ E E (innerSL ℂ (b x)) (a x)
    exact ((ContinuousLinearMap.smulRightL ℂ E E).continuous.comp
      ((innerSL ℂ).continuous.comp hb)).clm_apply ha
  let r (x : G) := R (ρ x w) (ρ x w)
  have hr : Continuous r := hR (hρ w) (hρ w)
  have hri : Integrable r μ := hr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- The Haar average commutes with translation and has a norm-continuous orbit.
  let T : A := ∫ x, r x ∂μ
  have hTstar : star T = T := by
    let adj : A →L⋆[ℂ] A := ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
    have hσ (c : ℝ) (z : ℂ) : star (c • z) = c • star z := by
      simp [Complex.real_smul, star_mul, mul_comm]
    change adj (∫ x, r x ∂μ) = T
    rw [← adj.integral_comp_commSL hσ hri]
    exact integral_congr_ae (Eventually.of_forall fun x => adjoint_rankOne _ _)
  have hleft (x : G) : ρ x * T = ∫ y, R (ρ (x * y) w) (ρ y w) ∂μ := by
    change (ContinuousLinearMap.mul ℂ A (ρ x)) (∫ y, r y ∂μ) = _
    rw [← ContinuousLinearMap.integral_comp_comm _ hri]
    apply integral_congr_ae
    filter_upwards with y
    apply ContinuousLinearMap.ext
    intro u
    simp [R, r, rankOne_apply, map_mul, ContinuousLinearMap.mul_apply]
  have hright (x : G) : T * ρ x = ∫ y, R (ρ y w) (ρ (x⁻¹ * y) w) ∂μ := by
    change ((ContinuousLinearMap.mul ℂ A).flip (ρ x)) (∫ y, r y ∂μ) = _
    rw [← ContinuousLinearMap.integral_comp_comm _ hri]
    apply integral_congr_ae
    filter_upwards with y
    change rankOne ℂ (ρ y w) (ρ y w) ∘L ρ x = rankOne ℂ (ρ y w) (ρ (x⁻¹ * y) w)
    rw [rankOne_comp, ← ContinuousLinearMap.star_eq_adjoint, hstar, map_mul]
    rfl
  have hcomm (x : G) : ρ x * T = T * ρ x := by
    rw [hleft, hright]
    rw [← integral_mul_left_eq_self (fun y => R (ρ y w) (ρ (x⁻¹ * y) w)) x]
    simp [← mul_assoc]
  have hTc : Continuous fun x => ρ x * T := by
    simp_rw [hleft]
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := μ)
        (f := fun x y => R (ρ (x * y) w) (ρ y w))
        (hR ((hρ w).comp (continuous_fst.mul continuous_snd)) ((hρ w).comp continuous_snd))
        (isCompact_univ : IsCompact (univ : Set G)))
  have hTpos : ⟪w, T w⟫_ℂ ≠ 0 := by
    intro hz
    let J : A →L[ℂ] ℂ := (innerSL ℂ w).comp (ContinuousLinearMap.apply ℂ E w)
    have hJ : J T = ∫ x, J (r x) ∂μ := (J.integral_comp_comm hri).symm
    have hzero : (∫ x, J (r x) ∂μ) = 0 := hJ ▸ hz
    have hreal : (∫ x, ‖⟪w, ρ x w⟫_ℂ‖ ^ 2 ∂μ) = 0 := by
      have hh := congrArg Complex.re hzero
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (J.integrable_comp hri)] at hh
      change (∫ x, (J (r x)).re ∂μ) = 0 at hh
      rw [← hh]
      apply integral_congr_ae
      filter_upwards with x
      change ‖⟪w, ρ x w⟫_ℂ‖ ^ 2 = (⟪w, r x w⟫_ℂ).re
      rw [show r x w = ⟪ρ x w, w⟫_ℂ • ρ x w from rankOne_apply .., inner_smul_right,
        ← inner_conj_symm w (ρ x w), Complex.mul_conj]
      simpa only [Complex.norm_conj, Complex.ofReal_re] using
        (Complex.sq_norm ⟪ρ x w, w⟫_ℂ)
    have hc : Continuous fun x => ‖⟪w, ρ x w⟫_ℂ‖ ^ 2 :=
      (continuous_const.inner (hρ w)).norm.pow 2
    have hzeroae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x => sq_nonneg ‖⟪w, ρ x w⟫_ℂ‖)
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hreal
    have hzeroeq := Measure.eq_of_ae_eq hzeroae hc continuous_const
    have hs := congrFun hzeroeq 1
    simp only [map_one, ContinuousLinearMap.one_apply, Pi.zero_apply] at hs
    exact (inner_self_ne_zero.mpr hw) (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hs))
  have hnonzero : (ρ g - 1) * T ≠ 0 := by
    intro hz
    apply hTpos
    have he : w = (ρ g - 1).adjoint v := by
      change ρ g⁻¹ v - v = (ρ g - 1).adjoint v
      rw [← ContinuousLinearMap.star_eq_adjoint, star_sub, hstar, star_one]
      rfl
    nth_rewrite 1 [he]
    rw [ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.mul_apply, hz]
    simp
  let s : Set A := insert T (range ρ)
  have hpair : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a := by
    rintro a (rfl | ⟨x, rfl⟩) b (rfl | ⟨y, rfl⟩)
    · rfl
    · exact (hcomm y).symm
    · exact hcomm x
    · rw [← map_mul, mul_comm x y, map_mul]
  have hsstar : ∀ a ∈ s, star a ∈ s := by
    rintro a (rfl | ⟨x, rfl⟩)
    · exact Or.inl hTstar
    · exact Or.inr ⟨x⁻¹, (hstar x).symm⟩
  let S := StarAlgebra.adjoin ℂ s
  letI : CommRing S := StarAlgebra.adjoinCommRingOfComm ℂ hpair
    (fun a ha b hb => hpair a ha _ (hsstar b hb))
  let B := S.topologicalClosure
  letI : CommRing B := S.commRingTopologicalClosure mul_comm
  letI : IsClosed (B : Set A) := S.isClosed_topologicalClosure
  letI : CStarAlgebra B := StarSubalgebra.cstarAlgebra B
  letI : CommCStarAlgebra B := {
    mul_comm := mul_comm }
  let a (x : G) : B :=
    ⟨ρ x, S.le_topologicalClosure (StarAlgebra.subset_adjoin ℂ s (Or.inr ⟨x, rfl⟩))⟩
  let t : B := ⟨T, S.le_topologicalClosure (StarAlgebra.subset_adjoin ℂ s (Or.inl rfl))⟩
  let b := (a g - 1) * t
  have hb : b ≠ 0 := fun he => hnonzero (congrArg Subtype.val he)
  have hsep : ∃ φ : WeakDual.characterSpace ℂ B, φ b ≠ 0 := by
    by_contra! h
    apply hb
    apply (gelfandTransform_isometry B).injective
    apply ContinuousMap.ext
    intro φ
    change φ b = φ 0
    exact (h φ).trans (map_zero φ).symm
  obtain ⟨φ, hφ⟩ := hsep
  have hφt : φ t ≠ 0 := by
    intro hz
    exact hφ (by simp [b, hz])
  have hnorm (x : G) : ‖φ (a x)‖ = 1 := by
    have hu : star (a x) * a x = 1 := by
      apply Subtype.ext
      change star (ρ x) * ρ x = 1
      rw [hstar, ← map_mul, inv_mul_cancel, map_one]
    have h := congrArg φ hu
    have hs : φ (star (a x)) = star (φ (a x)) := map_star φ _
    rw [map_mul, map_one, hs, mul_comm] at h
    change φ (a x) * (starRingEnd ℂ) (φ (a x)) = 1 at h
    rw [Complex.mul_conj] at h
    have hh : Complex.normSq (φ (a x)) = 1 := Complex.ofReal_injective h
    rw [← Complex.sq_norm] at hh
    nlinarith [norm_nonneg (φ (a x))]
  let χ : G →* Circle :=
    { toFun := fun x => ⟨φ (a x), mem_sphere_zero_iff_norm.mpr (hnorm x)⟩
      map_one' := Circle.coe_injective (by
        have he : a 1 = 1 := Subtype.ext (map_one ρ)
        change φ (a 1) = 1
        rw [he, map_one])
      map_mul' := fun x y => Circle.coe_injective (by
        have he : a (x * y) = a x * a y := Subtype.ext (map_mul ρ x y)
        change φ (a (x * y)) = φ (a x) * φ (a y)
        rw [he, map_mul]) }
  refine ⟨χ, ?_, ?_⟩
  · have hc : Continuous fun x => a x * t := hTc.subtype_mk _
    have hh : Continuous fun x => φ (a x * t) / φ t :=
      ((map_continuous φ).comp hc).div_const _
    have he : (fun x => φ (a x * t) / φ t) = fun x => φ (a x) := by
      funext x
      rw [map_mul, mul_div_cancel_right₀ _ hφt]
    exact (he ▸ hh).subtype_mk _
  · intro he
    have he' : φ (a g) = 1 := congrArg (fun x : Circle => (x : ℂ)) he
    exact hφ (by simp [b, he'])

private theorem local_pow_ne_one (hexp : Monoid.exponent G = 0)
    {W : Set G} (hW : IsOpen W) (h1 : 1 ∈ W) {n : ℕ} (hn : 0 < n) :
    ∃ g ∈ W, g ^ n ≠ 1 := by
  classical
  by_contra! h
  let p : G →* G := powMonoidHom n
  have hH : IsOpen (p.ker : Set G) :=
    p.ker.isOpen_of_mem_nhds (mem_of_superset (hW.mem_nhds h1) h)
  obtain ⟨F, hF⟩ := finite_coset_cover p.ker hH (univ : Set G)
  have hrange : (p.range : Set G).Finite := by
    apply (F.finite_toSet.image (fun x : (univ : Set G) => p x)).subset
    rintro y ⟨x, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_iUnion₂.mp (hF (subset_closure (mem_univ x)))
    exact ⟨a, ha, by simp [map_mul, MonoidHom.mem_ker.mp hb]⟩
  letI : Finite p.range := hrange.to_subtype
  have hd := Group.exponent_dvd_nat_card (G := p.range)
  have hp (x : G) : x ^ (n * Nat.card p.range) = 1 := by
    have hh := Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hd
      (⟨p x, ⟨x, rfl⟩⟩ : p.range)
    rw [pow_mul]
    exact congrArg (fun y : p.range => (y : G)) hh
  have he := Monoid.exponent_dvd_of_forall_pow_eq_one hp
  rw [hexp, zero_dvd_iff] at he
  exact (Nat.mul_pos hn Nat.card_pos).ne' he

private theorem circle_small_powers {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : Circle, z ∈ Metric.ball 1 r → z ≠ 1 →
      ∀ w : Circle, ∃ k : ℤ, dist w (z ^ k) < ε := by
  have he : (Circle.exp : ℝ → Circle) 0 = 1 := Circle.exp_zero
  obtain ⟨s, hs, hse⟩ := Metric.continuousAt_iff.mp
    (Circle.exp.continuous.continuousAt (x := (0 : ℝ))) ε hε
  have hopen := Circle.isOpen_centeredArc (min s Real.pi)
  have hmem : (1 : Circle) ∈ Circle.centeredArc (min s Real.pi) := by
    rw [Circle.mem_centeredArc (min_le_right _ _)]
    simpa using lt_min hs Real.pi_pos
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen 1 hmem
  refine ⟨r, hr, fun z hz hne w => ?_⟩
  let t := Complex.arg (z : ℂ)
  let u := Complex.arg (w : ℂ)
  have ht : |t| < s := ((Circle.mem_centeredArc (min_le_right _ _)).mp (hsub hz)).trans_le
    (min_le_left _ _)
  have ht0 : t ≠ 0 := by
    intro h
    have hh : Circle.exp t = z := Circle.exp_arg z
    rw [h, Circle.exp_zero] at hh
    exact hne hh.symm
  let k : ℤ := ⌊u / t⌋
  have hnonneg : 0 ≤ u / t - (k : ℝ) := sub_nonneg.mpr (Int.floor_le _)
  have hlt : u / t - (k : ℝ) < 1 := by linarith [Int.lt_floor_add_one (u / t)]
  have hsmall : |u - (k : ℝ) * t| < s := by
    have heq : u - (k : ℝ) * t = (u / t - (k : ℝ)) * t := by field_simp
    rw [heq, abs_mul, abs_of_nonneg hnonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) hlt.le).trans_lt ht
  have hzpow : z ^ k = Circle.exp ((k : ℝ) * t) := by
    rw [← Circle.exp_arg z, ← Circle.exp_zsmul, zsmul_eq_mul]
  refine ⟨k, ?_⟩
  calc
    dist w (z ^ k) =
        dist (Circle.exp (u - (k : ℝ) * t) * z ^ k) (1 * z ^ k) := by
          rw [one_mul]
          congr 1
          rw [hzpow, ← Circle.exp_add, sub_add_cancel, Circle.exp_arg]
    _ = dist (Circle.exp (u - (k : ℝ) * t)) 1 := circle_dist_mul _ _ _
    _ < ε := by
      rw [← he]
      exact hse (by simpa [Real.dist_eq] using hsmall)

private theorem localOscillation (hexp : Monoid.exponent G = 0)
    {U : Set G} (hU : IsOpen U) (h1 : 1 ∈ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ χ : G →* Circle, Continuous χ ∧
      ∀ z : Circle, ∃ u ∈ U, dist z (χ u) < ε := by
  classical
  obtain ⟨r, hr, hsmall⟩ := circle_small_powers (show 0 < ε / 2 by positivity)
  have hne : ∃ c ∈ Metric.ball (1 : Circle) r, c ≠ 1 := by
    by_contra! h
    have heq : Metric.ball (1 : Circle) r = {1} :=
      Subset.antisymm (fun x hx => mem_singleton_iff.mpr (h x hx))
        (singleton_subset_iff.mpr (Metric.mem_ball_self hr))
    have hopen : IsOpen ({1} : Set Circle) := heq ▸ Metric.isOpen_ball
    have hall : (univ : Set Circle) ⊆ ({1} : Set Circle) :=
      isPreconnected_univ.subset_left_of_subset_union hopen isClosed_singleton.isOpen_compl
        disjoint_compl_right (by simp) ⟨1, trivial, mem_singleton 1⟩
    have hh' : (-1 : Circle) = 1 := hall (mem_univ _)
    have he := congrArg (fun x : Circle => (x : ℂ)) hh'
    norm_num at he
  obtain ⟨c, hc, hc1⟩ := hne
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun k : ℤ => Metric.ball (c ^ k) (ε / 2)) (fun _ => Metric.isOpen_ball)
    (by intro z _; obtain ⟨k, hk⟩ := hsmall c hc hc1 z; exact mem_iUnion.mpr ⟨k, hk⟩)
  let T : Set Circle := ⋂ k ∈ F, {z | dist (c ^ k) (z ^ k) < ε / 2}
  have hT : IsOpen T := isOpen_biInter_finset fun k _ =>
    isOpen_lt (continuous_const.dist (continuous_zpow k)) continuous_const
  have hcT : c ∈ T := by
    simp [T, half_pos hε]
  obtain ⟨s, hs, hsT⟩ := Metric.isOpen_iff.mp hT c hcT
  obtain ⟨d, hd, hdense⟩ := circle_small_powers hs
  let W : Set G := ⋂ k ∈ F, (fun x : G => x ^ k) ⁻¹' U
  have hW : IsOpen W := isOpen_biInter_finset fun k _ => hU.preimage (continuous_zpow k)
  have h1W : 1 ∈ W := by simp [W, h1]
  obtain ⟨E, hE⟩ := isCompact_univ.elim_finite_subcover
    (fun z : Circle => Metric.ball z (d / 2)) (fun _ => Metric.isOpen_ball)
    (by intro z _; exact mem_iUnion.mpr ⟨z, Metric.mem_ball_self (half_pos hd)⟩)
  let N := E.card + 1
  obtain ⟨g, hg, hgn⟩ := local_pow_ne_one hexp hW h1W (Nat.factorial_pos N)
  obtain ⟨ψ, hψ, hψg⟩ := character_separates_one hgn
  have hp : (ψ g) ^ N.factorial ≠ 1 := by simpa using hψg
  have hordered (i j : ℕ) (hij : i < j) (hj : j < N)
      (heq : (ψ g) ^ i = (ψ g) ^ j) : False := by
    have hpow : (ψ g) ^ (j - i) = 1 := by
      apply mul_left_cancel (a := (ψ g) ^ i)
      rw [← pow_add, Nat.add_sub_of_le hij.le, mul_one, heq]
    obtain ⟨m, hm⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hij) (by omega : j - i ≤ N)
    exact hp (by rw [hm, pow_mul, hpow, one_pow])
  have hinj : (Finset.range N : Set ℕ).InjOn ((ψ g) ^ ·) := by
    intro i hi j hj hij
    rcases lt_trichotomy i j with hlt | he | hgt
    · exact (hordered i j hlt (by simpa using hj) hij).elim
    · exact he
    · exact (hordered j i hgt (by simpa using hi) hij.symm).elim
  have hball (i : ℕ) : ∃ z, z ∈ E ∧ (ψ g) ^ i ∈ Metric.ball z (d / 2) := by
    obtain ⟨z, hz, hgz⟩ := mem_iUnion₂.mp (hE (mem_univ ((ψ g) ^ i)))
    exact ⟨z, hz, hgz⟩
  choose q hq using hball
  obtain ⟨i, hi, j, hj, hij, hqeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (by simp [N] : E.card < (Finset.range N).card) (fun i _ => (hq i).1)
  let v : Circle := (ψ g) ^ i * ((ψ g) ^ j)⁻¹
  have hv1 : v ≠ 1 := by
    intro he
    apply hij (hinj hi hj ?_)
    simpa [v, mul_inv_eq_one] using he
  have hv : v ∈ Metric.ball 1 d := by
    change dist v 1 < d
    rw [← circle_dist_mul _ _ ((ψ g) ^ j)]
    simp only [v, mul_assoc, inv_mul_cancel, mul_one, one_mul]
    have ha := (hq i).2
    have hb := (hq j).2
    rw [← hqeq] at hb
    change dist ((ψ g) ^ i) (q i) < d / 2 at ha
    change dist ((ψ g) ^ j) (q i) < d / 2 at hb
    rw [dist_comm] at hb
    linarith [dist_triangle ((ψ g) ^ i) (q i) ((ψ g) ^ j)]
  obtain ⟨k, hk⟩ := hdense v hv hv1 c
  let χ : G →* Circle := (ψ ^ i * (ψ ^ j)⁻¹) ^ k
  have hχ : Continuous χ := ((hψ.pow i).mul ((hψ.pow j).inv)).zpow k
  have hχg : χ g = v ^ k := by simp [χ, v]
  have hχT : χ g ∈ T := hsT (by rw [Metric.mem_ball, dist_comm, hχg]; exact hk)
  refine ⟨χ, hχ, fun z => ?_⟩
  obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.mp (hF (mem_univ z))
  refine ⟨g ^ l, mem_iInter₂.mp hg l hl, ?_⟩
  rw [map_zpow]
  have hh : dist (c ^ l) (χ g ^ l) < ε / 2 := mem_iInter₂.mp hχT l hl
  change dist z (c ^ l) < ε / 2 at hzl
  linarith [dist_triangle z (c ^ l) (χ g ^ l)]

private theorem subgroup_of_phase_net (χ : G →* Circle) {V : Set G} (h1 : 1 ∈ V)
    {δ : ℝ} (hδ : 0 < δ) (hnet : ∀ z, ∃ v ∈ V, dist z (χ v) < δ)
    (H : Subgroup G) (hclose : ∀ a ∈ V, ∀ b ∈ V,
      dist (χ a) (χ b) < δ + δ → a⁻¹ * b ∈ H) : V ⊆ (H : Set G) := by
  let A := Metric.thickening δ (χ '' (V ∩ (H : Set G)))
  let B := Metric.thickening δ (χ '' (V \ (H : Set G)))
  have hab : Disjoint A B := by
    rw [disjoint_left]
    intro z hzA hzB
    obtain ⟨_, ⟨a, ⟨ha, haH⟩, rfl⟩, hza⟩ := Metric.mem_thickening_iff.mp hzA
    obtain ⟨_, ⟨b, ⟨hb, hbH⟩, rfl⟩, hzb⟩ := Metric.mem_thickening_iff.mp hzB
    have hh : dist (χ a) (χ b) < δ + δ := by
      rw [dist_comm] at hza
      linarith [dist_triangle (χ a) z (χ b)]
    exact hbH (by simpa using H.mul_mem haH (hclose a ha b hb hh))
  have hcover : (univ : Set Circle) ⊆ A ∪ B := by
    intro z _
    obtain ⟨v, hv, hzv⟩ := hnet z
    by_cases h : v ∈ H
    · exact Or.inl (Metric.mem_thickening_iff.mpr ⟨χ v, ⟨v, ⟨hv, h⟩, rfl⟩, hzv⟩)
    · exact Or.inr (Metric.mem_thickening_iff.mpr ⟨χ v, ⟨v, ⟨hv, h⟩, rfl⟩, hzv⟩)
  have hA : (univ : Set Circle) ⊆ A :=
    isPreconnected_univ.subset_left_of_subset_union Metric.isOpen_thickening
      Metric.isOpen_thickening hab hcover
      ⟨χ 1, trivial, Metric.mem_thickening_iff.mpr
        ⟨χ 1, ⟨1, ⟨h1, H.one_mem⟩, rfl⟩, by simpa⟩⟩
  intro v hv
  by_contra h
  exact hab.le_bot ⟨hA (mem_univ (χ v)), Metric.mem_thickening_iff.mpr
    ⟨χ v, ⟨v, ⟨hv, h⟩, rfl⟩, by simpa⟩⟩

private theorem phase_refinement (hexp : Monoid.exponent G = 0)
    {U : Set G} (hU : IsOpen U) (hne : U.Nonempty) (hgen : Subgroup.closure U = ⊤)
    {P : Set (Set G)} (hP : P.Finite) (hPo : ∀ Q ∈ P, IsOpen Q)
    (hPh : ∀ Q ∈ P, (U ∩ Q).Nonempty)
    (f : C(G, ℂ)) {ε : ℝ} (hε : 0 < ε)
    (hphase : ∀ x ∈ U, ∃ z : Circle, dist (f x) (z : ℂ) < ε / 4) :
    ∃ χ : G →* Circle, Continuous χ ∧ ∃ S : Set G,
      IsOpen S ∧ S ⊆ U ∧ Subgroup.closure S = ⊤ ∧
      (∀ Q ∈ P, (S ∩ Q).Nonempty) ∧
      (∀ x ∈ S, dist (f x) (χ x : ℂ) < ε) := by
  classical
  obtain ⟨a, ha⟩ := hne
  obtain ⟨z, hz⟩ := hphase a ha
  let O : Set G := U ∩ {x | dist (f x) (z : ℂ) < ε / 2}
  have ho : IsOpen O := hU.inter (isOpen_lt (f.continuous.dist continuous_const) continuous_const)
  have hao : a ∈ O := ⟨ha, by change dist (f a) (z : ℂ) < ε / 2; linarith⟩
  obtain ⟨V₁, hV₁, h11, hmul₁⟩ := exists_open_nhds_one_mul_subset
    ((ho.preimage (continuous_mul_left a)).mem_nhds (show a * 1 ∈ O by simpa))
  obtain ⟨V₂, hV₂, h12, hmul₂⟩ := exists_open_nhds_one_mul_subset (hV₁.mem_nhds h11)
  let V : Set G := V₂ ∩ (fun x : G => x⁻¹) ⁻¹' V₂
  have hV : IsOpen V := hV₂.inter (hV₂.preimage continuous_inv)
  have h1 : 1 ∈ V := ⟨h12, by simpa⟩
  have hv3 : ∀ p ∈ V, ∀ u ∈ V, ∀ v ∈ V, (a * p) * (u⁻¹ * v) ∈ O := by
    intro p hp u hu v hv
    rw [mul_assoc]
    exact hmul₁ (mul_mem_mul (hmul₂ (by simpa using mul_mem_mul hp.1 h12))
      (hmul₂ (mul_mem_mul hu.2 hv.1)))
  let H := Subgroup.closure V
  have hH : IsOpen (H : Set G) := H.isOpen_of_mem_nhds
    (mem_of_superset (hV.mem_nhds h1) Subgroup.subset_closure)
  obtain ⟨F, hcover⟩ := finite_coset_cover H hH U
  let p (Q : P) : G := (hPh Q Q.property).choose
  have hp (Q : P) : p Q ∈ U ∩ (Q : Set G) := (hPh Q Q.property).choose_spec
  letI : Finite P := hP.to_subtype
  let ι := (↑(F : Set U)) ⊕ P
  let A : ι → G := Sum.elim (fun i => ((i : U) : G)) p
  let R : ι → Set G := Sum.elim (fun _ => univ) Subtype.val
  have hAU (i : ι) : A i ∈ U := by
    cases i with
    | inl i => exact i.val.property
    | inr Q => exact (hp Q).1
  have hAR (i : ι) : A i ∈ R i := by
    cases i with
    | inl i => exact mem_univ _
    | inr Q => exact (hp Q).2
  have hR (i : ι) : IsOpen (R i) := by
    cases i with
    | inl i => exact isOpen_univ
    | inr Q => exact hPo Q Q.property
  choose c hc using fun i => hphase (A i) (hAU i)
  let Oi (i : ι) : Set G := U ∩ R i ∩ {x | dist (f x) (c i : ℂ) < ε / 2}
  have hOi (i : ι) : IsOpen (Oi i) := (hU.inter (hR i)).inter
    (isOpen_lt (f.continuous.dist continuous_const) continuous_const)
  have hAi (i : ι) : A i ∈ Oi i := ⟨⟨hAU i, hAR i⟩, by
    change dist (f (A i)) (c i : ℂ) < ε / 2
    linarith [hc i]⟩
  let W := V ∩ ⋂ i, (fun g => A i * g) ⁻¹' Oi i
  have hW : IsOpen W := hV.inter (isOpen_iInter_of_finite fun i =>
    (hOi i).preimage (continuous_mul_left (A i)))
  have h1W : 1 ∈ W := ⟨h1, mem_iInter.mpr fun i => by simpa using hAi i⟩
  let δ := ε / 16
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨χ, hχ, hnet⟩ := localOscillation hexp hW h1W hδ
  have hadjust (b : G) (d : Circle) : ∃ w ∈ W, dist d (χ (b * w)) < δ := by
    obtain ⟨w, hw, hd⟩ := hnet (d * (χ b)⁻¹)
    refine ⟨w, hw, ?_⟩
    rw [← circle_dist_mul _ _ (χ b)] at hd
    simpa [map_mul, mul_assoc, mul_comm, mul_left_comm] using hd
  let S := U ∩ {x | dist (f x) (χ x : ℂ) < ε}
  have hS : IsOpen S := hU.inter
    (isOpen_lt (f.continuous.dist (continuous_subtype_val.comp hχ)) continuous_const)
  have hfound (i : ι) : ∃ w ∈ V, A i * w ∈ S ∩ R i := by
    obtain ⟨w, hw, hcw⟩ := hadjust (A i) (c i)
    have hm : A i * w ∈ Oi i := mem_iInter.mp hw.2 i
    refine ⟨w, hw.1, ⟨hm.1.1, ?_⟩, hm.1.2⟩
    change dist (f (A i * w)) (χ (A i * w) : ℂ) < ε
    have ht := dist_triangle (f (A i * w)) (c i : ℂ) (χ (A i * w) : ℂ)
    have hmf : dist (f (A i * w)) (c i : ℂ) < ε / 2 := hm.2
    change dist (c i : ℂ) (χ (A i * w) : ℂ) < δ at hcw
    dsimp [δ] at hcw
    linarith
  obtain ⟨w, hw, hzw⟩ := hadjust a z
  let b := a * w
  have hb (x : G) (hxO : x ∈ O) (hxχ : dist (χ b) (χ x) < δ + δ) : x ∈ S := by
    refine ⟨hxO.1, ?_⟩
    change dist (f x) (χ x : ℂ) < ε
    have hfx : dist (f x) (z : ℂ) < ε / 2 := hxO.2
    change dist (z : ℂ) (χ b : ℂ) < δ at hzw
    change dist (χ b : ℂ) (χ x : ℂ) < δ + δ at hxχ
    dsimp [δ] at *
    linarith [dist_triangle (f x) (z : ℂ) (χ x : ℂ),
      dist_triangle (z : ℂ) (χ b : ℂ) (χ x : ℂ)]
  have hbS : b ∈ S := hb b (by simpa [b] using hv3 w hw.1 1 h1 1 h1)
    (by simpa using add_pos hδ hδ)
  have hle : H ≤ Subgroup.closure S := by
    rw [Subgroup.closure_le]
    refine subgroup_of_phase_net χ h1 hδ
      (fun z => let ⟨v, hv, hz⟩ := hnet z; ⟨v, hv.1, hz⟩) _ ?_
    intro u hu v hv huv
    have hh : dist (χ b) (χ (b * (u⁻¹ * v))) < δ + δ := by
      calc
        _ = dist (1 : Circle) (χ (u⁻¹ * v)) := by
          calc
            _ = dist (1 * χ b) (χ (u⁻¹ * v) * χ b) := by
              rw [one_mul, map_mul χ b (u⁻¹ * v)]
              exact congrArg (dist (χ b)) (mul_comm _ _)
            _ = _ := circle_dist_mul _ _ _
        _ = dist (χ u) (χ v) := by
          rw [map_mul, map_inv, ← circle_dist_mul _ _ (χ u)]
          simp [mul_assoc, mul_comm, mul_left_comm]
        _ < _ := huv
    have hx := hb _ (hv3 w hw.1 u hu v hv) hh
    have hh : b⁻¹ * (b * (u⁻¹ * v)) ∈ Subgroup.closure S :=
      (Subgroup.closure S).mul_mem
        ((Subgroup.closure S).inv_mem (Subgroup.subset_closure hbS)) (Subgroup.subset_closure hx)
    simpa [← mul_assoc] using hh
  refine ⟨χ, hχ, S, hS, inter_subset_left, span_top_of_cosets hgen hle hcover ?_, ?_, fun x hx => hx.2⟩
  · intro a ha
    obtain ⟨w, hw, hs⟩ := hfound (.inl ⟨a, ha⟩)
    exact ⟨(a : G) * w, ⟨w, Subgroup.subset_closure hw, rfl⟩, hs.1⟩
  · intro Q hQ
    obtain ⟨w, _, hs⟩ := hfound (.inr ⟨Q, hQ⟩)
    exact ⟨_, hs⟩

private def phaseBad (f : C(G, ℂ)) (ε : ℝ) : Set G :=
  {x | ε / 8 < Metric.infDist (f x) (range fun z : Circle => (z : ℂ))}

private def phaseGood (f : C(G, ℂ)) (ε : ℝ) : Set (NonemptyCompacts G) :=
  {K | ((K : Set G) ∩ phaseBad f ε).Nonempty ∨
    ∃ χ : G →* Circle, Continuous χ ∧
      ∀ x ∈ (K : Set G), dist (f x) (χ x : ℂ) < ε}

private theorem phaseBad_open (f : C(G, ℂ)) (ε : ℝ) : IsOpen (phaseBad f ε) :=
  isOpen_lt continuous_const ((Metric.continuous_infDist_pt _).comp f.continuous)

private theorem phaseGood_open (f : C(G, ℂ)) (ε : ℝ) : IsOpen (phaseGood f ε) := by
  rw [isOpen_iff_mem_nhds]
  intro K hK
  rcases hK with h | ⟨χ, hχ, hx⟩
  · exact mem_of_superset ((open_hits (phaseBad_open f ε)).mem_nhds h) (fun L hL => Or.inl hL)
  · have ho : IsOpen {x | dist (f x) (χ x : ℂ) < ε} :=
      isOpen_lt (f.continuous.dist (continuous_subtype_val.comp hχ)) continuous_const
    exact mem_of_superset ((open_inside ho).mem_nhds hx) (fun L hL => Or.inr ⟨χ, hχ, hL⟩)

private theorem phaseGood_refine (hexp : Monoid.exponent G = 0)
    (f : C(G, ℂ)) {ε : ℝ} (hε : 0 < ε) {K : NonemptyCompacts G}
    (hK : K ∈ core G) {W : Set (NonemptyCompacts G)} (hW : IsOpen W) (hKW : K ∈ W) :
    ∃ L ∈ core G, L ∈ W ∧ L ∈ phaseGood f ε := by
  classical
  by_cases hb : ((K : Set G) ∩ phaseBad f ε).Nonempty
  · exact ⟨K, hK, hKW, Or.inl hb⟩
  obtain ⟨U, hU, hKU, hgen⟩ := hK
  obtain ⟨D, ⟨P, ⟨hP, hPne, hPo⟩, rfl⟩, hDK, hDW⟩ :=
    NonemptyCompacts.isTopologicalBasis.exists_subset_of_mem_open hKW hW
  have hcov : closure U ⊆ ⋃₀ P := hKU ▸ hDK.1
  have hhit (Q : Set G) (hQ : Q ∈ P) : (U ∩ Q).Nonempty := by
    obtain ⟨x, hx, hxQ⟩ := hDK.2 Q hQ
    rw [hKU] at hx
    exact (mem_closure_iff.mp hx Q (hPo Q hQ) hxQ).mono (by intro y hy; exact ⟨hy.2, hy.1⟩)
  have hne : U.Nonempty := by
    obtain ⟨Q, hQ⟩ := hPne
    exact (hhit Q hQ).mono inter_subset_left
  have hphase (x : G) (hx : x ∈ U) : ∃ z : Circle, dist (f x) (z : ℂ) < ε / 4 := by
    have hxK : x ∈ (K : Set G) := hKU.symm ▸ subset_closure hx
    have hc : Metric.infDist (f x) (range fun z : Circle => (z : ℂ)) ≤ ε / 8 :=
      le_of_not_gt (fun hh => hb ⟨x, hxK, hh⟩)
    have hlt : Metric.infDist (f x) (range fun z : Circle => (z : ℂ)) < ε / 4 := by linarith
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := (Metric.infDist_lt_iff
      (range_nonempty (fun z : Circle => (z : ℂ)))).mp hlt
    exact ⟨z, hz⟩
  obtain ⟨χ, hχ, S, hS, hSU, hSgen, hShit, hSphase⟩ :=
    phase_refinement hexp hU hne hgen hP hPo hhit f hε hphase
  let p (Q : P) : G := (hShit Q Q.property).choose
  have hp (Q : P) : p Q ∈ S ∩ (Q : Set G) := (hShit Q Q.property).choose_spec
  letI : Finite P := hP.to_subtype
  have hSn : S.Nonempty := by
    obtain ⟨Q, hQ⟩ := hPne
    exact (hShit Q hQ).mono inter_subset_left
  obtain ⟨T, hT, hpT, hTS, hTgen⟩ := shrink_generating hS hSn hSgen
    (B := range p) (finite_range p) (by rintro _ ⟨Q, rfl⟩; exact (hp Q).1)
  have hTp (Q : P) : p Q ∈ closure T := subset_closure (hpT (mem_range_self Q))
  have hTn : (closure T).Nonempty := by
    obtain ⟨Q, hQ⟩ := hPne
    exact ⟨p ⟨Q, hQ⟩, hTp ⟨Q, hQ⟩⟩
  let L : NonemptyCompacts G := ⟨⟨closure T, isClosed_closure.isCompact⟩, hTn⟩
  refine ⟨L, ⟨T, hT, rfl, hTgen⟩, hDW ⟨hTS.trans (hSU.trans (subset_closure.trans hcov)), ?_⟩,
    Or.inr ⟨χ, hχ, fun x hx => hSphase x (hTS hx)⟩⟩
  intro Q hQ
  exact ⟨p ⟨Q, hQ⟩, hTp ⟨Q, hQ⟩, (hp ⟨Q, hQ⟩).2⟩

private theorem dense_core {D : Set (NonemptyCompacts G)}
    (h : ∀ K ∈ core G, ∀ W : Set (NonemptyCompacts G), IsOpen W → K ∈ W →
      ∃ L ∈ core G, L ∈ W ∧ L ∈ D) :
    Dense (Subtype.val ⁻¹' D : Set (closure (core G))) := by
  intro K
  rw [mem_closure_iff]
  intro W hW hKW
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hW
  obtain ⟨Q, hQV, hQc⟩ := mem_closure_iff.mp K.property V hV hKW
  obtain ⟨L, hLc, hLV, hLD⟩ := h Q hQc V hV hQV
  exact ⟨⟨L, subset_closure hLc⟩, hLV, hLD⟩

private def apart (V : Set G) : Set (NonemptyCompacts G) :=
  {K | ∃ x ∈ (K : Set G) ∩ V, ∃ y ∈ (K : Set G) ∩ V, x ≠ y}

private theorem apart_open {V : Set G} (hV : IsOpen V) : IsOpen (apart V) := by
  rw [isOpen_iff_mem_nhds]
  rintro K ⟨x, ⟨hx, hxV⟩, y, ⟨hy, hyV⟩, hxy⟩
  obtain ⟨A, hxA, hA, B, hyB, hB, hAB⟩ := exists_open_nhds_disjoint_closure hxy
  filter_upwards [(open_hits (hA.inter hV)).mem_nhds
    (show ((K : Set G) ∩ (A ∩ V)).Nonempty from ⟨x, hx, hxA, hxV⟩),
    (open_hits (hB.inter hV)).mem_nhds
    (show ((K : Set G) ∩ (B ∩ V)).Nonempty from ⟨y, hy, hyB, hyV⟩)] with L hLA hLB
  obtain ⟨u, hu, huA, huV⟩ := hLA
  obtain ⟨v, hv, hvB, hvV⟩ := hLB
  refine ⟨u, ⟨hu, huV⟩, v, ⟨hv, hvV⟩, fun heq => ?_⟩
  exact disjoint_left.mp hAB (subset_closure huA) (heq ▸ subset_closure hvB)

private theorem core_perfect (hexp : Monoid.exponent G = 0)
    {K : NonemptyCompacts G} (hK : K ∈ core G) : Perfect (K : Set G) := by
  obtain ⟨U, hU, hKU, _⟩ := hK
  exact hKU.symm ▸ (open_preperfect hexp hU).perfect_closure

private theorem perfect_apart {K : NonemptyCompacts G} (hK : Perfect (K : Set G))
    {V : Set G} (hV : IsOpen V) {x : G} (hx : x ∈ (K : Set G)) (hxV : x ∈ V) :
    K ∈ apart V := by
  have hacc := hK.2 x hx
  rw [accPt_principal_iff_clusterPt, clusterPt_principal_iff] at hacc
  obtain ⟨y, hyV, hyK, hne⟩ := hacc V (hV.mem_nhds hxV)
  exact ⟨x, ⟨hx, hxV⟩, y, ⟨hyK, hyV⟩, fun h => hne (mem_singleton_iff.mpr h.symm)⟩

private theorem core_univ :
    (⟨⟨univ, isCompact_univ⟩, univ_nonempty⟩ : NonemptyCompacts G) ∈ core G :=
  ⟨univ, isOpen_univ, closure_univ.symm, Subgroup.closure_univ⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_382825.main := by
  classical
  intro G _ _ _ _ _ hexp
  letI : MetricSpace G := metrizableSpaceMetric G
  let X := closure (OMA.core G)
  letI : IsClosed X := isClosed_closure
  letI : CompleteSpace X := IsClosed.completeSpace_coe
  letI : Nonempty X := ⟨⟨_, subset_closure OMA.core_univ⟩⟩
  let B := countableBasis G
  have hB := isBasis_countableBasis G
  letI : Countable B := (countable_countableBasis G).to_subtype
  let B₁ := {U : B // (U : Set G).Nonempty}
  let B₂ := {p : B × B // closure (p.1 : Set G) ⊆ (p.2 : Set G)}
  let η (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hη (n : ℕ) : 0 < η n := by dsimp [η]; positivity
  let f : ℕ → C(G, ℂ) := denseSeq _
  have hf : DenseRange f := denseRange_denseSeq _
  let D (i : (ℕ × ℕ) ⊕ B₁ ⊕ B₂) : Set (NonemptyCompacts G) :=
    match i with
    | .inl (m, n) => OMA.phaseGood (f m) (η n)
    | .inr (.inl U) => {K | (((Subgroup.closure (K : Set G) : Subgroup G) : Set G) ∩
        (U.val : Set G)).Nonempty}
    | .inr (.inr p) => {K | (K : Set G) ⊆ (closure (p.val.1 : Set G))ᶜ} ∪
        OMA.apart (p.val.2 : Set G)
  have hDo (i) : IsOpen (D i) := by
    rcases i with ⟨m, n⟩ | U | p
    · exact OMA.phaseGood_open _ _
    · exact OMA.span_hits_open (hB.isOpen U.val.property)
    · exact (OMA.open_inside isClosed_closure.isOpen_compl).union
        (OMA.apart_open (hB.isOpen p.val.2.property))
  have hDd (i) : Dense (Subtype.val ⁻¹' D i : Set X) := by
    apply OMA.dense_core
    intro K hK W hW hKW
    rcases i with ⟨m, n⟩ | U | p
    · exact OMA.phaseGood_refine hexp (f m) (hη n) hK hW hKW
    · refine ⟨K, hK, hKW, ?_⟩
      obtain ⟨O, _, hKO, hO⟩ := hK
      have hgen : Subgroup.closure (K : Set G) = ⊤ := top_unique
        (hO ▸ Subgroup.closure_mono (hKO ▸ subset_closure))
      obtain ⟨x, hx⟩ := U.property
      exact ⟨x, hgen.symm ▸ Subgroup.mem_top x, hx⟩
    · refine ⟨K, hK, hKW, ?_⟩
      by_cases hk : (K : Set G) ⊆ (closure (p.val.1 : Set G))ᶜ
      · exact Or.inl hk
      · obtain ⟨x, hx, hx'⟩ := not_subset.mp hk
        exact Or.inr (OMA.perfect_apart (OMA.core_perfect hexp hK)
          (hB.isOpen p.val.2.property) hx (p.property (not_not.mp hx')))
  obtain ⟨K, hK⟩ := (dense_iInter_of_isOpen
    (fun i => (hDo i).preimage continuous_subtype_val) hDd).nonempty
  have hKD (i) : K.val ∈ D i := mem_iInter.mp hK i
  refine ⟨(K.val : Set G), ⟨K.val.isCompact.isClosed, ?_⟩, ?_, ?_⟩
  · intro x hx
    rw [accPt_principal_iff_clusterPt, clusterPt_principal_iff]
    intro U hU
    obtain ⟨V, hV, hxV, hVU⟩ := hB.mem_nhds_iff.mp hU
    obtain ⟨W, hW, hxW, hWV⟩ := (isCompact_singleton (x := x)).exists_isOpen_closure_subset
      ((hB.isOpen hV).mem_nhdsSet.mpr (singleton_subset_iff.mpr hxV))
    obtain ⟨A, hA, hxA, hAW⟩ := hB.exists_subset_of_mem_open (hxW (mem_singleton x)) hW
    let p : B₂ := ⟨(⟨A, hA⟩, ⟨V, hV⟩), (closure_mono hAW).trans hWV⟩
    rcases hKD (.inr (.inr p)) with h | ⟨y, ⟨hy, hyV⟩, z, ⟨hz, hzV⟩, hyz⟩
    · exact False.elim ((h hx) (subset_closure hxA))
    · by_cases hxy : y = x
      · exact ⟨z, hVU hzV, hz, by simpa [hxy, eq_comm] using hyz⟩
      · exact ⟨y, hVU hyV, hy, hxy⟩
  · intro g hg ε hε
    obtain ⟨g₀, hg₀⟩ := ContinuousMap.exists_extension
      K.val.isCompact.isClosed.isClosedEmbedding_subtypeVal
      (⟨fun x => (g x : ℂ), continuous_subtype_val.comp hg⟩ : C((K.val : Set G), ℂ))
    have hg₀x (x : (K.val : Set G)) : g₀ x = (g x : ℂ) :=
      DFunLike.congr_fun hg₀ x
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by linarith)
    have hn' : η n < ε / 2 := by simpa [η] using hn
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Metric.mem_closure_iff.mp (hf g₀)
      (η n / 8) (by linarith [hη n])
    have hm' (x : G) : dist (f m x) (g₀ x) < η n / 8 := by
      calc
        dist (f m x) (g₀ x) = ‖(f m - g₀) x‖ := by simp [Complex.dist_eq]
        _ ≤ ‖f m - g₀‖ := ContinuousMap.norm_coe_le_norm _ _
        _ = dist g₀ (f m) := by rw [dist_comm, dist_eq_norm]
        _ < η n / 8 := hm
    rcases hKD (.inl (m, n)) with ⟨x, hx, hbad⟩ | ⟨χ, hχ, hc⟩
    · have hle := Metric.infDist_le_dist_of_mem
        (x := f m x) (mem_range_self (f := fun z : Circle => (z : ℂ)) (g ⟨x, hx⟩))
      have hh := hm' x
      rw [hg₀x ⟨x, hx⟩] at hh
      change η n / 8 < Metric.infDist (f m x) _ at hbad
      linarith
    · refine ⟨χ, hχ, fun x => ?_⟩
      rw [← Complex.dist_eq]
      have h₁ := hm' x
      rw [hg₀x x] at h₁
      rw [dist_comm] at h₁
      linarith [dist_triangle (g x : ℂ) (f m x) (χ x : ℂ), hc x x.property]
  · rw [dense_iff_inter_open]
    intro U hU hne
    obtain ⟨x, hx⟩ := hne
    obtain ⟨V, hV, hxV, hVU⟩ := hB.exists_subset_of_mem_open hx hU
    obtain ⟨y, hy, hyV⟩ := hKD (.inr (.inl ⟨⟨V, hV⟩, x, hxV⟩))
    exact ⟨y, hVU hyV, hy⟩
