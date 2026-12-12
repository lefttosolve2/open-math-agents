import OMAStatements.S_mo_283672

/-!
Source https://mathoverflow.net/questions/283672 (C. Dubussy).
Lozio

The normal cone remembers exactly the maximizing directions in every
support function. Thickening K within O gives uniform exponential decay
on its normal cone and hence the zero value at the compactifying point.
The resulting norm identity allows a Hahn-Banach extension without loss.
-/

open Filter Topology Function Set TopologicalSpace OMA.S_mo_283672
open scoped Distributions RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {O K : Set V}

omit [FiniteDimensional ℝ V] in
private lemma closed_normals (hK : Body O K) : IsClosed (normals K) := by
  have he : normals K = {p : V × V | p.2 ∈ K} ∩
      ⋂ ξ ∈ K, {p : V × V | ⟪ξ,p.1⟫ ≤ ⟪p.2,p.1⟫} := by
    ext p
    simp [normals]
  rw [he]
  refine (hK.2.1.isClosed.preimage continuous_snd).inter
    (isClosed_iInter fun ξ => isClosed_iInter fun _ => ?_)
  exact isClosed_le (continuous_const.inner continuous_fst)
    (continuous_snd.inner continuous_fst)

private lemma escape (hK : Body O K) :
    Tendsto (fun p : ↥(normals K) => ‖p.val.1‖) (coclosedCompact _) atTop := by
  rw [coclosedCompact_eq_cocompact]
  refine tendsto_atTop.2 ?_
  intro R
  apply mem_cocompact.mpr
  refine ⟨_, (closed_normals hK).isClosedEmbedding_subtypeVal.isCompact_preimage
    ((isCompact_closedBall (0 : V) R).prod hK.2.1), ?_⟩
  intro p hp
  change R ≤ ‖p.val.1‖
  by_contra! h
  apply hp
  exact ⟨by simpa [Metric.mem_closedBall] using h.le,p.property.1⟩

omit [FiniteDimensional ℝ V] in
private lemma shifted (x ξ : V) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η ∈ Metric.closedBall ξ δ, ⟪η,x⟫ = ⟪ξ,x⟫ + δ * ‖x‖ := by
  by_cases hx : x = 0
  · exact ⟨ξ, Metric.mem_closedBall_self hδ.le,by simp [hx]⟩
  have hn := norm_pos_iff.mpr hx
  refine ⟨ξ + (δ / ‖x‖) • x, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
  · rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp

private lemma decay (hO : IsOpen O) (hK : Body O K) (f : ↥(H O)) (i : ℕ) :
    Tendsto (fun p : ↥(normals K) =>
      Real.exp ⟪p.val.2,p.val.1⟫ • iteratedFDeriv ℝ i f.val p.val.1)
      (coclosedCompact _) (𝓝 0) := by
  obtain ⟨δ,hδ,hs⟩ := hK.2.1.exists_cthickening_subset_open hO hK.2.2.2
  have hD : Body O (Metric.cthickening δ K) :=
    ⟨hK.1.mono (Metric.self_subset_cthickening K),hK.2.1.cthickening,
      hK.2.2.1.cthickening δ,hs⟩
  obtain ⟨M,hM,h⟩ := f.property.2 _ hD i
  have ht := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((escape hK).const_mul_atTop hδ))).mul_const M
  rw [zero_mul] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun p => norm_nonneg _) ?_
  intro p
  obtain ⟨η,hη,he⟩ := shifted p.val.1 p.val.2 δ hδ
  specialize h η (Metric.closedBall_subset_cthickening p.property.1 δ hη) p.val.1
  rw [he, Real.exp_add, mul_comm (Real.exp _), mul_assoc] at h
  change ‖Real.exp ⟪p.val.2,p.val.1⟫ • _‖ ≤ Real.exp (-(δ * ‖p.val.1‖)) * M
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_neg,
    le_inv_mul_iff₀ (Real.exp_pos _)]
  exact h

private noncomputable def lifted (hO : IsOpen O) (hK : Body O K)
    (n : ℕ) (f : ↥(H O)) : Sections K n :=
  OnePoint.continuousMapMk
    ⟨fun p i => Real.exp ⟪p.val.2,p.val.1⟫ • iteratedFDeriv ℝ i.val f.val p.val.1,
      continuous_pi fun i =>
        ((continuous_subtype_val.snd.inner continuous_subtype_val.fst).rexp).smul
          (((f.property.1 i.val).continuous_iteratedFDeriv le_rfl).comp
            continuous_subtype_val.fst)⟩
    0 (tendsto_pi_nhds.mpr fun i => decay hO hK f i.val)

private noncomputable def liftLM (hO : IsOpen O) (hK : Body O K)
    (n : ℕ) : ↥(H O) →ₗ[ℝ] Sections K n where
  toFun := lifted hO hK n
  map_add' f g := by
    apply ContinuousMap.ext
    rw [OnePoint.forall]
    refine ⟨(zero_add 0).symm,?_⟩
    intro p
    funext i
    change Real.exp ⟪p.val.2,p.val.1⟫ • iteratedFDeriv ℝ i.val (f.val + g.val) p.val.1 =
      Real.exp ⟪p.val.2,p.val.1⟫ • iteratedFDeriv ℝ i.val f.val p.val.1 +
      Real.exp ⟪p.val.2,p.val.1⟫ • iteratedFDeriv ℝ i.val g.val p.val.1
    rw [iteratedFDeriv_add (f.property.1 i.val) (g.property.1 i.val), Pi.add_apply, smul_add]
  map_smul' c f := by
    apply ContinuousMap.ext
    rw [OnePoint.forall]
    refine ⟨(smul_zero c).symm,?_⟩
    intro p
    funext i
    change Real.exp ⟪p.val.2,p.val.1⟫ • iteratedFDeriv ℝ i.val (c • f.val) p.val.1 =
      c • Real.exp ⟪p.val.2,p.val.1⟫ • iteratedFDeriv ℝ i.val f.val p.val.1
    rw [iteratedFDeriv_const_smul_apply (f.property.1 i.val).contDiffAt, smul_comm]

private lemma lift_eq (hO : IsOpen O) (hK : Body O K) (n : ℕ) (f : ↥(H O)) :
    Lift K n f.val (liftLM hO hK n f) := ⟨rfl,fun _ _ => rfl⟩

omit [FiniteDimensional ℝ V] in
private lemma unique_lift {n : ℕ} {f : V → ℝ} {g h : Sections K n}
    (hg : Lift K n f g) (hh : Lift K n f h) : g = h := by
  apply ContinuousMap.ext
  rw [OnePoint.forall]
  exact ⟨hg.1.trans hh.1.symm,fun p => funext fun i => (hg.2 p i).trans (hh.2 p i).symm⟩

omit [FiniteDimensional ℝ V] in
private lemma identity (hK : Body O K) {n : ℕ} {f : V → ℝ} {g : Sections K n}
    (hg : Lift K n f g) (M : ℝ) (hM : 0 ≤ M) :
    ‖g‖ ≤ M ↔ ∀ i ≤ n, Bound K i f M := by
  rw [ContinuousMap.norm_le _ hM, OnePoint.forall]
  constructor
  · rintro ⟨_,hu⟩ i hi ξ hξ x
    obtain ⟨η,hη,he⟩ := hK.2.1.exists_isMaxOn hK.1
      (f := fun z => ⟪z,x⟫) (continuous_id.inner continuous_const).continuousOn
    let p : ↥(normals K) := ⟨(x,η), hη, fun z hz => he hz⟩
    have hb := (pi_norm_le_iff_of_nonneg hM).mp (hu p) ⟨i,Nat.lt_succ_of_le hi⟩
    rw [hg.2, norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le] at hb
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (he hξ)) (norm_nonneg _)).trans hb
  · intro h
    refine ⟨by rw [hg.1,norm_zero]; exact hM,fun p => ?_⟩
    refine (pi_norm_le_iff_of_nonneg hM).mpr fun i => ?_
    rw [hg.2, norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact h i.val (Nat.le_of_lt_succ i.isLt) _ p.property.1 _

omit [FiniteDimensional ℝ V] in
private lemma ordinary (f : Tests V) : (f : V → ℝ) ∈ H O := by
  refine ⟨fun i => (f.hasCompactSupport.toSchwartzMap f.contDiff).smooth i,?_⟩
  intro K hK i
  have hd : Continuous (iteratedFDeriv ℝ i f) :=
    (f.hasCompactSupport.toSchwartzMap f.contDiff).smooth i |>.continuous_iteratedFDeriv le_rfl
  have hc : Continuous (fun p : V × V =>
      Real.exp ⟪p.1,p.2⟫ * ‖iteratedFDeriv ℝ i f p.2‖) :=
    (continuous_fst.inner continuous_snd).rexp.mul (hd.comp continuous_snd).norm
  obtain ⟨M,hM⟩ := (hK.2.1.prod f.hasCompactSupport).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro ξ hξ x
  by_cases hx : x ∈ tsupport (f : V → ℝ)
  · exact (Real.le_norm_self _).trans ((hM (ξ,x) ⟨hξ,hx⟩).trans (le_max_left _ _))
  · have hh : x ∉ tsupport (iteratedFDeriv ℝ i f) :=
      fun h => hx (tsupport_iteratedFDeriv_subset i h)
    have hz : iteratedFDeriv ℝ i f x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hh).eq_of_nhds
    rw [hz,norm_zero,mul_zero]
    exact le_max_right _ _

omit [FiniteDimensional ℝ V] in
private lemma transfer {A B : Type} [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (G : A →ₗ[ℝ] B) (hi : Injective G)
    (L : A →ₗ[ℝ] ℝ) (C : ℝ) (hC : 0 ≤ C) :
    (∀ a, ‖L a‖ ≤ C * ‖G a‖) ↔
      ∃ U : B →L[ℝ] ℝ, (∀ g, ‖U g‖ ≤ C * ‖g‖) ∧ ∀ a, L a = U (G a) := by
  constructor
  · intro h
    let e := LinearEquiv.ofInjective G hi
    let P := L.comp e.symm.toLinearMap
    have hp (x : LinearMap.range G) : ‖P x‖ ≤ C * ‖x‖ := by
      obtain ⟨a,rfl⟩ := e.surjective x
      change ‖L (e.symm (e a))‖ ≤ C * ‖G a‖
      rw [e.symm_apply_apply]
      exact h a
    obtain ⟨U,hU,hu⟩ := exists_extension_norm_eq _ (P.mkContinuous C hp)
    have hu' := hu.trans_le ((P.mkContinuous C hp).opNorm_le_bound hC hp)
    refine ⟨U,fun g => (U.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hu' (norm_nonneg g)),fun a => ?_⟩
    change L a = U (e a).val
    rw [hU]
    change L a = L (e.symm (e a))
    rw [e.symm_apply_apply]
  · rintro ⟨U,hU,he⟩ a
    rw [he]
    exact hU _

private lemma ub {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (U : B →L[ℝ] ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖U x‖ ≤ C * ‖x‖ :=
  ⟨‖U‖,norm_nonneg _,U.le_opNorm⟩

private lemma inj (hO : IsOpen O) (hK : Body O K) (n : ℕ) :
    Injective (liftLM hO hK n) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hb := (identity hK (lift_eq hO hK n f) 0 le_rfl).mp (by
    rw [hf]
    exact le_of_eq (norm_zero (E := Sections K n)))
  obtain ⟨ξ,hξ⟩ := hK.1
  apply Subtype.ext
  funext x
  have h := hb 0 (Nat.zero_le _) ξ hξ x
  rw [norm_iteratedFDeriv_zero] at h
  exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h (Real.exp_pos _))
    (norm_nonneg _))


private lemma hull (hO : IsOpen O) (ho : Convex ℝ O) {K J : Set V}
    (hK : Body O K) (hJ : Body O J) :
    ∃ B, Body O B ∧ K ⊆ B ∧ J ⊆ B := by
  obtain ⟨s,hs,hs'⟩ := hK.2.2.1.exists_subset_interior_convexHull_finset_of_isCompact
    hK.2.1 (hO.mem_nhdsSet.mpr hK.2.2.2)
  obtain ⟨t,ht,ht'⟩ := hJ.2.2.1.exists_subset_interior_convexHull_finset_of_isCompact
    hJ.2.1 (hO.mem_nhdsSet.mpr hJ.2.2.2)
  let A := (s : Set V) ∪ (t : Set V)
  have he : A ⊆ O :=
    union_subset ((subset_convexHull ℝ _).trans hs') ((subset_convexHull ℝ _).trans ht')
  have hk : K ⊆ convexHull ℝ A := (hs.trans interior_subset).trans
    (convexHull_mono (subset_union_left (s := (s : Set V)) (t := (t : Set V))))
  have hj : J ⊆ convexHull ℝ A := (ht.trans interior_subset).trans
    (convexHull_mono (subset_union_right (s := (s : Set V)) (t := (t : Set V))))
  exact ⟨_,⟨hK.1.mono hk, (s.finite_toSet.union t.finite_toSet).isCompact_convexHull ℝ,
    convex_convexHull ℝ A, convexHull_min he ho⟩, hk, hj⟩

private lemma basis (hO : IsOpen O) (ho : Convex ℝ O) (hne : O.Nonempty) :
    (zeroFilter O).HasBasis (fun _ : Index O => True) (ball O) := by
  obtain ⟨z,hz⟩ := hne
  have : Nonempty (Index O) :=
    ⟨⟨({z},0,1),⟨singleton_nonempty _,isCompact_singleton,convex_singleton _,
      singleton_subset_iff.mpr hz⟩,zero_lt_one⟩⟩
  apply Filter.hasBasis_iInf_principal
  intro p q
  obtain ⟨B,hB,hp,hq⟩ := hull hO ho p.property.1 q.property.1
  let r : Index O := ⟨(B,max p.val.2.1 q.val.2.1,min p.val.2.2 q.val.2.2),
    hB, lt_min p.property.2 q.property.2⟩
  refine ⟨r,?_,?_⟩
  · intro f hf i hi ξ hξ x
    exact (hf i (hi.trans (le_max_left _ _)) ξ (hp hξ) x).trans (min_le_left _ _)
  · intro f hf i hi ξ hξ x
    exact (hf i (hi.trans (le_max_right _ _)) ξ (hq hξ) x).trans (min_le_right _ _)

private lemma characterization (hO : IsOpen O) (ho : Convex ℝ O) (hne : O.Nonempty)
    (L : ↥(H O) →ₗ[ℝ] ℝ) :
    OnScale O L ↔ ∃ K, Body O K ∧ ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ (f : ↥(H O)) (M : ℝ), 0 ≤ M → (∀ i ≤ n, Bound K i f.val M) → ‖L f‖ ≤ C * M := by
  rw [OnScale, Metric.tendsto_nhds]
  constructor
  · intro h
    obtain ⟨⟨⟨K,n,δ⟩,hK,hδ⟩,_,hh⟩ :=
      (basis hO ho hne).eventually_iff.mp (h 1 zero_lt_one)
    refine ⟨K,hK,n,δ⁻¹,by positivity,?_⟩
    intro f M hM h
    rw [le_inv_mul_iff₀ hδ]
    by_contra! hlt
    have hl : 0 < ‖L f‖ := pos_of_mul_pos_right (hM.trans_lt hlt) hδ.le
    have hm : ‖L f‖⁻¹ * M < δ := (inv_mul_lt_iff₀ hl).mpr (by rwa [mul_comm])
    have hb : ∀ i ≤ n, Bound K i (‖L f‖⁻¹ • f.val) δ := by
      intro i hi ξ hξ x
      rw [iteratedFDeriv_const_smul_apply (f.property.1 i).contDiffAt, norm_smul,
        Real.norm_of_nonneg (by positivity), mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (h i hi ξ hξ x) (by positivity)).trans hm.le
    have hh' := hh (x := ‖L f‖⁻¹ • f) hb
    rw [dist_zero_right, map_smul, norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hl.ne'] at hh'
    exact lt_irrefl _ hh'
  · rintro ⟨K,hK,n,C,hC,h⟩ ε hε
    let δ := ε / (C+1)
    have hδ : 0 < δ := by unfold δ; positivity
    refine (basis hO ho hne).eventually_iff.mpr ⟨⟨(K,n,δ),hK,hδ⟩,trivial,?_⟩
    intro f hf
    rw [dist_zero_right]
    refine (h f δ hδ.le hf).trans_lt ?_
    have he : δ * (C + 1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith

set_option maxHeartbeats 600000 in
private lemma exact_bound (hO : IsOpen O) (K : Set V) (hK : Body O K)
    (n : ℕ) (C : ℝ) (hC : 0 ≤ C) (L : ↥(H O) →ₗ[ℝ] ℝ) :
    (∀ (f : ↥(H O)) (M : ℝ), 0 ≤ M → (∀ i ≤ n, Bound K i f.val M) → ‖L f‖ ≤ C*M) ↔
      ∃ U : Sections K n →L[ℝ] ℝ, (∀ g, ‖U g‖ ≤ C * ‖g‖) ∧
        ∀ f : ↥(H O), ∃ g, Lift K n f.val g ∧ L f = U g := by
  constructor
  · intro h
    have hm (f : ↥(H O)) : ‖L f‖ ≤ C * ‖liftLM hO hK n f‖ :=
      h f _ (norm_nonneg (liftLM hO hK n f)) ((identity hK (lift_eq hO hK n f) _
        (norm_nonneg (liftLM hO hK n f))).mp le_rfl)
    have he := (transfer (A := ↥(H O)) (B := Sections K n)
      (liftLM hO hK n) (inj hO hK n) L C hC).mp
    obtain ⟨U,hU,hu⟩ := he (fun f => hm f)
    exact ⟨U,hU,fun f => ⟨_,lift_eq hO hK n f,hu f⟩⟩
  · rintro ⟨U,hu,hU⟩ f M hM h
    obtain ⟨g,hg,he⟩ := hU f
    rw [he]
    exact (hu g).trans (mul_le_mul_of_nonneg_left ((identity hK hg M hM).mpr h) hC)

private lemma on_scale (hO : IsOpen O) (ho : Convex ℝ O) (hne : O.Nonempty)
    (L : ↥(H O) →ₗ[ℝ] ℝ) :
    OnScale O L ↔
      ∃ K, Body O K ∧ (∃ s : Finset V, K = convexHull ℝ (s : Set V)) ∧
        ∃ (n : ℕ) (U : Sections K n →L[ℝ] ℝ),
        ∀ f : ↥(H O), ∃ g, Lift K n f.val g ∧ L f = U g := by
  rw [characterization hO ho hne]
  constructor
  · rintro ⟨K,hK,n,C,hC,h⟩
    obtain ⟨s,hs,hs'⟩ := hK.2.2.1.exists_subset_interior_convexHull_finset_of_isCompact
      hK.2.1 (hO.mem_nhdsSet.mpr hK.2.2.2)
    let B := convexHull ℝ (s : Set V)
    have hKB : K ⊆ B := hs.trans interior_subset
    have hB : Body O B := ⟨hK.1.mono hKB, s.finite_toSet.isCompact_convexHull ℝ,
      convex_convexHull ℝ _, hs'⟩
    obtain ⟨U,_,hU⟩ := (exact_bound hO B hB n C hC L).mp
      (fun f M hM hb => h f M hM fun i hi ξ hξ => hb i hi ξ (hKB hξ))
    exact ⟨B,hB,⟨s,rfl⟩,n,U,hU⟩
  · rintro ⟨K,hK,hpoly,n,U,hU⟩
    obtain ⟨C,hC,hu⟩ := ub (B := Sections K n) U
    refine ⟨K,hK,n,C,hC,?_⟩
    intro f M hM h
    obtain ⟨g,hg,he⟩ := hU f
    rw [he]
    exact (hu g).trans (mul_le_mul_of_nonneg_left ((identity hK hg M hM).mpr h) hC)

theorem OMA.solution : type_of% @OMA.S_mo_283672.main := by
  intro V _ _ _ O hO ho hne
  refine ⟨exact_bound hO,on_scale hO ho hne,?_⟩
  intro T
  constructor
  · rintro ⟨L,hL,h⟩
    obtain ⟨K,hK,hpoly,n,U,hU⟩ := (on_scale hO ho hne L).mp hL
    refine ⟨K,hK,hpoly,n,U,?_⟩
    intro f
    obtain ⟨hf,he⟩ := h f
    obtain ⟨g,hg,he'⟩ := hU ⟨f,hf⟩
    exact ⟨g,hg,he.trans he'⟩
  · rintro ⟨K,hK,hpoly,n,U,hU⟩
    let L := U.toLinearMap.comp (liftLM hO hK n)
    have hL : OnScale O L := (on_scale hO ho hne L).mpr
      ⟨K,hK,hpoly,n,U,fun f => ⟨_,lift_eq hO hK n f,rfl⟩⟩
    refine ⟨L,hL,?_⟩
    intro f
    obtain ⟨g,hg,he⟩ := hU f
    have hf := ordinary (O := O) f
    refine ⟨hf,he.trans ?_⟩
    exact congrArg U (unique_lift hg (lift_eq hO hK n ⟨f,hf⟩))

