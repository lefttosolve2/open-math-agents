import OMAStatements.S_mo_76989

namespace OMA.DisproofHelpers

open OMA.S_mo_76989 Set Topology

def halfBall : Set Spatial := {x ∈ kleinBall | x 0 ≤ 0}

instance : Group Unit where
  mul _ _ := ()
  one := ()
  inv _ := ()
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel _ := rfl

instance : MulAction Unit halfBall where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance : ContinuousConstSMul Unit halfBall where
  continuous_const_smul _ := continuous_id

instance : IsCancelSMul Unit halfBall where
  left_cancel' _ _ _ h := h
  right_cancel' _ _ _ _ := rfl

instance : ProperlyDiscontinuousSMul Unit halfBall where
  finite_disjoint_inter_image _ _ := Set.toFinite _

lemma isOpen_kleinBall : IsOpen kleinBall := by
  refine isOpen_lt continuous_const ?_
  unfold lorentzForm
  fun_prop

lemma convex_kleinBall : Convex ℝ kleinBall := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  simp only [kleinBall, lorentzForm, mem_ofPred_eq, one_pow, sub_pos,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  have hsq : ∑ i : Fin 3, (a * x i + b * y i) ^ 2 ≤
      a * ∑ i : Fin 3, x i ^ 2 + b * ∑ i : Fin 3, y i ^ 2 := by
    calc ∑ i : Fin 3, (a * x i + b * y i) ^ 2
        = ∑ i : Fin 3, (a ^ 2 * x i ^ 2 + b ^ 2 * y i ^ 2 + a * b * (2 * x i * y i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_; ring
      _ ≤ ∑ i : Fin 3, (a ^ 2 * x i ^ 2 + b ^ 2 * y i ^ 2 + a * b * (x i ^ 2 + y i ^ 2)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : 2 * x i * y i ≤ x i ^ 2 + y i ^ 2 := two_mul_le_add_sq (x i) (y i)
            nlinarith [mul_nonneg ha.le hb.le]
      _ = (a + b) * (a * ∑ i : Fin 3, x i ^ 2 + b * ∑ i : Fin 3, y i ^ 2) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      _ = a * ∑ i : Fin 3, x i ^ 2 + b * ∑ i : Fin 3, y i ^ 2 := by rw [hab, one_mul]
  have hlt : a * ∑ i : Fin 3, x i ^ 2 + b * ∑ i : Fin 3, y i ^ 2 < 1 := by
    have h1 : a * ∑ i : Fin 3, x i ^ 2 < a * 1 := mul_lt_mul_of_pos_left hx ha
    have h2 : b * ∑ i : Fin 3, y i ^ 2 < b * 1 := mul_lt_mul_of_pos_left hy hb
    linarith
  exact hsq.trans_lt hlt

lemma convex_halfBall : Convex ℝ halfBall := by
  refine convex_kleinBall.inter ?_
  intro x hx y hy a b ha hb _
  change (a • x + b • y) 0 ≤ 0
  change x 0 ≤ 0 at hx
  change y 0 ≤ 0 at hy
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith

lemma zero_mem_halfBall : (0 : Spatial) ∈ halfBall := by
  refine ⟨?_, by simp⟩
  simp [kleinBall, lorentzForm]

lemma interior_halfBall_eq : interior halfBall = kleinBall ∩ {x : Spatial | x 0 < 0} := by
  refine Subset.antisymm ?_ (interior_maximal (fun x hx => ⟨hx.1, hx.2.le⟩)
    (isOpen_kleinBall.inter (isOpen_lt (continuous_apply (0 : Fin 3)) continuous_const)))
  intro x hx
  have hxD : x ∈ halfBall := interior_subset hx
  refine ⟨hxD.1, lt_of_le_of_ne hxD.2 ?_⟩
  intro hx0
  obtain ⟨U, hUD, hUopen, hxU⟩ := mem_interior.mp hx
  have hcont : Continuous (fun t : ℝ => fun i : Fin 3 => if i = 0 then x 0 + t else x i) := by
    refine continuous_pi fun i => ?_
    by_cases hi : i = 0 <;> simp [hi] <;> continuity
  have ht0 : Filter.Tendsto (fun t : ℝ => fun i : Fin 3 => if i = 0 then x 0 + t else x i)
      (nhds 0) (nhds x) := by
    have hlim := hcont.continuousAt (x := (0 : ℝ)) |>.tendsto
    have hxeq : (fun i : Fin 3 => if i = 0 then x 0 + 0 else x i) = x := by
      ext i; by_cases hi : i = 0 <;> simp [hi]
    rwa [hxeq] at hlim
  have hmem : ∀ᶠ t in nhds (0 : ℝ), (fun i : Fin 3 => if i = 0 then x 0 + t else x i) ∈ U :=
    ht0.eventually (hUopen.mem_nhds hxU)
  rw [Metric.eventually_nhds_iff] at hmem
  obtain ⟨ε, hε, hball⟩ := hmem
  have hdist : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  have h1 : (fun i : Fin 3 => if i = 0 then x 0 + ε / 2 else x i) ∈ halfBall :=
    hUD (hball hdist)
  have h2 := h1.2
  simp [hx0] at h2
  linarith

lemma isGeodesicRegion_halfBall : IsGeodesicRegion halfBall := by
  refine ⟨fun _ hx => hx.1, ?_, convex_halfBall, ?_, ?_⟩
  · have hset : (Subtype.val ⁻¹' halfBall : Set kleinBall) = {x : kleinBall | (x : Spatial) 0 ≤ 0} := by
      ext x
      simp [halfBall]
    rw [hset]
    exact isClosed_le ((continuous_apply (0 : Fin 3) : Continuous (fun x : Spatial => x 0)).comp
      continuous_subtype_val) (continuous_const : Continuous fun _ : kleinBall => (0 : ℝ))
  · refine ⟨fun i => if i = 0 then -1/2 else 0, ?_⟩
    rw [interior_halfBall_eq]
    refine ⟨?_, by norm_num⟩
    simp [kleinBall, lorentzForm, Fin.sum_univ_three]
    norm_num
  · intro x ⟨hxD, hxfr⟩
    have hx0 : x 0 = 0 := by
      refine le_antisymm hxD.2 (not_lt.mp fun hlt => hxfr.2 ?_)
      rw [interior_halfBall_eq]
      exact ⟨hxD.1, hlt⟩
    refine ⟨LinearMap.proj 0, ?_, kleinBall, isOpen_kleinBall, hxD.1, ?_⟩
    · intro h0
      have := LinearMap.congr_fun h0 (fun _ => 1)
      simp at this
    · ext y
      simp [halfBall, hx0]

lemma isHyperbolicAction_halfBall : IsHyperbolicAction halfBall Unit := by
  refine ⟨1, fun _ _ => rfl, fun _ _ hv _ => hv, fun _ x => ?_⟩
  ext i
  simp [projectivize]

lemma quotientBoundary_halfBall_nonempty : (quotientBoundary halfBall Unit).Nonempty := by
  refine ⟨Quotient.mk _ ⟨0, zero_mem_halfBall⟩, ⟨0, zero_mem_halfBall⟩, ?_, rfl⟩
  refine ⟨subset_closure zero_mem_halfBall, ?_⟩
  rw [interior_halfBall_eq]
  simp

noncomputable def homeoQuotient : halfBall ≃ₜ ManifoldQuotient halfBall Unit where
  toFun := Quotient.mk _
  invFun := Quotient.lift id fun _ _ hab => by
    obtain ⟨_, hg⟩ := hab
    exact hg.symm
  left_inv _ := rfl
  right_inv q := Quotient.inductionOn q fun _ => rfl
  continuous_toFun := continuous_quotient_mk'
  continuous_invFun := continuous_id.quotient_lift _

lemma halfBall_inter_frontier_eq :
    halfBall ∩ frontier halfBall = kleinBall ∩ {x : Spatial | x 0 = 0} := by
  ext x
  constructor
  · rintro ⟨hxD, hxfr⟩
    refine ⟨hxD.1, le_antisymm hxD.2 (not_lt.mp fun hlt => hxfr.2 ?_)⟩
    rw [interior_halfBall_eq]
    exact ⟨hxD.1, hlt⟩
  · rintro ⟨hxK, hx0⟩
    have hxD : x ∈ halfBall := ⟨hxK, hx0.le⟩
    refine ⟨hxD, ⟨subset_closure hxD, ?_⟩⟩
    rw [interior_halfBall_eq]
    intro hmem
    have : x 0 < 0 := hmem.2
    linarith [show x 0 = 0 from hx0]

lemma convex_boundary : Convex ℝ (halfBall ∩ frontier halfBall) := by
  rw [halfBall_inter_frontier_eq]
  refine convex_kleinBall.inter ?_
  intro x hx y hy a b _ _ _
  change (a • x + b • y) 0 = 0
  change x 0 = 0 at hx
  change y 0 = 0 at hy
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith

end OMA.DisproofHelpers

open OMA.S_mo_76989 OMA.DisproofHelpers Set Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_76989.main) := by
  intro h
  obtain ⟨X, t, p, hconn, hsurj, hcov, _, x, hx, y, hy, hnot⟩ :=
    h halfBall Unit isGeodesicRegion_halfBall isHyperbolicAction_halfBall
      quotientBoundary_halfBall_nonempty
  let _ := t
  have : Nonempty halfBall := ⟨⟨0, zero_mem_halfBall⟩⟩
  have : ContractibleSpace halfBall := convex_halfBall.contractibleSpace ⟨0, zero_mem_halfBall⟩
  have : SimplyConnectedSpace halfBall := SimplyConnectedSpace.ofContractible halfBall
  have : LocallyPathConnectedSpace halfBall := convex_halfBall.locallyPathConnectedSpace
  obtain ⟨x₀⟩ := hconn.toNonempty
  obtain ⟨s, ⟨hs_init, hs_comp⟩, _⟩ := hcov.existsUnique_continuousMap_lifts
    ⟨homeoQuotient, homeoQuotient.continuous⟩ (homeoQuotient.symm (p x₀)) x₀ (by simp)
  let sp : X → X := fun w => s (homeoQuotient.symm (p w))
  have hsp_cont : Continuous sp :=
    s.continuous.comp (homeoQuotient.symm.continuous.comp hcov.continuous)
  have hpsp : ∀ w : X, p (sp w) = p w := fun w => by
    have := congrFun hs_comp (homeoQuotient.symm (p w))
    simpa [sp] using this
  have hs_eq : ∀ z : X, sp z = z := by
    let S : Set X := {z | sp z = z}
    have hS_open : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      intro z hz
      obtain ⟨e, hze, hep⟩ := hcov.isLocalHomeomorph z
      have hz_mem : z ∈ e.source ∩ sp ⁻¹' e.source := ⟨hze, by rw [mem_preimage, show sp z = z from hz]; exact hze⟩
      refine Filter.mem_of_superset
        ((e.open_source.inter (e.open_source.preimage hsp_cont)).mem_nhds hz_mem) ?_
      intro w ⟨hw1, hw2⟩
      apply e.injOn hw2 hw1
      rw [← hep, hpsp w]
    have hS_closed : IsClosed S := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro z hz
      have : Nonempty (p ⁻¹' {p z}) := ⟨⟨z, rfl⟩⟩
      let q := (hcov (p z)).toTrivialization
      have := (hcov (p z)).discreteTopology_fiber
      have hqz : z ∈ q.source := by
        rw [q.source_eq, mem_preimage]
        exact (hcov (p z)).mem_toTrivialization_baseSet
      have hqsz : sp z ∈ q.source := by
        rw [q.source_eq, mem_preimage, hpsp z]
        exact (hcov (p z)).mem_toTrivialization_baseSet
      have hne_snd : (q (sp z)).2 ≠ (q z).2 := by
        intro heq
        apply hz
        have hqeq : q (sp z) = q z :=
          Prod.ext (by rw [q.coe_fst hqsz, q.coe_fst hqz, hpsp z]) heq
        exact q.injOn hqsz hqz hqeq
      let U := q.source ∩ sp ⁻¹' q.source
      have hU_open : IsOpen U := q.open_source.inter (q.open_source.preimage hsp_cont)
      have hq_cont : ContinuousOn (fun w => q w) q.source :=
        q.toOpenPartialHomeomorph.continuousOn
      have hcont_snd : ContinuousOn (fun w => (q (sp w)).2) U :=
        continuous_snd.comp_continuousOn
          (hq_cont.comp (hsp_cont.continuousOn (s := U)) (fun _ hw => hw.2))
      have hcont_snd2 : ContinuousOn (fun w => (q w).2) U :=
        continuous_snd.comp_continuousOn (hq_cont.mono inter_subset_left)
      have h1_open : IsOpen (U ∩ (fun w => (q (sp w)).2) ⁻¹' {(q (sp z)).2}) :=
        hcont_snd.isOpen_inter_preimage hU_open (isOpen_discrete _)
      have h2_open : IsOpen (U ∩ (fun w => (q w).2) ⁻¹' {(q z).2}) :=
        hcont_snd2.isOpen_inter_preimage hU_open (isOpen_discrete _)
      refine Filter.mem_of_superset ((h1_open.inter h2_open).mem_nhds
        ⟨⟨⟨hqz, hqsz⟩, rfl⟩, ⟨⟨hqz, hqsz⟩, rfl⟩⟩) ?_
      intro w ⟨⟨_, hw1⟩, ⟨_, hw2⟩⟩ hweq
      simp only [mem_preimage, mem_singleton_iff] at hw1 hw2
      simp only [S, mem_ofPred_eq] at hweq
      apply hne_snd
      rw [← hw1, hweq, hw2]
    have hS_univ : S = Set.univ :=
      IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨x₀, by simpa [S, sp] using hs_init⟩
    exact fun z => by
      change z ∈ S
      rw [hS_univ]
      exact mem_univ z
  let eX : X ≃ₜ halfBall :=
    { toFun := fun w => homeoQuotient.symm (p w)
      invFun := fun d => s d
      left_inv := hs_eq
      right_inv := fun d => by
        have := congrFun hs_comp d
        simpa using homeoQuotient.symm_apply_eq.mpr this
      continuous_toFun := homeoQuotient.symm.continuous.comp hcov.continuous
      continuous_invFun := s.continuous }
  have hpre_eq : p ⁻¹' quotientBoundary halfBall Unit =
      eX ⁻¹' (Subtype.val ⁻¹' (halfBall ∩ frontier halfBall)) := by
    ext w
    simp only [mem_preimage, quotientBoundary, mem_image, mem_ofPred_eq]
    dsimp [eX]
    constructor
    · rintro ⟨d, hd, hqd⟩
      have : d = homeoQuotient.symm (p w) := by
        rw [← hqd]
        rfl
      rw [← this]
      exact ⟨d.2, hd⟩
    · rintro ⟨_, hd⟩
      refine ⟨homeoQuotient.symm (p w), hd, ?_⟩
      exact homeoQuotient.apply_symm_apply (p w)
  have hpre_preconn : IsPreconnected (p ⁻¹' quotientBoundary halfBall Unit) := by
    rw [hpre_eq, eX.isPreconnected_preimage, ← Topology.IsInducing.subtypeVal.isPreconnected_image,
      Subtype.image_preimage_coe, inter_eq_self_of_subset_right inter_subset_left]
    exact convex_boundary.isPreconnected
  rw [hpre_preconn.connectedComponentIn hx] at hnot
  exact hnot hy
