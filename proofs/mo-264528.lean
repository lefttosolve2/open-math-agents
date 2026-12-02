import OMAStatements.S_mo_264528

noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace OMA.S_mo_264528
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem reduce (s : Finset E) (hp : (chamber s).Nonempty) :
    ∃ r ⊆ s, chamber r = chamber s ∧ exposed r := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases H : ∃ a ∈ s, chamber (s.erase a) = chamber s
    · obtain ⟨a,ha,he⟩ := H
      obtain ⟨r,hr,hc,hf⟩ := ih _ (Finset.erase_ssubset ha) (he ▸ hp)
      exact ⟨r,hr.trans (Finset.erase_subset _ _),hc.trans he,hf⟩
    refine ⟨s,Subset.rfl,rfl,?_⟩
    intro a ha
    have hsub : ¬chamber (s.erase a) ⊆ chamber s := by
      intro h; exact H ⟨a,ha,Set.Subset.antisymm h (fun x hx b hb => hx b (Finset.mem_of_mem_erase hb))⟩
    obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp hsub
    have hz0 : ⟪a,z⟫ ≤ 0 := by
      by_contra! hg
      apply hz'; intro b hb
      by_cases he : b=a
      · simpa [he] using hg
      · exact hz b (Finset.mem_erase.mpr ⟨he,hb⟩)
    obtain ⟨p,hp⟩ := hp
    refine ⟨⟪a,p⟫ • z - ⟪a,z⟫ • p,by simp [inner_sub_right,real_inner_smul_right,mul_comm],?_⟩
    intro b hb hba
    simp only [inner_sub_right,real_inner_smul_right]
    exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hz0 (hp b hb).le)
      (mul_pos (hp a ha) (hz b (Finset.mem_erase.mpr ⟨hba,hb⟩))))

theorem recover {s t : Finset E} (hs : ∀ a ∈ s, ‖a‖=1) (ht : ∀ b ∈ t, ‖b‖=1)
    (he : exposed s) (hc : chamber s = chamber t) : s ⊆ t := by
  classical
  intro a ha
  obtain ⟨x,hx,hpos⟩ := he a ha
  have hbad : x ∉ chamber t := by rw [←hc]; exact fun h => (h a ha).ne' hx
  change ¬∀ b ∈ t, 0 < ⟪b,x⟫ at hbad
  push Not at hbad
  obtain ⟨b,hb,hbx⟩ := hbad
  by_contra hat
  have hab : a ≠ b := fun e => hat (e ▸ hb)
  have hab1 := (inner_lt_one_iff_real_of_norm_eq_one (hs a ha) (ht b hb)).mpr hab
  have ha' : 0 < ⟪a,a-b⟫ := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq,hs a ha]; linarith
  have hb' : ⟪b,a-b⟫ < 0 := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq,ht b hb,real_inner_comm a b]; linarith
  have hh : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ c ∈ s, 0 < ⟪c,x + δ • (a-b)⟫ := by
    apply (Filter.eventually_all_finset s).mpr
    intro c hc'
    by_cases hca : c = a
    · subst c
      filter_upwards [self_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ))] with δ hδ
      simpa [inner_add_right,real_inner_smul_right,hx] using mul_pos hδ ha'
    · have hlim : Continuous (fun δ : ℝ => ⟪c,x+δ • (a-b)⟫) := by fun_prop
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      apply continuousAt_const.eventually_lt hlim.continuousAt
      simpa using hpos c hc' hca
  have hδpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hd⟩ := (hδpos.and hh).exists
  have hmem : x + δ • (a-b) ∈ chamber t := hc ▸ hd
  have hh' := hmem b hb
  rw [inner_add_right,real_inner_smul_right] at hh'
  linarith [mul_neg_of_pos_of_neg hδ hb']

theorem gram_isometry {ι : Type*} [Fintype ι] [FiniteDimensional ℝ E]
    (v w : ι → E) (h : ∀ i j, ⟪v i,v j⟫ = ⟪w i,w j⟫) :
    ∃ L : E ≃ₗᵢ[ℝ] E, ∀ i, L (v i)=w i := by
  classical
  let A := Fintype.linearCombination ℝ v
  let B := Fintype.linearCombination ℝ w
  have hn (c : ι → ℝ) : ‖A c‖ = ‖B c‖ := by
    have hi : ⟪A c,A c⟫ = ⟪B c,B c⟫ := by
      simp only [A,B,Fintype.linearCombination_apply,sum_inner,inner_sum,
        real_inner_smul_left,real_inner_smul_right,h]
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hi
    nlinarith [norm_nonneg (A c),norm_nonneg (B c)]
  have ker : LinearMap.ker A ≤ LinearMap.ker B := by
    intro c hc; apply norm_eq_zero.mp; rw [←hn,LinearMap.mem_ker.mp hc,norm_zero]
  let M := ((LinearMap.ker A).liftQ B ker).comp A.quotKerEquivRange.symm.toLinearMap
  have hm (c) (hc : A c ∈ LinearMap.range A) : M ⟨A c,hc⟩=B c := by simp [M]
  have hnorm (x : LinearMap.range A) : ‖M x‖ = ‖x‖ := by
    obtain ⟨_,c,rfl⟩ := x
    exact (congrArg (fun z : E => ‖z‖) (hm c ⟨c,rfl⟩)).trans (hn c).symm
  let J : LinearMap.range A →ₗᵢ[ℝ] E := { M with norm_map' := hnorm }
  let L := LinearIsometryEquiv.ofSurjective J.extend (LinearMap.surjective_of_injective (f:=J.extend.toLinearMap) J.extend.injective)
  refine ⟨L,fun i => ?_⟩
  let c : ι → ℝ := Pi.single i 1
  have hv : A c = v i := by simp [A,c,Fintype.linearCombination_apply_single]
  have hw : B c = w i := by simp [B,c,Fintype.linearCombination_apply_single]
  rw [←hv,←hw]
  exact (J.extend_apply (⟨A c,⟨c,rfl⟩⟩ : LinearMap.range A)).trans (hm c _)

theorem transport (s : Finset E) (L : E ≃ₗᵢ[ℝ] E) :
    L '' chamber s = chamber (s.map L.toEquiv.toEmbedding) := by
  ext y
  obtain ⟨x,rfl⟩ := L.surjective y
  rw [L.injective.mem_set_image]
  change (∀ a ∈ s, 0 < ⟪a,x⟫) ↔ ∀ b ∈ s.map _, 0 < ⟪b,L x⟫
  simp only [Finset.forall_mem_map]; simp

theorem transport_exposed {s : Finset E} (hs : exposed s) (L : E ≃ₗᵢ[ℝ] E) :
    exposed (s.map L.toEquiv.toEmbedding) := by
  intro _ h
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp h
  obtain ⟨x,hx,hpos⟩ := hs a ha
  refine ⟨L x,by simpa using hx,?_⟩
  intro _ hb hne
  obtain ⟨b,hbs,rfl⟩ := Finset.mem_map.mp hb
  simpa using hpos b hbs (fun e => hne (e ▸ rfl))

theorem classify [FiniteDimensional ℝ E] (s t : Finset E)
    (hs : ∀ a ∈ s, ‖a‖=1) (ht : ∀ b ∈ t, ‖b‖=1)
    (hes : exposed s) (het : exposed t) :
    (∃ L : E ≃ₗᵢ[ℝ] E, L '' chamber s = chamber t) ↔ gramMatch s t := by
  classical
  constructor
  · rintro ⟨L,hL⟩
    rw [transport] at hL
    have hnorm : ∀ b ∈ s.map L.toEquiv.toEmbedding, ‖b‖=1 := by
      simp only [Finset.forall_mem_map]; simpa using hs
    have hwall : s.map L.toEquiv.toEmbedding = t := Finset.Subset.antisymm
      (recover hnorm ht (transport_exposed hes L) hL) (recover ht hnorm het hL.symm)
    subst t
    let e : (↥s) ≃ (↥(s.map L.toEquiv.toEmbedding)) := Finset.equivMap L.toEquiv.toEmbedding s
    exact ⟨e,fun i j => (L.inner_map_map (i:E) (j:E)).symm⟩
  · rintro ⟨e,he⟩
    obtain ⟨L,hL⟩ := gram_isometry (fun i : s => (i:E)) (fun i : s => (e i:E)) he
    refine ⟨L,(transport s L).trans ?_⟩
    congr 1
    ext b; constructor
    · intro hb
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hb
      exact hL ⟨a,ha⟩ ▸ (e ⟨a,ha⟩).property
    · intro hb
      obtain ⟨a,ha⟩ := e.surjective ⟨b,hb⟩
      exact Finset.mem_map.mpr ⟨a,a.property,(hL a).trans (congrArg Subtype.val ha)⟩

theorem slice_exposed (s : Finset E) (p : E) (hs : ∀ a ∈ s, ‖a‖=1)
    (hp : ∀ a ∈ s, ⟪a,p⟫=1) : exposed s := by
  intro a ha
  refine ⟨p-a,?_,?_⟩
  · rw [inner_sub_right,hp a ha,real_inner_self_eq_norm_sq,hs a ha]; norm_num
  · intro b hb hne
    rw [inner_sub_right,hp b hb]
    linarith [(inner_lt_one_iff_real_of_norm_eq_one (hs b hb) (hs a ha)).mpr hne]

theorem chamber_open (s : Finset E) : IsOpen (chamber s) := by
  classical
  rw [show chamber s = ⋂ a ∈ s, {x : E | 0 < ⟪a,x⟫} by ext; simp [chamber]]
  exact s.finite_toSet.isOpen_biInter fun a _ => isOpen_lt continuous_const (by fun_prop)

theorem scale_mem {s : Finset E} {x : E} (hx : x ∈ chamber s) {r : ℝ} (hr : 0<r) :
    r • x ∈ chamber s := by
  intro a ha; rw [real_inner_smul_right]; exact mul_pos hr (hx a ha)

theorem untranslated {s t : Finset E} (d : E)
    (h : ∀ x ∈ chamber s, x+d ∈ chamber t) : chamber s ⊆ chamber t := by
  intro x hx
  have hc : Continuous (fun δ : ℝ => x-δ • d) := by fun_prop
  have hlim : ∀ᶠ δ : ℝ in 𝓝[>] 0, x-δ • d ∈ chamber s := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact hc.continuousAt.eventually ((chamber_open s).mem_nhds (by simpa using hx))
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hmem⟩ := (hp.and hlim).exists
  have hg := scale_mem (h _ (scale_mem hmem (inv_pos.mpr hδ))) hδ
  simpa [smul_add,smul_sub,smul_smul,hδ.ne'] using hg

theorem affine_classify [FiniteDimensional ℝ E] (s t : Finset E)
    (hs : ∀ a ∈ s, ‖a‖=1) (ht : ∀ b ∈ t, ‖b‖=1)
    (hes : exposed s) (het : exposed t) :
    (∃ (L : E ≃ₗᵢ[ℝ] E) (d : E), (fun x => L x + d) '' chamber s = chamber t) ↔
      gramMatch s t := by
  rw [←classify s t hs ht hes het]
  constructor
  · rintro ⟨L,d,hL⟩
    let r := s.map L.toEquiv.toEmbedding
    have he : (fun x => x+d) '' chamber r = chamber t := by
      rw [show chamber r = L '' chamber s from (transport s L).symm,Set.image_image]
      exact hL
    refine ⟨L,(transport s L).trans (Set.Subset.antisymm (untranslated d ?_) (untranslated (-d) ?_))⟩
    · intro x hx; exact he ▸ Set.mem_image_of_mem _ hx
    · intro y hy; rw [←he] at hy
      obtain ⟨x,hx,rfl⟩ := hy
      simpa using hx
  · rintro ⟨L,hL⟩; exact ⟨L,0,by simpa using hL⟩

theorem equal_sum_example :
    (∀ i, ∑ j, rowsA j i = ∑ j, rowsB j i) ∧
    dotRow (rowsA 0) (rowsA 2) ≠ 0 ∧
    (∀ i j, i ≠ j → dotRow (rowsB i) (rowsB j) = 0) := by decide

end OMA.S_mo_264528

open OMA.S_mo_264528 in
theorem OMA.solution : type_of% @OMA.S_mo_264528.main := by
  intro E _ _ _
  exact ⟨reduce, fun _ _ hs ht he hf hc => Finset.Subset.antisymm (recover hs ht he hc)
    (recover ht hs hf hc.symm), affine_classify, slice_exposed, equal_sum_example⟩
