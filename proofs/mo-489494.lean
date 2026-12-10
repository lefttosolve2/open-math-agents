import OMAStatements.S_mo_489494
import Mathlib

-- Problem: mo-489494
-- Upstream: https://mathoverflow.net/questions/489494
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_489494

open OMA.S_mo_489494 Set
open Filter TopologicalSpace
variable {L : Type} [DistribLattice L] [BoundedOrder L]

theorem bo_le {a b : L} (h : a ≤ b) : basicOpen a ⊆ basicOpen b :=
  fun _ hx => PrimeFilter.upper _ hx h

theorem bo_top : basicOpen (⊤ : L) = univ := by
  ext P
  exact iff_of_true P.top_mem trivial

theorem bo_bot : basicOpen (⊥ : L) = ∅ := by
  ext P
  exact iff_of_false P.bot_not_mem (by simp)

theorem bo_inf (a b : L) : basicOpen (a ⊓ b) = basicOpen a ∩ basicOpen b := by
  ext P
  exact ⟨fun h => ⟨P.upper h inf_le_left, P.upper h inf_le_right⟩,
    fun h => P.inf_mem h.1 h.2⟩

theorem bo_sup (a b : L) : basicOpen (a ⊔ b) = basicOpen a ∪ basicOpen b := by
  ext P
  exact ⟨fun h => P.prime h, fun h => h.elim (fun ha => P.upper ha le_sup_left)
    (fun hb => P.upper hb le_sup_right)⟩

theorem bo_upper (a : L) : IsUpperSet (basicOpen a) :=
  fun _ _ h hp => h hp

theorem carrier_inj : Function.Injective (PrimeFilter.carrier (L := L)) := by
  intro p q h
  cases p
  cases q
  congr

theorem directed_glb (D : Set (PrimeFilter L)) (hne : D.Nonempty)
    (hd : DirectedOn (· ≥ ·) D) :
    ∃ P : PrimeFilter L, IsGLB D P ∧ P.carrier = {a | ∀ Q ∈ D, a ∈ Q.carrier} := by
  classical
  let P : PrimeFilter L :=
    { carrier := {a | ∀ Q ∈ D, a ∈ Q.carrier}
      top_mem := fun Q _ => Q.top_mem
      bot_not_mem := fun h => by
        obtain ⟨Q,hQ⟩ := hne
        exact Q.bot_not_mem (h Q hQ)
      upper := fun {_ _} ha hab Q hQ => Q.upper (ha Q hQ) hab
      inf_mem := fun {_ _} ha hb Q hQ => Q.inf_mem (ha Q hQ) (hb Q hQ)
      prime := by
        intro a b hab
        change (∀ Q ∈ D, a ∈ Q.carrier) ∨ (∀ Q ∈ D, b ∈ Q.carrier)
        by_contra h
        push Not at h
        obtain ⟨Q,hQ,hQa⟩ := h.1
        obtain ⟨R,hR,hRb⟩ := h.2
        obtain ⟨T,hT,htq,htr⟩ := hd Q hQ R hR
        exact (T.prime (hab T hT)).elim (fun ha => hQa (htq ha))
          (fun hb => hRb (htr hb)) }
  exact ⟨P, ⟨fun _ hQ _ ha => ha _ hQ, fun _ hQ _ ha R hR => hQ hR ha⟩, rfl⟩

theorem directed_lub (D : Set (PrimeFilter L)) (hne : D.Nonempty)
    (hd : DirectedOn (· ≤ ·) D) :
    ∃ P : PrimeFilter L, IsLUB D P ∧ P.carrier = {a | ∃ Q ∈ D, a ∈ Q.carrier} := by
  let P : PrimeFilter L :=
    { carrier := {a | ∃ Q ∈ D, a ∈ Q.carrier}
      top_mem := by
        obtain ⟨Q,hQ⟩ := hne
        exact ⟨Q,hQ,Q.top_mem⟩
      bot_not_mem := fun ⟨Q,_,h⟩ => Q.bot_not_mem h
      upper := fun {_ _} ⟨Q,hQ,ha⟩ hab => ⟨Q,hQ,Q.upper ha hab⟩
      inf_mem := by
        rintro a b ⟨Q,hQ,ha⟩ ⟨R,hR,hb⟩
        obtain ⟨T,hT,htq,htr⟩ := hd Q hQ R hR
        exact ⟨T,hT,T.inf_mem (htq ha) (htr hb)⟩
      prime := fun {_ _} ⟨Q,hQ,h⟩ => (Q.prime h).elim (fun ha => Or.inl ⟨Q,hQ,ha⟩)
        (fun hb => Or.inr ⟨Q,hQ,hb⟩) }
  exact ⟨P, ⟨fun Q hQ _ ha => ⟨Q,hQ,ha⟩, fun _ hQ _ ⟨R,hR,ha⟩ => hQ hR ha⟩, rfl⟩

theorem patch_clopen (a : L) : @IsClopen _ (patchTopology L) (basicOpen a) := by
  let := patchTopology L
  exact ⟨isOpen_compl_iff.mp (GenerateOpen.basic _ (Or.inr ⟨a,rfl⟩)),
    GenerateOpen.basic _ (Or.inl ⟨a,rfl⟩)⟩

theorem patch_compact : @CompactSpace _ (patchTopology L) := by
  let := patchTopology L
  constructor
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro F _
  let P : PrimeFilter L :=
    { carrier := {a | basicOpen a ∈ F}
      top_mem := by change basicOpen ⊤ ∈ F; rw [bo_top]; exact univ_mem
      bot_not_mem := by change basicOpen ⊥ ∉ F; rw [bo_bot]; exact Ultrafilter.empty_notMem
      upper := fun {_ _} ha hab => Filter.mem_of_superset ha (bo_le hab)
      inf_mem := by
        intro a b ha hb
        change basicOpen (a ⊓ b) ∈ F
        rw [bo_inf]
        exact inter_mem ha hb
      prime := by
        intro a b h
        change basicOpen (a ⊔ b) ∈ F at h
        rw [bo_sup, Ultrafilter.union_mem_iff] at h
        exact h }
  refine ⟨P, trivial, ?_⟩
  rw [nhds_generateFrom]
  simp only [le_iInf_iff, Filter.le_principal_iff]
  intro s hs
  obtain ⟨hP,hs⟩ := hs
  rcases hs with ⟨a,rfl⟩ | ⟨a,rfl⟩
  · exact hP
  · exact Ultrafilter.compl_mem_iff_notMem.mpr hP

theorem patch_t2 : @T2Space _ (patchTopology L) := by
  classical
  let := patchTopology L
  constructor
  intro p q hpq
  have hn : p.carrier ≠ q.carrier := fun h => hpq (carrier_inj h)
  have h : ∃ a : L, (a ∈ p.carrier ∧ a ∉ q.carrier) ∨
      (a ∈ q.carrier ∧ a ∉ p.carrier) := by
    by_contra hh
    apply hn
    ext a
    have hh' := not_exists.mp hh a
    tauto
  obtain ⟨a,ha|ha⟩ := h
  · exact ⟨basicOpen a, (basicOpen a)ᶜ, (patch_clopen a).2,
      (patch_clopen a).1.isOpen_compl, ha.1, ha.2, disjoint_compl_right⟩
  · exact ⟨(basicOpen a)ᶜ, basicOpen a, (patch_clopen a).1.isOpen_compl,
      (patch_clopen a).2, ha.2, ha.1, disjoint_compl_left⟩

theorem bo_reflect {a b : L} (h : basicOpen a ⊆ basicOpen b) : a ≤ b := by
  by_contra hab
  have hd : Disjoint (Order.PFilter.principal a : Set L) (Order.Ideal.principal b : Set L) :=
    Set.disjoint_left.mpr fun c hc hc' => hab (le_trans hc hc')
  obtain ⟨J,hJ,hb,hdis⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hd
  let F := hJ.compl_filter.toPFilter
  let P : PrimeFilter L :=
    { carrier := (J : Set L)ᶜ
      top_mem := fun ht => hJ.toIsProper.ne_top (Order.Ideal.top_of_top_mem ht)
      bot_not_mem := fun h => h J.bot_mem
      upper := fun {_ _} ha hab hb => ha (J.lower hab hb)
      inf_mem := fun {_ _} ha hb => Order.PFilter.inf_mem (F := F) ha hb
      prime := by
        intro x y hxy
        by_contra h'
        push Not at h'
        exact hxy (Order.Ideal.sup_mem (by simpa using h'.1) (by simpa using h'.2)) }
  have ha : P ∈ basicOpen a := Set.disjoint_left.mp hdis (show a ∈ Order.PFilter.principal a from le_rfl)
  exact h ha (hb (Order.Ideal.mem_principal_self))


theorem bo_spectral (a : L) : (spectralTopology L).IsOpen (basicOpen a) :=
  GenerateOpen.basic _ ⟨a,rfl⟩

theorem patch_le_spectral : patchTopology L ≤ spectralTopology L := by
  apply le_generateFrom
  rintro _ ⟨a,rfl⟩
  exact (patch_clopen a).2

theorem bo_fin_inf {ι : Type*} (t : Finset ι) (f : ι → L) :
    basicOpen (t.inf f) = ⋂ i ∈ t, basicOpen (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [bo_top]
  | insert i t hi ih => simp [Finset.inf_insert, bo_inf, ih]

theorem bo_fin_sup {ι : Type*} (t : Finset ι) (f : ι → L) :
    basicOpen (t.sup f) = ⋃ i ∈ t, basicOpen (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [bo_bot]
  | insert i t hi ih => simp [Finset.sup_insert, bo_sup, ih]

theorem spectral_local {U : Set (PrimeFilter L)} (h : (spectralTopology L).IsOpen U) :
    ∀ P ∈ U, ∃ a : L, P ∈ basicOpen a ∧ basicOpen a ⊆ U := by
  change GenerateOpen (range basicOpen) U at h
  induction h with
  | basic u hu =>
    obtain ⟨a,rfl⟩ := hu
    exact fun P hP => ⟨a,hP,subset_rfl⟩
  | univ => exact fun P _ => ⟨⊤,by rw [bo_top]; trivial,subset_univ _⟩
  | inter u v hu hv ihu ihv =>
    intro P hP
    obtain ⟨a,ha,has⟩ := ihu P hP.1
    obtain ⟨b,hb,hbs⟩ := ihv P hP.2
    exact ⟨a ⊓ b, by rw [bo_inf]; exact ⟨ha,hb⟩,
      by rw [bo_inf]; exact inter_subset_inter has hbs⟩
  | sUnion s hs ih =>
    intro P hP
    obtain ⟨V,hV,hPV⟩ := hP
    obtain ⟨a,ha,has⟩ := ih V hV P hPV
    exact ⟨a,ha,has.trans (subset_sUnion_of_mem hV)⟩

theorem spectral_of_local {U : Set (PrimeFilter L)}
    (h : ∀ P ∈ U, ∃ a : L, P ∈ basicOpen a ∧ basicOpen a ⊆ U) :
    (spectralTopology L).IsOpen U := by
  let := spectralTopology L
  have he : U = ⋃ a : {a : L // basicOpen a ⊆ U}, basicOpen a.1 := by
    ext P
    constructor
    · intro hp
      obtain ⟨a,ha,hs⟩ := h P hp
      exact mem_iUnion.mpr ⟨⟨a,hs⟩,ha⟩
    · intro hp
      obtain ⟨a,ha⟩ := mem_iUnion.mp hp
      exact a.2 ha
  rw [he]
  exact isOpen_iUnion fun a => bo_spectral a.1

theorem patch_upper_spectral {U : Set (PrimeFilter L)}
    (ho : (patchTopology L).IsOpen U) (hu : IsUpperSet U) :
    (spectralTopology L).IsOpen U := by
  classical
  let := patchTopology L
  have := patch_compact (L := L)
  apply spectral_of_local
  intro P hP
  let C := Uᶜ
  have hc : IsCompact C := (IsOpen.isClosed_compl ho).isCompact
  have hcover : C ⊆ ⋃ a : {a : L // a ∈ P.carrier}, (basicOpen a.1)ᶜ := by
    intro Q hQ
    have hn : ¬ P ≤ Q := fun h => hQ (hu h hP)
    change ¬ P.carrier ⊆ Q.carrier at hn
    obtain ⟨a,ha,hqa⟩ := not_subset.mp hn
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,hqa⟩
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover
    (fun a : {a : L // a ∈ P.carrier} => (basicOpen a.1)ᶜ)
    (fun a => (patch_clopen a.1).1.isOpen_compl) hcover
  refine ⟨t.inf Subtype.val, ?_, ?_⟩
  · rw [bo_fin_inf]
    exact mem_iInter.mpr fun a => mem_iInter.mpr fun _ => a.2
  · rw [bo_fin_inf]
    intro Q hQ
    by_contra hQu
    obtain ⟨a,ha⟩ := mem_iUnion.mp (ht hQu)
    obtain ⟨hat,hna⟩ := mem_iUnion.mp ha
    exact hna (mem_iInter.mp (mem_iInter.mp hQ a) hat)

theorem bo_scott (a : L) : (scottTopology L).IsOpen (basicOpen a) := by
  refine ⟨bo_upper a, ?_⟩
  intro D hne hd P hp hP
  obtain ⟨Q,hQ,hc⟩ := directed_lub D hne hd
  have he := hp.unique hQ
  subst Q
  change a ∈ P.carrier at hP
  rw [hc] at hP
  obtain ⟨R,hRD,hRa⟩ := hP
  exact ⟨R,hRD,hRa⟩

theorem scott_le_spectral : scottTopology L ≤ spectralTopology L := by
  apply le_generateFrom
  rintro _ ⟨a,rfl⟩
  exact bo_scott a

theorem spectral_topologies (U : Set (PrimeFilter L)) :
    ((spectralTopology L).IsOpen U ↔
      (patchTopology L).IsOpen U ∧ (alexandroffTopology L).IsOpen U) ∧
    ((spectralTopology L).IsOpen U ↔
      (patchTopology L).IsOpen U ∧ (scottTopology L).IsOpen U) := by
  have hforward : (spectralTopology L).IsOpen U →
      (patchTopology L).IsOpen U ∧ (scottTopology L).IsOpen U :=
    fun h => ⟨patch_le_spectral U h, scott_le_spectral U h⟩
  exact ⟨⟨fun h => ⟨(hforward h).1, (hforward h).2.1⟩,
    fun h => patch_upper_spectral h.1 h.2⟩,
    ⟨hforward, fun h => patch_upper_spectral h.1 h.2.1⟩⟩

theorem compact_spectral_of_patch {U : Set (PrimeFilter L)}
    (h : @IsCompact _ (patchTopology L) U) : @IsCompact _ (spectralTopology L) U := by
  have him := @IsCompact.image _ _ (patchTopology L) (spectralTopology L) U id h
    (continuous_id_of_le patch_le_spectral)
  simpa using him

theorem bo_compact_spectral (a : L) : @IsCompact _ (spectralTopology L) (basicOpen a) := by
  apply compact_spectral_of_patch
  let := patchTopology L
  have := patch_compact (L := L)
  exact (patch_clopen a).1.isCompact

theorem compact_spectral_basic {U : Set (PrimeFilter L)}
    (hc : @IsCompact _ (spectralTopology L) U) (ho : (spectralTopology L).IsOpen U) :
    ∃ a : L, basicOpen a = U := by
  classical
  let := spectralTopology L
  let A := {a : L // basicOpen a ⊆ U}
  have hcover : U ⊆ ⋃ a : A, basicOpen a.1 := by
    intro P hP
    obtain ⟨a,ha,hs⟩ := spectral_local ho P hP
    exact mem_iUnion.mpr ⟨⟨a,hs⟩,ha⟩
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover (fun a : A => basicOpen a.1)
    (fun a => bo_spectral a.1) hcover
  refine ⟨t.sup Subtype.val, ?_⟩
  rw [bo_fin_sup]
  exact subset_antisymm (iUnion_subset fun a => iUnion_subset fun _ => a.2) ht

theorem clopen_upper_basic {U : Set (PrimeFilter L)}
    (hc : @IsClopen _ (patchTopology L) U) (hu : IsUpperSet U) :
    ∃ a : L, basicOpen a = U := by
  apply compact_spectral_basic _ (patch_upper_spectral hc.2 hu)
  apply compact_spectral_of_patch
  let := patchTopology L
  have := patch_compact (L := L)
  exact hc.1.isCompact

noncomputable def basicIso (p : Set (PrimeFilter L) → Prop)
    (hp : ∀ a : L, p (basicOpen a))
    (hs : ∀ U, p U → ∃ a : L, basicOpen a = U) :
    L ≃o {U // p U} := by
  let f : L → {U // p U} := fun a => ⟨basicOpen a,hp a⟩
  have hrel : ∀ a b, f a ≤ f b ↔ a ≤ b := fun _ _ => ⟨bo_reflect,bo_le⟩
  have hb : Function.Bijective f :=
    ⟨fun a b hab => le_antisymm ((hrel a b).mp (hab.le)) ((hrel b a).mp (hab.ge)),
      fun U => by obtain ⟨a,ha⟩ := hs U.1 U.2; exact ⟨a,Subtype.ext ha⟩⟩
  exact { Equiv.ofBijective f hb with map_rel_iff' := hrel _ _ }


theorem bo_family (a : L) : basicOpen a ∈ patchCoScottFamily L := by
  refine ⟨(patch_clopen a).2, bo_upper a, ?_⟩
  intro D hne hd hDU P hP
  obtain ⟨Q,hQ,hc⟩ := directed_glb D hne hd
  have he := hP.unique hQ
  subst Q
  change a ∈ P.carrier
  rw [hc]
  exact fun R hR => hDU hR

theorem family_binary (U V : Set (PrimeFilter L))
    (hU : U ∈ patchCoScottFamily L) (hV : V ∈ patchCoScottFamily L) :
    U ∩ V ∈ patchCoScottFamily L ∧ U ∪ V ∈ patchCoScottFamily L := by
  let := patchTopology L
  obtain ⟨hUo,hUu,hUc⟩ := hU
  obtain ⟨hVo,hVu,hVc⟩ := hV
  constructor
  · refine ⟨IsOpen.inter hUo hVo, hUu.inter hVu, ?_⟩
    intro D hne hd hD P hp
    exact ⟨hUc D hne hd (hD.trans inter_subset_left) P hp,
      hVc D hne hd (hD.trans inter_subset_right) P hp⟩
  · refine ⟨IsOpen.union hUo hVo, hUu.union hVu, ?_⟩
    intro D hne hd hD P hp
    by_contra hn
    have hnu : P ∉ U := fun h => hn (Or.inl h)
    have hnv : P ∉ V := fun h => hn (Or.inr h)
    have hDU : ¬ D ⊆ U := fun h => hnu (hUc D hne hd h P hp)
    have hDV : ¬ D ⊆ V := fun h => hnv (hVc D hne hd h P hp)
    obtain ⟨Q,hQD,hQU⟩ := not_subset.mp hDU
    obtain ⟨R,hRD,hRV⟩ := not_subset.mp hDV
    obtain ⟨T,hTD,hTQ,hTR⟩ := hd Q hQD R hRD
    exact (hD hTD).elim (fun h => hQU (hUu hTQ h)) (fun h => hRV (hVu hTR h))

theorem family_generate :
    TopologicalSpace.generateFrom (patchCoScottFamily L) = spectralTopology L := by
  apply le_antisymm
  · apply le_generateFrom
    rintro _ ⟨a,rfl⟩
    exact GenerateOpen.basic _ (bo_family a)
  · apply le_generateFrom
    intro U hU
    exact patch_upper_spectral hU.1 hU.2.1

def tailPF (n : ℕ) : PrimeFilter (WithTop ℕ) where
  carrier := Ici (↑(n+1 : ℕ) : WithTop ℕ)
  top_mem := by
    change (↑(n+1 : ℕ) : WithTop ℕ) ≤ ⊤
    exact le_top
  bot_not_mem := by
    change ¬ (↑(n+1 : ℕ) : WithTop ℕ) ≤ (↑(0 : ℕ) : WithTop ℕ)
    simp
  upper := by
    intro a b h hx
    change (↑(n+1 : ℕ) : WithTop ℕ) ≤ a at h
    change (↑(n+1 : ℕ) : WithTop ℕ) ≤ b
    exact le_trans h hx
  inf_mem := by
    intro a b ha hb
    change (↑(n+1 : ℕ) : WithTop ℕ) ≤ a at ha
    change (↑(n+1 : ℕ) : WithTop ℕ) ≤ b at hb
    change (↑(n+1 : ℕ) : WithTop ℕ) ≤ a ⊓ b
    exact le_inf ha hb
  prime := by
    intro a b h
    change (↑(n+1 : ℕ) : WithTop ℕ) ≤ a ⊔ b at h
    change (↑(n+1 : ℕ) : WithTop ℕ) ≤ a ∨ (↑(n+1 : ℕ) : WithTop ℕ) ≤ b
    exact le_sup_iff.mp h

theorem tail_le {m n : ℕ} (h : m ≤ n) : tailPF n ≤ tailPF m := by
  intro a ha
  change (↑(n+1 : ℕ) : WithTop ℕ) ≤ a at ha
  change (↑(m+1 : ℕ) : WithTop ℕ) ≤ a
  exact le_trans (WithTop.coe_le_coe.mpr (Nat.succ_le_succ h)) ha

theorem family_not_union :
    ∃ S : Set (Set (PrimeFilter (WithTop ℕ))),
      (∀ U ∈ S, U ∈ patchCoScottFamily (WithTop ℕ)) ∧
      ⋃₀ S ∉ patchCoScottFamily (WithTop ℕ) := by
  let S := range (fun n : ℕ => basicOpen (↑(n+1 : ℕ) : WithTop ℕ))
  let D := range tailPF
  have hne : D.Nonempty := ⟨tailPF 0,⟨0,rfl⟩⟩
  have hd : DirectedOn (· ≥ ·) D := by
    rintro Q ⟨m,rfl⟩ R ⟨n,rfl⟩
    exact ⟨tailPF (max m n),⟨max m n,rfl⟩,tail_le (le_max_left _ _),
      tail_le (le_max_right _ _)⟩
  obtain ⟨P,hP,_⟩ := directed_glb D hne hd
  refine ⟨S, ?_, ?_⟩
  · rintro U ⟨n,rfl⟩
    exact bo_family _
  · intro h
    have hD : D ⊆ ⋃₀ S := by
      rintro Q ⟨n,rfl⟩
      exact ⟨basicOpen (↑(n+1 : ℕ) : WithTop ℕ),⟨n,rfl⟩,by change (↑(n+1 : ℕ) : WithTop ℕ) ≤ ↑(n+1 : ℕ); exact le_rfl⟩
    obtain ⟨U,⟨n,rfl⟩,hPU⟩ := h.2.2 D hne hd hD P hP
    have hc := hP.1 (show tailPF (n+1) ∈ D from ⟨n+1,rfl⟩) hPU
    change (↑(n+1+1 : ℕ) : WithTop ℕ) ≤ (↑(n+1 : ℕ) : WithTop ℕ) at hc
    have hh : n + 1 + 1 ≤ n + 1 := WithTop.coe_le_coe.mp hc
    omega

end OMA.Aux_mo_489494

open OMA.S_mo_489494 OMA.Aux_mo_489494 in
theorem OMA.solution : type_of% @OMA.S_mo_489494.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, family_not_union⟩
  · intro L _ _ D hne hd
    obtain ⟨P,hP,_⟩ := directed_glb D hne hd
    exact ⟨P,hP⟩
  · intro L _ _ D hne hd
    obtain ⟨P,hP,_⟩ := directed_lub D hne hd
    exact ⟨P,hP⟩
  · intro L _ _
    refine ⟨patch_compact, patch_t2, ?_, ?_⟩
    · exact ⟨basicIso _ (fun a => ⟨bo_compact_spectral a,bo_spectral a⟩)
        (fun _ h => compact_spectral_basic h.1 h.2), fun _ => rfl⟩
    · exact ⟨basicIso _ (fun a => ⟨patch_clopen a,bo_upper a⟩)
        (fun _ h => clopen_upper_basic h.1 h.2), fun _ => rfl⟩
  · intro L _ _ U
    exact spectral_topologies U
  · intro L _ _
    exact ⟨bo_family, family_binary, family_generate⟩
