import OMAStatements.S_mo_222499
import Mathlib

open Set Topology
open OMA.S_mo_222499

namespace OMA_mo_222499

private lemma probe_point_injective : Function.Injective Probe.point := by
  intro a b h
  cases h
  rfl

private lemma isClosed_image_subtypeVal {Y : Type*} [TopologicalSpace Y] {B : Set Y}
    (hB : IsClosed B) {s : Set B} (hs : IsClosed s) : IsClosed (Subtype.val '' s) := by
  obtain ⟨t, ht, rfl⟩ := isClosed_induced_iff.mp hs
  have heq : Subtype.val '' (Subtype.val ⁻¹' t : Set B) = t ∩ B := by
    ext y
    simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right,
      mem_inter_iff]
    tauto
  rw [heq]
  exact ht.inter hB

private lemma isOpen_image_subtypeVal {Y : Type*} [TopologicalSpace Y] {B : Set Y}
    (hB : IsOpen B) {s : Set B} (hs : IsOpen s) : IsOpen (Subtype.val '' s) := by
  obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.mp hs
  have heq : Subtype.val '' (Subtype.val ⁻¹' t : Set B) = t ∩ B := by
    ext y
    simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right,
      mem_inter_iff]
    tauto
  rw [heq]
  exact ht.inter hB

private def ccMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B) (hf : Continuous f) : ConnectedComponents A → ConnectedComponents B :=
  Quotient.lift (fun a => ConnectedComponents.mk (f a)) fun a b (hab : connectedComponent a = connectedComponent b) => by
    apply Quotient.sound
    change connectedComponent (f a) = connectedComponent (f b)
    have hmem : f b ∈ connectedComponent (f a) := by
      have hconn : IsPreconnected (f '' connectedComponent a) :=
        isPreconnected_connectedComponent.image f hf.continuousOn
      exact hconn.subset_connectedComponent ⟨a, mem_connectedComponent, rfl⟩
        ⟨b, hab.symm ▸ mem_connectedComponent, rfl⟩
    exact connectedComponent_eq hmem

private lemma isOpen_probe_iff (s : Set Probe) :
    IsOpen s ↔ s = ∅ ∨ (Probe.generic ∈ s ∧ IsOpen (Probe.point ⁻¹' s)) := by
  constructor
  · intro hs
    induction hs with
    | basic s hs => exact Or.inr hs
    | univ => exact Or.inr ⟨trivial, isOpen_univ⟩
    | inter s t _ _ ihs iht =>
      rcases ihs with rfl | ⟨hs1, hs2⟩
      · exact Or.inl (empty_inter t)
      · rcases iht with rfl | ⟨ht1, ht2⟩
        · exact Or.inl (inter_empty s)
        · exact Or.inr ⟨⟨hs1, ht1⟩, hs2.inter ht2⟩
    | sUnion S _ ih =>
      by_cases hne : (⋃₀ S).Nonempty
      · rcases hne with ⟨x, s, hsS, hxs⟩
        have hsne : s ≠ ∅ := Set.Nonempty.ne_empty ⟨x, hxs⟩
        rcases ih s hsS with hse | ⟨hgen, _⟩
        · exact absurd hse hsne
        · refine Or.inr ⟨mem_sUnion.mpr ⟨s, hsS, hgen⟩, ?_⟩
          rw [preimage_sUnion]
          refine isOpen_biUnion fun t htS => ?_
          rcases ih t htS with rfl | ⟨_, htopen⟩
          · simp
          · exact htopen
      · exact Or.inl (not_nonempty_iff_eq_empty.mp hne)
  · rintro (rfl | hs)
    · exact isOpen_empty
    · exact TopologicalSpace.isOpen_generateFrom_of_mem hs

private lemma isOpen_singleton_generic : IsOpen ({Probe.generic} : Set Probe) := by
  rw [isOpen_probe_iff]
  right
  refine ⟨mem_singleton _, ?_⟩
  have hpre : Probe.point ⁻¹' ({Probe.generic} : Set Probe) = ∅ := by
    ext b
    simp
  rw [hpre]
  exact isOpen_empty

/-- If a topological space has infinitely many connected components, it has a clopen
partition into a nonempty clopen set and another clopen set with infinitely many
connected components. -/
private lemma exists_clopen_split {Y : Type*} [TopologicalSpace Y]
    (hinf : Infinite (ConnectedComponents Y)) :
    ∃ A B : Set Y, IsClopen A ∧ IsClopen B ∧ A.Nonempty ∧ Disjoint A B ∧
      Infinite (ConnectedComponents B) := by
  have hnotconn : ¬ PreconnectedSpace Y := by
    intro hpc
    have : Subsingleton (ConnectedComponents Y) := by
      refine ⟨fun a b => ?_⟩
      induction a using Quotient.ind with
      | _ x =>
        induction b using Quotient.ind with
        | _ y =>
          apply Quotient.sound
          change connectedComponent x = connectedComponent y
          have hmem : y ∈ connectedComponent x :=
            (preconnectedSpace_iff_univ.mp hpc).subset_connectedComponent (mem_univ x) (mem_univ y)
          exact connectedComponent_eq hmem
    exact not_finite (ConnectedComponents Y)
  have hnotu : ¬ IsPreconnected (univ : Set Y) := by
    rwa [← preconnectedSpace_iff_univ]
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ] at hnotu
  push Not at hnotu
  obtain ⟨U, V, hUc, hVc, hsub, hUV_disj, hnotU, hnotV⟩ := hnotu
  have hUV_union : U ∪ V = univ := eq_univ_of_univ_subset hsub
  have hU_eq : U = Vᶜ := by
    ext x
    constructor
    · intro hx hxv
      exact hUV_disj.le_bot ⟨hx, hxv⟩
    · intro hxv
      have : x ∈ U ∪ V := hUV_union ▸ mem_univ x
      exact this.resolve_right hxv
  have hV_eq : V = Uᶜ := by
    rw [hU_eq, compl_compl]
  have hU_clopen : IsClopen U := ⟨hUc, hU_eq ▸ hVc.isOpen_compl⟩
  have hV_clopen : IsClopen V := ⟨hVc, hV_eq ▸ hUc.isOpen_compl⟩
  have hU_nonempty : U.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hUe
    apply hnotV
    rw [← hUV_union, hUe, empty_union]
  have hV_nonempty : V.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hVe
    apply hnotU
    rw [← hUV_union, hVe, union_empty]
  let φ : ConnectedComponents U ⊕ ConnectedComponents V → ConnectedComponents Y :=
    Sum.elim (ccMap Subtype.val continuous_subtype_val) (ccMap Subtype.val continuous_subtype_val)
  have hφ_surj : Function.Surjective φ := by
    intro c
    induction c using Quotient.ind with
    | _ y =>
      have hy : y ∈ U ∪ V := hUV_union ▸ mem_univ y
      rcases hy with hyU | hyV
      · exact ⟨Sum.inl (ConnectedComponents.mk ⟨y, hyU⟩), rfl⟩
      · exact ⟨Sum.inr (ConnectedComponents.mk ⟨y, hyV⟩), rfl⟩
  by_cases hV_inf : Infinite (ConnectedComponents V)
  · exact ⟨U, V, hU_clopen, hV_clopen, hU_nonempty, hUV_disj, hV_inf⟩
  · have hV_fin : Finite (ConnectedComponents V) := not_infinite_iff_finite.mp hV_inf
    have hU_inf : Infinite (ConnectedComponents U) := by
      rw [← not_finite_iff_infinite]
      intro hU_fin
      have : Finite (ConnectedComponents Y) := Finite.of_surjective φ hφ_surj
      exact not_finite (ConnectedComponents Y)
    exact ⟨V, U, hV_clopen, hU_clopen, hV_nonempty, hUV_disj.symm, hU_inf⟩

private lemma exists_infinite_cantor_map {Y : Type*} [TopologicalSpace Y]
    (hinf : Infinite (ConnectedComponents Y)) :
    ∃ g : Y → Cantor, Continuous g ∧ (range g).Infinite := by
  let State := {B : Set Y // IsClopen B ∧ Infinite (ConnectedComponents B)}
  have hstep : ∀ s : State,
      ∃ (A : Set Y) (s' : State), IsClopen A ∧ A.Nonempty ∧ A ⊆ s.1 ∧ s'.1 ⊆ s.1 ∧
        Disjoint A s'.1 := by
    intro ⟨B, hB_clopen, hB_inf⟩
    obtain ⟨A0, B0, hA0_cl, hB0_cl, hA0_ne, hdisj, hB0_inf⟩ := exists_clopen_split hB_inf
    let A : Set Y := Subtype.val '' A0
    let B' : Set Y := Subtype.val '' B0
    have hA_cl : IsClopen A :=
      ⟨isClosed_image_subtypeVal hB_clopen.isClosed hA0_cl.isClosed,
       isOpen_image_subtypeVal hB_clopen.isOpen hA0_cl.isOpen⟩
    have hB'_cl : IsClopen B' :=
      ⟨isClosed_image_subtypeVal hB_clopen.isClosed hB0_cl.isClosed,
       isOpen_image_subtypeVal hB_clopen.isOpen hB0_cl.isOpen⟩
    have hA_ne : A.Nonempty := hA0_ne.image _
    have hA_sub : A ⊆ B := by rintro y ⟨⟨x, hx⟩, _, rfl⟩; exact hx
    have hB'_sub : B' ⊆ B := by rintro y ⟨⟨x, hx⟩, _, rfl⟩; exact hx
    have hdisj' : Disjoint A B' := by
      rw [Set.disjoint_left]
      rintro y ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
      have : a = b := Subtype.ext hba.symm
      subst this
      exact hdisj.le_bot ⟨ha, hb⟩
    let e : B0 ≃ₜ B' :=
      { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨⟨y.1, hB'_sub y.2⟩, by
          rcases y.2 with ⟨b, hb, hby⟩
          have : b = ⟨y.1, hB'_sub y.2⟩ := Subtype.ext hby
          rwa [← this]⟩
        left_inv := fun x => by ext; rfl
        right_inv := fun y => by ext; rfl
        continuous_toFun :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk (fun x => ⟨x.1, x.2, rfl⟩)
        continuous_invFun :=
          (continuous_subtype_val.subtype_mk (fun y => hB'_sub y.2)).subtype_mk (fun y => by
            rcases y.2 with ⟨b, hb, hby⟩
            have : b = ⟨y.1, hB'_sub y.2⟩ := Subtype.ext hby
            rwa [← this]) }
    have hB'_inf : Infinite (ConnectedComponents B') := by
      let ψ : ConnectedComponents B0 → ConnectedComponents B' := ccMap e e.continuous
      let ψ_inv : ConnectedComponents B' → ConnectedComponents B0 := ccMap e.symm e.symm.continuous
      have hψ_inj : Function.Injective ψ := by
        intro a b hab
        have hlinv : ∀ z : ConnectedComponents B0, ψ_inv (ψ z) = z := by
          intro z
          induction z using Quotient.ind with
          | _ x =>
            change ConnectedComponents.mk (e.symm (e x)) = ConnectedComponents.mk x
            simp
        have := congrArg ψ_inv hab
        rwa [hlinv a, hlinv b] at this
      exact Infinite.of_injective ψ hψ_inj
    exact ⟨A, ⟨B', hB'_cl, hB'_inf⟩, hA_cl, hA_ne, hA_sub, hB'_sub, hdisj'⟩
  have huniv_inf : Infinite (ConnectedComponents (univ : Set Y)) := by
    let e : Y ≃ₜ (univ : Set Y) := (Homeomorph.Set.univ Y).symm
    let ψ : ConnectedComponents Y → ConnectedComponents (univ : Set Y) := ccMap e e.continuous
    let ψ_inv : ConnectedComponents (univ : Set Y) → ConnectedComponents Y :=
      ccMap e.symm e.symm.continuous
    have hψ_inj : Function.Injective ψ := by
      intro a b hab
      have hlinv : ∀ z : ConnectedComponents Y, ψ_inv (ψ z) = z := by
        intro z
        induction z using Quotient.ind with
        | _ x =>
          change ConnectedComponents.mk (e.symm (e x)) = ConnectedComponents.mk x
          simp
      have := congrArg ψ_inv hab
      rwa [hlinv a, hlinv b] at this
    exact Infinite.of_injective ψ hψ_inj
  let s0 : State := ⟨univ, isClopen_univ, huniv_inf⟩
  let seq : ℕ → State := Nat.rec s0 (fun _ s => (hstep s).choose_spec.choose)
  let A : ℕ → Set Y := fun n => (hstep (seq n)).choose
  have hA_spec : ∀ n, IsClopen (A n) ∧ (A n).Nonempty ∧ A n ⊆ (seq n).1 ∧
      (seq (n + 1)).1 ⊆ (seq n).1 ∧ Disjoint (A n) (seq (n + 1)).1 :=
    fun n => (hstep (seq n)).choose_spec.choose_spec
  have hseq_anti : ∀ {m n}, m ≤ n → (seq n).1 ⊆ (seq m).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | step _ ih => exact (hA_spec _).2.2.2.1.trans ih
  have hA_disj : Pairwise (fun m n => Disjoint (A m) (A n)) := by
    intro m n hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hA_spec m).2.2.2.2.mono_right ((hA_spec n).2.2.1.trans (hseq_anti hlt))
    · exact ((hA_spec n).2.2.2.2.mono_right ((hA_spec m).2.2.1.trans (hseq_anti hgt))).symm
  classical
  let g : Y → Cantor := fun y n => decide (y ∈ A n)
  refine ⟨g, ?_, ?_⟩
  · refine continuous_pi fun n => ?_
    rw [continuous_discrete_rng]
    intro b
    cases b
    · have hpre : (fun y : Y => decide (y ∈ A n)) ⁻¹' {false} = (A n)ᶜ := by
        ext y; simp
      rw [hpre]
      exact (hA_spec n).1.isClosed.isOpen_compl
    · have hpre : (fun y : Y => decide (y ∈ A n)) ⁻¹' {true} = A n := by
        ext y; simp
      rw [hpre]
      exact (hA_spec n).1.isOpen
  · let x : ℕ → Y := fun n => (hA_spec n).2.1.some
    have hx : ∀ n, x n ∈ A n := fun n => (hA_spec n).2.1.some_mem
    have hginj : Function.Injective (fun n => g (x n)) := by
      intro m n hmn
      by_contra hne
      have h1 : g (x m) m = true := by simp [g, hx m]
      have h2 : g (x n) m = false := by
        have hnot : x n ∉ A m := fun hmem => (hA_disj hne).le_bot ⟨hmem, hx n⟩
        simp [g, hnot]
      have h3 : g (x m) m = g (x n) m := congrFun hmn m
      rw [h1, h2] at h3
      exact Bool.noConfusion h3
    exact Set.infinite_of_injective_forall_mem hginj (fun n => ⟨x n, rfl⟩)

end OMA_mo_222499

theorem OMA.solution : type_of% @OMA.S_mo_222499.main := by
  intro X _
  constructor
  · intro hclosed f hf
    let F : Set X := f ⁻¹' ({Probe.generic} : Set Probe)ᶜ
    have hF_closed : IsClosed F :=
      OMA_mo_222499.isOpen_singleton_generic.isClosed_compl.preimage hf
    have hF_fin : Finite (ConnectedComponents F) := hclosed F hF_closed
    let g : F → Cantor := fun x =>
      match hfx : f x.1 with
      | Probe.generic => absurd hfx x.2
      | Probe.point b => b
    have hfg : ∀ x : F, f x.1 = Probe.point (g x) := by
      intro x
      dsimp [g]
      split
      · rename_i hfx
        exact absurd hfx x.2
      · rename_i b hfx
        exact hfx
    have hg_cont : Continuous g := by
      rw [continuous_def]
      intro U hU
      let s : Set Probe := insert Probe.generic (Probe.point '' U)
      have hs_open : IsOpen s := by
        rw [OMA_mo_222499.isOpen_probe_iff]
        right
        refine ⟨mem_insert _ _, ?_⟩
        have hpre : Probe.point ⁻¹' s = U := by
          ext b
          simp [s, OMA_mo_222499.probe_point_injective.eq_iff]
        rw [hpre]
        exact hU
      have hpre_eq : g ⁻¹' U = Subtype.val ⁻¹' (f ⁻¹' s) := by
        ext x
        simp only [mem_preimage, hfg x, s, mem_insert_iff, mem_image,
          OMA_mo_222499.probe_point_injective.eq_iff]
        constructor
        · intro hx
          exact Or.inr ⟨g x, hx, rfl⟩
        · rintro (habs | ⟨b, hb, hgb⟩)
          · cases habs
          · rwa [← hgb]
      rw [hpre_eq]
      exact (hs_open.preimage hf).preimage continuous_subtype_val
    have hg_const : ∀ x y : F, connectedComponent x = connectedComponent y → g x = g y := by
      intro x y hxy
      have hconn : IsPreconnected (g '' connectedComponent x) :=
        isPreconnected_connectedComponent.image g hg_cont.continuousOn
      have hsub : (g '' connectedComponent x).Subsingleton :=
        TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _) hconn
      exact hsub ⟨x, mem_connectedComponent, rfl⟩ ⟨y, hxy.symm ▸ mem_connectedComponent, rfl⟩
    let G : ConnectedComponents F → Cantor := Quotient.lift g hg_const
    have hG_range : range g ⊆ range G := by
      rintro b ⟨x, rfl⟩
      exact ⟨ConnectedComponents.mk x, rfl⟩
    have hg_fin : (range g).Finite := (Set.finite_range G).subset hG_range
    have hf_sub : range f ⊆ insert Probe.generic (Probe.point '' range g) := by
      rintro y ⟨x, rfl⟩
      by_cases hx : f x = Probe.generic
      · exact Or.inl hx
      · right
        exact ⟨g ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, (hfg ⟨x, hx⟩).symm⟩
    exact ((hg_fin.image Probe.point).insert Probe.generic).subset hf_sub
  · intro hprobe F hF_closed
    by_contra hnotfin
    have hinf : Infinite (ConnectedComponents F) := not_finite_iff_infinite.mp hnotfin
    obtain ⟨g, hg_cont, hg_inf⟩ := OMA_mo_222499.exists_infinite_cantor_map hinf
    classical
    let f : X → Probe := fun x =>
      if hx : x ∈ F then Probe.point (g ⟨x, hx⟩) else Probe.generic
    have hf_cont : Continuous f := by
      rw [continuous_def]
      intro s hs
      rw [OMA_mo_222499.isOpen_probe_iff] at hs
      rcases hs with rfl | ⟨hgen, hU_open⟩
      · simp
      · have hU_cl : IsClosed ((g ⁻¹' (Probe.point ⁻¹' s))ᶜ) :=
          (hU_open.preimage hg_cont).isClosed_compl
        have himg_cl : IsClosed (Subtype.val '' (g ⁻¹' (Probe.point ⁻¹' s))ᶜ : Set X) :=
          OMA_mo_222499.isClosed_image_subtypeVal hF_closed hU_cl
        have hpre_eq : f ⁻¹' s = (Subtype.val '' (g ⁻¹' (Probe.point ⁻¹' s))ᶜ)ᶜ := by
          ext x
          simp only [mem_preimage, mem_compl_iff, mem_image, f]
          by_cases hx : x ∈ F
          · simp only [dif_pos hx]
            constructor
            · rintro hmem ⟨y, hy, rfl⟩
              exact hy hmem
            · intro hnot
              by_contra hnotmem
              exact hnot ⟨⟨x, hx⟩, hnotmem, rfl⟩
          · simp only [dif_neg hx]
            constructor
            · rintro _ ⟨y, _, rfl⟩
              exact hx y.2
            · intro _
              exact hgen
        rw [hpre_eq]
        exact himg_cl.isOpen_compl
    have hf_inf : (range f).Infinite := by
      have hsub : Probe.point '' range g ⊆ range f := by
        rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨x.1, by simp [f, x.2]⟩
      exact (hg_inf.image OMA_mo_222499.probe_point_injective.injOn).mono hsub
    exact hf_inf (hprobe f hf_cont)
