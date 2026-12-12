import OMAStatements.S_mo_492078

-- Target: mo-492078
-- Source: https://mathoverflow.net/questions/492078 (Santi Spadaro)

namespace OMA.R_mo_492078_R1

open Set Filter Topology TopologicalSpace
open scoped Function Topology

/-- Perfect normality lets a discrete subspace be decomposed into countably many
closed discrete subspaces. -/
private theorem countable_discrete_of_countable_closed_discrete {X : Type*}
    [TopologicalSpace X] [T6Space X]
    (hcount : ∀ D : Set X, IsClosed D → IsDiscrete D → D.Countable)
    {D : Set X} (hD : IsDiscrete D) : D.Countable := by
  have hclosed : IsClosed (closure D \ D) := by
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    by_cases hxD : x ∈ closure D
    · have hx' : x ∈ D := by
        by_contra h; exact hx ⟨hxD, h⟩
      obtain ⟨U, ho, hU⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hD x hx'
      have hxU : x ∈ U := (show x ∈ U ∩ D by rw [hU]; simp).1
      refine ⟨U, ?_, ho, hxU⟩
      intro y hy hy'
      have hyx : y ∈ closure (U ∩ D) := by
        rw [inter_comm]
        exact ho.closure_inter ⟨hy'.1, hy⟩
      rw [hU, isClosed_singleton.closure_eq, mem_singleton_iff] at hyx
      exact hy'.2 (hyx ▸ hx')
    · exact ⟨(closure D)ᶜ, fun _ hy hy' => hy hy'.1, isClosed_closure.isOpen_compl, hxD⟩
  obtain ⟨V, hV, hEq⟩ := hclosed.isGδ.eq_iInter_nat
  have hpiece (n : ℕ) : D ∩ (V n)ᶜ = closure D ∩ (V n)ᶜ := by
    refine inter_subset_inter_left _ subset_closure |>.antisymm ?_
    rintro x ⟨hx, hn⟩
    refine ⟨?_, hn⟩
    by_contra hxD
    have hmem : x ∈ closure D \ D := ⟨hx, hxD⟩
    rw [hEq] at hmem
    exact hn (mem_iInter.mp hmem n)
  have hpart : ∀ n, (D ∩ (V n)ᶜ).Countable := by
    intro n
    apply hcount _
    · rw [hpiece]
      exact isClosed_closure.inter (hV n).isClosed_compl
    · exact hD.mono inter_subset_left
  have hcover : D ⊆ ⋃ n, D ∩ (V n)ᶜ := by
    intro x hx
    have hout : x ∉ ⋂ n, V n := by
      rw [← hEq]
      exact fun h => h.2 hx
    obtain ⟨n, hn⟩ := not_forall.mp (fun h => hout (mem_iInter.mpr h))
    exact mem_iUnion.mpr ⟨n, hx, hn⟩
  exact (countable_iUnion hpart).mono hcover

/-- Countable spread and a basis of separable open neighborhoods imply separability. -/
theorem separableSpace_of_countable_discrete_of_local {X : Type*} [TopologicalSpace X]
    (hcount : ∀ D : Set X, IsDiscrete D → D.Countable)
    (hlocal : ∀ x (W : Set X), IsOpen W → x ∈ W →
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ SeparableSpace U) : SeparableSpace X := by
  classical
  let E : Set (X × Set X) := {p | IsOpen p.2 ∧ p.1 ∈ p.2 ∧ SeparableSpace p.2}
  let R : (X × Set X) → (X × Set X) → Prop := fun p q => p.1 ∉ q.2 ∧ q.1 ∉ p.2
  let F : Set (Set (X × Set X)) := {M | M ⊆ E ∧ M.Pairwise R}
  obtain ⟨M, hM⟩ := zorn_subset F (by
    intro C hC hchain
    refine ⟨⋃₀ C, ⟨?_, ?_⟩, fun A hA => subset_sUnion_of_mem hA⟩
    · exact sUnion_subset fun A hA => (hC hA).1
    · intro p hp q hq hpq
      obtain ⟨A, hA, hpA⟩ := mem_sUnion.mp hp
      obtain ⟨B, hB, hqB⟩ := mem_sUnion.mp hq
      rcases hchain.total hA hB with hAB | hBA
      · exact (hC hB).2 (hAB hpA) hqB hpq
      · exact (hC hA).2 hpA (hBA hqB) hpq)
  have hME : M ⊆ E := hM.1.1
  have hMR : M.Pairwise R := hM.1.2
  let D := Prod.fst '' M
  have hD : IsDiscrete D := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    rintro x ⟨p, hp, rfl⟩
    refine ⟨p.2, (hME hp).1, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, q, hq, rfl⟩
      by_cases hpq : p = q
      · simp [hpq]
      · exact False.elim ((hMR hp hq hpq).2 hy)
    · intro hy
      rw [mem_singleton_iff] at hy
      exact hy ▸ ⟨(hME hp).2.1, ⟨p, hp, rfl⟩⟩
  have : Countable D := (hcount D hD).to_subtype
  let f : M → D := fun p => ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩
  have hf : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    by_contra hne
    have hval : p.1.1 = q.1.1 := congrArg Subtype.val hpq
    apply (hMR p.2 q.2 hne).1
    rw [hval]
    exact (hME q.2).2.1
  have : Countable M := hf.countable
  let A : Set X := ⋃ p : M, p.1.2
  have hA : Dense A := by
    intro x
    by_contra hx
    obtain ⟨U, hU, hxU, hsmall, hsep⟩ := hlocal x (closure A)ᶜ isClosed_closure.isOpen_compl hx
    let p := (x, U)
    have hkeep : insert p M ∈ F := by
      refine ⟨?_, ?_⟩
      · exact insert_subset ⟨hU, hxU, hsep⟩ hME
      · intro q hq r hr hqr
        rcases mem_insert_iff.mp hq with rfl | hq
        · have hr' : r ∈ M := (mem_insert_iff.mp hr).resolve_left (Ne.symm hqr)
          have hrA : r.1 ∈ A := mem_iUnion.mpr ⟨⟨r, hr'⟩, (hME hr').2.1⟩
          exact ⟨fun h => hx (subset_closure (mem_iUnion.mpr ⟨⟨r, hr'⟩, h⟩)),
            fun h => hsmall h (subset_closure hrA)⟩
        · rcases mem_insert_iff.mp hr with rfl | hr
          · have hqA : q.1 ∈ A := mem_iUnion.mpr ⟨⟨q, hq⟩, (hME hq).2.1⟩
            exact ⟨fun h => hsmall h (subset_closure hqA),
              fun h => hx (subset_closure (mem_iUnion.mpr ⟨⟨q, hq⟩, h⟩))⟩
          · exact hMR hq hr hqr
    have hin : p ∈ M := (hM.2 hkeep (subset_insert p M)) (mem_insert _ _)
    exact hx (subset_closure (mem_iUnion.mpr ⟨⟨p, hin⟩, hxU⟩))
  apply hA.isSeparable_iff.mp
  apply IsSeparable.iUnion
  intro p
  let : SeparableSpace p.1.2 := (hME p.2).2.2
  exact IsSeparable.of_subtype _

/-- The compact connected neighborhood itself is available without hereditary separability. -/
theorem exists_separable_compact_connected_closure {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [LocallyConnectedSpace X] [SeparableSpace X]
    {x : X} {W : Set X} (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsConnected U ∧ IsCompact (closure U) ∧
      IsConnected (closure U) ∧ closure U ⊆ W ∧ SeparableSpace (closure U) := by
  obtain ⟨K, hK, hxK, hKW⟩ := exists_compact_subset hW hxW
  obtain ⟨U, ⟨hU, hxU, hc⟩, hUK⟩ := (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp
    (isOpen_interior.mem_nhds hxK)
  have hcl : closure U ⊆ K := closure_minimal (hUK.trans interior_subset) hK.isClosed
  let : SeparableSpace U := hU.isOpenEmbedding_subtypeVal.separableSpace
  refine ⟨U, hU, hxU, hc, hK.of_isClosed_subset isClosed_closure hcl, hc.closure, hcl.trans hKW, ?_⟩
  exact ((denseRange_inclusion_iff subset_closure).2 subset_rfl).separableSpace
    (continuous_inclusion subset_closure)

/-- Neighborhood traces on a countable dense sequence distinguish all points in a Hausdorff space. -/
private theorem small_of_separable_t2 (X : Type*) [TopologicalSpace X]
    [T2Space X] [SeparableSpace X] : Small.{0} X := by
  rcases isEmpty_or_nonempty X with h | h
  · let : IsEmpty X := h
    infer_instance
  · let : Nonempty X := h
    let f (x : X) : Filter ℕ := comap (denseSeq X) (𝓝 x)
    apply small_of_injective (f := f)
    intro x y hxy
    by_contra hneq
    have hd : Disjoint (f x) (f y) := Filter.disjoint_comap (disjoint_nhds_nhds.mpr hneq)
    have hy : NeBot (f y) := comap_neBot_iff.mpr fun W hW => by
      obtain ⟨_, hmem, n, rfl⟩ := mem_closure_iff_nhds.mp (denseRange_denseSeq X y) W hW
      exact ⟨n, hmem⟩
    rw [hxy] at hd
    exact hy.ne (disjoint_self.mp hd)

private theorem of_small_models
    (h : ∀ (X : Type) [TopologicalSpace X] [T6Space X] [LocallyCompactSpace X]
      [LocallyConnectedSpace X] [SeparableSpace X], ∀ S : Set X, SeparableSpace S) :
    type_of% @OMA.S_mo_492078.main := by
  intro X _ _ _ _ _ S
  have : Small.{0} X := small_of_separable_t2 X
  let e := (equivShrink.{0} X).symm
  let : TopologicalSpace (Shrink.{0} X) := e.topologicalSpace
  let E : Shrink.{0} X ≃ₜ X := e.homeomorph
  have : T6Space (Shrink.{0} X) := E.isEmbedding.t6Space
  have : LocallyCompactSpace (Shrink.{0} X) := E.isOpenEmbedding.locallyCompactSpace
  have : LocallyConnectedSpace (Shrink.{0} X) := E.isOpenEmbedding.locallyConnectedSpace
  have : SeparableSpace (Shrink.{0} X) := E.isOpenEmbedding.separableSpace
  have : SeparableSpace (E.symm '' S) := h _ _
  exact (E.symm.isEmbedding.homeomorphImage S).isOpenEmbedding.separableSpace

/-- Closed discrete subspaces have pairwise disjoint open neighborhoods. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T6Space X] [LocallyCompactSpace X]
    [LocallyConnectedSpace X] [SeparableSpace X],
    ∀ D : Set X, IsClosed D → IsDiscrete D →
      ∃ U : D → Set X, (∀ x, IsOpen (U x) ∧ (x : X) ∈ U x) ∧ Pairwise (Disjoint on U)

/-- Every point has an open connected neighborhood with compact,
hereditarily separable closure. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T6Space X] [LocallyCompactSpace X]
    [LocallyConnectedSpace X] [SeparableSpace X],
    ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsConnected U ∧ IsCompact (closure U) ∧
      ∀ S : Set X, S ⊆ closure U → SeparableSpace S

theorem main : H1 → H2 → type_of% @OMA.S_mo_492078.main := by
  intro hcw hcompact
  apply of_small_models
  intro X _ _ _ _ _ S
  have hcountX {D : Set X} (hD : IsDiscrete D) : D.Countable := by
    apply countable_discrete_of_countable_closed_discrete _ hD
    intro C hC hdisc
    obtain ⟨U, ho, hdisj⟩ := hcw X C hC hdisc
    exact (hdisj.countable_of_isOpen_disjoint (fun x => (ho x).1)
      (fun x => ⟨x, (ho x).2⟩)).to_set
  apply separableSpace_of_countable_discrete_of_local
  · intro D hD
    have hi : IsEmbedding ((↑) : S → X) := IsEmbedding.subtypeVal
    exact ((hcountX (hD.image hi.isInducing)).preimage hi.injective).mono
      (subset_preimage_image ((↑) : S → X) D)
  · intro x W hW hxW
    obtain ⟨V, hV, hxV, _, _, hsep⟩ := hcompact X (x : X)
    let U : Set S := W ∩ ((↑) : S → X) ⁻¹' V
    refine ⟨U, hW.inter (hV.preimage continuous_subtype_val), ⟨hxW, hxV⟩, inter_subset_left, ?_⟩
    let _ := hsep (((↑) : S → X) '' U) (by
      rintro _ ⟨y, hy, rfl⟩
      exact subset_closure hy.2)
    exact (IsEmbedding.subtypeVal.homeomorphImage U).isOpenEmbedding.separableSpace

end OMA.R_mo_492078_R1
