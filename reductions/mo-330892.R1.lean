import OMAStatements.S_mo_330892

-- Credit: @para1lel

namespace OMA.R_mo_330892_R1

open TopologicalSpace

/-- A locally Lindelöf, non-Lindelöf Hausdorff P-space in which each discrete
subset has Lindelöf closure. -/
def H1 : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y),
    (∀ s : Set Y, IsGδ s → IsOpen s) ∧ ¬ LindelofSpace Y ∧
    (∀ y : Y, ∃ L : Set Y, IsLindelof L ∧ y ∈ interior L) ∧
    ∀ D : Set Y, IsDiscrete D → IsLindelof (closure D)

/-- The closedness lemma for Lindelöf subspaces of Hausdorff P-spaces. -/
def H2 : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y],
    (∀ s : Set Y, IsGδ s → IsOpen s) → ∀ L : Set Y, IsLindelof L → IsClosed L

theorem main : H1 → H2 → type_of% @OMA.S_mo_330892.main := by
  classical
  intro hSeed hClosed
  obtain ⟨Y, tY, hT2, hP, hNot, hLocal, hDiscrete⟩ := hSeed
  let _ := tY
  let _ := hT2
  let e : Y → Option Y := some
  let good (U : Set (Option Y)) : Prop :=
    IsOpen (e ⁻¹' U) ∧ (none ∈ U → IsLindelof (e ⁻¹' U)ᶜ)
  let t : TopologicalSpace (Option Y) :=
    { IsOpen := good
      isOpen_univ := ⟨by simp, fun _ => by simp⟩
      isOpen_inter := by
        intro U V hU hV
        exact ⟨hU.1.inter hV.1, fun hn => by
          rw [Set.preimage_inter, Set.compl_inter]
          exact (hU.2 hn.1).union (hV.2 hn.2)⟩
      isOpen_sUnion := by
        intro S hS
        have hOpen : IsOpen (e ⁻¹' ⋃₀ S) := by
          rw [Set.preimage_sUnion]
          exact isOpen_iUnion fun U => isOpen_iUnion fun hU => (hS U hU).1
        refine ⟨hOpen, ?_⟩
        intro hn
        obtain ⟨U, hU, hNone⟩ := Set.mem_sUnion.mp hn
        exact ((hS U hU).2 hNone).of_isClosed_subset hOpen.isClosed_compl
          (Set.compl_subset_compl.mpr (Set.preimage_mono (Set.subset_sUnion_of_mem hU))) }
  let _ := t
  have cont : Continuous e := continuous_def.mpr fun _ hU => hU.1
  have hOld (U : Set Y) (hU : IsOpen U) : IsOpen (e '' U) := by
    change good (e '' U)
    refine ⟨?_, ?_⟩
    · rw [Set.preimage_image_eq _ (show Function.Injective e from Option.some_injective Y)]
      exact hU
    · rintro ⟨x, _, hx⟩
      cases hx
  have hNew (L : Set Y) (hL : IsLindelof L) : IsOpen (e '' L)ᶜ := by
    have hPre : e ⁻¹' (e '' L)ᶜ = Lᶜ := by
      rw [Set.preimage_compl, Set.preimage_image_eq _ (show Function.Injective e from Option.some_injective Y)]
    change good (e '' L)ᶜ
    simp only [good, hPre, compl_compl]
    exact ⟨(hClosed Y hP L hL).isOpen_compl, fun _ => hL⟩
  have hHaus : T2Space (Option Y) := by
    constructor
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => exact (hxy rfl).elim
      | some y =>
        obtain ⟨L, hL, hy⟩ := hLocal y
        refine ⟨(e '' L)ᶜ, e '' interior L, hNew L hL,
          hOld _ isOpen_interior, ?_, ⟨y, hy, rfl⟩, ?_⟩
        · rintro ⟨z, _, hz⟩
          cases hz
        · exact Set.disjoint_left.mpr fun _ hh ⟨z, hz, hz'⟩ => hh ⟨z, interior_subset hz, hz'⟩
    | some x =>
      cases y with
      | none =>
        obtain ⟨L, hL, hx⟩ := hLocal x
        refine ⟨e '' interior L, (e '' L)ᶜ, hOld _ isOpen_interior, hNew L hL,
          ⟨x, hx, rfl⟩, ?_, ?_⟩
        · rintro ⟨z, _, hz⟩
          cases hz
        · exact Set.disjoint_left.mpr fun _ ⟨z, hz, hz'⟩ hh => hh ⟨z, interior_subset hz, hz'⟩
      | some y =>
        obtain ⟨U, V, hU, hV, hx, hy, hDisj⟩ := t2_separation (show x ≠ y from fun h => hxy (congrArg some h))
        exact ⟨e '' U, e '' V, hOld U hU, hOld V hV, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩,
          hDisj.image (show Set.InjOn e Set.univ from (Option.some_injective Y).injOn)
            (Set.subset_univ U) (Set.subset_univ V)⟩
  have hLind : LindelofSpace (Option Y) := by
    apply isLindelof_univ_iff.mp
    rw [isLindelof_iff_countable_subcover]
    intro ι U hU hCover
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hCover (Set.mem_univ (none : Option Y)))
    have hL : IsLindelof (e ⁻¹' U i)ᶜ := (hU i).2 hi
    have hCoverY : (e ⁻¹' U i)ᶜ ⊆ ⋃ j, e ⁻¹' U j := by
      intro y _
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hCover (Set.mem_univ (e y)))
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
    obtain ⟨T, hCount, hT⟩ := hL.elim_countable_subcover (fun j => e ⁻¹' U j)
      (fun j => (hU j).1) hCoverY
    refine ⟨insert i T, hCount.insert i, ?_⟩
    intro x _
    by_cases hx : x ∈ U i
    · exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Set.mem_insert i T, hx⟩⟩
    · cases x with
      | none => exact (hx hi).elim
      | some y =>
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hT (show y ∈ (e ⁻¹' U i)ᶜ from hx))
        obtain ⟨hjT, hy⟩ := Set.mem_iUnion.mp hj
        exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨Set.mem_insert_of_mem i hjT, hy⟩⟩
  refine ⟨Option Y, t, hHaus, hLind, ?_, Set.range e, none, ?_, ?_⟩
  · intro S hS
    obtain ⟨U, hU, rfl⟩ := hS.eq_iInter_nat
    change good (⋂ n, U n)
    constructor
    · rw [Set.preimage_iInter]
      exact hP _ (IsGδ.iInter_of_isOpen fun n => (hU n).1)
    · intro hNone
      rw [Set.preimage_iInter, Set.compl_iInter]
      exact isLindelof_iUnion fun n => (hU n).2 (Set.mem_iInter.mp hNone n)
  · constructor
    · apply mem_closure_iff.mpr
      intro U hU hn
      have hNonempty : (e ⁻¹' U).Nonempty := by
        by_contra! h
        apply hNot
        apply isLindelof_univ_iff.mp
        simpa only [h, Set.compl_empty] using hU.2 hn
      obtain ⟨y, hy⟩ := hNonempty
      exact ⟨e y, hy, ⟨y, rfl⟩⟩
    · rintro ⟨y, hy⟩
      cases hy
  · intro D hD hDisc hIn
    have hDiscY : IsDiscrete (e ⁻¹' D) := hDisc.preimage cont.continuousOn (Option.some_injective Y)
    have hL := hDiscrete _ hDiscY
    have hn : (none : Option Y) ∈ (e '' closure (e ⁻¹' D))ᶜ := by
      rintro ⟨y, _, hy⟩
      cases hy
    obtain ⟨z, hz, hzD⟩ := mem_closure_iff.mp hIn _ (hNew _ hL) hn
    obtain ⟨y, rfl⟩ := hD hzD
    exact hz ⟨y, subset_closure (show y ∈ e ⁻¹' D from hzD), rfl⟩

end OMA.R_mo_330892_R1
