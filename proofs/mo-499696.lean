import OMAStatements.S_mo_499696

/-!
# Counterexample to constructible implying globally constructible on quasi-compact spaces

We disprove `OMA.S_mo_499696.main` using the compact Hausdorff connected unit interval
`X = [0, 2] ⊆ ℝ` and the open subset `C = [0, 1) ⊆ X`.

Because `X` is compact, Hausdorff, and connected, the only retro-compact open subsets of `X`
are `∅` and `X`, so `C` is not globally constructible in `X`. Yet `X` is covered by the two
open neighborhoods `[0, 2)` and `(0, 2]`, each of which is connected, Hausdorff, and
non-compact (hence has `∅` as its only quasi-compact open subset); thus every open subset
(including `C ∩ U`) is retro-compact open in those subspaces, making `C` constructible.
-/

open OMA.S_mo_499696

namespace OMA.P_mo_499696

private abbrev X0 : Type := Set.Icc (0 : ℝ) 2

private def C0 : Set X0 := {x : X0 | (x : ℝ) < 1}

private lemma compact_X0 : CompactSpace X0 :=
  isCompact_iff_compactSpace.mp isCompact_Icc

private lemma connected_X0 : ConnectedSpace X0 :=
  Subtype.connectedSpace (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 2))

private lemma retroCompact_open_empty_or_univ (W : Set X0)
    (hW_open : IsOpen W) (hW_rc : RetroCompact W) :
    W = ∅ ∨ W = Set.univ := by
  let := compact_X0
  let := connected_X0
  have hW_comp : IsCompact W := by
    simpa [Set.inter_univ] using hW_rc Set.univ isOpen_univ isCompact_univ
  have hW_clopen : IsClopen W := ⟨hW_comp.isClosed, hW_open⟩
  exact isClopen_iff.mp hW_clopen

private lemma not_globallyConstructible_C0 : ¬ GloballyConstructible C0 := by
  rintro ⟨n, U, V, hU, hV, hC⟩
  have hterm : ∀ i : Fin n,
      U i ∩ (Set.univ \ V i) = ∅ ∨ U i ∩ (Set.univ \ V i) = Set.univ := by
    intro i
    rcases retroCompact_open_empty_or_univ (U i) (hU i).1 (hU i).2 with hUi | hUi <;>
    rcases retroCompact_open_empty_or_univ (V i) (hV i).1 (hV i).2 with hVi | hVi <;>
    simp [hUi, hVi]
  by_cases hex : ∃ i : Fin n, U i ∩ (Set.univ \ V i) = Set.univ
  · obtain ⟨i, hi⟩ := hex
    have h2 : (⟨2, by norm_num⟩ : X0) ∈ C0 := by
      rw [hC, Set.mem_iUnion]
      exact ⟨i, by rw [hi]; trivial⟩
    change (2 : ℝ) < 1 at h2
    norm_num at h2
  · have h0 : (⟨0, by norm_num⟩ : X0) ∈ C0 := by
      change (0 : ℝ) < 1
      norm_num
    rw [hC, Set.mem_iUnion] at h0
    obtain ⟨i, hi⟩ := h0
    rcases hterm i with h_empty | h_univ
    · rw [h_empty] at hi
      exact hi
    · exact hex ⟨i, h_univ⟩

private lemma globallyConstructible_open_of_not_compact_connected
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    (hnot : ¬ CompactSpace Y) {S : Set Y} (hS : IsOpen S) :
    GloballyConstructible S := by
  have hS_rc : RetroCompact S := by
    intro K hK_open hK_comp
    have hK_clopen : IsClopen K := ⟨hK_comp.isClosed, hK_open⟩
    rcases isClopen_iff.mp hK_clopen with rfl | rfl
    · simp [isCompact_empty]
    · exfalso
      exact hnot ⟨hK_comp⟩
  have hE_rc : RetroCompact (∅ : Set Y) := by
    intro K _ _
    simp [isCompact_empty]
  refine ⟨1, fun _ => S, fun _ => ∅, fun _ => ⟨hS, hS_rc⟩, fun _ => ⟨isOpen_empty, hE_rc⟩, ?_⟩
  ext y
  simp

private lemma isOpen_C0 : IsOpen C0 :=
  isOpen_Iio.preimage continuous_subtype_val

private lemma constructible_C0 : Constructible C0 := by
  intro x
  by_cases hx : (x : ℝ) < 2
  · let U : Set X0 := {y : X0 | (y : ℝ) < 2}
    have hU_open : IsOpen U := isOpen_Iio.preimage continuous_subtype_val
    let e : ↥U ≃ₜ Set.Ico (0 : ℝ) 2 :=
      { toFun := fun z => ⟨z.1.1, z.1.2.1, z.2⟩
        invFun := fun w => ⟨⟨w.1, w.2.1, le_of_lt w.2.2⟩, w.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := Continuous.subtype_mk
          (continuous_subtype_val.comp continuous_subtype_val) _
        continuous_invFun := Continuous.subtype_mk
          (Continuous.subtype_mk continuous_subtype_val _) _ }
    have : ConnectedSpace (Set.Ico (0 : ℝ) 2) :=
      Subtype.connectedSpace (isConnected_Ico (by norm_num : (0 : ℝ) < 2))
    have : ConnectedSpace ↥U :=
      e.symm.surjective.connectedSpace e.symm.continuous
    have hnot : ¬ CompactSpace ↥U := by
      intro hcomp
      have hIco_comp : IsCompact (Set.Ico (0 : ℝ) 2) := by
        have himg : Set.range (fun w : ↥U => (e w : ℝ)) = Set.Ico (0 : ℝ) 2 := by
          ext r
          constructor
          · rintro ⟨w, rfl⟩
            exact (e w).2
          · intro hr
            refine ⟨e.symm ⟨r, hr⟩, ?_⟩
            simp
        rw [← himg]
        exact isCompact_range (continuous_subtype_val.comp e.continuous)
      have hIco_closed : IsClosed (Set.Ico (0 : ℝ) 2) := hIco_comp.isClosed
      have h2 : (2 : ℝ) ∈ Set.Ico (0 : ℝ) 2 := by
        rw [← hIco_closed.closure_eq, closure_Ico (by norm_num : (0 : ℝ) ≠ 2)]
        exact ⟨by norm_num, le_rfl⟩
      exact absurd h2.2 (lt_irrefl 2)
    refine ⟨U, hU_open, hx, ?_⟩
    exact globallyConstructible_open_of_not_compact_connected hnot
      (isOpen_C0.preimage continuous_subtype_val)
  · have hx_pos : (0 : ℝ) < (x : ℝ) := by
      have hx2 : (2 : ℝ) ≤ (x : ℝ) := le_of_not_gt hx
      linarith
    let U : Set X0 := {y : X0 | (0 : ℝ) < (y : ℝ)}
    have hU_open : IsOpen U := isOpen_Ioi.preimage continuous_subtype_val
    let e : ↥U ≃ₜ Set.Ioc (0 : ℝ) 2 :=
      { toFun := fun z => ⟨z.1.1, z.2, z.1.2.2⟩
        invFun := fun w => ⟨⟨w.1, le_of_lt w.2.1, w.2.2⟩, w.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := Continuous.subtype_mk
          (continuous_subtype_val.comp continuous_subtype_val) _
        continuous_invFun := Continuous.subtype_mk
          (Continuous.subtype_mk continuous_subtype_val _) _ }
    have : ConnectedSpace (Set.Ioc (0 : ℝ) 2) :=
      Subtype.connectedSpace (isConnected_Ioc (by norm_num : (0 : ℝ) < 2))
    have : ConnectedSpace ↥U :=
      e.symm.surjective.connectedSpace e.symm.continuous
    have hnot : ¬ CompactSpace ↥U := by
      intro hcomp
      have hIoc_comp : IsCompact (Set.Ioc (0 : ℝ) 2) := by
        have himg : Set.range (fun w : ↥U => (e w : ℝ)) = Set.Ioc (0 : ℝ) 2 := by
          ext r
          constructor
          · rintro ⟨w, rfl⟩
            exact (e w).2
          · intro hr
            refine ⟨e.symm ⟨r, hr⟩, ?_⟩
            simp
        rw [← himg]
        exact isCompact_range (continuous_subtype_val.comp e.continuous)
      have hIoc_closed : IsClosed (Set.Ioc (0 : ℝ) 2) := hIoc_comp.isClosed
      have h0 : (0 : ℝ) ∈ Set.Ioc (0 : ℝ) 2 := by
        rw [← hIoc_closed.closure_eq, closure_Ioc (by norm_num : (0 : ℝ) ≠ 2)]
        exact ⟨le_rfl, by norm_num⟩
      exact absurd h0.1 (lt_irrefl 0)
    refine ⟨U, hU_open, hx_pos, ?_⟩
    exact globallyConstructible_open_of_not_compact_connected hnot
      (isOpen_C0.preimage continuous_subtype_val)

end OMA.P_mo_499696

/-- Disproof of `OMA.S_mo_499696.main`: on `X = [0, 2]`, `[0, 1)` is constructible
locally via `[0, 2)` and `(0, 2]`, yet not globally constructible. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_499696.main) := by
  intro hmain
  have heq := hmain OMA.P_mo_499696.X0 OMA.P_mo_499696.compact_X0 OMA.P_mo_499696.C0
  exact OMA.P_mo_499696.not_globallyConstructible_C0 (heq.mp OMA.P_mo_499696.constructible_C0)
