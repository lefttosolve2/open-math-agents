import OMAStatements.S_mo_471104

namespace OMA.P_mo_471104

open OMA.S_mo_471104
open Filter
open scoped SetRel Uniformity

theorem solution : type_of% @OMA.S_mo_471104.main := by
  intro X I Y U f
  let sets : Set (SetRel X X) := {R | ∃ E : ℕ → SetRel X X, IsEntourageChain U f E ∧ E 0 ⊆ R}
  let F : Filter (X × X) :=
    { sets := sets
      univ_sets := by
        refine ⟨fun _ => Set.univ, ⟨fun _ _ => trivial, fun _ _ _ _ => trivial,
          fun _ _ _ => trivial, fun _ i => ?_⟩, Set.subset_univ _⟩
        simp
      sets_of_superset := by
        rintro A B ⟨E, hE, hEA⟩ hAB
        exact ⟨E, hE, hEA.trans hAB⟩
      inter_sets := by
        rintro A B ⟨E₁, hE₁, h1A⟩ ⟨E₂, hE₂, h2B⟩
        refine ⟨fun n => E₁ n ∩ E₂ n, ⟨fun n x => ⟨hE₁.1 n x, hE₂.1 n x⟩,
          fun n x y hxy => ⟨hE₁.2.1 n x y hxy.1, hE₂.2.1 n x y hxy.2⟩,
          fun n p hp => ?_,
          fun n i => ?_⟩, Set.inter_subset_inter h1A h2B⟩
        · rcases hp with ⟨z, hz1, hz2⟩
          exact ⟨hE₁.2.2.1 n ⟨z, hz1.1, hz2.1⟩, hE₂.2.2.1 n ⟨z, hz1.2, hz2.2⟩⟩
        · rw [Set.preimage_inter]
          exact Filter.inter_mem (hE₁.2.2.2 n i) (hE₂.2.2.2 n i) }
  let core : UniformSpace.Core X :=
    { uniformity := F
      refl := by
        rw [Filter.le_def]
        rintro R ⟨E, hE, hER⟩
        intro p hp
        rcases p with ⟨x, y⟩
        have hxy : x = y := hp
        subst hxy
        exact hER (hE.1 0 x)
      symm := by
        rw [Filter.tendsto_def]
        rintro R ⟨E, hE, hER⟩
        refine ⟨E, hE, fun p hp => ?_⟩
        exact hER (hE.2.1 0 p.1 p.2 hp)
      comp := by
        rw [Filter.le_def]
        rintro R ⟨E, hE, hER⟩
        have hmono : Monotone (fun s : SetRel X X => s ○ s) :=
          fun _ _ h _ ⟨z, h1, h2⟩ => ⟨z, h h1, h h2⟩
        rw [Filter.mem_lift'_sets hmono]
        refine ⟨E 1, ?_, (hE.2.2.1 0).trans hER⟩
        exact ⟨fun n => E (n + 1),
          ⟨fun n x => hE.1 (n + 1) x, fun n x y h => hE.2.1 (n + 1) x y h,
           fun n => hE.2.2.1 (n + 1), fun n i => hE.2.2.2 (n + 1) i⟩,
          Set.Subset.rfl⟩ }
  let V : UniformSpace X := UniformSpace.ofCore core
  refine ⟨V, ?_, ?_, fun R => Iff.rfl⟩
  · intro i
    show Filter.Tendsto (fun p : Y i × Y i => (f i p.1, f i p.2)) (@uniformity (Y i) (U i)) F
    rw [Filter.tendsto_def]
    rintro R ⟨E, hE, hER⟩
    exact Filter.mem_of_superset (hE.2.2.2 0 i) (Set.preimage_mono hER)
  · intro W hW
    rw [Filter.le_def]
    intro R hR
    -- Build an entourage chain in W recursively starting below R
    have hex_symm : ∀ S ∈ @uniformity X W, ∃ T ∈ @uniformity X W,
        (∀ x, (x, x) ∈ T) ∧ (∀ x y, (x, y) ∈ T → (y, x) ∈ T) ∧ T ○ T ⊆ S := by
      intro S hS
      rcases (@comp_symm_mem_uniformity_sets X W S hS) with ⟨T, hTmem, hTsymm, hTcomp⟩
      refine ⟨T, hTmem, fun x => @refl_mem_uniformity X W x T hTmem,
        fun x y hxy => hTsymm.symm x y hxy, hTcomp⟩
    have hstep : ∀ S : {S : SetRel X X // S ∈ @uniformity X W},
        {T : SetRel X X // T ∈ @uniformity X W ∧ (∀ x, (x, x) ∈ T) ∧
          (∀ x y, (x, y) ∈ T → (y, x) ∈ T) ∧ T ○ T ⊆ S.val} := fun S =>
      Classical.choice (by
        rcases hex_symm S.val S.property with ⟨T, h1, h2, h3, h4⟩
        exact ⟨⟨T, h1, h2, h3, h4⟩⟩)
    let E0 := hstep ⟨R, hR⟩
    let chain : ℕ → {T : SetRel X X // T ∈ @uniformity X W ∧ (∀ x, (x, x) ∈ T) ∧
        (∀ x y, (x, y) ∈ T → (y, x) ∈ T)} :=
      Nat.rec ⟨E0.val, E0.property.1, E0.property.2.1, E0.property.2.2.1⟩ fun _ prev =>
        let next := hstep ⟨prev.val, prev.property.1⟩
        ⟨next.val, next.property.1, next.property.2.1, next.property.2.2.1⟩
    have hchain_comp : ∀ n, (chain (n + 1)).val ○ (chain (n + 1)).val ⊆ (chain n).val := fun n =>
      (hstep ⟨(chain n).val, (chain n).property.1⟩).property.2.2.2
    have hE0_sub : (chain 0).val ⊆ R := by
      rintro ⟨x, y⟩ hp
      exact E0.property.2.2.2 ⟨x, E0.property.2.1 x, hp⟩
    refine ⟨fun n => (chain n).val,
      ⟨fun n => (chain n).property.2.1,
       fun n => (chain n).property.2.2,
       hchain_comp,
       fun n i => hW i (chain n).property.1⟩,
      hE0_sub⟩

end OMA.P_mo_471104

theorem OMA.solution : type_of% @OMA.S_mo_471104.main :=
  OMA.P_mo_471104.solution
