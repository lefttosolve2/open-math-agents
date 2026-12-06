import OMAStatements.S_mo_471104

open Filter OMA.S_mo_471104
open scoped SetRel Uniformity

theorem OMA.solution : type_of% @OMA.S_mo_471104.main := by
  intro X I Y U f
  let F : Filter (X × X) := {
    sets := {R : SetRel X X | ∃ E : ℕ → SetRel X X, IsEntourageChain U f E ∧ E 0 ⊆ R}
    univ_sets := by
      refine ⟨fun _ => Set.univ, ⟨fun _ _ => trivial, fun _ _ _ _ => trivial,
        fun _ _ _ => trivial, fun _ _ => Filter.univ_mem⟩, Set.subset_univ _⟩
    sets_of_superset := fun ⟨E, hE, hsub⟩ hRR' => ⟨E, hE, hsub.trans hRR'⟩
    inter_sets := fun ⟨E₁, hE₁, h1⟩ ⟨E₂, hE₂, h2⟩ => by
      refine ⟨fun n => E₁ n ∩ E₂ n, ⟨?_, ?_, ?_, ?_⟩, Set.inter_subset_inter h1 h2⟩
      · intro n x; exact ⟨hE₁.1 n x, hE₂.1 n x⟩
      · intro n x y hxy; exact ⟨hE₁.2.1 n x y hxy.1, hE₂.2.1 n x y hxy.2⟩
      · intro n p hp
        rcases hp with ⟨z, hxz, hzy⟩
        exact ⟨hE₁.2.2.1 n ⟨z, hxz.1, hzy.1⟩, hE₂.2.2.1 n ⟨z, hxz.2, hzy.2⟩⟩
      · intro n i
        exact Filter.inter_mem (hE₁.2.2.2 n i) (hE₂.2.2.2 n i)
  }
  let core : UniformSpace.Core X := {
    uniformity := F
    refl := by
      intro R ⟨E, hE, hsub⟩ p hp
      rcases p with ⟨x, y⟩
      have hxy : x = y := hp
      subst hxy
      exact hsub (hE.1 0 x)
    symm := by
      intro R ⟨E, hE, hsub⟩
      refine ⟨E, hE, fun p hp => ?_⟩
      exact hsub (hE.2.1 0 p.1 p.2 hp)
    comp := by
      intro R ⟨E, hE, hsub⟩
      refine Filter.mem_of_superset (Filter.mem_lift' (t := E 1) ?_) ((hE.2.2.1 0).trans hsub)
      exact ⟨fun n => E (n + 1), ⟨fun n => hE.1 (n + 1), fun n => hE.2.1 (n + 1),
        fun n => hE.2.2.1 (n + 1), fun n => hE.2.2.2 (n + 1)⟩, Set.Subset.rfl⟩
  }
  let V : UniformSpace X := UniformSpace.ofCore core
  refine ⟨V, ?_, ?_, ?_⟩
  · intro i
    show Filter.Tendsto (fun p : Y i × Y i => (f i p.1, f i p.2)) (@uniformity (Y i) (U i)) F
    intro R ⟨E, hE, hsub⟩
    exact Filter.mem_of_superset (hE.2.2.2 0 i) (Set.preimage_mono hsub)
  · intro W hW R hR
    have hstep : ∀ S ∈ @uniformity X W,
        ∃ T ∈ @uniformity X W, (∀ x y, (x, y) ∈ T → (y, x) ∈ T) ∧ T ○ T ⊆ S := by
      intro S hS
      obtain ⟨T, hT, hTsym, hTcomp⟩ := @comp_symm_of_uniformity X W S hS
      exact ⟨T, hT, fun x y hxy => hTsym hxy, hTcomp⟩
    have hinit : ∃ T ∈ @uniformity X W, (∀ x y, (x, y) ∈ T → (y, x) ∈ T) ∧ T ⊆ R := by
      obtain ⟨T, hT, hTsym, hTcomp⟩ := hstep R hR
      refine ⟨T, hT, hTsym, fun p hp => hTcomp ⟨p.2, hp, @refl_mem_uniformity X W p.2 T hT⟩⟩
    classical
    let next : {T : SetRel X X // T ∈ @uniformity X W} →
        {T : SetRel X X // T ∈ @uniformity X W} :=
      fun S => ⟨(hstep S.1 S.2).choose, (hstep S.1 S.2).choose_spec.1⟩
    let Esub : ℕ → {T : SetRel X X // T ∈ @uniformity X W} :=
      fun n => Nat.rec ⟨hinit.choose, hinit.choose_spec.1⟩ (fun _ prev => next prev) n
    let E : ℕ → SetRel X X := fun n => (Esub n).1
    refine ⟨E, ⟨?_, ?_, ?_, ?_⟩, hinit.choose_spec.2.2⟩
    · intro n x
      exact @refl_mem_uniformity X W x (E n) (Esub n).2
    · intro n x y hxy
      cases n with
      | zero => exact hinit.choose_spec.2.1 x y hxy
      | succ k =>
        exact (hstep (Esub k).1 (Esub k).2).choose_spec.2.1 x y (by dsimp [E, Esub, next] at hxy; exact hxy)
    · intro n
      dsimp [E, Esub, next]
      exact (hstep (Esub n).1 (Esub n).2).choose_spec.2.2
    · intro n i
      exact hW i (Esub n).2
  · intro R
    rfl
