import OMAStatements.S_mo_294987

open CategoryTheory OMA.S_mo_294987

private theorem terminal_sieve (B : Discrete Unit) (S : Sieve B) :
    S = ⊥ ∨ S = ⊤ := by
  by_cases h : S (𝟙 B)
  · exact Or.inr (Sieve.id_mem_iff_eq_top.mp h)
  · left
    ext A f
    have hAB : A = B := Subsingleton.elim _ _
    subst A
    have hf : f = 𝟙 B := Subsingleton.elim _ _
    simp [hf, h]

theorem OMA.solution : type_of% @OMA.S_mo_294987.main := by
  constructor
  · intro C _ J Q A
    constructor
    · rintro ⟨S, hS, hLocal⟩
      let R ⦃B : C⦄ ⦃f : B ⟶ A⦄ (hf : S f) : Sieve B := (hLocal f hf).choose
      have hR ⦃B : C⦄ ⦃f : B ⟶ A⦄ (hf : S f) :
          R hf ∈ J B ∧ ∀ ⦃D : C⦄ (g : D ⟶ B), R hf g → Q D :=
        (hLocal f hf).choose_spec
      refine ⟨Sieve.bind S.arrows @R, J.bind_covering hS (fun _ _ hf => (hR hf).1), ?_⟩
      rintro D g ⟨B, k, f, hf, hk, rfl⟩
      exact (hR hf).2 k hk
    · rintro ⟨S, hS, hQ⟩
      exact ⟨⊤, J.top_mem A, fun _ f _ =>
        ⟨S.pullback f, J.pullback_stable f hS, fun _ g hg => hQ (g ≫ f) hg⟩⟩
  · let J := GrothendieckTopology.trivial (Discrete Unit)
    refine ⟨Discrete Unit, inferInstance, J, ⟨⟨()⟩⟩, ?_, ?_⟩
    · intro A
      exact ⟨⊤, J.top_mem A, fun _ _ _ => trivial⟩
    · intro h
      obtain ⟨B, _, X, t, e, _, hcover⟩ := h ⟨()⟩
      let _ : TopologicalSpace X := t
      let emptyFamily : OpenSieve X := ⟨∅, fun _ _ _ h => h.elim⟩
      let bottomFamily : OpenSieve X :=
        ⟨Set.Iic ⊥, fun _ _ hUV hV => hUV.trans hV⟩
      have hEmpty : e ⊥ = emptyFamily := by
        apply Subtype.ext
        exact Set.eq_empty_of_subset_empty (by
          change e ⊥ ≤ emptyFamily
          rw [← e.apply_symm_apply emptyFamily, e.le_iff_le]
          exact bot_le)
      have hBottom : e.symm bottomFamily ≠ ⊥ := by
        intro he
        have he' : bottomFamily = emptyFamily := by
          rw [← e.apply_symm_apply bottomFamily, he, hEmpty]
        have hm : (⊥ : TopologicalSpace.Opens X) ∈ bottomFamily.val := by
          change (⊥ : TopologicalSpace.Opens X) ≤ ⊥
          exact le_rfl
        rw [he'] at hm
        exact hm
      have hTop : e.symm bottomFamily = ⊤ :=
        (terminal_sieve _ _).resolve_left hBottom
      have hCovers : Covers bottomFamily := by
        rw [← e.apply_symm_apply bottomFamily]
        exact (hcover _).mp (hTop ▸ J.top_mem B)
      have hEmptySpace (x : X) : False := by
        obtain ⟨U, hU, hx⟩ := hCovers x
        exact (hU : U ≤ ⊥) hx
      have hFalse : (⊥ : Sieve B) ∈ J B :=
        (hcover _).mpr (fun x => (hEmptySpace x).elim)
      exact bot_ne_top (GrothendieckTopology.trivial_covering.mp hFalse)
