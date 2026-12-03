import OMAStatements.S_mo_293009

theorem OMA.solution : type_of% @OMA.S_mo_293009.main := by
  intro A V _ _ _ _ _ _ _ _
  haveI : Nontrivial V := IsSimpleModule.nontrivial A V
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hscalar : ∀ a : A, ∃ c : ℂ, ∀ v : V, a • v = c • v := by
    intro a
    let φ : Module.End ℂ V :=
      { toFun := fun v => a • v
        map_add' := fun x y => smul_add a x y
        map_smul' := fun c x => by
          simp only [RingHom.id_apply]
          rw [← algebraMap_smul A c x, ← algebraMap_smul A c (a • x), smul_smul, smul_smul,
            mul_comm] }
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue φ
    let K : Submodule A V :=
      { carrier := {v : V | a • v = c • v}
        add_mem' := fun {x y} hx hy => by
          show a • (x + y) = c • (x + y)
          rw [smul_add, smul_add, hx, hy]
        zero_mem' := by show a • (0 : V) = c • (0 : V); simp
        smul_mem' := fun b {x} hx => by
          show a • (b • x) = c • (b • x)
          rw [smul_smul, mul_comm, ← smul_smul, hx, ← algebraMap_smul A c x,
            ← algebraMap_smul A c (b • x), smul_smul, smul_smul, mul_comm] }
    have hKne : K ≠ ⊥ := by
      obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
      intro hbot
      have hvK : v ∈ K := by
        show a • v = c • v
        exact hv.apply_eq_smul
      rw [hbot, Submodule.mem_bot] at hvK
      exact hv.2 hvK
    have hKtop : K = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top K).resolve_left hKne
    refine ⟨c, fun v => ?_⟩
    have hvK : v ∈ K := hKtop ▸ Submodule.mem_top
    exact hvK
  let L : Submodule A V :=
    { carrier := (Submodule.span ℂ ({v₀} : Set V) : Set V)
      add_mem' := fun hx hy => Submodule.add_mem _ hx hy
      zero_mem' := Submodule.zero_mem _
      smul_mem' := fun a {x} hx => by
        obtain ⟨c, hc⟩ := hscalar a
        rw [hc x]
        exact Submodule.smul_mem _ c hx }
  have hLne : L ≠ ⊥ := by
    intro hbot
    have hvL : v₀ ∈ L := Submodule.subset_span (Set.mem_singleton v₀)
    rw [hbot, Submodule.mem_bot] at hvL
    exact hv₀ hvL
  have hLtop : L = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top L).resolve_left hLne
  have hspan_top : Submodule.span ℂ ({v₀} : Set V) = ⊤ := by
    ext v
    simp only [Submodule.mem_top, iff_true]
    have hvL : v ∈ L := hLtop ▸ Submodule.mem_top
    exact hvL
  rw [← finrank_top ℂ V, ← hspan_top, finrank_span_singleton hv₀]
