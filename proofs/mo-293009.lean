import OMAStatements.S_mo_293009

theorem OMA.solution : type_of% @OMA.S_mo_293009.main := by
  intro A V _ _ _ _ _ _ _ _
  letI : Nontrivial V := IsSimpleModule.nontrivial A V
  have ha (a : A) : ∃ eig : ℂ, ∀ x : V, a • x = eig • x := by
    let f : Module.End ℂ V :=
      { toFun := fun x => a • x
        map_add' := smul_add _
        map_smul' := fun c x => smul_comm a c x }
    obtain ⟨eig,heig⟩ := f.exists_eigenvalue
    obtain ⟨x,hx⟩ := heig.exists_hasEigenvector
    let S : Submodule A V :=
      { carrier := {y | a • y = eig • y}
        zero_mem' := by simp
        add_mem' := by intro u v hu hv; change a • (u+v) = eig • (u+v); rw [smul_add, smul_add, hu, hv]
        smul_mem' := by
          intro b y hy
          change a • (b • y) = eig • (b • y)
          rw [smul_comm a b, smul_comm eig b]
          exact congrArg (fun x : V => b • x) hy }
    have hs : x ∈ S := hx.apply_eq_smul
    have hn : S ≠ ⊥ := fun h => hx.2 (by simpa [h] using hs)
    have ht : S = ⊤ := (eq_bot_or_eq_top S).resolve_left hn
    refine ⟨eig, fun y => ?_⟩
    exact (show y ∈ S by rw [ht]; trivial)
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  have htop : Submodule.span ℂ ({x} : Set V) = ⊤ := by
    apply top_unique
    intro y _
    have hy : y ∈ Submodule.span A ({x} : Set V) := by
      rw [IsSimpleModule.span_singleton_eq_top A hx]
      trivial
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨eig,heig⟩ := ha a
    exact Submodule.mem_span_singleton.mpr ⟨eig, (heig x).symm⟩
  rw [← finrank_top (R := ℂ) (M := V), ← htop, finrank_span_singleton hx]
