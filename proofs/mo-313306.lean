import OMAStatements.S_mo_313306

/-! The columns `(1,1)` and `(1,2)` satisfy the support conditions and form a basis. -/
open OMA.S_mo_313306

theorem OMA.solution : type_of% @OMA.S_mo_313306.main := by
  let d : Plane →ₗ[ℚ] Plane :=
    { toFun := fun x => (x.1 + x.2, x.1 + 2*x.2)
      map_add' := by intro x y; ext <;> simp <;> ring
      map_smul' := by intro a x; ext <;> simp <;> ring }
  have hsur : Function.Surjective d := by
    rintro ⟨a,b⟩
    exact ⟨(2*a-b,b-a), by ext <;> dsimp [d] <;> ring⟩
  have htop := LinearMap.range_eq_top.mpr hsur
  have hx : (1,0) ∈ axis := by rfl
  let v : axis := ⟨(1,0),hx⟩
  have hv : v ≠ 0 := by intro h; have := congrArg (fun w : axis => w.val.1) h; norm_num [v] at this
  letI : Nontrivial axis := ⟨⟨v,0,hv⟩⟩
  have hp : 0 < Module.finrank ℚ axis := Module.finrank_pos
  refine ⟨d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [d]
  · norm_num [d]
  · norm_num [d]
  · norm_num [d]
  · rw [htop, top_inf_eq]
    exact hp
  · rw [htop]
    have hz : Module.finrank ℚ (Plane ⧸ (⊤ : Submodule ℚ Plane)) = 0 := Module.finrank_zero_of_subsingleton
    rwa [hz]
