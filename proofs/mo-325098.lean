import OMAStatements.S_mo_325098

theorem OMA.solution : type_of% @OMA.S_mo_325098.main := by
  refine ⟨fun x _ => x 0, continuous_pi fun _ => continuous_apply 0, ?_, ?_⟩
  · intro U _
    have himg : Set.rangeFactorization (fun x : ℕ → Bool => fun _ : ℕ => x 0) '' U =
        ⋃ x ∈ U, {y : Set.range (fun x : ℕ → Bool => fun _ : ℕ => x 0) | (y : ℕ → Bool) 0 = x 0} := by
      ext y
      simp only [Set.mem_image, Set.mem_iUnion, Subtype.ext_iff]
      constructor
      · rintro ⟨x, hx, hxy⟩
        refine ⟨x, hx, ?_⟩
        change (y : ℕ → Bool) 0 = x 0
        rw [← hxy]
        rfl
      · rintro ⟨x, hx, hyx⟩
        change (y : ℕ → Bool) 0 = x 0 at hyx
        rcases y with ⟨yv, u, rfl⟩
        refine ⟨x, hx, ?_⟩
        ext i
        exact hyx.symm
    rw [himg]
    refine isOpen_biUnion fun x _ => ?_
    change IsOpen ((fun y : Set.range (fun x : ℕ → Bool => fun _ : ℕ => x 0) => (y : ℕ → Bool) 0) ⁻¹' {x 0})
    exact (isOpen_discrete {x 0}).preimage ((continuous_apply 0).comp continuous_subtype_val)
  · intro hfin
    have huniv : Set.Finite (Set.univ : Set ℕ) := by
      refine (hfin 0).subset fun i _ => ?_
      refine ⟨fun _ => false, fun k => if k = 0 then true else false, ?_, ?_⟩
      · intro k hk
        simp [hk]
      · simp
    exact Set.infinite_univ huniv
