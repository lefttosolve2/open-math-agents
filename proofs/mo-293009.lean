import OMAStatements.S_mo_293009
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_293009.main := by
  intro A V _ _ _ _ _ _ _ _
  -- the A-action commutes with the complex scalar action
  have hcomm : ∀ (a : A) (c : ℂ) (v : V), a • (c • v) = c • (a • v) := by
    intro a c v
    rw [← algebraMap_smul A c v, ← algebraMap_smul A c (a • v), ← mul_smul, ← mul_smul,
      mul_comm]
  haveI : Nontrivial V := IsSimpleModule.nontrivial A V
  -- Step 1: every element of A acts as a scalar
  have hscalar : ∀ a : A, ∃ μ : ℂ, ∀ v : V, a • v = μ • v := by
    intro a
    let L : Module.End ℂ V :=
      { toFun := fun v => a • v
        map_add' := fun x y => smul_add a x y
        map_smul' := fun c x => hcomm a c x }
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue L
    obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
    have hw1 : a • w = μ • w := hw.apply_eq_smul
    have hw0 : w ≠ 0 := hw.2
    let W : Submodule A V :=
      { carrier := {v | a • v = μ • v}
        add_mem' := by
          intro x y hx hy
          simp only [Set.mem_setOf_eq] at hx hy ⊢
          rw [smul_add, smul_add, hx, hy]
        zero_mem' := by simp
        smul_mem' := by
          intro b x hx
          simp only [Set.mem_setOf_eq] at hx ⊢
          rw [← mul_smul, mul_comm, mul_smul, hx, hcomm] }
    have hWne : W ≠ ⊥ := by
      intro h
      have hmem : w ∈ W := hw1
      rw [h, Submodule.mem_bot] at hmem
      exact hw0 hmem
    have hWtop : W = ⊤ := (eq_bot_or_eq_top W).resolve_left hWne
    refine ⟨μ, fun v => ?_⟩
    have hmem : v ∈ W := by rw [hWtop]; exact Submodule.mem_top
    exact hmem
  -- Step 2: the complex line through a nonzero vector is an A-submodule
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let S : Submodule A V :=
    { carrier := {v | ∃ c : ℂ, c • v₀ = v}
      add_mem' := by
        rintro x y ⟨c, rfl⟩ ⟨d, rfl⟩
        exact ⟨c + d, add_smul c d v₀⟩
      zero_mem' := ⟨0, zero_smul ℂ v₀⟩
      smul_mem' := by
        rintro b x ⟨c, rfl⟩
        obtain ⟨μ, hμ⟩ := hscalar b
        exact ⟨μ * c, by rw [hμ, mul_smul]⟩ }
  have hSne : S ≠ ⊥ := by
    intro h
    have hmem : v₀ ∈ S := ⟨1, one_smul ℂ v₀⟩
    rw [h, Submodule.mem_bot] at hmem
    exact hv₀ hmem
  have hStop : S = ⊤ := (eq_bot_or_eq_top S).resolve_left hSne
  refine finrank_eq_one v₀ hv₀ (fun w => ?_)
  have hmem : w ∈ S := by rw [hStop]; exact Submodule.mem_top
  exact hmem
