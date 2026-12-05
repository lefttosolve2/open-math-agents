import OMAStatements.S_mo_238476
import Mathlib

open Complex

 theorem OMA.solution : type_of% @OMA.S_mo_238476.main := by
  let L : OMA.S_mo_238476.V →ₗ[ℂ] ℂ :=
    { toFun := fun x => x 2
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp }
  have hL : ∀ x : OMA.S_mo_238476.V, x 2 = 0 → L x = 0 := by
    intro x hx
    exact hx
  have hsub : OMA.S_mo_238476.incidence ⊆ {p : OMA.S_mo_238476.V × OMA.S_mo_238476.V × OMA.S_mo_238476.V | p.2.2 2 = 0} := by
    intro p hp
    have hp' := hp
    rcases hp' with ⟨h1, h2, hs⟩
    have hspan : p.2.2 ∈ Submodule.span ℂ ({p.1, p.2.1} : Set OMA.S_mo_238476.V) := hs
    have hle : Submodule.span ℂ ({p.1, p.2.1} : Set OMA.S_mo_238476.V) ≤ LinearMap.ker L := by
      apply Submodule.span_le.2
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact hL _ h1
      · exact hL _ h2
    have : p.2.2 ∈ LinearMap.ker L := hle hspan
    exact this
  constructor
  · intro p hp
    have hclosed : IsClosed {p : OMA.S_mo_238476.V × OMA.S_mo_238476.V × OMA.S_mo_238476.V | p.2.2 2 = 0} := by
      let X := OMA.S_mo_238476.V × OMA.S_mo_238476.V × OMA.S_mo_238476.V
      have hc : Continuous (fun _ : X => (0 : ℂ)) := continuous_const
      have hcoord : Continuous (fun p : X => p.2.2 2) := by
        exact continuous_apply 2 |>.comp continuous_snd |>.comp continuous_snd
      refine isClosed_eq ?hf ?hg
      all_goals assumption
    exact (closure_minimal hsub hclosed) hp
  · refine ⟨fun i => if i = 2 then 1 else 0, ?_⟩
    simp
