import OMAStatements.S_mo_238476

/-!
# Proof of the planar secant-incidence closure property (`mo-238476`)

Every triple `(x, y, z) ∈ incidence` has `x 2 = 0`, `y 2 = 0`, and `z` in the linear
span of `{x, y}`, so `z` lies in the kernel of the continuous linear coordinate
functional `v ↦ v 2`. Because `{p | p.2.2 2 = 0}` is closed, the closure of `incidence`
remains inside `{p | p.2.2 2 = 0}`, while `e₂` witnesses a vector outside that plane.
-/

namespace OMA.P_mo_238476

open OMA.S_mo_238476

private lemma solve_main :
    (∀ p ∈ closure incidence, p.2.2 2 = 0) ∧
    (∃ z : V, z 2 ≠ 0) := by
  let proj₂ : V →ₗ[ℂ] ℂ := LinearMap.proj 2
  let plane : Set (V × V × V) := {p | p.2.2 2 = 0}
  have hsub : incidence ⊆ plane := by
    intro p hp
    rcases hp with ⟨hp1, hp2, hp3⟩
    have hspan : Submodule.span ℂ ({p.1, p.2.1} : Set V) ≤ LinearMap.ker proj₂ := by
      rw [Submodule.span_le]
      intro v hv
      rcases hv with rfl | rfl
      · simpa [proj₂] using hp1
      · simpa [proj₂] using hp2
    exact hspan hp3
  have hcont : Continuous (fun p : V × V × V => p.2.2 2) :=
    (continuous_apply 2).comp (continuous_snd.comp continuous_snd)
  have hclosed : IsClosed plane := isClosed_singleton.preimage hcont
  refine ⟨closure_minimal hsub hclosed, ?_⟩
  exact ⟨fun i => if i = 2 then 1 else 0, by simp⟩

end OMA.P_mo_238476

theorem OMA.solution : type_of% @OMA.S_mo_238476.main :=
  OMA.P_mo_238476.solve_main
