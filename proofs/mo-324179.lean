import OMAStatements.S_mo_324179
import Mathlib

/-!
Pull a finite open cover of `Y` back to `X` along `f`, refine it there with multiplicity at most
`d + 1`, and pull the refinement back to `Y` along the section `s`. The new sets are open and cover
`Y`; each lies in a set of the original cover because `f ∘ s` is the identity; and the multiplicity
at `y` is the multiplicity of the refinement at `s y`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_324179.main := by
  intro X Y _ _ _ _ f hf hs d hX
  obtain ⟨s, hsc, hsf⟩ := hs
  intro ι _ U hU hcov
  obtain ⟨k, V, hVo, hVc, hVr, hVm⟩ :=
    hX (fun i => f ⁻¹' U i) (fun i => (hU i).preimage hf) (fun x => hcov (f x))
  refine ⟨k, fun j => s ⁻¹' V j, fun j => (hVo j).preimage hsc, fun y => hVc (s y), ?_, ?_⟩
  · intro j
    obtain ⟨i, hi⟩ := hVr j
    refine ⟨i, ?_⟩
    intro y hy
    have h1 : f (s y) ∈ U i := hi hy
    rw [hsf y] at h1
    exact h1
  · intro y
    exact hVm (s y)
