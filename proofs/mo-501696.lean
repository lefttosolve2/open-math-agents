import OMAStatements.S_mo_501696
import Mathlib

/-!
Over `R = ℚ`, the unit vectors `eₖ` are linearly independent in `ℚ^ℕ`; the functional on their
span with `eₖ ↦ 1` extends to all of `ℚ^ℕ` (vector spaces). A functional of the form
`x ↦ ∑_{k ∈ s} αₖ xₖ` vanishes on `eₘ` for `m ∉ s`, but the extension takes the value `1` there.
-/

open OMA.S_mo_501696

theorem OMA.solution : type_of% @OMA.S_mo_501696.main := by
  intro H
  have hli : LinearIndependent ℚ (fun k : ℕ => (Pi.single k (1 : ℚ) : ℕ → ℚ)) :=
    Pi.linearIndependent_single_one ℕ ℚ
  let b := Module.Basis.span hli
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (b.constr ℚ (fun _ => (1 : ℚ)))
  obtain ⟨s, α, hs⟩ := H ℚ g
  obtain ⟨m, hm⟩ : ∃ m, m ∉ s := ⟨s.sup id + 1, fun h => by
    have := Finset.le_sup (f := id) h
    simp only [id] at this
    omega⟩
  have h1 : g (Pi.single m 1) = 1 := by
    have := congrArg (fun F => F (b m)) hg
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.constr_basis] at this
    rwa [Module.Basis.span_apply] at this
  have h0 : g (Pi.single m 1) = 0 := by
    rw [hs]
    refine Finset.sum_eq_zero fun k hk => ?_
    have : k ≠ m := fun h => hm (h ▸ hk)
    simp [Pi.single_apply, this]
  rw [h1] at h0
  exact one_ne_zero h0
