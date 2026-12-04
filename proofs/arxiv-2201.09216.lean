import OMAStatements.S_arxiv_2201_09216
import Mathlib

/-!
The images of the `z i` in the quotient by `range d ⊔ C'` form a basis of their span, so a
functional on that span takes the values `y i` on them; extend it to the whole quotient and
compose with the quotient map. The result kills `range d` (so it is a cocycle) and `C'`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_09216.main := by
  intro K C _ _ _ d _ C' _ n z hz y
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ((Module.Basis.span hz).constr K y)
  have hzero : ∀ x ∈ LinearMap.range d ⊔ C',
      (φ.comp (LinearMap.range d ⊔ C').mkQ) x = 0 := by
    intro x hx
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx,
      map_zero]
  refine ⟨φ.comp (LinearMap.range d ⊔ C').mkQ, ?_, ?_, ?_⟩
  · exact LinearMap.ext fun x => hzero _ (Submodule.mem_sup_left (LinearMap.mem_range_self d x))
  · intro x hx
    exact hzero x (Submodule.mem_sup_right hx)
  · intro i
    have h := LinearMap.congr_fun hφ (Module.Basis.span hz i)
    rw [LinearMap.comp_apply, Module.Basis.constr_basis, Submodule.subtype_apply,
      Module.Basis.coe_span_apply] at h
    exact h
