import OMAStatements.S_mo_173146
import Mathlib

/-!
# Proof of MO 173146: Continuous bijection from compact to Hausdorff is a homeomorphism

Using `Continuous.isClosedMap` (`CompactSpace X` and `T2Space Y`), the inverse of
`Equiv.ofBijective f hbij` pulls back every closed set `C ⊆ X` to the closed image `f '' C`,
hence is continuous; the resulting `Homeomorph` witnesses `IsHomeomorph f`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_173146.main := by
  intro X Y _ _ _ _ f hf hbij
  let e : X ≃ Y := Equiv.ofBijective f hbij
  have hinv_cont : Continuous e.symm := by
    rw [continuous_iff_isClosed]
    intro C hC
    have himg : e.symm ⁻¹' C = f '' C := by
      ext y
      constructor
      · intro hy
        exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩
        change e.symm (e x) ∈ C
        simpa using hx
    rw [himg]
    exact hf.isClosedMap C hC
  exact ({ toEquiv := e, continuous_toFun := hf, continuous_invFun := hinv_cont } : X ≃ₜ Y).isHomeomorph
