import OMAStatements.S_mo_504329
import Mathlib

/-!
The right adjoint `R` preserves kernels and monomorphisms, so `S.map R` is exact with a mono
on the left. The map `R.map S.g` is epi: maps out of `R.obj S.X₃` are detected by the separator
`P`, and every `P ⟶ R.obj S.X₃` lifts through `R.map S.g` by adjunction, using that `Q.obj P`
is projective and `S.g` is epi.
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_504329.main := by
  intro A D _ _ _ _ Q R adj P hP _ _ S hS
  have : R.IsRightAdjoint := ⟨Q, ⟨adj⟩⟩
  have := hS.mono_f
  have := hS.epi_g
  have hex : (S.map R).Exact :=
    hS.exact.map_of_mono_of_preservesKernel R inferInstance inferInstance
  have hepi : Epi (R.map S.g) := by
    constructor
    intro Z u v huv
    apply hP.def
    intro h
    have hk := Projective.factorThru_comp ((adj.homEquiv P S.X₃).symm h) S.g
    have e : (adj.homEquiv P S.X₂) (Projective.factorThru ((adj.homEquiv P S.X₃).symm h) S.g) ≫
        R.map S.g = h := by
      rw [← adj.homEquiv_naturality_right, hk, Equiv.apply_symm_apply]
    rw [← e, Category.assoc, Category.assoc, huv]
  exact ShortComplex.ShortExact.mk' hex (inferInstanceAs (Mono (R.map S.f))) hepi
