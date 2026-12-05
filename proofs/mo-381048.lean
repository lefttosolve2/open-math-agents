import OMAStatements.S_mo_381048
import Mathlib

/-!
The map `S` is injective: if `S y = 0` then every functional on `Y` vanishes at `y`, because `T`
is onto the dual of `Y`, so `y = 0` by the Hahn-Banach theorem. It is surjective: a functional
`ψ` on `X` gives the element `ψ ∘ T⁻¹` of the double dual of `Y`, which comes from some `y`
because `Y` is reflexive, and then `S y = ψ`. A continuous linear bijection between Banach spaces
is an isomorphism by the open mapping theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_381048.main := by
  intro X Y _ _ _ _ _ T S hJ hTS
  have hi : Function.Injective S := by
    refine (injective_iff_map_eq_zero S).mpr fun y hy => ?_
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun f => ?_
    obtain ⟨x, rfl⟩ := T.surjective f
    rw [hTS x y, hy]
    rfl
  have hs : Function.Surjective S := by
    intro ψ
    obtain ⟨y, hy⟩ := hJ (ψ.comp (T.symm : StrongDual ℝ Y →L[ℝ] X))
    refine ⟨y, ?_⟩
    ext x
    have h1 : NormedSpace.inclusionInDoubleDual ℝ Y y (T x) =
        (ψ.comp (T.symm : StrongDual ℝ Y →L[ℝ] X)) (T x) := by
      rw [hy]
    rw [NormedSpace.dual_def] at h1
    rw [← hTS x y, h1]
    simp
  have hinj : S.ker = ⊥ := LinearMap.ker_eq_bot.mpr hi
  have hsurj : S.range = ⊤ := LinearMap.range_eq_top.mpr hs
  exact ⟨ContinuousLinearEquiv.ofBijective S hinj hsurj,
    ContinuousLinearEquiv.coe_ofBijective S hinj hsurj⟩
