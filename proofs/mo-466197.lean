import OMAStatements.S_mo_466197

namespace OMA.P_mo_466197

open OMA.S_mo_466197

theorem solution : type_of% @OMA.S_mo_466197.main := by
  intro k A _ _ _ d a ha s hs
  dsimp only
  let R := MvPolynomial (Fin d) k
  let f : R →ₐ[k] A := MvPolynomial.aeval a
  let _ : Algebra R A := f.toRingHom.toAlgebra
  have hfinj : Function.Injective f := (injective_iff_map_eq_zero f).mpr (algebraicIndependent_iff.mp ha)
  constructor
  · rintro ⟨_, hfin⟩ x _
    exact Algebra.IsIntegral.isIntegral (R := R) x
  · intro hint
    refine ⟨hfinj, ?_⟩
    -- Since Algebra.adjoin k s = ⊤, also Algebra.adjoin R s = ⊤!
    have hadj_top : Algebra.adjoin R (s : Set A) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ Algebra.adjoin k (s : Set A) := hs ▸ Algebra.mem_top
      have hsub : (Algebra.adjoin k (s : Set A) : Set A) ⊆ (Algebra.adjoin R (s : Set A) : Set A) := by
        change Algebra.adjoin k (s : Set A) ≤ (Algebra.adjoin R (s : Set A)).restrictScalars k
        rw [Algebra.adjoin_le_iff]
        exact Algebra.subset_adjoin
      exact hsub hx
    have hfg : (Algebra.adjoin R (s : Set A)).toSubmodule.FG :=
      fg_adjoin_of_finite s.finite_toSet hint
    obtain ⟨t, ht⟩ := hfg
    refine ⟨⟨t, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ (Algebra.adjoin R (s : Set A)).toSubmodule := by
      rw [hadj_top]
      trivial
    rwa [← ht] at hx

end OMA.P_mo_466197

theorem OMA.solution : type_of% @OMA.S_mo_466197.main :=
  OMA.P_mo_466197.solution
