import OMAStatements.S_mo_169152

open OMA.S_mo_169152
open scoped CStarAlgebra

theorem OMA.solution : type_of% @OMA.S_mo_169152.main := by
  intro X A B C _ _ _ _ α β δ γ comm pullback
  let P := fiberProduct α β
  have closed : IsClosed (P : Set (A × B)) :=
    isClosed_eq ((map_continuous α).comp continuous_fst) ((map_continuous β).comp continuous_snd)
  let : NonUnitalCStarAlgebra P :=
    NonUnitalStarSubalgebra.nonUnitalCStarAlgebra P (h_closed := closed)
  let incl := NonUnitalStarSubalgebraClass.subtype P
  let p := (NonUnitalStarAlgHom.fst ℂ A B).comp incl
  let q := (NonUnitalStarAlgHom.snd ℂ A B).comp incl
  let σ := comparison α β δ γ comm
  obtain ⟨χ, legs, _⟩ := pullback P p q (fun z => z.property)
  have rightInv : Function.RightInverse χ σ := by
    intro z
    exact Subtype.ext (Prod.ext (legs z).1 (legs z).2)
  have composite : χ.comp σ = NonUnitalStarAlgHom.id ℂ X := by
    apply (pullback X δ γ comm).unique
    · intro x
      exact legs (σ x)
    · intro x
      exact ⟨rfl, rfl⟩
  have leftInv : Function.LeftInverse χ σ := DFunLike.congr_fun composite
  refine ⟨⟨χ, leftInv, rightInv⟩, ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hγ, hδ⟩
      apply leftInv.injective
      apply Subtype.ext
      exact Prod.ext (hδ.trans (map_zero δ).symm) (hγ.trans (map_zero γ).symm)
    · rintro rfl
      exact ⟨map_zero γ, map_zero δ⟩
  · ext b
    constructor
    · rintro ⟨a, hab⟩
      let z : P := ⟨(a, b), hab⟩
      exact ⟨χ z, (legs z).2⟩
    · rintro ⟨x, rfl⟩
      exact ⟨δ x, comm x⟩
  · ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      change γ x = 0 at hx
      change α (δ x) = 0
      rw [comm x, hx, map_zero]
    · intro ha
      change α a = 0 at ha
      let z : P := ⟨(a, 0), ha.trans (map_zero β).symm⟩
      exact ⟨χ z, (legs z).2, (legs z).1⟩
