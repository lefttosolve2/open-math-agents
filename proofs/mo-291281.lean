import OMAStatements.S_mo_291281
open IsLocalRing
universe u
open OMA.S_mo_291281
namespace OMAAux_S_mo_291281

theorem main_aux : ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (p : Ideal R) [p.IsPrime],
  ((∃ x : R, maximalIdeal R = p ⊔ Ideal.span {x}) → IsIntegrallyClosed (R ⧸ p)) ∧
  (Ring.KrullDimLE 1 (R ⧸ p) → IsIntegrallyClosed (R ⧸ p) →
    ∃ x : R, maximalIdeal R = p ⊔ Ideal.span {x})  := by
  intro R _ _ _ p _
  have hp : p ≤ maximalIdeal R := le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)
  have : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top ‹_›)
  have : IsLocalRing (R ⧸ p) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  have tfae := tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R ⧸ p)
  have sur := Ideal.Quotient.mk_surjective (I := p)
  have hmax : maximalIdeal (R ⧸ p) = (maximalIdeal R).map (Ideal.Quotient.mk p) :=
    (IsLocalRing.map_maximalIdeal_of_surjective _ sur).symm
  have mapp : p.map (Ideal.Quotient.mk p) = ⊥ := Ideal.map_quotient_self p
  constructor
  · rintro ⟨x, hx⟩
    have pr : (maximalIdeal (R ⧸ p)).IsPrincipal := by
      refine ⟨Ideal.Quotient.mk p x, ?_⟩
      rw [hmax, hx, Ideal.map_sup, mapp, bot_sup_eq, Ideal.map_span, Set.image_singleton]
    have h1 : IsPrincipalIdealRing (R ⧸ p) := (tfae.out 4 0).mp pr
    have h2 : IsIntegrallyClosed (R ⧸ p) ∧
        ∀ P : Ideal (R ⧸ p), P ≠ ⊥ → P.IsPrime → P = maximalIdeal (R ⧸ p) := (tfae.out 0 3).mp h1
    exact h2.1
  · intro hd hic
    have h4 : IsIntegrallyClosed (R ⧸ p) ∧
        ∀ P : Ideal (R ⧸ p), P ≠ ⊥ → P.IsPrime → P = maximalIdeal (R ⧸ p) := by
      refine ⟨hic, fun P hP hP' => ?_⟩
      exact eq_maximalIdeal (hP'.isMaximal_of_ne_bot hP)
    obtain ⟨y, hy⟩ := (tfae.out 3 4).mp h4
    obtain ⟨x, rfl⟩ := sur y
    refine ⟨x, ?_⟩
    have e : (maximalIdeal R).map (Ideal.Quotient.mk p) = (Ideal.span {x}).map (Ideal.Quotient.mk p) := by
      rw [← hmax, hy, Ideal.map_span, Set.image_singleton]
    have := congrArg (Ideal.comap (Ideal.Quotient.mk p)) e
    rw [Ideal.comap_map_of_surjective _ sur, Ideal.comap_map_of_surjective _ sur,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hp, sup_comm] at this
    exact this
end OMAAux_S_mo_291281

theorem OMA.solution : type_of% @OMA.S_mo_291281.main := by exact @OMAAux_S_mo_291281.main_aux
