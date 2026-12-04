import OMAStatements.S_mo_291281

open IsLocalRing

theorem OMA.solution : type_of% @OMA.S_mo_291281.main := by
  intro R _ _ _ p _
  have hsurj : Function.Surjective (Ideal.Quotient.mk p) := Ideal.Quotient.mk_surjective
  have : IsLocalRing (R ⧸ p) := IsLocalRing.of_surjective' (Ideal.Quotient.mk p) hsurj
  have hmax : (maximalIdeal R).map (Ideal.Quotient.mk p) = maximalIdeal (R ⧸ p) :=
    map_maximalIdeal_of_surjective _ hsurj
  have h45 : (IsIntegrallyClosed (R ⧸ p) ∧
      ∀ P : Ideal (R ⧸ p), P ≠ ⊥ → P.IsPrime → P = maximalIdeal (R ⧸ p)) ↔
      (maximalIdeal (R ⧸ p)).IsPrincipal :=
    (tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R := R ⧸ p)).out 3 4
  constructor
  · rintro ⟨x, hx⟩
    have hprinc : (maximalIdeal (R ⧸ p)).IsPrincipal := by
      refine ⟨⟨Ideal.Quotient.mk p x, ?_⟩⟩
      rw [← hmax, hx, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span,
        Set.image_singleton]
    exact (h45.mpr hprinc).1
  · intro hdim hic
    have h4 : IsIntegrallyClosed (R ⧸ p) ∧
        ∀ P : Ideal (R ⧸ p), P ≠ ⊥ → P.IsPrime → P = maximalIdeal (R ⧸ p) := by
      refine ⟨hic, fun P hP hPp => ?_⟩
      exact eq_maximalIdeal (Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hdim P hP hPp)
    obtain ⟨⟨y, hy⟩⟩ := h45.mp h4
    obtain ⟨x, rfl⟩ := hsurj y
    refine ⟨x, ?_⟩
    have : IsLocalHom (Ideal.Quotient.mk p) := IsLocalHom.of_surjective _ hsurj
    rw [← maximalIdeal_comap (Ideal.Quotient.mk p), hy]
    have e : (Ideal.span {Ideal.Quotient.mk p x} : Ideal (R ⧸ p)) =
        (Ideal.span {x}).map (Ideal.Quotient.mk p) := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [show (Submodule.span (R ⧸ p) {Ideal.Quotient.mk p x} : Ideal (R ⧸ p)) =
        Ideal.span {Ideal.Quotient.mk p x} from rfl, e,
      Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm]
