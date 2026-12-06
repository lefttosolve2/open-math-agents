import OMAStatements.S_mo_291281

open IsLocalRing

theorem OMA.solution : type_of% @OMA.S_mo_291281.main := by
  intro R _ _ _ p _
  let q := Ideal.Quotient.mk p
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have := IsLocalRing.of_surjective' q hq
  have hmap : (maximalIdeal R).map q = maximalIdeal (R ⧸ p) :=
    map_maximalIdeal_of_surjective q hq
  have hk : Ideal.comap q ⊥ = p := Ideal.mk_ker
  have hp : p ≤ maximalIdeal R := le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance)
  have hprincip : (maximalIdeal (R ⧸ p)).IsPrincipal ↔
      ∃ x : R, maximalIdeal R = p ⊔ Ideal.span {x} := by
    constructor
    · rintro ⟨⟨z, hz⟩⟩
      obtain ⟨x, rfl⟩ := hq z
      refine ⟨x, ?_⟩
      have h : (maximalIdeal R).map q = (Ideal.span ({x} : Set R)).map q := by
        rw [hmap, Ideal.map_span, Set.image_singleton, hz]
      have hc := congrArg (Ideal.comap q) h
      rw [Ideal.comap_map_of_surjective q hq, Ideal.comap_map_of_surjective q hq, hk,
        sup_of_le_left hp, sup_comm] at hc
      exact hc
    · rintro ⟨x, hx⟩
      refine ⟨⟨q x, ?_⟩⟩
      rw [← hmap, hx, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span,
        Set.image_singleton]
  have h := tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R ⧸ p)
  constructor
  · intro hx
    have hnormal : IsIntegrallyClosed (R ⧸ p) ∧ _ := (h.out 4 3).mp (hprincip.mpr hx)
    exact hnormal.1
  · intro hdim hnorm
    apply hprincip.mp
    apply (h.out 3 4).mp
    exact ⟨hnorm, fun P hP hprime =>
      eq_maximalIdeal ((Ring.krullDimLE_one_iff_of_isPrime_bot.mp hdim) P hP hprime)⟩
