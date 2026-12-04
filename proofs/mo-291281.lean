import OMAStatements.S_mo_291281

namespace OMA.P_mo_291281

open OMA.S_mo_291281 IsLocalRing

theorem solution : type_of% @OMA.S_mo_291281.main := by
  intro R _ _ _ p hp
  let Q := R ⧸ p
  let π : R →+* Q := Ideal.Quotient.mk p
  -- Q is a Noetherian local domain!
  have hQ_local : IsLocalRing Q := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
  let _ : IsLocalRing Q := hQ_local
  have hmax_comap : Ideal.comap π (maximalIdeal Q) = maximalIdeal R := by
    apply le_antisymm
    · exact IsLocalRing.le_maximalIdeal (Ideal.IsMaximal.ne_top (Ideal.comap_isMaximal_of_surjective π Ideal.Quotient.mk_surjective))
    · intro r hr
      rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨u, hu_eq⟩ := hu
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : Qˣ).1
      have h1 : π (r * s) = 1 := by
        rw [map_mul, ← hu_eq, hs, Units.mul_inv]
      have hmem : r * s - 1 ∈ p := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, h1, sub_self]
      have hmem_m : r * s - 1 ∈ maximalIdeal R :=
        (IsLocalRing.le_maximalIdeal hp.ne_top) hmem
      have hrs_m : r * s ∈ maximalIdeal R := Ideal.mul_mem_right s _ hr
      have h1_m : (1 : R) ∈ maximalIdeal R := by
        have := Ideal.sub_mem _ hrs_m hmem_m
        simp at this
      exact (maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_m isUnit_one)
  have hmax_map : Ideal.map π (maximalIdeal R) = maximalIdeal Q := by
    rw [← hmax_comap, Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective]
  -- Equivalence: (∃ x : R, maximalIdeal R = p ⊔ Ideal.span {x}) ↔ (maximalIdeal Q).IsPrincipal!
  have hprinc_iff : (∃ x : R, maximalIdeal R = p ⊔ Ideal.span {x}) ↔ (maximalIdeal Q).IsPrincipal := by
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨⟨π x, ?_⟩⟩
      rw [← hmax_map, hx, Ideal.map_sup, Ideal.map_span, Set.image_singleton]
      have hp_zero : Ideal.map π p = ⊥ := by
        rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
      rw [hp_zero, bot_sup_eq]
    · rintro ⟨⟨y, hy⟩⟩
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨x, ?_⟩
      apply le_antisymm
      · intro r hr
        have hrm : π r ∈ maximalIdeal Q := hmax_map ▸ Ideal.mem_map_of_mem π hr
        rw [hy, Submodule.mem_span_singleton] at hrm
        obtain ⟨q, hq⟩ := hrm
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
        have hsub : r - s * x ∈ p := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, smul_eq_mul] at *
          exact sub_eq_zero.mpr hq.symm
        have heq : r = (r - s * x) + s * x := by ring
        rw [heq]
        exact Submodule.add_mem_sup hsub (Ideal.mul_mem_left _ s (Ideal.subset_span rfl))
      · refine sup_le (IsLocalRing.le_maximalIdeal hp.ne_top) ?_
        rw [Ideal.span_singleton_le_iff_mem, ← hmax_comap, Ideal.mem_comap, hy]
        exact Submodule.subset_span rfl
  constructor
  · intro hx
    have hprinc : (maximalIdeal Q).IsPrincipal := hprinc_iff.mp hx
    by_cases hfield : IsField Q
    · let _ : Field Q := hfield.toField
      infer_instance
    · have htfae := IsDiscreteValuationRing.TFAE (R := Q) hfield
      have hic := (htfae.out 4 3).mp hprinc
      exact hic.1
  · intro hdim hic
    rw [hprinc_iff]
    by_cases hfield : IsField Q
    · refine ⟨⟨0, ?_⟩⟩
      let _ : Field Q := hfield.toField
      rw [IsLocalRing.maximalIdeal_eq_bot]
      simp
    · have htfae := IsDiscreteValuationRing.TFAE (R := Q) hfield
      apply (htfae.out 3 4).mp
      refine ⟨hic, maximalIdeal Q, ⟨?_, (maximalIdeal.isMaximal Q).isPrime⟩, ?_⟩
      · intro hbot
        exact hfield (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot)
      · rintro P ⟨hP_ne, hP_prime⟩
        -- In KrullDimLE 1 domain Q, any nonzero prime P is maximal (hence = maximalIdeal Q)!
        by_contra hne
        have hlt1 : (⊥ : PrimeSpectrum Q) < ⟨P, hP_prime⟩ := by
          change (⊥ : Ideal Q) < P
          exact bot_lt_iff_ne_bot.mpr hP_ne
        have hlt2 : (⟨P, hP_prime⟩ : PrimeSpectrum Q) < ⟨maximalIdeal Q, (maximalIdeal.isMaximal Q).isPrime⟩ := by
          change P < maximalIdeal Q
          exact lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hP_prime.ne_top) hne
        have hlen : (2 : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum Q) := by
          let hseries : LTSeries (PrimeSpectrum Q) :=
            { length := 2
              toFun := ![⊥, ⟨P, hP_prime⟩, ⟨maximalIdeal Q, (maximalIdeal.isMaximal Q).isPrime⟩]
              step := fun i => by
                fin_cases i
                · exact hlt1
                · exact hlt2 }
          rw [Order.krullDim]
          exact le_iSup (fun s : LTSeries (PrimeSpectrum Q) => (s.length : WithBot ℕ∞)) hseries
        have hle1 : ringKrullDim Q ≤ 1 := hdim.krullDim_le
        change Order.krullDim (PrimeSpectrum Q) ≤ 1 at hle1
        have h21 : (2 : WithBot ℕ∞) ≤ 1 := hlen.trans hle1
        norm_cast at h21

end OMA.P_mo_291281

theorem OMA.solution : type_of% @OMA.S_mo_291281.main :=
  OMA.P_mo_291281.solution
