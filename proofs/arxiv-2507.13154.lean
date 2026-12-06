import OMAStatements.S_arxiv_2507_13154

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_13154.main := by
  intro A _ _ _ _
  have hbij : Function.Bijective (fun x : A => x + x) ↔ Odd (Fintype.card A) := by
    constructor
    · intro hf
      rw [← Nat.not_even_iff_odd]
      rintro ⟨k, hk⟩
      have hdvd : 2 ∣ Fintype.card (Multiplicative A) := by
        rw [Fintype.card_multiplicative]
        exact ⟨k, by omega⟩
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card 2 hdvd
      have hx2 : x ^ 2 = 1 := by
        rw [← hx]
        exact pow_orderOf_eq_one x
      have hx1 : x ≠ 1 := by
        intro h1
        rw [h1, orderOf_one] at hx
        omega
      have hfx : (fun y : A => y + y) (Multiplicative.toAdd x) =
          (fun y : A => y + y) 0 := by
        simp only [zero_add]
        have : Multiplicative.toAdd (x ^ 2) = Multiplicative.toAdd (1 : Multiplicative A) :=
          congrArg Multiplicative.toAdd hx2
        simpa [sq, toAdd_mul, toAdd_one] using this
      have h0 := hf.injective hfx
      exact hx1 (by simpa using congrArg Multiplicative.ofAdd h0)
    · rintro ⟨k, hk⟩
      rw [← Finite.injective_iff_bijective]
      intro x y hxy
      have h2 : (x - y) + (x - y) = 0 := by
        calc (x - y) + (x - y) = (x + x) - (y + y) := by abel
          _ = 0 := sub_eq_zero.mpr hxy
      have h2smul : 2 • (x - y) = 0 := by
        simpa [two_nsmul] using h2
      have hcard : Fintype.card A • (x - y) = 0 := card_nsmul_eq_zero
      rw [hk, add_nsmul, one_nsmul, mul_nsmul] at hcard
      rw [h2smul, smul_zero, zero_add] at hcard
      exact sub_eq_zero.mp hcard
  refine ⟨hbij, fun hodd => ?_⟩
  have hf := hbij.mpr hodd
  refine ⟨Measurable.of_discrete, ?_⟩
  ext s hs
  rw [MeasureTheory.Measure.map_apply Measurable.of_discrete hs]
  rw [MeasureTheory.Measure.count_apply hs,
    MeasureTheory.Measure.count_apply (Measurable.of_discrete hs)]
  congr 1
  change (⇑(Equiv.ofBijective (fun x => x + x) hf) ⁻¹' s).encard = s.encard
  rw [← Equiv.image_symm_eq_preimage (Equiv.ofBijective _ hf) s]
  exact (Equiv.ofBijective _ hf).symm.injective.encard_image s
