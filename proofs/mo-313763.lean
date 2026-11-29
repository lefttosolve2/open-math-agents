import OMAStatements.S_mo_313763

namespace OMA.S_mo_313763

open MvPolynomial

private abbrev R := MvPolynomial (Fin 4) ℚ
private abbrev T := MvPolynomial (Fin 2) ℚ

private noncomputable def generators : Set R :=
  {X 0 - X 1, X 2 - X 3, X 0 * X 1 - X 2 * X 3}

private noncomputable def J : Ideal R := Ideal.span generators

private theorem has_generators : GeneratedByBinomials J := by
  refine ⟨generators, rfl, ?_⟩
  intro f hf
  rcases hf with h | h | h
  · subst f
    exact ⟨{0}, {1}, by decide, by decide, by decide, by simp⟩
  · subst f
    exact ⟨{2}, {3}, by decide, by decide, by decide, by simp⟩
  · obtain rfl : f = X 0 * X 1 - X 2 * X 3 := h
    exact ⟨{0,1}, {2,3}, by decide, by decide, by decide, by
      simp [Finset.prod_insert, show (0 : Fin 4) ≠ 1 by decide,
        show (2 : Fin 4) ≠ 3 by decide]⟩

private def collapse : Fin 4 → Fin 2 := ![0,0,1,1]
private def sectionVar : Fin 2 → Fin 4 := ![0,2]
private noncomputable def relation : T := X 0 ^ 2 - X 1 ^ 2

private theorem first_eq :
    Ideal.Quotient.mk J (X 0) = Ideal.Quotient.mk J (X 1) :=
  (Ideal.Quotient.eq).2 (Ideal.subset_span (Set.mem_insert _ _))

private theorem second_eq :
    Ideal.Quotient.mk J (X 2) = Ideal.Quotient.mk J (X 3) :=
  (Ideal.Quotient.eq).2 (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))

private theorem products_eq :
    Ideal.Quotient.mk J (X 0 * X 1) = Ideal.Quotient.mk J (X 2 * X 3) :=
  (Ideal.Quotient.eq).2 (Ideal.subset_span (by simp [generators]))

/-- Identifying the two pairs of variables leaves just the difference of squares. -/
private theorem mem_J (f : R) : f ∈ J ↔ relation ∣ rename collapse f := by
  let H : Ideal T := Ideal.span {relation}
  let π := (rename (R := ℚ) collapse).toRingHom
  have hle : J ≤ H.comap π := by
    apply Ideal.span_le.mpr
    intro g hg
    change rename collapse g ∈ Ideal.span {relation}
    rcases hg with h | h | h
    · subst g
      simp [collapse]
    · subst g
      simp [collapse]
    · obtain rfl : g = X 0 * X 1 - X 2 * X 3 := h
      simp [collapse, relation, pow_two, Matrix.cons_val_two, Matrix.cons_val_three]
  constructor
  · intro hf
    exact Ideal.mem_span_singleton.mp (hle hf)
  · rintro ⟨q, hq⟩
    let ρ := Ideal.Quotient.mk J
    have retract :
        ρ.comp ((rename (R := ℚ) sectionVar).toRingHom.comp π) = ρ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [π]
      · intro i
        fin_cases i <;> simp [π, collapse, sectionVar, ρ, first_eq, second_eq]
    have hr : ρ (rename sectionVar relation) = 0 := by
      have h := products_eq
      simp only [map_mul, ← first_eq, ← second_eq] at h
      simpa [ρ, relation, sectionVar, pow_two, sub_eq_zero] using h
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change ρ f = 0
    rw [← RingHom.congr_fun retract f]
    change ρ (rename sectionVar (rename collapse f)) = 0
    rw [hq, map_mul, map_mul, hr, zero_mul]

private theorem variable_not_dvd (i : Fin 2) : ¬ (X i : T) ∣ relation := by
  rintro ⟨q, h⟩
  fin_cases i
  · have he := congrArg (eval (![0,1] : Fin 2 → ℚ)) h
    norm_num [relation] at he
  · have he := congrArg (eval (![1,0] : Fin 2 → ℚ)) h
    norm_num [relation] at he

private theorem example_cellular : Cellular J := by
  intro i
  left
  intro f hf
  apply (mem_J f).2
  have h := (mem_J _).1 hf
  rw [map_mul, rename_X] at h
  have hp : Prime (X (collapse i) : T) := MvPolynomial.X_prime
  exact (hp.irreducible.isRelPrime_iff_not_dvd.mpr
    (variable_not_dvd _)).symm.dvd_of_dvd_mul_right h

private theorem example_not_primary : ¬ J.IsPrimary := by
  intro hJ
  have hprod : (X 0 - X 2) * (X 0 + X 2) ∈ J := by
    apply (mem_J _).2
    have heq : rename collapse ((X 0 - X 2) * (X 0 + X 2) : R) = relation := by
      simp [relation, collapse]
      ring
    rw [heq]
  rcases (Ideal.isPrimary_iff.mp hJ).2 hprod with h | ⟨n, h⟩
  · obtain ⟨q, hq⟩ := (mem_J _).mp h
    have he := congrArg (eval (![1,-1] : Fin 2 → ℚ)) hq
    norm_num [relation, collapse, Matrix.cons_val_two] at he
  · obtain ⟨q, hq⟩ := (mem_J _).mp h
    have he := congrArg (eval (![1,1] : Fin 2 → ℚ)) hq
    norm_num [relation, collapse, Matrix.cons_val_two] at he

private theorem primary_criterion {A : Type*} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) :
    I.IsPrimary ↔ associatedPrimes A (A ⧸ I) = {I.radical} := by
  refine ⟨associatedPrimes.eq_singleton_of_isPrimary, fun hass ↦ ?_⟩
  have hr : IsAssociatedPrime I.radical (A ⧸ I) :=
    AssociatedPrimes.mem_iff.mp (by simp [hass])
  apply Ideal.isPrimary_iff.mpr
  refine ⟨fun h ↦ hr.isPrime.ne_top (by simp [h, Ideal.radical_top]), ?_⟩
  intro f g hfg
  by_cases hf : f ∈ I
  · exact Or.inl hf
  right
  have hne : Ideal.Quotient.mk I f ≠ 0 := fun h ↦ hf (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨P, hP, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing A _ hne
  have heq : P = I.radical := by
    have : P ∈ associatedPrimes A (A ⧸ I) := hP
    simpa [hass] using this
  rw [← heq]
  apply hle
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
    Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, mul_comm]
  exact hfg

end OMA.S_mo_313763

open OMA.S_mo_313763 in
theorem OMA.solution : type_of% @OMA.S_mo_313763.main :=
  ⟨⟨_, has_generators, example_cellular, example_not_primary⟩,
    fun _ _ _ I _ _ ↦ primary_criterion I⟩
