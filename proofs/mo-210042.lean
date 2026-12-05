import OMAStatements.S_mo_210042

open Polynomial Set in
theorem OMA.solution : type_of% @OMA.S_mo_210042.main := by
  intro k _
  simp only
  have hloc : {p : PrimeSpectrum k[X] | Function.Surjective
      (fun f : p.asIdeal.ResidueField[X] =>
        (C (algebraMap k[X] p.asIdeal.ResidueField X) * X - 1) * f)} =
      {p | (X : k[X]) ∈ p.asIdeal} := by
    ext p
    simp only [mem_setOf_eq]
    rw [← Ideal.algebraMap_residueField_eq_zero]
    generalize algebraMap k[X] p.asIdeal.ResidueField X = c
    constructor
    · intro hs
      obtain ⟨f, hf⟩ := hs 1
      have hu : IsUnit (C c * X - 1 : p.asIdeal.ResidueField[X]) := IsUnit.of_mul_eq_one _ hf
      obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp hu
      have := congrArg (fun q => Polynomial.coeff q 1) hr
      simp [Polynomial.coeff_one] at this
      exact this.symm
    · intro hc g
      refine ⟨-g, ?_⟩
      simp [hc]
  rw [hloc]
  refine ⟨rfl, ?_, ?_⟩
  · refine ⟨⟨Ideal.span {X}, (Ideal.span_singleton_prime X_ne_zero).mpr prime_X⟩, ?_⟩
    exact Ideal.subset_span rfl
  · intro hopen
    let P0 : PrimeSpectrum k[X] := ⟨Ideal.span {X}, (Ideal.span_singleton_prime X_ne_zero).mpr prime_X⟩
    let Pb : PrimeSpectrum k[X] := ⟨⊥, Ideal.isPrime_bot⟩
    have hsp : Pb ⤳ P0 := (PrimeSpectrum.le_iff_specializes Pb P0).mp bot_le
    have hmem := hsp.mem_open hopen (show (X : k[X]) ∈ P0.asIdeal from Ideal.subset_span rfl)
    have : (X : k[X]) = 0 := hmem
    exact X_ne_zero this
