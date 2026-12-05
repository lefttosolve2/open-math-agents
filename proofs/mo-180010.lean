import OMAStatements.S_mo_180010

open MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180010.main) := by
  intro h
  set g : MvPolynomial (Fin 1) ℂ := (X 0 - 1) ^ 2 with hg
  set x : Fin 1 → ℂ := fun _ => 1 with hx
  have hZ : zeroLocus ℂ (Ideal.span (Set.range ![g])) = {x} := by
    ext y
    rw [mem_zeroLocus_iff, Set.mem_singleton_iff]
    constructor
    · intro hy
      have := hy g (Ideal.subset_span ⟨0, rfl⟩)
      simp [hg] at this
      funext i
      fin_cases i
      simp [hx, sub_eq_zero.mp this]
    · rintro rfl p hp
      rw [Matrix.range_cons, Matrix.range_empty, Set.union_empty] at hp
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hp
      simp [hg, hx]
  have hT : OMA.S_mo_180010.torusPart (Ideal.span (Set.range ![g])) = {x} := by
    ext y
    simp only [OMA.S_mo_180010.torusPart, Set.mem_setOf_eq, hZ, Set.mem_singleton_iff]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, fun _ => one_ne_zero⟩
  have hmax : (vanishingIdeal ℂ ({x} : Set (Fin 1 → ℂ)) : Ideal (MvPolynomial (Fin 1) ℂ)).IsMaximal :=
    isMaximal_iff_eq_vanishingIdeal_singleton.mpr ⟨x, rfl⟩
  have hrad : (Ideal.span (Set.range ![g])).radical = vanishingIdeal ℂ {x} := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), hZ]
  obtain ⟨p, hp, hdim⟩ := h 1 1 ![g] _ rfl (hrad ▸ hmax.isPrime) (hT ▸ ⟨x, rfl⟩)
  rw [hT] at hp hdim
  rw [Set.mem_singleton_iff] at hp
  subst hp
  have hJ : OMA.S_mo_180010.jacobian ![g] x = 0 := by
    ext i j
    fin_cases i; fin_cases j
    simp [OMA.S_mo_180010.jacobian, hg, hx]
  rw [hJ, Matrix.rank_zero] at hdim
  have : ringKrullDim (MvPolynomial (Fin 1) ℂ ⧸ vanishingIdeal ℂ ({x} : Set (Fin 1 → ℂ))) = 0 :=
    ringKrullDim_eq_zero_of_isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp hmax)
  rw [this] at hdim
  norm_num at hdim
