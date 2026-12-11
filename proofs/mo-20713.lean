import OMAStatements.S_mo_20713

open OMA.S_mo_20713
open scoped nonZeroDivisors

private theorem polyMap_injective : Function.Injective polyMap := by
  have hS : S ≤ R⁰ := by
    apply Submonoid.closure_le.mpr
    intro p hp
    exact mem_nonZeroDivisors_iff_ne_zero.mpr hp.1
  have hden : denominators ≤ PowerSeriesRing⁰ := by
    intro z hz
    rcases Submonoid.mem_map.mp hz with ⟨p, hp, rfl⟩
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro he
    apply mem_nonZeroDivisors_iff_ne_zero.mp (hS hp)
    apply MvPolynomial.coe_injective (Fin 2) ℚ
    simpa using he
  exact (IsLocalization.injective (S := Localized) hden).comp
    (MvPolynomial.coe_injective (Fin 2) ℚ)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_20713.main) := by
  rintro ⟨m, hm⟩
  let _ := m
  let q := QuotientAddGroup.mk' constants
  have hq : q 1 = 0 := by
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    refine ⟨1, ?_⟩
    simp
  let x : R := MvPolynomial.X 0
  have hx : q (polyMap x) = 0 := by
    have h : q (polyMap x * 1) = x • q 1 := hm x 1
    simpa only [mul_one, hq, smul_zero] using h
  obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp hx
  have he : MvPolynomial.C a = x := polyMap_injective ha
  have hc := congrArg (MvPolynomial.coeff (Finsupp.single (0 : Fin 2) 1)) he
  have hs : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro h
    have heval := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    simp at heval
  simp [x, MvPolynomial.coeff_C, MvPolynomial.coeff_X, hs] at hc
