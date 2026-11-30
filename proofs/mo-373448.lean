import OMAStatements.S_mo_373448

open Polynomial Ideal

noncomputable section

private abbrev P₂ : Ideal ℤ[X] := Ideal.span {(2 : ℤ[X])}
private abbrev Pₓ : Ideal ℤ[X] := Ideal.span {(X : ℤ[X])}

private theorem primeTwo : Prime (2 : ℤ[X]) := by
  simpa using (Polynomial.prime_C_iff (r := (2 : ℤ))).mpr Int.prime_two

private instance : P₂.IsPrime := (Ideal.span_singleton_prime primeTwo.ne_zero).mpr primeTwo
private instance : Pₓ.IsPrime :=
  (Ideal.span_singleton_prime X_ne_zero).mpr Polynomial.prime_X

private abbrev Denom : Submonoid ℤ[X] := P₂.primeCompl ⊓ Pₓ.primeCompl
private abbrev R : Type := Localization Denom

private instance : IsDomain R :=
  IsLocalization.isDomain_localization (fun _p hp => mem_nonZeroDivisors_of_ne_zero
    (fun e => hp.1 (e.symm ▸ P₂.zero_mem)))

private theorem primeIdealPrincipal {J P : Ideal ℤ[X]} {p : ℤ[X]}
    (hJ : J.IsPrime) (hJ0 : J ≠ ⊥) (hJP : J ≤ P) (hP : P = Ideal.span {p})
    (hp : Prime p) : J.IsPrincipal := by
  obtain ⟨x, hx, hxprime⟩ := hJ.exists_mem_prime_of_ne_bot hJ0
  have hpx : p ∣ x := Ideal.mem_span_singleton.mp (hP ▸ hJP hx)
  have hxp : x ∣ p := (hp.associated_of_dvd hxprime hpx).dvd'
  have hpJ : p ∈ J := J.mem_of_dvd hxp hx
  refine ⟨p, le_antisymm (by simpa only [← hP] using hJP) ?_⟩
  exact (J.span_singleton_le_iff_mem).mpr hpJ

private instance : IsPrincipalIdealRing R := by
  apply IsPrincipalIdealRing.of_prime
  intro I hI
  let J : Ideal ℤ[X] := I.under ℤ[X]
  have hJ : J.IsPrime := (IsLocalization.isPrime_iff_isPrime_disjoint Denom R I).mp hI |>.1
  have hd : Disjoint (Denom : Set ℤ[X]) ↑J :=
    (IsLocalization.isPrime_iff_isPrime_disjoint Denom R I).mp hI |>.2
  have hsub : (J : Set ℤ[X]) ⊆ (P₂ : Set ℤ[X]) ∪ (Pₓ : Set ℤ[X]) := by
    intro p hp
    by_contra h
    exact Set.disjoint_left.mp hd ⟨fun h₂ => h (Or.inl h₂), fun hₓ => h (Or.inr hₓ)⟩ hp
  have hpr : J.IsPrincipal := by
    by_cases hz : J = ⊥
    · rw [hz]
      exact bot_isPrincipal
    · rcases Ideal.subset_union.mp hsub with h | h
      · exact primeIdealPrincipal hJ hz h rfl primeTwo
      · exact primeIdealPrincipal hJ hz h rfl Polynomial.prime_X
  obtain ⟨p, hp⟩ := hpr
  refine ⟨algebraMap ℤ[X] R p, ?_⟩
  calc
    I = Ideal.map (algebraMap ℤ[X] R) J := (IsLocalization.map_under Denom (S := R) I).symm
    _ = _ := by rw [hp, Ideal.map_span, Set.image_singleton]

private noncomputable def evalRat : ℤ[X] →+* ℚ :=
  (Int.castRingHom ℚ).comp (Polynomial.evalRingHom 0)

private theorem evalUnit (p : Denom) : IsUnit (evalRat p) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  have he : (p : ℤ[X]).eval 0 = 0 := by
    have hh : (((p : ℤ[X]).eval 0 : ℤ) : ℚ) = 0 := h
    exact_mod_cast hh
  exact p.property.2 (Ideal.mem_span_singleton.mpr (Polynomial.X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])))

private noncomputable def evalLoc : R →+* ℚ :=
  IsLocalization.lift (M := Denom) (S := R) evalUnit

private theorem evalSurj : Function.Surjective evalLoc := by
  intro v
  let d : Denom := ⟨X + C (v.den : ℤ), by
    constructor
    · intro h
      obtain ⟨f, hf⟩ := Ideal.mem_span_singleton.mp h
      have hh := congrArg (fun p : ℤ[X] => p.coeff 1) hf
      rw [show (2 : ℤ[X]) = C 2 by norm_num, coeff_C_mul] at hh
      simp at hh
      omega
    · intro h
      have hh := Polynomial.X_dvd_iff.mp (Ideal.mem_span_singleton.mp h)
      simp [v.den_nz] at hh⟩
  refine ⟨IsLocalization.mk' R (C v.num) d, ?_⟩
  apply (IsLocalization.lift_mk'_spec evalUnit _ _ d).mpr
  have hn : (v.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr v.den_nz
  have hv : (v.num : ℚ) / (v.den : ℚ) = v := Rat.num_div_den v
  calc
    evalRat (C v.num) = (v.num : ℚ) := by simp [evalRat]
    _ = v * (v.den : ℚ) := (div_eq_iff hn).mp hv
    _ = evalRat d * v := by simp [evalRat, d, mul_comm]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373448.main) := by
  intro H
  let : Algebra R ℚ := evalLoc.toAlgebra
  let : Module.Finite R ℚ := Module.Finite.of_surjective (Algebra.linearMap R ℚ) evalSurj
  have hex : ∃ x : ℚ, x ≠ 0 ∧ ∀ n : ℤ, n ≠ 0 → ∃ y : ℚ, n • y = x := by
    refine ⟨1, one_ne_zero, fun n hn => ⟨(n : ℚ)⁻¹, ?_⟩⟩
    rw [zsmul_eq_mul, mul_inv_cancel₀ (Int.cast_ne_zero.mpr hn)]
  obtain ⟨r, hr, hdiv⟩ := H R ℚ hex
  have hu : ¬IsUnit (2 : R) := by
    intro h
    have hh : IsUnit (algebraMap ℤ[X] R (2 : ℤ[X])) := by rwa [map_ofNat]
    obtain ⟨p, hp, hdp⟩ := (IsLocalization.algebraMap_isUnit_iff Denom (S := R)).mp hh
    exact hp.1 (Ideal.mem_span_singleton.mpr hdp)
  obtain ⟨k, hk⟩ := FiniteMultiplicity.of_not_isUnit hu hr
  obtain ⟨s, hs⟩ := hdiv ((2 : ℤ) ^ (k + 1)) (by positivity)
  apply hk
  exact ⟨s, by simpa [zsmul_eq_mul] using hs.symm⟩
