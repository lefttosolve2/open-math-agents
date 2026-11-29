import OMAStatements.S_mo_454486

open Polynomial
open scoped nonZeroDivisors

namespace OMA454486

-- A primitive square divisor over the fraction field descends by Gauss's lemma.
private theorem squarefree_fraction {A B : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] [CommRing B] [IsDomain B] (f : A →+* B)
    (hf : Function.Injective f) (p : A[X]) (hp : Squarefree (p.map f)) :
    Squarefree (p.map (algebraMap A (FractionRing A))) := by
  classical
  let K := FractionRing A
  let i : A →+* K := algebraMap A K
  have hi : Function.Injective i := IsFractionRing.injective A K
  let : NormalizedGCDMonoid A := Classical.arbitrary _
  intro q hqd
  have hp0 : p ≠ 0 := by
    intro he
    subst p
    exact hp.ne_zero (Polynomial.map_zero f)
  have hpK : p.map i ≠ 0 := (Polynomial.map_ne_zero_iff hi).2 hp0
  have hq0 : q ≠ 0 := by
    intro he
    subst q
    exact hpK (by simpa using hqd)
  by_contra hnu
  have hqpos : 0 < q.natDegree := by
    by_contra! hn
    have he : q = C (q.coeff 0) := eq_C_of_natDegree_le_zero hn
    rw [he, isUnit_C] at hnu
    exact hnu (isUnit_iff_ne_zero.2 (fun h => hq0 (he.trans (h ▸ C_0))))
  let v := IsLocalization.integerNormalization A⁰ q
  let u := v.primPart
  obtain ⟨s, hs, hsq⟩ := IsLocalization.integerNormalization_spec A⁰ q
  change v.map i = s • q at hsq
  have hs0 : i s ≠ 0 := fun h => nonZeroDivisors.ne_zero hs (hi (h.trans (map_zero i).symm))
  have hvq : v.map i ∣ q := by
    rw [hsq, Algebra.smul_def, Polynomial.algebraMap_apply]
    exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hs0)).mul_left_dvd.mpr dvd_rfl
  have huprim : u.IsPrimitive := v.isPrimitive_primPart
  have huq : u.map i ∣ q := by
    apply dvd_trans _ hvq
    rw [v.eq_C_content_mul_primPart, Polynomial.map_mul, mul_comm]
    exact dvd_mul_right _ _
  have hupo : 0 < u.natDegree := by
    have he : (v.map i).natDegree = q.natDegree := by
      rw [hsq, Algebra.smul_def, Polynomial.algebraMap_apply, natDegree_C_mul hs0]
    simpa [natDegree_map_eq_of_injective hi, u, Polynomial.natDegree_primPart] using (he.symm ▸ hqpos : 0 < (v.map i).natDegree)
  have hd : u * u ∣ p := (huprim.mul huprim).dvd_of_fraction_map_dvd_fraction_map (K := K)
    (by rw [Polynomial.map_mul]; exact (mul_dvd_mul huq huq).trans hqd)
  have huB : IsUnit (u.map f) := by
    obtain ⟨r, hr⟩ := hd
    refine hp _ ⟨r.map f, ?_⟩
    rw [hr, Polynomial.map_mul, Polynomial.map_mul]
  exact not_isUnit_of_natDegree_pos _ (by rwa [natDegree_map_eq_of_injective hf]) huB

private theorem derivative_certificate {A B : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [UniqueFactorizationMonoid A] [CommRing B] [IsDomain B] (f : A →+* B)
    (hf : Function.Injective f) (p : A[X]) (hp : Squarefree (p.map f)) :
    ∃ a b : A[X], ∃ c : A, c ≠ 0 ∧ a * p + b * p.derivative = C c := by
  let K := FractionRing A
  let i : A →+* K := algebraMap A K
  have hi : Function.Injective i := IsFractionRing.injective A K
  have hs := PerfectField.separable_iff_squarefree.mpr (squarefree_fraction f hf p hp)
  obtain ⟨u, v, huv⟩ := hs
  let U := IsLocalization.integerNormalization A⁰ u
  let V := IsLocalization.integerNormalization A⁰ v
  obtain ⟨s, hs, hU⟩ := IsLocalization.integerNormalization_spec A⁰ u
  obtain ⟨t, ht, hV⟩ := IsLocalization.integerNormalization_spec A⁰ v
  change U.map i = s • u at hU
  change V.map i = t • v at hV
  refine ⟨C t * U, C s * V, s * t, mul_ne_zero (nonZeroDivisors.ne_zero hs)
    (nonZeroDivisors.ne_zero ht), ?_⟩
  apply (Polynomial.map_injective i hi)
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_mul, map_C, map_C, hU, hV, ← derivative_map, map_C, map_mul,
      Algebra.smul_def, Algebra.smul_def, Polynomial.algebraMap_apply, Polynomial.algebraMap_apply]
  change u * p.map i + v * (p.map i).derivative = 1 at huv
  calc _ = (C (i s) * C (i t)) * (u * p.map i + v * (p.map i).derivative) := by ring
       _ = _ := by rw [huv, mul_one, C_mul]

private theorem natDegree_zero_of_sq_dvd {A : Type*} [CommRing A] [IsDomain A]
    {p q a b : A[X]} {c : A} (hc : c ≠ 0) (hab : a * p + b * p.derivative = C c)
    (h : q * q ∣ p) : q.natDegree = 0 := by
  have hqp : q ∣ p := (dvd_mul_right q q).trans h
  have hqd : q ∣ p.derivative := by
    simpa using pow_sub_one_dvd_derivative_of_pow_dvd (n := 2) (by simpa [pow_two] using h : q ^ 2 ∣ p)
  have hqc : q ∣ C c := hab ▸ dvd_add (hqp.mul_left _) (hqd.mul_left _)
  simpa using natDegree_le_of_dvd hqc (C_ne_zero.mpr hc)

open MvPolynomial in
private noncomputable def asUnivariate {σ A : Type*} [DecidableEq σ] [CommRing A] (j : σ) :
    MvPolynomial σ A ≃ₐ[A] Polynomial (MvPolynomial {k // k ≠ j} A) :=
  (renameEquiv A (Equiv.optionSubtypeNe j).symm).trans (optionEquivLeft A _)

private theorem asUnivariate_map {σ A B : Type*} [DecidableEq σ] [CommRing A] [CommRing B] (j : σ)
    (f : A →+* B) (p : MvPolynomial σ A) :
    asUnivariate j (MvPolynomial.map f p) =
    (asUnivariate j p).map (MvPolynomial.map f) := by
  let L := (asUnivariate (A := B) j).toRingEquiv.toRingHom.comp (MvPolynomial.map f)
  let R := (Polynomial.mapRingHom (MvPolynomial.map f)).comp
    (asUnivariate (A := A) j).toRingEquiv.toRingHom
  change L p = R p
  have hLR : L = R := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [L, R, asUnivariate, MvPolynomial.renameEquiv_apply, MvPolynomial.optionEquivLeft_C]
    · intro x
      by_cases h : x = j
      · subst x
        simp [L, R, asUnivariate, MvPolynomial.renameEquiv_apply, MvPolynomial.optionEquivLeft_X_none]
      · simp [L, R, asUnivariate, MvPolynomial.renameEquiv_apply,
              Equiv.optionSubtypeNe_symm_of_ne h, MvPolynomial.optionEquivLeft_X_some]
  rw [hLR]

private theorem asUnivariate_natDegree {σ A : Type*} [DecidableEq σ] [CommRing A] (j : σ)
    (p : MvPolynomial σ A) : (asUnivariate j p).natDegree = MvPolynomial.degreeOf j p := by
  simpa only [asUnivariate, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply] using
    (MvPolynomial.degreeOf_eq_natDegree j p).symm

private theorem survives_mod {σ : Type*} (p : MvPolynomial σ ℤ) (hp : p ≠ 0) :
    ∃ L : ℕ, ∀ ℓ : ℕ, L < ℓ → MvPolynomial.map (Int.castRingHom (ZMod ℓ)) p ≠ 0 := by
  classical
  have hcoeff : ∃ s, p.coeff s ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.ext p 0 (by simpa using h))
  obtain ⟨s, hs⟩ := hcoeff
  refine ⟨(p.coeff s).natAbs, fun ℓ hℓ hzero => ?_⟩
  have hn : ((p.coeff s : ℤ) : ZMod ℓ) = 0 := by
    simpa [MvPolynomial.coeff_map] using congrArg (MvPolynomial.coeff s) hzero
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn
  have hdn : ℓ ∣ (p.coeff s).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hd
  exact (not_le_of_gt hℓ) (Nat.le_of_dvd (Int.natAbs_pos.mpr hs) hdn)

private theorem result (n : ℕ) (F : MvPolynomial (Fin n) ℤ)
    (hF : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)) :
    ∃ L : ℕ, ∀ ℓ : ℕ, ℓ.Prime → L < ℓ →
      Squarefree (MvPolynomial.map (Int.castRingHom (ZMod ℓ)) F) := by
  classical
  -- A separate Bézout identity bounds the degree of a repeated factor in each variable.
  let A (i : Fin n) := MvPolynomial {j : Fin n // j ≠ i} ℤ
  have hcert (i : Fin n) : ∃ a b : Polynomial (A i), ∃ c : A i, c ≠ 0 ∧
      a * asUnivariate i F + b * (asUnivariate i F).derivative = C c := by
    have hi : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
    apply derivative_certificate (MvPolynomial.map (Int.castRingHom ℚ))
      (MvPolynomial.map_injective _ hi)
    rw [← asUnivariate_map]
    let e := (asUnivariate (A := ℚ) i).toRingEquiv
    intro q hq
    change q * q ∣ e (MvPolynomial.map (Int.castRingHom ℚ) F) at hq
    have hd : e.symm q * e.symm q ∣ MvPolynomial.map (Int.castRingHom ℚ) F := by
      simpa only [map_mul, RingEquiv.symm_apply_apply] using map_dvd e.symm hq
    simpa only [RingEquiv.apply_symm_apply] using (hF _ hd).map e
  choose a b c hc hab using hcert
  choose L hL using fun i => survives_mod (c i) (hc i)
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hF.ne_zero (map_zero _)
  -- Keep the reduction of F nonzero even if the variable set is empty.
  obtain ⟨L₀, hL₀⟩ := survives_mod F hF0
  refine ⟨max L₀ (Finset.univ.sup L), fun ℓ hp hℓ => ?_⟩
  let : Fact ℓ.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod ℓ)
  let P := MvPolynomial.map f F
  have hP : P ≠ 0 := hL₀ ℓ ((le_max_left _ _).trans_lt hℓ)
  intro Q hQ
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    exact hP (by simpa using hQ)
  have hdeg (i : Fin n) : MvPolynomial.degreeOf i Q = 0 := by
    rw [← asUnivariate_natDegree]
    have hci : MvPolynomial.map f (c i) ≠ 0 :=
      hL i ℓ (((Finset.le_sup (f := L) (Finset.mem_univ i)).trans
        (le_max_right _ _)).trans_lt hℓ)
    have hmap := congrArg (Polynomial.map (MvPolynomial.map f)) (hab i)
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← derivative_map,
      ← asUnivariate_map, map_C] at hmap
    exact natDegree_zero_of_sq_dvd hci hmap (by
      simpa using map_dvd (asUnivariate i).toRingEquiv hQ)
  have hvars : Q.vars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi) (hdeg i)
  have hQc := MvPolynomial.vars_eq_empty_iff_eq_C.mp hvars
  rw [hQc]
  apply IsUnit.map
  exact isUnit_iff_ne_zero.mpr (fun h => hQ0 (hQc.trans (h ▸ map_zero _)))

end OMA454486

theorem OMA.solution : type_of% @OMA.S_mo_454486.main :=
  OMA454486.result
