import OMAStatements.S_mo_429289

namespace OMA.P_mo_429289

open OMA.S_mo_429289 Polynomial
open scoped Matrix

theorem solution : type_of% @OMA.S_mo_429289.main := by
  intro n hn p q hp
  dsimp only
  let b := AdjoinRoot.powerBasisAux' (cyclotomic.monic n ℤ)
  let P := Algebra.leftMulMatrix b p
  let Q := Algebra.leftMulMatrix b q
  -- CycloInt n = AdjoinRoot (cyclotomic n ℤ) is an integral domain since cyclotomic n ℤ is irreducible!
  have hirr : Irreducible (cyclotomic n ℤ) := cyclotomic.irreducible hn
  have hprime : Prime (cyclotomic n ℤ) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have hdom : IsDomain (CycloInt n) := by
    have hprimeI : (Ideal.span {cyclotomic n ℤ}).IsPrime :=
      (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
    exact @Ideal.Quotient.isDomain _ _ (Ideal.span {cyclotomic n ℤ}) inferInstance hprimeI
  -- leftMulMatrix b x *ᵥ b.repr y = b.repr (x * y)
  have hmulVec : ∀ x y : CycloInt n, Algebra.leftMulMatrix b x *ᵥ b.repr y = b.repr (x * y) := by
    intro x y
    exact Algebra.leftMulMatrix_mulVec_repr b x y
  -- leftMulMatrix b (x * y) = leftMulMatrix b x * leftMulMatrix b y
  have hmulMat : ∀ x y : CycloInt n,
      Algebra.leftMulMatrix b (x * y) = Algebra.leftMulMatrix b x * Algebra.leftMulMatrix b y := by
    intro x y
    exact map_mul (Algebra.leftMulMatrix b) x y
  -- Since p ≠ 0 and CycloInt n is a domain, P.det ≠ 0!
  have hP_det_ne : P.det ≠ 0 := by
    intro hdet0
    -- Over ℚ, leftMulMatrix b p is singular so has a nonzero kernel vector, hence over ℤ too!
    have hmap : (P.map (Int.castRingHom ℚ)).det = 0 := by
      have hd := RingHom.map_det (Int.castRingHom ℚ) P
      rw [hdet0, map_zero] at hd
      exact hd.symm
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hmap
    -- Clear denominators of v : Fin _ → ℚ to get a nonzero integer vector w!
    let D : ℕ := ∏ i, (v i).den
    have hD_pos : 0 < D := Finset.prod_pos fun i _ => (v i).pos
    let w : Fin (cyclotomic n ℤ).natDegree → ℤ := fun i => (v i).num * ((D / (v i).den : ℕ) : ℤ)
    have hw_cast : ∀ i, (w i : ℚ) = (D : ℚ) * v i := by
      intro i
      dsimp only [w]
      have hdvd : (v i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hden_ne : ((v i).den : ℚ) ≠ 0 := by exact_mod_cast (v i).pos.ne'
      have hdiv : ((D / (v i).den : ℕ) : ℚ) = (D : ℚ) / ((v i).den : ℚ) :=
        Nat.cast_div hdvd hden_ne
      calc (w i : ℚ) = ((v i).num : ℚ) * ((D : ℚ) / ((v i).den : ℚ)) := by
            rw [Int.cast_mul, Int.cast_natCast, hdiv]
        _ = (D : ℚ) * (((v i).num : ℚ) / ((v i).den : ℚ)) := by ring
        _ = (D : ℚ) * v i := by rw [Rat.num_div_den]
    have hw_ne : w ≠ 0 := by
      intro h0
      apply hv_ne
      ext i
      have hi : (w i : ℚ) = 0 := by rw [h0]; simp
      rw [hw_cast i] at hi
      exact (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast hD_pos.ne')
    have hPw : P *ᵥ w = 0 := by
      ext i
      have hq : ((P *ᵥ w) i : ℚ) = 0 := by
        have h1 : ((P *ᵥ w) i : ℚ) = ((P.map (Int.castRingHom ℚ)) *ᵥ (fun j => (w j : ℚ))) i := by
          simp [Matrix.mulVec, dotProduct]
        rw [h1]
        have h2 : (fun j => (w j : ℚ)) = (D : ℚ) • v := by ext j; simp [hw_cast j]
        rw [h2, Matrix.mulVec_smul, hv_ker, smul_zero, Pi.zero_apply]
      exact_mod_cast hq
    let r : CycloInt n := b.repr.symm (Finsupp.equivFunOnFinite.symm w)
    have hr_repr : b.repr r = w := by
      ext i
      simp [r]
    have hpr : p * r = 0 := by
      apply b.repr.injective
      ext i
      have h1 : b.repr (p * r) i = (P *ᵥ b.repr r) i := (congrFun (hmulVec p r) i).symm
      rw [h1, show (b.repr r : Fin _ → ℤ) = w from funext (congrFun hr_repr), hPw, map_zero]
      rfl
    have hr_ne : r ≠ 0 := by
      intro hr0
      apply hw_ne
      ext i
      rw [← congrFun hr_repr i, hr0, map_zero]
      rfl
    let _ : IsDomain (CycloInt n) := hdom
    exact (mul_eq_zero.mp hpr).elim hp hr_ne
  -- Divisibility characterization: (∃ r, p * r = q) ↔ ∀ i, P.det ∣ (P.adjugate *ᵥ b.repr q) i!
  have hdvd_iff : (∃ r : CycloInt n, p * r = q) ↔ ∀ i, P.det ∣ (P.adjugate *ᵥ b.repr q) i := by
    constructor
    · rintro ⟨r, rfl⟩ i
      have h1 : P.adjugate *ᵥ b.repr (p * r) = P.det • b.repr r := by
        rw [← hmulVec p r, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
          Matrix.one_mulVec]
      rw [h1, Pi.smul_apply, smul_eq_mul]
      exact dvd_mul_right P.det _
    · intro hdiv
      let w : Fin (cyclotomic n ℤ).natDegree → ℤ := fun i => (P.adjugate *ᵥ b.repr q) i / P.det
      have hw_mul : P.det • w = P.adjugate *ᵥ b.repr q := by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, w]
        exact Int.mul_ediv_cancel' (hdiv i)
      let r : CycloInt n := b.repr.symm (Finsupp.equivFunOnFinite.symm w)
      have hr_repr : (b.repr r : Fin _ → ℤ) = w := by
        ext i; simp [r]
      refine ⟨r, ?_⟩
      apply b.repr.injective
      ext i
      have h1 : P.det * b.repr (p * r) i = P.det * b.repr q i := by
        have hLHS : P.det • (P *ᵥ w) = P *ᵥ (P.det • w) := by
          rw [Matrix.mulVec_smul]
        have hRHS : P *ᵥ (P.adjugate *ᵥ b.repr q) = P.det • b.repr q := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
        have heq : P.det • (P *ᵥ w) = P.det • b.repr q := by
          rw [hLHS, hw_mul, hRHS]
        have hi := congrFun heq i
        simp only [Pi.smul_apply, smul_eq_mul] at hi
        rw [← congrFun (hmulVec p r) i, hr_repr]
        exact hi
      exact mul_left_cancel₀ hP_det_ne h1
  -- Unit characterization: IsUnit r ↔ (Algebra.leftMulMatrix b r).det.natAbs = 1!
  have hunit_iff : ∀ r : CycloInt n, IsUnit r ↔ (Algebra.leftMulMatrix b r).det.natAbs = 1 := by
    intro r
    constructor
    · rintro ⟨u, rfl⟩
      have h1 : Algebra.leftMulMatrix b (u : CycloInt n) *
          Algebra.leftMulMatrix b ((u⁻¹ : (CycloInt n)ˣ) : CycloInt n) = 1 := by
        rw [← hmulMat, Units.mul_inv, map_one]
      have hd := congrArg Matrix.det h1
      rw [Matrix.det_mul, Matrix.det_one] at hd
      have hnat : (Algebra.leftMulMatrix b (u : CycloInt n)).det.natAbs *
          (Algebra.leftMulMatrix b ((u⁻¹ : (CycloInt n)ˣ) : CycloInt n)).det.natAbs = 1 := by
        rw [← Int.natAbs_mul, hd]; rfl
      exact (mul_eq_one.mp hnat).1
    · intro hdet1
      have hdet_unit : IsUnit (Algebra.leftMulMatrix b r).det :=
        Int.isUnit_iff_natAbs_eq.mpr hdet1
      have hmat_unit : IsUnit (Algebra.leftMulMatrix b r) :=
        (Matrix.isUnit_iff_isUnit_det _).mpr hdet_unit
      obtain ⟨M, hM⟩ := hmat_unit
      let w : Fin (cyclotomic n ℤ).natDegree → ℤ := (M⁻¹ : _) *ᵥ b.repr 1
      let s : CycloInt n := b.repr.symm (Finsupp.equivFunOnFinite.symm w)
      have hs_repr : (b.repr s : Fin _ → ℤ) = w := by ext i; simp [s]
      have hrs : r * s = 1 := by
        apply b.repr.injective
        ext i
        rw [← congrFun (hmulVec r s) i, hs_repr]
        change (Algebra.leftMulMatrix b r *ᵥ ((M⁻¹ : _) *ᵥ b.repr 1)) i = b.repr 1 i
        rw [Matrix.mulVec_mulVec, ← hM, Units.mul_inv, Matrix.one_mulVec]
      exact isUnit_iff_exists_inv.mpr ⟨s, hrs⟩
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨hdvd_iff.mp ⟨u, rfl⟩, ?_⟩
    have hu1 : (Algebra.leftMulMatrix b u).det.natAbs = 1 := (hunit_iff u).mp u.isUnit
    rw [hmulMat, Matrix.det_mul, Int.natAbs_mul, hu1, mul_one]
  · rintro ⟨hdiv, hnorm⟩
    obtain ⟨r, rfl⟩ := hdvd_iff.mpr hdiv
    rw [hmulMat, Matrix.det_mul, Int.natAbs_mul] at hnorm
    have hP_abs_ne : P.det.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hP_det_ne
    have hr_abs : (Algebra.leftMulMatrix b r).det.natAbs = 1 := by
      have : P.det.natAbs * (Algebra.leftMulMatrix b r).det.natAbs = P.det.natAbs * 1 := by
        simpa using hnorm
      exact mul_left_cancel₀ hP_abs_ne this
    obtain ⟨u, hu⟩ := (hunit_iff r).mpr hr_abs
    exact ⟨u, by rw [hu]⟩

end OMA.P_mo_429289

theorem OMA.solution : type_of% @OMA.S_mo_429289.main :=
  OMA.P_mo_429289.solution
