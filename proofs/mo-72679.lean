import OMAStatements.S_mo_72679

namespace QuadraticValuation

open OMA.S_mo_72679

theorem value_le_iff {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    (r s : R) : value s ≤ value r ↔ r ∣ s := by
  change (∃ c : R, c • (algebraMap R (FractionRing R)) r =
    algebraMap R (FractionRing R) s) ↔ r ∣ s
  constructor
  · rintro ⟨c, hc⟩
    rw [Algebra.smul_def, ← map_mul] at hc
    exact ⟨c, (IsFractionRing.injective R _ hc).symm.trans (mul_comm _ _)⟩
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    rw [Algebra.smul_def, ← map_mul, mul_comm]

theorem value_pow {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    (r : R) (n : ℕ) : value (r ^ n) = value r ^ n := by simp [value]

abbrev R := PowerSeries ℚ
abbrev P := Polynomial ℚ
abbrev T := PowerSeries P

noncomputable def viaOne : CoeffRing R →+* T :=
  MvPolynomial.eval₂Hom (PowerSeries.map Polynomial.C)
    (fun i => if i = 0 then PowerSeries.C Polynomial.X else 1)

theorem vanish {p : CoeffRing R}
    (hp : ∀ m, value (p.coeff m) ^ 2 ≤ value ((PowerSeries.X : R) ^ 3) ^ 2)
    {n : ℕ} (hn : n < 3) : PowerSeries.coeff n (viaOne p) = 0 := by
  have hd : MvPolynomial.C ((PowerSeries.X : R) ^ 3) ∣ p := by
    rw [MvPolynomial.C_dvd_iff_dvd_coeff]
    intro m
    exact (value_le_iff _ _).mp
      ((pow_le_pow_iff_left₀ zero_le zero_le (by decide : (2 : ℕ) ≠ 0)).mp (hp m))
  obtain ⟨q, rfl⟩ := hd
  apply PowerSeries.X_pow_dvd_iff.mp _ n hn
  refine ⟨viaOne q, ?_⟩
  simp [viaOne, PowerSeries.map_X]

theorem coeff0_mul (p q : T) : PowerSeries.coeff 0 (p * q) =
    PowerSeries.coeff 0 p * PowerSeries.coeff 0 q := by
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using
    (PowerSeries.constantCoeff (R := P)).map_mul p q

theorem coeff1_mul (p q : T) : PowerSeries.coeff 1 (p * q) =
    PowerSeries.coeff 0 p * PowerSeries.coeff 1 q +
      PowerSeries.coeff 1 p * PowerSeries.coeff 0 q := by
  rw [PowerSeries.coeff_mul, show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0,1), (1,0)} by decide]
  simp

theorem coeff2_mul (p q : T) : PowerSeries.coeff 2 (p * q) =
    PowerSeries.coeff 0 p * PowerSeries.coeff 2 q +
      PowerSeries.coeff 1 p * PowerSeries.coeff 1 q +
      PowerSeries.coeff 2 p * PowerSeries.coeff 0 q := by
  rw [PowerSeries.coeff_mul, show Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0,2), (1,1), (2,0)} by decide]
  simp [add_assoc]

theorem coefficient_obstruction (d0 d1 d2 e0 e1 e2 f0 f1 f2 : P)
    (ha0 : d0 * (e0 * e0) = Polynomial.X ^ 2)
    (ha1 : d0 * (e0 * e1 + e1 * e0) + d1 * (e0 * e0) = 0)
    (ha2 : d0 * (e0 * e2 + e1 * e1 + e2 * e0) +
      d1 * (e0 * e1 + e1 * e0) + d2 * (e0 * e0) = 1)
    (hb0 : d0 * e0 * f0 = 0)
    (hb1 : d0 * e0 * f1 + (d0 * e1 + d1 * e0) * f0 = 0)
    (hb2 : d0 * e0 * f2 + (d0 * e1 + d1 * e0) * f1 +
      (d0 * e2 + d1 * e1 + d2 * e0) * f0 = Polynomial.X) : False := by
  let x : P := Polynomial.X
  have hx : Prime x := Polynomial.prime_X
  have h0 : d0 ≠ 0 := by
    intro h
    exact (pow_ne_zero 2 hx.ne_zero) (by simpa [h] using ha0.symm)
  have he : e0 ≠ 0 := by
    intro h
    exact (pow_ne_zero 2 hx.ne_zero) (by simpa [h] using ha0.symm)
  by_cases hxe : x ∣ e0
  · obtain ⟨k, hk⟩ := hxe
    have hdk : d0 * k ^ 2 = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hx.ne_zero)
      calc
        x ^ 2 * (d0 * k ^ 2) = d0 * (e0 * e0) := by rw [hk]; ring
        _ = x ^ 2 * 1 := ha0.trans (mul_one _).symm
    have hu : IsUnit d0 := IsUnit.of_mul_eq_one _ hdk
    have h1 : 2 * d0 * e1 = -(d1 * e0) := by
      apply mul_right_cancel₀ he
      linear_combination ha1
    have hdiv : x ∣ e1 := by
      have ht : x ∣ 2 * d0 * e1 := by
        rw [h1, dvd_neg]
        exact dvd_mul_of_dvd_right ⟨k, hk⟩ _
      have htwo : IsUnit (2 : P) := by
        rw [← map_ofNat (Polynomial.C : ℚ →+* P) 2]
        exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)).map _
      exact (hx.dvd_or_dvd ht).resolve_left (fun h =>
        hx.not_isUnit (isUnit_of_dvd_unit h (htwo.mul hu)))
    have hd : x ∣ d0 * (e0 * e2 + e1 * e1 + e2 * e0) +
        d1 * (e0 * e1 + e1 * e0) + d2 * (e0 * e0) := by
      have hk' : x ∣ e0 := ⟨k,hk⟩
      exact dvd_add
        (dvd_add
          (dvd_mul_of_dvd_right (dvd_add
            (dvd_add (dvd_mul_of_dvd_left hk' _) (dvd_mul_of_dvd_left hdiv _))
            (dvd_mul_of_dvd_right hk' _)) _)
          (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left hk' _)
            (dvd_mul_of_dvd_right hk' _)) _))
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hk' _) _)
    rw [ha2] at hd
    exact hx.not_isUnit (isUnit_of_dvd_one hd)
  · have hxe2 : ¬ x ∣ e0 * e0 := fun h => (hx.dvd_or_dvd h).elim hxe hxe
    have hxd : x ^ 2 ∣ d0 := by
      apply hx.pow_dvd_of_dvd_mul_right 2 hxe2
      exact ⟨1, by simpa using ha0⟩
    have hf0 : f0 = 0 := (mul_eq_zero.mp hb0).resolve_left (mul_ne_zero h0 he)
    have hf1 : f1 = 0 := by
      apply (mul_eq_zero.mp _).resolve_left (mul_ne_zero h0 he)
      simpa [hf0] using hb1
    have hx2 : x ^ 2 ∣ x := by
      rw [hf0, hf1, mul_zero, mul_zero, add_zero, add_zero] at hb2
      change x ^ 2 ∣ Polynomial.X
      rw [← hb2]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hxd _) _
    have hh := (pow_dvd_pow_iff hx.ne_zero hx.not_isUnit (n := 2) (m := 1)).mp
      (by simpa using hx2)
    omega

set_option maxHeartbeats 1000000 in
theorem impossible_series (d e f a b : T)
    (ha : PowerSeries.C Polynomial.X ^ 2 + PowerSeries.X ^ 2 = d * e ^ 2 + a)
    (hb : PowerSeries.C (2 * Polynomial.X) * PowerSeries.X ^ 2 = 2 * d * e * f + b)
    (hA : ∀ n < 3, PowerSeries.coeff n a = 0)
    (hB : ∀ n < 3, PowerSeries.coeff n b = 0) : False := by
  let C := PowerSeries.C (R := P)
  let k := PowerSeries.coeff (R := P)
  have htwo : (2 : T) = C 2 := (map_ofNat C 2).symm
  have hb' : C (2 * Polynomial.X) * PowerSeries.X ^ 2 = C 2 * (d * e * f) + b := by
    rw [htwo] at hb
    simpa only [mul_assoc] using hb
  have ha' : C (Polynomial.X ^ 2) + PowerSeries.X ^ 2 = d * e ^ 2 + a := by
    simpa only [map_pow] using ha
  have ha0 := congrArg (k 0) ha'
  have ha1 := congrArg (k 1) ha'
  have ha2 := congrArg (k 2) ha'
  have hb0 := congrArg (k 0) hb'
  have hb1 := congrArg (k 1) hb'
  have hb2 := congrArg (k 2) hb'
  dsimp only [k, C] at ha0 ha1 ha2 hb0 hb1 hb2
  simp only [map_add, PowerSeries.coeff_C, PowerSeries.coeff_X_pow] at ha0 ha1 ha2
  norm_num [coeff0_mul, coeff1_mul, coeff2_mul, pow_two, hA 0 (by decide),
    hA 1 (by decide), hA 2 (by decide)] at ha0 ha1 ha2
  have hbconst : PowerSeries.constantCoeff b = 0 := by
    simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using hB 0 (by decide)
  norm_num [hbconst, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_C, coeff0_mul, coeff1_mul, coeff2_mul,
    hB 0 (by decide), hB 1 (by decide), hB 2 (by decide)] at hb0 hb1 hb2
  apply coefficient_obstruction (k 0 d) (k 1 d) (k 2 d)
    (k 0 e) (k 1 e) (k 2 e) (k 0 f) (k 1 f) (k 2 f)
  · simpa only [k, PowerSeries.coeff_zero_eq_constantCoeff, pow_two] using ha0.symm
  · simpa only [k, PowerSeries.coeff_zero_eq_constantCoeff] using ha1.symm
  · simpa only [k, PowerSeries.coeff_zero_eq_constantCoeff] using ha2.symm
  · simpa only [k, PowerSeries.coeff_zero_eq_constantCoeff, mul_eq_zero] using hb0
  · simpa only [k, PowerSeries.coeff_zero_eq_constantCoeff] using hb1
  · simpa only [k, PowerSeries.coeff_zero_eq_constantCoeff] using hb2.symm

end QuadraticValuation

open OMA.S_mo_72679 QuadraticValuation in
set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_72679.main) := by
  intro h
  let u : R := PowerSeries.X
  let s : CoeffRing R := MvPolynomial.X 0
  let t : CoeffRing R := MvPolynomial.X 1
  let a := s ^ 2 + MvPolynomial.C (u ^ 2) * t ^ 2
  let b := MvPolynomial.C (2 * u ^ 2) * (s * t)
  let c := MvPolynomial.C (u ^ 4) * t ^ 2
  have htwo : IsUnit (2 : R) := by
    rw [← map_ofNat (PowerSeries.C : ℚ →+* R) 2]
    exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)).map _
  have hs : (s ^ 2).IsHomogeneous 2 := MvPolynomial.isHomogeneous_X_pow 0 2
  have ht : (t ^ 2).IsHomogeneous 2 := MvPolynomial.isHomogeneous_X_pow 1 2
  have ha : a.IsHomogeneous 2 := hs.add (ht.C_mul _)
  have hb : b.IsHomogeneous 2 := ((MvPolynomial.isHomogeneous_X R 0).mul
    (MvPolynomial.isHomogeneous_X R 1)).C_mul _
  have hc : c.IsHomogeneous 2 := ht.C_mul _
  let ν := value (u ^ 3) ^ 2
  have hdisc : ∀ m, value ((b ^ 2 - 4 * a * c).coeff m) ≤ ν := by
    have heq : b ^ 2 - 4 * a * c = MvPolynomial.C (u ^ 6) * (-4 * t ^ 4) := by
      dsimp only [a, b, c]
      simp only [map_mul, map_pow, map_ofNat]
      ring
    have hd : MvPolynomial.C (u ^ 6) ∣ b ^ 2 - 4 * a * c := ⟨_, heq⟩
    intro m
    have hh := (value_le_iff _ _).mpr ((MvPolynomial.C_dvd_iff_dvd_coeff _ _).mp hd m)
    have hv : value (u ^ 6) = ν := by rw [show u ^ 6 = (u ^ 3) ^ 2 by ring, value_pow]
    exact hh.trans_eq hv
  obtain ⟨d,e,f,a',b',_,hA,hB,_,hva,hvb,_⟩ :=
    h R htwo a b c 2 2 2 ha hb hc (by decide) ν hdisc
  have hs' : viaOne s = PowerSeries.C Polynomial.X := by
    simp [s, viaOne, MvPolynomial.eval₂Hom_X']
  have ht' : viaOne t = 1 := by
    simp [t, viaOne, MvPolynomial.eval₂Hom_X']
  have hC (r : R) : viaOne (MvPolynomial.C r) = PowerSeries.map Polynomial.C r :=
    MvPolynomial.eval₂Hom_C _ _ _
  have hu : PowerSeries.map Polynomial.C u = PowerSeries.X := PowerSeries.map_X _
  have ha' := congrArg viaOne hA
  have hb' := congrArg viaOne hB
  simp only [a, map_add, map_mul, map_pow, hs', ht', hC, hu, one_pow, mul_one] at ha'
  simp only [b, map_mul, map_ofNat, map_add, map_pow, hs', ht', hC, hu, mul_one] at hb'
  apply impossible_series (viaOne d) (viaOne e) (viaOne f) (viaOne a') (viaOne b') ha' _
    (fun _ hn => vanish hva hn) (fun _ hn => vanish hvb hn)
  simpa only [map_mul, map_ofNat, mul_comm, mul_left_comm, mul_assoc] using hb'
