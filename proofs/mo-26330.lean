import OMAStatements.S_mo_26330

-- Problem: Dissecting trapezoids into triangles of equal area
-- Upstream: formal-conjectures statements/mo-26330.lean:0 (declaration OMA.S_mo_26330.main)
-- Credit: @apullin

/- The normalized bases have lengths u and 1-u. The seven coarse triangles
   have doubled areas (5, 11, 6, 18, 3, 1, 1) divided by 45.
   The layout equations yield a degree 12 polynomial for u. Reduction modulo
   59 certifies irreducibility, and an exact residual bound locates another
   root above imaginary part 1/2. The map u ↦ (1-u)/u then gives a conjugate
   of the base ratio in the left half-plane. -/

namespace OMA.Mo26330
open Polynomial

/-- The eliminant for the seven triangles with area counts 5, 11, 6, 18, 3, 1, 1. -/
def polyVal {R : Type*} [CommRing R] (x : R) : R :=
  124556484375*x^12 - 675372937500*x^11 + 1785617156250*x^10 - 2997562342500*x^9
  + 3528333725625*x^8 - 3046982980500*x^7 + 1967460899910*x^6 - 950818100272*x^5
  + 338596078748*x^4 - 85680504304*x^3 + 14376780104*x^2 - 1396721920*x + 57886400

theorem map_polyVal {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    f (polyVal x) = polyVal (f x) := by
  simp only [polyVal, map_add, map_sub, map_mul, map_pow, map_ofNat]

noncomputable def pZ : ℤ[X] := polyVal X
noncomputable def pQ : ℚ[X] := pZ.map (algebraMap ℤ ℚ)
noncomputable def p59 : (ZMod 59)[X] := pZ.map (Int.castRingHom _)

theorem natDegree_pZ : pZ.natDegree = 12 := by
  unfold pZ polyVal
  compute_degree!

theorem leadingCoeff_pZ : pZ.leadingCoeff = 124556484375 := by
  rw [leadingCoeff, natDegree_pZ]
  simp [pZ, polyVal, coeff_X_pow, coeff_X]

theorem pZ_primitive : pZ.IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro d hd
  have h2 := (C_dvd_iff_dvd_coeff d pZ).mp hd 2
  have h12 := (C_dvd_iff_dvd_coeff d pZ).mp hd 12
  rw [← natDegree_pZ, ← leadingCoeff, leadingCoeff_pZ] at h12
  have h2' : pZ.coeff 2 = 14376780104 := by
    simp [pZ, polyVal, coeff_X_pow, coeff_X]
  rw [h2'] at h2
  have hc : IsCoprime (14376780104 : ℤ) 124556484375 :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by decide)
  obtain ⟨a, b, hab⟩ := hc
  exact isUnit_iff_dvd_one.mpr (hab ▸ dvd_add (dvd_mul_of_dvd_right h2 a)
    (dvd_mul_of_dvd_right h12 b))

instance fact_prime59 : Fact (Nat.Prime 59) := ⟨by decide⟩

theorem lc_mod_ne : (Int.castRingHom (ZMod 59)) pZ.leadingCoeff ≠ 0 := by
  rw [leadingCoeff_pZ]
  change (124556484375 : ZMod 59) ≠ 0
  reduce_mod_char <;> decide

theorem natDegree_p59 : p59.natDegree = 12 := by
  rw [p59, natDegree_map_of_leadingCoeff_ne_zero _ lc_mod_ne, natDegree_pZ]

theorem aeval_polyVal {K R : Type*} [CommRing K] [CommRing R] [Algebra K R] (x : R) :
    aeval x (polyVal (X : K[X])) = polyVal x := by
  change (aeval x).toRingHom (polyVal (X : K[X])) = _
  rw [map_polyVal]
  change polyVal (aeval x (X : K[X])) = _
  rw [aeval_X]

theorem aeval_pQ {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    aeval x pQ = polyVal x := by
  rw [pQ, pZ, ← coe_mapRingHom, map_polyVal, coe_mapRingHom, map_X, aeval_polyVal]

theorem aeval_p59 {R : Type*} [CommRing R] [Algebra (ZMod 59) R] (x : R) :
    aeval x p59 = polyVal x := by
  rw [p59, pZ, ← coe_mapRingHom, map_polyVal, coe_mapRingHom, map_X, aeval_polyVal]

end OMA.Mo26330

namespace OMA.Mo26330
open Polynomial

def modVal {A : Type*} [CommRing A] (x : A) : A :=
  48*x^12 + 19*x^11 + 33*x^10 + 41*x^9 + x^8 + 29*x^7 + 43*x^6 + 26*x^5 + 56*x^4 + 38*x^3 + 3*x^2
    + 7*x + 25

def Rem14 {A : Type*} [CommRing A] (x : A) : A :=
  36*x^11 + 4*x^10 + 36*x^9 + 20*x^8 + 17*x^7 + 44*x^6 + 6*x^5 + 16*x^4 + 47*x^3 + 57*x^2 + 33*x
    + 30

def Rem29 {A : Type*} [CommRing A] (x : A) : A :=
  36*x^11 + 12*x^10 + 34*x^9 + 48*x^8 + 55*x^7 + 55*x^6 + 24*x^5 + 16*x^4 + 4*x^3 + x^2 + 17*x +
    17

def Rem59 {A : Type*} [CommRing A] (x : A) : A :=
  51*x^11 + 22*x^10 + 29*x^8 + 17*x^7 + 37*x^6 + 19*x^5 + 25*x^4 + 36*x^3 + 11*x^2 + 47*x + 29

def basis2 {A : Type*} [CommRing A] (x : A) : A :=
  15*x^11 + 36*x^10 + 28*x^9 + 2*x^8 + 11*x^7 + 13*x^6 + 2*x^5 + 25*x^4 + 44*x^3 + 39*x^2 + 23*x
    + 55

def basis3 {A : Type*} [CommRing A] (x : A) : A :=
  3*x^11 + 58*x^10 + 15*x^9 + 14*x^8 + 55*x^7 + 20*x^6 + 32*x^5 + 20*x^4 + 7*x^3 + 35*x + 14

def basis4 {A : Type*} [CommRing A] (x : A) : A :=
  54*x^11 + 20*x^10 + 51*x^9 + 20*x^8 + 35*x^7 + 36*x^6 + 7*x^5 + 57*x^4 + 45*x^3 + 43*x^2 + 53*x
    + 5

def basis5 {A : Type*} [CommRing A] (x : A) : A :=
  6*x^11 + 23*x^10 + 20*x^9 + 57*x^8 + 37*x^7 + 2*x^6 + 32*x^5 + 25*x^4 + 18*x^3 + 55*x^2 + 58*x
    + 2

def basis6 {A : Type*} [CommRing A] (x : A) : A :=
  48*x^11 + 23*x^10 + 46*x^9 + 6*x^8 + 8*x^7 + 29*x^6 + 58*x^5 + 55*x^4 + 55*x^3 + 35*x^2 + 25*x
    + 31

def basis7 {A : Type*} [CommRing A] (x : A) : A :=
  18*x^11 + 3*x^10 + 28*x^9 + 3*x^8 + 49*x^7 + 44*x^6 + x^5 + 40*x^3 + 15*x^2 + 30*x + 43

def basis8 {A : Type*} [CommRing A] (x : A) : A :=
  x^11 + 6*x^10 + 39*x^9 + 24*x^8 + 9*x^7 + 12*x^6 + 21*x^5 + 34*x^4 + 44*x^3 + 14*x^2 + 40*x + 6

def basis9 {A : Type*} [CommRing A] (x : A) : A :=
  42*x^11 + 28*x^10 + 12*x^9 + 51*x^8 + 7*x^7 + 47*x^6 + 2*x^5 + 43*x^4 + 49*x^3 + 34*x^2 + 50*x
    + 50

def basis10 {A : Type*} [CommRing A] (x : A) : A :=
  27*x^11 + 50*x^10 + 46*x^9 + 51*x^8 + 27*x^7 + 50*x^6 + 16*x^5 + 22*x^4 + 28*x^3 + x^2 + 22*x +
    46

def basis11 {A : Type*} [CommRing A] (x : A) : A :=
  7*x^11 + 56*x^10 + 31*x^9 + 8*x^8 + 4*x^7 + 31*x^6 + 7*x^5 + 8*x^4 + 26*x^3 + 20*x^2 + 44*x +
    15

def frobeniusRem2 {A : Type*} [CommRing A] (x : A) : A :=
  57*x^11 + 47*x^10 + 27*x^9 + 12*x^8 + 58*x^7 + 12*x^6 + 18*x^5 + 18*x^4 + 34*x^3 + 46*x^2 +
    26*x + 3

def frobeniusRem3 {A : Type*} [CommRing A] (x : A) : A :=
  21*x^11 + 53*x^10 + 2*x^9 + 38*x^8 + 55*x^7 + 26*x^6 + 44*x^5 + 5*x^4 + 43*x^3 + 32*x^2 + 18*x
    + 43

def frobeniusRem4 {A : Type*} [CommRing A] (x : A) : A :=
  40*x^11 + 56*x^10 + 36*x^9 + 37*x^8 + 42*x^7 + 31*x^6 + 36*x^5 + 26*x^4 + 7*x^3 + 45*x^2 + 55*x
    + 29

def frobeniusRem5 {A : Type*} [CommRing A] (x : A) : A :=
  27*x^11 + 11*x^10 + 22*x^9 + 6*x^8 + 6*x^7 + 6*x^6 + 9*x^5 + 52*x^4 + 49*x^3 + 36*x^2 + 3*x +
    33

def frobeniusRem6 {A : Type*} [CommRing A] (x : A) : A :=
  27*x^11 + 2*x^10 + 16*x^9 + 11*x^8 + 55*x^7 + 8*x^6 + 52*x^5 + 2*x^4 + 25*x^3 + 10*x^2 + 35*x +
    9

set_option maxHeartbeats 3000000 in
theorem exclude_small_frobenius {A : Type*} [CommRing A] [Nontrivial A] [CharP A 59]
    (x : A) (hx : polyVal x = 0) :
    (x^(59^4) ≠ x) ∧ (x^(59^5) ≠ x) ∧ (x^(59^6) ≠ x) := by
  have hp : modVal x = 0 := by
    unfold modVal polyVal at *
    reduce_mod_char! at hx
    exact hx
  unfold modVal at hp
  have h14 : x^14 = Rem14 x := by

    unfold Rem14
    linear_combination (norm := ring_nf <;> reduce_mod_char!) (16*x^2 + 33*x + 46) * hp
  have h29 : x^29 = Rem29 x := by
    rw [show x ^ 29 = (x ^ 14) ^ 2 * x from by rw [← pow_mul, ← pow_succ], h14]
    unfold Rem14 Rem29
    linear_combination (norm := ring_nf <;> reduce_mod_char!) (27*x^11 + 58*x^10 + 46*x^9 + 20*x^8 + 51*x^7 + 13*x^6 + 47*x^5 + 29*x^4 + 8*x^3 + 33*x^2 + 34*x
    + 30) * hp
  have h59 : x^59 = Rem59 x := by
    rw [show x ^ 59 = (x ^ 29) ^ 2 * x from by rw [← pow_mul, ← pow_succ], h29]
    unfold Rem29 Rem59
    linear_combination (norm := ring_nf <;> reduce_mod_char!) (27*x^11 + 11*x^10 + 36*x^9 + 22*x^8 + 38*x^7 + 44*x^6 + 7*x^5 + 38*x^4 + 38*x^3 + 57*x^2 + 32*x
    + 13) * hp
  have hb2 : x^(59*2) = basis2 x := by
    rw [show x^(59*2) = x^(59*1) * x^59 from
      (pow_add x (59*1) 59), h59]
    unfold Rem59 basis2
    linear_combination (norm := ring_nf <;> reduce_mod_char!) (21*x^10 + 20*x^9 + 16*x^8 + 15*x^7 + 43*x^6 + 2*x^5 + 42*x^4 + 2*x^3 + 53*x^2 + 17*x + 22) * hp
  have hb3 : x^(59*3) = basis3 x := by
    rw [show x^(59*3) = x^(59*2) * x^59 from
      (pow_add x (59*2) 59), hb2, h59]
    unfold basis2 Rem59 basis3
    linear_combination (norm := ring_nf <;> reduce_mod_char!) (27*x^10 + 16*x^9 + 57*x^8 + 35*x^7 + 40*x^6 + 20*x^5 + 14*x^4 + 58*x^3 + 21*x^2 + 6*x + 42) * hp
  have hb4 : x^(59*4) = basis4 x := by
    rw [show x^(59*4) = x^(59*3) * x^59 from
      (pow_add x (59*3) 59), hb3, h59]
    unfold basis3 Rem59 basis4
    linear_combination (norm := ring_nf <;> reduce_mod_char!) (29*x^10 + 38*x^9 + 10*x^8 + 40*x^7 + 12*x^6 + 50*x^5 + 5*x^4 + 34*x^3 + 36*x^2 + 20*x + 42) * hp
  have hb5 : x^(59*5) = basis5 x := by
    rw [show x^(59*5) = x^(59*4) * x^59 from
      (pow_add x (59*4) 59), hb4, h59]
    unfold basis4 Rem59 basis5
    linear_combination (norm := ring_nf <;> reduce_mod_char!) (50*x^10 + 9*x^9 + 50*x^8 + 27*x^7 + 25*x^6 + 47*x^5 + 25*x^4 + x^3 + 44*x^2 + 14*x + 1) * hp
  have hb6 : x^(59*6) = basis6 x := by
    rw [show x^(59*6) = x^(59*5) * x^59 from
      (pow_add x (59*5) 59), hb5, h59]
    unfold basis5 Rem59 basis6
    linear_combination (norm := ring_nf <;> reduce_mod_char!) (58*x^10 + 3*x^9 + 19*x^8 + 13*x^7 + 14*x^6 + 15*x^5 + 28*x^4 + 15*x^3 + 41*x^2 + 8*x + 53) * hp
  have hb7 : x^(59*7) = basis7 x := by
    rw [show x^(59*7) = x^(59*6) * x^59 from
      (pow_add x (59*6) 59), hb6, h59]
    unfold basis6 Rem59 basis7
    linear_combination (norm := ring_nf <;> reduce_mod_char!) (51*x^10 + 41*x^9 + 45*x^8 + 5*x^7 + 26*x^6 + 58*x^5 + 4*x^4 + 5*x^3 + 22*x^2 + 14*x + 13) * hp
  have hb8 : x^(59*8) = basis8 x := by
    rw [show x^(59*8) = x^(59*7) * x^59 from
      (pow_add x (59*7) 59), hb7, h59]
    unfold basis7 Rem59 basis8
    linear_combination (norm := ring_nf <;> reduce_mod_char!) (56*x^10 + 20*x^9 + 56*x^8 + 55*x^7 + 4*x^6 + 14*x^5 + 54*x^4 + 12*x^3 + 44*x^2 + 57*x + 52) * hp
  have hb9 : x^(59*9) = basis9 x := by
    rw [show x^(59*9) = x^(59*8) * x^59 from
      (pow_add x (59*8) 59), hb8, h59]
    unfold basis8 Rem59 basis9
    linear_combination (norm := ring_nf <;> reduce_mod_char!) (49*x^10 + 28*x^9 + 24*x^8 + 25*x^7 + 15*x^6 + 15*x^5 + 20*x^4 + 22*x^3 + 14*x^2 + 12*x + 38) * hp
  have hb10 : x^(59*10) = basis10 x := by
    rw [show x^(59*10) = x^(59*9) * x^59 from
      (pow_add x (59*9) 59), hb9, h59]
    unfold basis9 Rem59 basis10
    linear_combination (norm := ring_nf <;> reduce_mod_char!) (52*x^10 + 53*x^9 + 34*x^8 + 35*x^7 + 54*x^6 + 51*x^5 + 14*x^4 + 43*x^3 + 53*x^2 + 19*x + 42) * hp
  have hb11 : x^(59*11) = basis11 x := by
    rw [show x^(59*11) = x^(59*10) * x^59 from
      (pow_add x (59*10) 59), hb10, h59]
    unfold basis10 Rem59 basis11
    linear_combination (norm := ring_nf <;> reduce_mod_char!) (25*x^10 + 47*x^9 + 36*x^8 + 4*x^7 + 15*x^6 + 5*x^5 + 10*x^4 + 49*x^3 + 35*x^2 + 14*x + 15) * hp
  have hf2 : x^(59^2) = frobeniusRem2 x := by
    rw [show x^(59^2) = (x^(59^1))^59 from (pow_mul x (59^1) 59), show x^(59^1) = Rem59 x from h59]
    calc
      (Rem59 x)^59 = 51 * x ^ (59*11) + 22 * x ^ (59*10) + 29 * x ^ (59*8) + 17 * x ^ (59*7) + 37 * x ^
        (59*6) + 19 * x ^ (59*5) + 25 * x ^ (59*4) + 36 * x ^ (59*3) + 11 * x ^ (59*2) + 47 *
        x ^ 59 + 29 := by
        rw [← frobenius_def]
        simp only [Rem59, map_add, map_mul, map_pow, map_ofNat]
        simp only [frobenius_def, ← pow_mul]
      _ = frobeniusRem2 x := by
        rw [hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb10, hb11, h59]
        unfold Rem59 basis2 basis3 basis4 basis5 basis6 basis7 basis8 basis10 basis11 frobeniusRem2
        ring_nf <;> reduce_mod_char!
  have hf3 : x^(59^3) = frobeniusRem3 x := by
    rw [show x^(59^3) = (x^(59^2))^59 from (pow_mul x (59^2) 59), hf2]
    calc
      (frobeniusRem2 x)^59 = 57 * x ^ (59*11) + 47 * x ^ (59*10) + 27 * x ^ (59*9) + 12 * x ^ (59*8) + 58 * x ^
        (59*7) + 12 * x ^ (59*6) + 18 * x ^ (59*5) + 18 * x ^ (59*4) + 34 * x ^ (59*3) + 46 *
        x ^ (59*2) + 26 * x ^ 59 + 3 := by
        rw [← frobenius_def]
        simp only [frobeniusRem2, map_add, map_mul, map_pow, map_ofNat]
        simp only [frobenius_def, ← pow_mul]
      _ = frobeniusRem3 x := by
        rw [hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, h59]
        unfold Rem59 basis2 basis3 basis4 basis5 basis6 basis7 basis8 basis9 basis10 basis11 frobeniusRem3
        ring_nf <;> reduce_mod_char!
  have hf4 : x^(59^4) = frobeniusRem4 x := by
    rw [show x^(59^4) = (x^(59^3))^59 from (pow_mul x (59^3) 59), hf3]
    calc
      (frobeniusRem3 x)^59 = 21 * x ^ (59*11) + 53 * x ^ (59*10) + 2 * x ^ (59*9) + 38 * x ^ (59*8) + 55 * x ^
        (59*7) + 26 * x ^ (59*6) + 44 * x ^ (59*5) + 5 * x ^ (59*4) + 43 * x ^ (59*3) + 32 *
        x ^ (59*2) + 18 * x ^ 59 + 43 := by
        rw [← frobenius_def]
        simp only [frobeniusRem3, map_add, map_mul, map_pow, map_ofNat]
        simp only [frobenius_def, ← pow_mul]
      _ = frobeniusRem4 x := by
        rw [hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, h59]
        unfold Rem59 basis2 basis3 basis4 basis5 basis6 basis7 basis8 basis9 basis10 basis11 frobeniusRem4
        ring_nf <;> reduce_mod_char!
  have exclude4 (he : x^(59^4) = x) : False := by
    have hh : frobeniusRem4 x - x = 0 := sub_eq_zero.mpr (hf4.symm.trans he)
    have ho : (1:A) = 0 := by
      unfold frobeniusRem4 at hh
      linear_combination
        (norm := ring_nf <;> reduce_mod_char!) (7*x^10 + 4*x^9 + 9*x^8 + 43*x^7 + 10*x^6 + 17*x^5 + 58*x^4 + 24*x^3 + 42*x^2 + 53*x + 27) * hp + (27*x^11 + 47*x^10 + 5*x^9 + 29*x^8 + 13*x^7 + 58*x^6 + 7*x^5 + 43*x^4 + 29*x^3 + 42*x^2 + 50*x
    + 50) * hh
    exact one_ne_zero ho
  have hf5 : x^(59^5) = frobeniusRem5 x := by
    rw [show x^(59^5) = (x^(59^4))^59 from (pow_mul x (59^4) 59), hf4]
    calc
      (frobeniusRem4 x)^59 = 40 * x ^ (59*11) + 56 * x ^ (59*10) + 36 * x ^ (59*9) + 37 * x ^ (59*8) + 42 * x ^
        (59*7) + 31 * x ^ (59*6) + 36 * x ^ (59*5) + 26 * x ^ (59*4) + 7 * x ^ (59*3) + 45 *
        x ^ (59*2) + 55 * x ^ 59 + 29 := by
        rw [← frobenius_def]
        simp only [frobeniusRem4, map_add, map_mul, map_pow, map_ofNat]
        simp only [frobenius_def, ← pow_mul]
      _ = frobeniusRem5 x := by
        rw [hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, h59]
        unfold Rem59 basis2 basis3 basis4 basis5 basis6 basis7 basis8 basis9 basis10 basis11 frobeniusRem5
        ring_nf <;> reduce_mod_char!
  have exclude5 (he : x^(59^5) = x) : False := by
    have hh : frobeniusRem5 x - x = 0 := sub_eq_zero.mpr (hf5.symm.trans he)
    have ho : (1:A) = 0 := by
      unfold frobeniusRem5 at hh
      linear_combination
        (norm := ring_nf <;> reduce_mod_char!) (55*x^10 + 17*x^9 + 21*x^8 + 26*x^7 + 50*x^6 + 40*x^5 + 3*x^4 + 35*x^3 + 58*x^2 + 8) * hp + (53*x^11 + 10*x^10 + 46*x^9 + 8*x^8 + 14*x^7 + 42*x^6 + 7*x^5 + 37*x^4 + 10*x^3 + 55*x^2 + 49*x
    + 19) * hh
    exact one_ne_zero ho
  have hf6 : x^(59^6) = frobeniusRem6 x := by
    rw [show x^(59^6) = (x^(59^5))^59 from (pow_mul x (59^5) 59), hf5]
    calc
      (frobeniusRem5 x)^59 = 27 * x ^ (59*11) + 11 * x ^ (59*10) + 22 * x ^ (59*9) + 6 * x ^ (59*8) + 6 * x ^
        (59*7) + 6 * x ^ (59*6) + 9 * x ^ (59*5) + 52 * x ^ (59*4) + 49 * x ^ (59*3) + 36 * x
        ^ (59*2) + 3 * x ^ 59 + 33 := by
        rw [← frobenius_def]
        simp only [frobeniusRem5, map_add, map_mul, map_pow, map_ofNat]
        simp only [frobenius_def, ← pow_mul]
      _ = frobeniusRem6 x := by
        rw [hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, h59]
        unfold Rem59 basis2 basis3 basis4 basis5 basis6 basis7 basis8 basis9 basis10 basis11 frobeniusRem6
        ring_nf <;> reduce_mod_char!
  have exclude6 (he : x^(59^6) = x) : False := by
    have hh : frobeniusRem6 x - x = 0 := sub_eq_zero.mpr (hf6.symm.trans he)
    have ho : (1:A) = 0 := by
      unfold frobeniusRem6 at hh
      linear_combination
        (norm := ring_nf <;> reduce_mod_char!) (7*x^10 + 41*x^9 + 10*x^8 + 10*x^7 + 40*x^6 + 7*x^5 + 44*x^4 + 42*x^3 + 32*x^2 + 37*x + 43) * hp + (40*x^11 + 11*x^10 + 23*x^9 + 56*x^8 + 34*x^7 + 25*x^6 + 47*x^5 + 28*x^4 + 44*x^3 + 5*x^2 + 48*x
    + 38) * hh
    exact one_ne_zero ho
  exact ⟨exclude4, exclude5, exclude6⟩

end OMA.Mo26330

namespace OMA.Mo26330
open Polynomial

theorem no_small_factor {g : (ZMod 59)[X]} (hi : Irreducible g)
    (hd : g ∣ p59) (hn : g.natDegree ≤ 6) : False := by
  letI : Fact (Irreducible g) := ⟨hi⟩
  letI : CharP (AdjoinRoot g) 59 :=
    (Algebra.charP_iff (ZMod 59) (AdjoinRoot g) 59).mp inferInstance
  let x := AdjoinRoot.root g
  have hp : polyVal x = 0 := by
    rw [← aeval_p59 x, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hd
  obtain ⟨h4, h5, h6⟩ := exclude_small_frobenius x hp
  have fixed (n : ℕ) (h : g.natDegree ∣ n) : x ^ (59 ^ n) = x := by
    have hf := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp h
    have hcard : Nat.card (ZMod 59) = 59 := by simp [Nat.card_eq_fintype_card]
    rw [hcard] at hf
    have H := (AdjoinRoot.mk_eq_zero (f := g)).mpr hf
    rw [← AdjoinRoot.aeval_eq] at H
    simpa only [map_sub, map_pow, aeval_X, sub_eq_zero] using H
  have h0 := hi.natDegree_pos
  obtain h | h | h : g.natDegree ∣ 4 ∨ g.natDegree ∣ 5 ∨ g.natDegree ∣ 6 := by
    interval_cases g.natDegree <;> decide
  · exact h4 (fixed 4 h)
  · exact h5 (fixed 5 h)
  · exact h6 (fixed 6 h)

theorem p59_irreducible : Irreducible p59 := by
  have hn : p59 ≠ 0 := by
    intro h
    have hdeg := natDegree_p59
    rw [h, natDegree_zero] at hdeg
    contradiction
  refine ⟨fun hu => (by
    have hd := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_p59] at hd
    contradiction), ?_⟩
  intro a b h
  by_contra! hh
  have hz : a * b ≠ 0 := h ▸ hn
  have haz : a ≠ 0 := (mul_ne_zero_iff.mp hz).1
  have hbz : b ≠ 0 := (mul_ne_zero_iff.mp hz).2
  have hsum := natDegree_mul haz hbz
  rw [← h, natDegree_p59] at hsum
  have helper (c : (ZMod 59)[X]) (hc : c ∣ p59)
      (hc0 : c ≠ 0) (hcu : ¬ IsUnit c) (hcn : c.natDegree ≤ 6) : False := by
    obtain ⟨g, hg, hd⟩ := WfDvdMonoid.exists_irreducible_factor hcu hc0
    exact no_small_factor hg (hd.trans hc) ((natDegree_le_of_dvd hd hc0).trans hcn)
  by_cases ha : a.natDegree ≤ 6
  · exact helper a ⟨b, h⟩ haz hh.1 ha
  · exact helper b ⟨a, by rw [mul_comm, ← h]⟩ hbz hh.2 (by omega)

theorem pQ_irreducible : Irreducible pQ := by
  apply pZ_primitive.irreducible_iff_irreducible_map_fraction_map.mp
  refine ⟨fun hu => p59_irreducible.not_isUnit (hu.map (mapRingHom (Int.castRingHom (ZMod 59)))), ?_⟩
  intro a b h
  let φ := Int.castRingHom (ZMod 59)
  have he : p59 = a.map φ * b.map φ := by rw [p59, h, Polynomial.map_mul]
  have hlc : φ a.leadingCoeff * φ b.leadingCoeff ≠ 0 := by
    rw [← map_mul, ← leadingCoeff_mul, ← h]
    exact lc_mod_ne
  have helper (c : ℤ[X]) (hd : c ∣ pZ) (hl : φ c.leadingCoeff ≠ 0) (hu : IsUnit (c.map φ)) :
      IsUnit c := by
    have hn := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_map_of_leadingCoeff_ne_zero φ hl] at hn
    have hh := eq_C_of_natDegree_le_zero hn.le
    rw [hh]
    exact isUnit_C.mpr ((isPrimitive_iff_isUnit_of_C_dvd.mp pZ_primitive) _ (hh ▸ hd))
  exact (p59_irreducible.isUnit_or_isUnit he).imp
    (helper a ⟨b, h⟩ (mul_ne_zero_iff.mp hlc).1)
    (helper b ⟨a, by rw [mul_comm, ← h]⟩ (mul_ne_zero_iff.mp hlc).2)

end OMA.Mo26330

namespace OMA.Mo26330
open Polynomial Set

theorem natDegree_pQ : pQ.natDegree = 12 := by
  rw [pQ, natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int, natDegree_pZ]

theorem leadingCoeff_pQ : pQ.leadingCoeff = 124556484375 := by
  rw [pQ, leadingCoeff_map_of_injective (algebraMap ℤ ℚ).injective_int, leadingCoeff_pZ]
  norm_num

def homVal {R : Type*} [CommRing R] (x d : R) : R :=
  124556484375*x^12 - 675372937500*x^11*d + 1785617156250*x^10*d^2 - 2997562342500*x^9*d^3
  + 3528333725625*x^8*d^4 - 3046982980500*x^7*d^5 + 1967460899910*x^6*d^6 - 950818100272*x^5*d^7
  + 338596078748*x^4*d^8 - 85680504304*x^3*d^9 + 14376780104*x^2*d^10 - 1396721920*x*d^11
  + 57886400*d^12

theorem map_homVal {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x d : R) :
    f (homVal x d) = homVal (f x) (f d) := by
  simp only [homVal, map_add, map_sub, map_mul, map_pow, map_ofNat]

theorem homVal_div {R : Type*} [Field R] (x d : R) (hd : d ≠ 0) :
    polyVal (x/d) = homVal x d / d^12 := by
  unfold polyVal homVal
  field_simp

def cNum : GaussianInt :=
  ⟨50084840688802450922567555909975791394928455,
    50214686288276325455020670005871304802495045⟩

noncomputable def cMid : ℂ := (cNum : ℂ) / 10^44

theorem normSq_of_gaussian (g : GaussianInt) : Complex.normSq (g : ℂ) = (g.norm : ℝ) := by
  rw [Complex.normSq_apply, Zsqrtd.norm_def]
  push_cast
  simp only [GaussianInt.intCast_re, GaussianInt.intCast_im]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem cMid_residual : Complex.normSq (polyVal cMid) <
    (124556484375 : ℝ)^2 * (1/1000000)^12 := by
  have hc : ((homVal cNum (10^44) : GaussianInt) : ℂ) = homVal (cNum : ℂ) (10^44) := by
    rw [map_homVal, map_pow, map_ofNat]
  rw [cMid, homVal_div _ _ (by norm_num), ← hc, Complex.normSq_div, normSq_of_gaussian]
  simp only [map_pow, Complex.normSq_ofNat]
  have H : ((homVal cNum (10^44) : GaussianInt).norm) * (1000000 : ℤ)^12 <
      (124556484375:ℤ)^2 * ((10*10:ℤ)^44)^12 := by decide +kernel
  have H' : (((homVal cNum (10^44) : GaussianInt).norm) : ℝ) * (1000000:ℝ)^12 <
      (124556484375:ℝ)^2 * ((10*10:ℝ)^44)^12 := by exact_mod_cast H
  apply (div_lt_iff₀ (by positivity)).2
  calc
    _ < (124556484375:ℝ)^2 * ((10*10:ℝ)^44)^12 / (1000000:ℝ)^12 :=
      (lt_div_iff₀ (by positivity)).2 H'
    _ = _ := by
      rw [div_pow, one_pow]
      generalize ((10*10:ℝ)^44)^12 = d
      ring

theorem exists_root_near {P : ℂ[X]} (hP : P ≠ 0) {c : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : Complex.normSq (P.eval c) < Complex.normSq P.leadingCoeff * δ ^ P.natDegree) :
    ∃ z, P.eval z = 0 ∧ Complex.normSq (c-z) < δ := by
  have hsplit := IsAlgClosed.splits P
  by_contra! h
  have hp := Multiset.prod_map_le_prod_map₀ (s := P.roots) (fun _ => δ)
    (fun z => Complex.normSq (c-z)) (by intros; exact hδ)
    (fun z hz => h z ((mem_roots hP).mp hz))
  simp only [Multiset.map_const', Multiset.prod_replicate, ← hsplit.natDegree_eq_card_roots] at hp
  apply (not_le_of_gt hc)
  rw [hsplit.eval_eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map]
  exact mul_le_mul_of_nonneg_left hp (Complex.normSq_nonneg _)

theorem exists_bad_u : ∃ z : ℂ, aeval z pQ = 0 ∧ 1/2 < z.im := by
  let P := pQ.map (algebraMap ℚ ℂ)
  have hn : P.natDegree = 12 := by
    dsimp only [P]
    rw [natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, natDegree_pQ]
  have hl : P.leadingCoeff = 124556484375 := by
    dsimp only [P]
    rw [leadingCoeff_map_of_injective (algebraMap ℚ ℂ).injective, leadingCoeff_pQ, map_ofNat]
  have hz : P ≠ 0 := leadingCoeff_ne_zero.mp (by rw [hl]; norm_num)
  obtain ⟨z, hz', hc⟩ := exists_root_near (c := cMid) (δ := 1/1000000) hz (by norm_num) (by
    simpa only [hn, hl, Complex.normSq_ofNat, ← sq, P, eval_map_algebraMap, aeval_pQ]
      using cMid_residual)
  refine ⟨z, (eval_map_algebraMap pQ z).symm.trans hz', ?_⟩
  have hmid : (501/1000:ℝ) < cMid.im := by
    unfold cMid cNum
    rw [show ((10:ℂ)^44) = ((10:ℝ)^44 : ℝ) from by push_cast; rfl, Complex.div_ofReal_im,
      GaussianInt.im_toComplex]
    norm_num
  rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hc
  nlinarith [sq_nonneg (cMid.re-z.re), sq_nonneg (cMid.im-z.im-1/1000)]

theorem exists_real_u : ∃ u : ℝ, u ∈ Icc (141493/1000000) (141494/1000000) ∧ aeval u pQ = 0 := by
  have h : Continuous (polyVal : ℝ → ℝ) := by unfold polyVal; fun_prop
  have h₁ : polyVal (141494/1000000:ℝ) ≤ 0 := by norm_num [polyVal]
  have h₂ : 0 ≤ polyVal (141493/1000000:ℝ) := by norm_num [polyVal]
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc' (by norm_num :
      (141493/1000000:ℝ) ≤ 141494/1000000) h.continuousOn ⟨h₁,h₂⟩
  exact ⟨u, hu, (aeval_pQ u).trans he⟩

theorem u_to_ratio {u : ℝ} (hu : aeval u pQ = 0)
    {z : ℂ} (hz : aeval z pQ = 0) (hbad : 1/2 < z.im) :
    IsAlgebraic ℚ ((1-u)/u) ∧
      ∃ v : ℂ, aeval v (minpoly ℚ ((1-u)/u)) = 0 ∧ v.re ≤ 0 := by
  let : Fact (Irreducible pQ) := ⟨pQ_irreducible⟩
  let : Module.Finite ℚ (AdjoinRoot pQ) := (AdjoinRoot.powerBasis pQ_irreducible.ne_zero).finite
  let f := AdjoinRoot.liftAlgHom pQ (Algebra.ofId ℚ ℝ) u hu
  let g := AdjoinRoot.liftAlgHom pQ (Algebra.ofId ℚ ℂ) z hz
  let w := (1 - AdjoinRoot.root pQ) / AdjoinRoot.root pQ
  have hf : f w = (1-u)/u := by
    have hfroot : f (AdjoinRoot.root pQ) = u := AdjoinRoot.liftAlgHom_root pQ _ u hu
    dsimp only [w]
    rw [map_div₀ f, map_sub f, map_one f, hfroot]
  have hg : g w = (1-z)/z := by
    have hgroot : g (AdjoinRoot.root pQ) = z := AdjoinRoot.liftAlgHom_root pQ _ z hz
    dsimp only [w]
    rw [map_div₀ g, map_sub g, map_one g, hgroot]
  have hm := minpoly.algHom_eq f f.injective w
  have hroot := minpoly.aeval_algHom ℚ g w
  rw [← hm, hf, hg] at hroot
  have halg := (IsAlgebraic.of_finite ℚ w).algHom f
  rw [hf] at halg
  refine ⟨halg, (1-z)/z, hroot, ?_⟩
  have hne : z ≠ 0 := by rintro rfl; norm_num at hbad
  have hpos := Complex.normSq_pos.mpr hne
  have hnorm : z.re ≤ Complex.normSq z := by
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg (z.re-1/2), sq_nonneg (z.im-1/2)]
  rw [sub_div, one_div, div_self hne, Complex.sub_re, Complex.one_re, Complex.inv_re]
  exact sub_nonpos.mpr ((div_le_one hpos).2 hnorm)

end OMA.Mo26330

namespace OMA.Mo26330
open Set MeasureTheory S_mo_26330
open scoped ENNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)

@[simp] theorem pt_x (x y : ℝ) : (pt x y) 0 = x := by
  simp [pt]

@[simp] theorem pt_y (x y : ℝ) : (pt x y) 1 = y := by
  simp [pt]

theorem ext_plane {a b : Plane} (hx : a 0 = b 0) (hy : a 1 = b 1) : a = b := by
  ext i
  fin_cases i <;> assumption

def tri (a b c : Plane) : Set Plane := convexHull ℝ {a,b,c}

noncomputable def area2 (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

theorem area2_cyclic (a b c : Plane) : area2 a b c = area2 b c a := by
  unfold area2
  ring

theorem area2_reverse (a b c : Plane) : area2 a b c = -area2 a c b := by
  unfold area2
  ring

theorem tri_isClosed (a b c : Plane) : IsClosed (tri a b c) :=
  (by simp : ({a,b,c} : Set Plane).Finite).isCompact_convexHull ℝ |>.isClosed

theorem tri_hull {s : Set Plane} (hs : Convex ℝ s) {a b c : Plane}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) : tri a b c ⊆ s := by
  apply convexHull_min _ hs
  rintro _ (rfl | rfl | rfl)
  · exact ha
  · exact hb
  · exact hc

theorem combo_mem_tri (a b c : Plane) (x y z : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x+y+z=1) :
    x • a + y • b + z • c ∈ tri a b c := by
  have H := (convex_convexHull ℝ ({a,b,c} : Set Plane)).sum_mem
    (t := Finset.univ) (w := ![x,y,z]) (z := ![a,b,c])
    (by intro i _; fin_cases i <;> assumption)
    (by simpa [Fin.sum_univ_three, add_assoc] using h)
    (by intro i _; apply subset_convexHull ℝ; fin_cases i <;> simp)
  simpa [Fin.sum_univ_three, add_assoc, tri] using H

noncomputable def refVolume : ℝ≥0∞ := volume (tri (pt 0 0) (pt 1 0) (pt 0 1))

theorem refVolume_lt_top : refVolume < ⊤ :=
  (by simp : ({pt 0 0,pt 1 0,pt 0 1} : Set Plane).Finite).isCompact_convexHull ℝ
    |>.measure_lt_top

noncomputable def direction (u v : Plane) : Plane →ₗ[ℝ] Plane :=
  ((EuclideanSpace.proj 0).toLinearMap.smulRight u) +
  ((EuclideanSpace.proj 1).toLinearMap.smulRight v)

theorem direction_apply (u v x : Plane) : direction u v x = x 0 • u + x 1 • v := rfl

theorem direction_det (u v : Plane) :
    LinearMap.det (direction u v) = u 0 * v 1 - u 1 * v 0 := by
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix e, Matrix.det_fin_two]
  simp [e, LinearMap.toMatrix_apply, direction_apply, EuclideanSpace.basisFun_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, mul_comm]

theorem triangle_volume (a b c : Plane) :
    volume (tri a b c) = ENNReal.ofReal |area2 a b c| * refVolume := by
  let L := direction (b-a) (c-a)
  let f : Plane →ᵃ[ℝ] Plane := AffineMap.const ℝ Plane a + L.toAffineMap
  have hf (x : Plane) : f x = a + L x := rfl
  have h0 : f (pt 0 0) = a := by simp [hf, L, direction_apply]
  have h1 : f (pt 1 0) = b := by simp [hf, L, direction_apply]
  have h2 : f (pt 0 1) = c := by simp [hf, L, direction_apply]
  have himage : f '' tri (pt 0 0) (pt 1 0) (pt 0 1) = tri a b c := by
    simp [tri, f.image_convexHull, image_insert_eq, h0, h1, h2]
  have hpre : (fun x : Plane => -a + x) ⁻¹' (L '' tri (pt 0 0) (pt 1 0) (pt 0 1))
      = f '' tri (pt 0 0) (pt 1 0) (pt 0 1) := by
    ext x
    simp only [mem_preimage, mem_image, hf]
    constructor <;> rintro ⟨y,hy,hyx⟩ <;> refine ⟨y,hy,?_⟩
    · rw [hyx, add_neg_cancel_left]
    · rw [← hyx, neg_add_cancel_left]
  rw [← himage, ← hpre, measure_preimage_add, Measure.addHaar_image_linearMap]
  simp [L, direction_det, area2, refVolume]

noncomputable def sideLinear (a b : Plane) : Plane →L[ℝ] ℝ :=
  (b 0 - a 0) • EuclideanSpace.proj 1 - (b 1 - a 1) • EuclideanSpace.proj 0

theorem side_linear (a b x : Plane) :
    area2 a b x = sideLinear a b x - sideLinear a b a := by
  unfold area2 sideLinear
  change (b 0 - a 0) * (x 1 - a 1) - (b 1 - a 1) * (x 0 - a 0) =
    ((b 0 - a 0)*x 1 - (b 1 - a 1)*x 0) - ((b 0 - a 0)*a 1 - (b 1 - a 1)*a 0)
  ring

theorem tri_side {a b p q r : Plane}
    (hp : 0 ≤ area2 a b p) (hq : 0 ≤ area2 a b q) (hr : 0 ≤ area2 a b r) :
    tri p q r ⊆ {x | 0 ≤ area2 a b x} := by
  let L := sideLinear a b
  have h (x : Plane) : (0 ≤ area2 a b x) ↔ x ∈ L ⁻¹' Ici (L a) := by
    simp [L, side_linear, sub_nonneg]
  have H := tri_hull ((convex_Ici (𝕜 := ℝ) (L a)).linear_preimage L.toLinearMap)
     ((h p).mp hp) ((h q).mp hq) ((h r).mp hr)
  exact fun x hx => (h x).mpr (H hx)

theorem area2_swap (a b c : Plane) : area2 b a c = -area2 a b c := by
  unfold area2
  ring

theorem tri_separated {a b p q r x y z w : Plane}
    (hw : 0 < area2 a b w)
    (hp : 0 ≤ area2 a b p) (hq : 0 ≤ area2 a b q) (hr : 0 ≤ area2 a b r)
    (hx : area2 a b x ≤ 0) (hy : area2 a b y ≤ 0) (hz : area2 a b z ≤ 0) :
    Disjoint (interior (tri p q r)) (interior (tri x y z)) := by
  let L := sideLinear a b
  have hne : L (w-a) ≠ 0 := by
    rw [map_sub]
    exact (by simpa only [side_linear] using hw : 0 < L w - L a).ne'
  have hsurj : Function.Surjective L := fun t => ⟨(t / L (w-a)) • (w-a), by
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]⟩
  have hpre := (L.isOpenMap hsurj).preimage_interior_eq_interior_preimage L.continuous (Ici (L a))
  have hs : tri p q r ⊆ L ⁻¹' Ici (L a) := by
    intro x h
    have h' := tri_side hp hq hr h
    change 0 ≤ area2 a b x at h'
    exact sub_nonneg.mp (side_linear a b x ▸ h')
  have hs' : tri x y z ⊆ {z | 0 ≤ area2 b a z} :=
    tri_side (by rw [area2_swap, neg_nonneg]; exact hx)
      (by rw [area2_swap, neg_nonneg]; exact hy) (by rw [area2_swap, neg_nonneg]; exact hz)
  refine Set.disjoint_left.mpr fun u hu hv => ?_
  have hlt := interior_mono hs hu
  rw [← hpre, interior_Ici, mem_preimage, mem_Ioi] at hlt
  have hle := hs' (interior_subset hv)
  change 0 ≤ area2 b a u at hle
  rw [area2_swap, side_linear] at hle
  exact (not_le_of_gt hlt) (neg_nonneg.mp hle |> sub_nonpos.mp)

theorem tri_ae_int (a b c : Plane) : tri a b c =ᵐ[volume] interior (tri a b c) := by
  apply ae_eq_set.mpr
  refine ⟨measure_mono_null (fun _ (h : _ ∈ tri a b c \ interior (tri a b c)) =>
    show _ ∈ frontier (tri a b c) from ⟨subset_closure h.1, h.2⟩)
    ((convex_convexHull ℝ ({a,b,c} : Set Plane)).addHaar_frontier volume), ?_⟩
  rw [sdiff_eq_empty.mpr interior_subset, measure_empty]

def trapezoid (u v : ℝ) : Set Plane := convexHull ℝ {pt 0 0, pt u 0, pt 0 1, pt v 1}

def strip (u v : ℝ) : Set Plane :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 0 ≤ u + (v-u)*x 1}

theorem strip_convex (u v : ℝ) : Convex ℝ (strip u v) := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 0 ≤ u + (v-u)*x 1 at hx
  change 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1 ∧ y 0 ≤ u + (v-u)*y 1 at hy
  rcases hx with ⟨hx0,hx1,hx2,hx3⟩
  rcases hy with ⟨hy0,hy1,hy2,hy3⟩
  refine ⟨?_,?_,?_,?_⟩ <;> change _ at *
  · change 0 ≤ a*x 0 + b*y 0
    exact add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
  · change 0 ≤ a*x 1 + b*y 1
    exact add_nonneg (mul_nonneg ha hx1) (mul_nonneg hb hy1)
  · change a*x 1 + b*y 1 ≤ 1
    linarith [mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb]
  · change a*x 0 + b*y 0 ≤ u + (v-u)*(a*x 1 + b*y 1)
    have h := congrArg (fun t => u*t) hab
    change u*(a+b) = u*1 at h
    linarith [mul_le_mul_of_nonneg_left hx3 ha, mul_le_mul_of_nonneg_left hy3 hb]

theorem trapezoid_subset_strip {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    trapezoid u v ⊆ strip u v := by
  apply convexHull_min _ (strip_convex ..)
  rintro _ (rfl|rfl|rfl|rfl) <;> simp [strip] <;> linarith

theorem strip_subset_triangles {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    strip u v ⊆ tri (pt 0 0) (pt u 0) (pt 0 1) ∪ tri (pt u 0) (pt v 1) (pt 0 1) := by
  intro x hx
  rcases hx with ⟨hx,hy,hy',hxy⟩
  by_cases h : x 0 ≤ u*(1-x 1)
  · left
    have hq : x 0 / u ≤ 1 - x 1 := (div_le_iff₀ hu).mpr (by linarith)
    have H := combo_mem_tri (pt 0 0) (pt u 0) (pt 0 1)
      (1 - x 0/u - x 1) (x 0/u) (x 1) (by linarith) (div_nonneg hx hu.le) hy (by ring)
    convert H using 1
    apply ext_plane
    · change x 0 = (1-x 0/u-x 1)*(pt 0 0) 0 + (x 0/u)*(pt u 0) 0 + x 1*(pt 0 1) 0
      simp [hu.ne']
    · change x 1 = (1-x 0/u-x 1)*(pt 0 0) 1 + (x 0/u)*(pt u 0) 1 + x 1*(pt 0 1) 1
      simp
  · right
    have hy0 : 0 ≤ 1 - x 1 := by linarith
    have hq : 0 ≤ (x 0-u*(1-x 1))/v := div_nonneg (by linarith) hv.le
    have hq' : (x 0-u*(1-x 1))/v ≤ x 1 := (div_le_iff₀ hv).mpr (by linarith)
    let w := (x 0-u*(1-x 1))/v
    have H := combo_mem_tri (pt u 0) (pt v 1) (pt 0 1) (1-x 1) w (x 1-w)
      hy0 hq (sub_nonneg.mpr hq') (by ring)
    convert H using 1
    apply ext_plane
    · change x 0 = (1-x 1)*(pt u 0) 0 + w*(pt v 1) 0 + (x 1-w)*(pt 0 1) 0
      simp [w, hv.ne']
      ring
    · change x 1 = (1-x 1)*(pt u 0) 1 + w*(pt v 1) 1 + (x 1-w)*(pt 0 1) 1
      simp

theorem trapezoid_eq_triangles {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    trapezoid u v = tri (pt 0 0) (pt u 0) (pt 0 1) ∪ tri (pt u 0) (pt v 1) (pt 0 1) := by
  apply (trapezoid_subset_strip hu hv |>.trans (strip_subset_triangles hu hv)).antisymm
  apply union_subset <;> apply tri_hull (convex_convexHull ℝ _) <;>
    apply subset_convexHull ℝ <;> simp

theorem volume_trapezoid {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    volume (trapezoid u v) = ENNReal.ofReal (u+v) * refVolume := by
  have hd : Disjoint (interior (tri (pt 0 0) (pt u 0) (pt 0 1)))
      (interior (tri (pt u 0) (pt v 1) (pt 0 1))) := by
    apply tri_separated (a := pt u 0) (b := pt 0 1) (w := pt 0 0) <;>
      simp [area2, hu, hu.le, hv.le]
  have h1 := tri_ae_int (pt 0 0) (pt u 0) (pt 0 1)
  have h2 := tri_ae_int (pt u 0) (pt v 1) (pt 0 1)
  rw [trapezoid_eq_triangles hu hv, measure_congr (h1.union h2),
    measure_union hd isOpen_interior.measurableSet, ← measure_congr h1, ← measure_congr h2,
    triangle_volume, triangle_volume]
  simp [area2, abs_of_pos hu, abs_of_pos hv, ENNReal.ofReal_add hu.le hv.le, add_mul]

theorem tri_union_volume {ι : Type*} [Fintype ι] (a b c : ι → Plane)
    (h : Pairwise fun i j => Disjoint (interior (tri (a i) (b i) (c i)))
      (interior (tri (a j) (b j) (c j)))) :
    volume (⋃ i, tri (a i) (b i) (c i)) =
      ∑ i, volume (tri (a i) (b i) (c i)) := by
  have hh : (⋃ i, tri (a i) (b i) (c i)) =ᵐ[volume] ⋃ i, interior (tri (a i) (b i) (c i)) := by
    simpa using
      (ae_eq_set_biUnion (countable_univ : (univ : Set ι).Countable)
        fun i _ => tri_ae_int (a i) (b i) (c i))
  rw [measure_congr hh, measure_iUnion h (fun _ => isOpen_interior.measurableSet), tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => (measure_congr (tri_ae_int (a i) (b i) (c i))).symm

theorem closed_cover_of_volume {s t : Set Plane} (hs : IsClosed s) (hc : Convex ℝ s)
    (hsi : (interior s).Nonempty)
    (ht : IsClosed t) (hst : t ⊆ s) (hv : volume t = volume s) (hfin : volume s < ⊤) :
    t = s := by
  have hnull : volume (s \ t) = 0 := by
    rw [measure_sdiff hst ht.measurableSet.nullMeasurableSet (hv ▸ hfin.ne), hv, tsub_self]
  have hsub : interior s ⊆ t := by
    intro x hx
    by_contra hn
    have ho : IsOpen (interior s \ t) := isOpen_interior.sdiff ht
    have hp := ho.measure_pos volume ⟨x,hx,hn⟩
    exact hp.ne' (measure_mono_null (sdiff_subset_sdiff_left interior_subset) hnull)
  have he := hc.closure_interior_eq_closure_of_nonempty_interior hsi
  rw [hs.closure_eq] at he
  exact hst.antisymm (he ▸ closure_minimal hsub ht)

end OMA.Mo26330

namespace OMA.Mo26330
open S_mo_26330 Set MeasureTheory
open scoped ENNReal

theorem refVolume_pos : 0 < refVolume := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hspan : affineSpan ℝ (insert (0 : Plane) (range b)) = ⊤ := by
    apply SetLike.coe_injective
    rw [affineSpan_insert_zero, b.span_eq]
    rfl
  have hs : insert (0 : Plane) (range b) ⊆ {pt 0 0, pt 1 0, pt 0 1} := by
    rintro x (rfl | ⟨i, rfl⟩)
    · exact mem_insert_iff.mpr (Or.inl (by simp [pt]))
    · fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply, pt]
  have hi : (interior (tri (pt 0 0) (pt 1 0) (pt 0 1))).Nonempty := by
    apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
    exact top_unique (hspan ▸ affineSpan_mono ℝ hs)
  exact (isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset)

def along (b c : Plane) (t : ℝ) : Plane := (1-t) • b + t • c

theorem area2_along (a b c : Plane) (s t : ℝ) :
    area2 a (along b c s) (along b c t) = (t-s) * area2 a b c := by
  unfold area2 along
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

noncomputable def cut (b c : Plane) (m k : ℕ) : Plane := along b c ((k:ℝ)/m)

theorem cut_mem {a b c : Plane} {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) :
    cut b c m k ∈ tri a b c := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have ht : (k:ℝ) / m ≤ 1 := (div_le_one hm').mpr (by exact_mod_cast hk)
  simpa [cut, along] using combo_mem_tri a b c 0 (1-(k:ℝ)/m) ((k:ℝ)/m)
    le_rfl (sub_nonneg.mpr ht) (by positivity) (by ring)

theorem area2_cut (a b c : Plane) {m : ℕ} (k : ℕ) :
    area2 a (cut b c m k) (cut b c m (k+1)) = area2 a b c / m := by
  rw [cut, cut, area2_along, Nat.cast_add, Nat.cast_one, ← sub_div]
  ring_nf

theorem cuts_disjoint {a b c : Plane} (h : 0 < area2 a b c) {m : ℕ} {i j : Fin m} (hne : i ≠ j) :
    Disjoint (interior (tri a (cut b c m i) (cut b c m (i+1))))
      (interior (tri a (cut b c m j) (cut b c m (j+1)))) := by
  wlog hij : i < j generalizing i j
  · exact (this hne.symm (lt_of_le_of_ne (le_of_not_gt hij) hne.symm)).symm
  have hm0 : 0 < m := (Nat.zero_le i.val).trans_lt i.isLt
  have hm : (0:ℝ) < m := by exact_mod_cast hm0
  have hcast : ((i:ℕ):ℝ) + 1 ≤ (j:ℕ) := by exact_mod_cast (show i.val + 1 ≤ j.val by omega)
  have hs (k : ℕ) : area2 (cut b c m (i+1)) a (cut b c m k) =
      (((i:ℕ):ℝ) + 1 - k) / m * area2 a b c := by
    rw [area2_cyclic, cut, cut, area2_along, ← sub_div, Nat.cast_add, Nat.cast_one]
  have hpos : 0 < area2 (cut b c m (i+1)) a (cut b c m i) := by
    rw [hs]
    simp only [add_sub_cancel_left]
    positivity
  have hzero1 : area2 (cut b c m (i+1)) a a = 0 := by unfold area2; ring
  have hzero2 : area2 (cut b c m (i+1)) a (cut b c m (i+1)) = 0 := by unfold area2; ring
  refine tri_separated hpos hzero1.ge hpos.le hzero2.ge hzero1.le ?_ ?_
  · rw [hs]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le) h.le
  · rw [hs, Nat.cast_add, Nat.cast_one]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le) h.le

theorem eq_of_indexed_tris {s : Set Plane} {ι : Type*} [Fintype ι]
    (hcard : 0 < Fintype.card ι) (a b c : ι → Plane)
    (hc : (⋃ i, tri (a i) (b i) (c i)) = s)
    (hd : Pairwise fun i j => Disjoint (interior (tri (a i) (b i) (c i)))
      (interior (tri (a j) (b j) (c j))))
    (he : ∀ i j, volume (tri (a i) (b i) (c i)) = volume (tri (a j) (b j) (c j))) :
    Equidissectible s := by
  let e := (Fintype.equivFin ι).symm
  have hr (i : Fin (Fintype.card ι)) : range ![a (e i), b (e i), c (e i)] =
      {a (e i), b (e i), c (e i)} := by
    simp only [Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union]
  refine ⟨Fintype.card ι, fun i => ![a (e i), b (e i), c (e i)], hcard, ?_, ?_, ?_⟩
  · simp only [hr]
    change (⋃ i, tri (a (e i)) (b (e i)) (c (e i))) = _
    exact (e.surjective.iUnion_comp (fun i => tri (a i) (b i) (c i))).trans hc
  · intro i j hij
    simpa only [hr, tri] using hd (e.injective.ne hij)
  · intro i j
    simpa only [hr, tri] using he (e i) (e j)

theorem equidis_normalized {u : ℝ} (hu : 0 < u) (hu' : u < 1)
    {ι : Type*} [Fintype ι] (m : ι → ℕ) (hm : ∑ i, m i = 45)
    (a b c : ι → Plane) (hpos : ∀ i, 0 < m i)
    (harea : ∀ i, area2 (a i) (b i) (c i) = (m i : ℝ) / 45)
    (hsub : ∀ i, tri (a i) (b i) (c i) ⊆ trapezoid u (1-u))
    (hdis : Pairwise fun i j => Disjoint (interior (tri (a i) (b i) (c i)))
      (interior (tri (a j) (b j) (c j)))) :
    Equidissectible (trapezoid u (1-u)) := by
  classical
  let κ := Σ i, Fin (m i)
  let aa (i : κ) := a i.1
  let bb (i : κ) := cut (b i.1) (c i.1) (m i.1) i.2
  let cc (i : κ) := cut (b i.1) (c i.1) (m i.1) (i.2.val+1)
  let slices (i : κ) := tri (aa i) (bb i) (cc i)
  have hk : Fintype.card κ = 45 := by
    simpa [κ, Fintype.card_sigma] using hm
  have hslice (i : κ) : slices i ⊆ tri (a i.1) (b i.1) (c i.1) := by
    apply tri_hull (convex_convexHull ℝ _)
    · apply subset_convexHull ℝ
      simp [aa]
    · exact cut_mem (hpos i.1) i.2.isLt.le
    · exact cut_mem (hpos i.1) (by have := i.2.isLt; omega)
  have H : Pairwise fun i j : κ => Disjoint (interior (slices i)) (interior (slices j)) := by
    rintro ⟨i, i'⟩ ⟨j, j'⟩ hne
    by_cases hj : i = j
    · subst j
      apply cuts_disjoint
      · rw [harea]
        have hi := hpos i
        positivity
      · intro he
        exact hne (congrArg (Sigma.mk i) he)
    · exact (hdis hj).mono (interior_mono (hslice _)) (interior_mono (hslice _))
  have hv (i : κ) : volume (slices i) = ENNReal.ofReal (1/45) * refVolume := by
    have hi : (m i.1 : ℝ) ≠ 0 := by exact_mod_cast (hpos i.1).ne'
    have har : area2 (aa i) (bb i) (cc i) = 1/45 := by
      dsimp only [aa, bb, cc]
      rw [area2_cut, harea]
      field_simp
    simp [slices, triangle_volume, har]
  have hvol : volume (trapezoid u (1-u)) = refVolume := by
    rw [volume_trapezoid hu (sub_pos.mpr hu'), add_sub_cancel, ENNReal.ofReal_one, one_mul]
  have hcov : (⋃ i, slices i) = trapezoid u (1-u) := by
    have hs : IsCompact (trapezoid u (1-u)) :=
      (by simp : ({pt 0 0, pt u 0, pt 0 1, pt (1-u) 1} : Set Plane).Finite).isCompact_convexHull ℝ
    apply closed_cover_of_volume hs.isClosed (convex_convexHull ℝ _)
    · have he : (interior (trapezoid u (1-u))).Nonempty := by
        by_contra hn
        have hemp : interior (trapezoid u (1-u)) = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
        have hz := (convex_convexHull ℝ ({pt 0 0, pt u 0, pt 0 1, pt (1-u) 1} : Set Plane)).addHaar_frontier volume
        change volume (frontier (trapezoid u (1-u))) = 0 at hz
        rw [frontier, hemp, sdiff_empty, hs.isClosed.closure_eq, hvol] at hz
        exact refVolume_pos.ne' hz
      exact he
    · exact isClosed_iUnion_of_finite fun i => tri_isClosed (aa i) (bb i) (cc i)
    · exact iUnion_subset fun i => (hslice i).trans (hsub i.1)
    · change volume (⋃ i, tri (aa i) (bb i) (cc i)) = _
      rw [tri_union_volume aa bb cc H, hvol]
      change (∑ i, volume (slices i)) = _
      simp only [hv, Finset.sum_const, Finset.card_univ, hk, nsmul_eq_mul, ← mul_assoc]
      rw [← ENNReal.ofReal_natCast 45, ← ENNReal.ofReal_mul (by positivity)]
      norm_num
    · exact hs.measure_lt_top
  exact eq_of_indexed_tris (by rw [hk]; decide) aa bb cc hcov H fun i j => (hv i).trans (hv j).symm

theorem equidis_image (e : Plane ≃ₗ[ℝ] Plane) {s : Set Plane}
    (hs : Equidissectible s) : Equidissectible (e '' s) := by
  obtain ⟨n, v, hn, hc, hd, he⟩ := hs
  let f := e.toLinearMap.toAffineMap
  let g := e.toContinuousLinearEquiv.toHomeomorph
  have hm (i : Fin n) : convexHull ℝ (range fun j => e (v i j)) =
      e '' convexHull ℝ (range (v i)) := by
    rw [show (fun j => e (v i j)) = e ∘ v i from rfl, range_comp]
    exact (f.image_convexHull _).symm
  refine ⟨n, fun i j => e (v i j), hn, ?_, ?_, ?_⟩
  · simp only [hm, ← image_iUnion, hc]
  · intro i j hij
    rw [hm i, hm j]
    change Disjoint (interior (g '' _)) (interior (g '' _))
    rw [← g.image_interior, ← g.image_interior]
    exact (disjoint_image_iff g.injective).mpr (hd i j hij)
  · intro i j
    simp only [hm]
    change volume (e.toLinearMap '' _) = volume (e.toLinearMap '' _)
    simp only [Measure.addHaar_image_linearMap, he i j]

theorem equidis_unnormalize {u : ℝ} (hu : 0 < u) (h : Equidissectible (trapezoid u (1-u))) :
    Equidissectible (T ((1-u)/u)) := by
  let f := direction (pt (1/u) 0) (pt 0 1)
  have hf (x : Plane) : f x = pt (x 0/u) (x 1) := by
    apply ext_plane <;> simp [f, direction_apply, div_eq_mul_inv]
  have hb : Function.Bijective f := by
    constructor
    · intro x y hxy
      have h0 : x 0 / u = y 0 / u := by simpa [hf] using congrArg (fun p : Plane => p 0) hxy
      have h1 : x 1 = y 1 := by simpa [hf] using congrArg (fun p : Plane => p 1) hxy
      exact ext_plane ((div_left_inj' hu.ne').mp h0) h1
    · intro x
      exact ⟨pt (x 0 * u) (x 1), by rw [hf]; apply ext_plane <;> simp [hu.ne']⟩
  let e := LinearEquiv.ofBijective f hb
  have he := equidis_image e h
  change Equidissectible (f.toAffineMap '' trapezoid u (1-u)) at he
  rw [trapezoid, f.toAffineMap.image_convexHull] at he
  simpa [T, image_insert_eq, hf, hu.ne'] using he

end OMA.Mo26330

namespace OMA.Mo26330
open S_mo_26330 Set

theorem mem_convex_along {s : Set Plane} (hs : Convex ℝ s) {a b : Plane}
    (ha : a ∈ s) (hb : b ∈ s) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    along a b t ∈ s :=
  hs ha hb (sub_nonneg.mpr ht') ht (sub_add_cancel _ _)

theorem area2_along_last (a b p q : Plane) (t : ℝ) :
    area2 a b (along p q t) = (1-t) * area2 a b p + t * area2 a b q := by
  unfold area2 along
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

@[simp] theorem area2_first (a b : Plane) : area2 a b a = 0 := by unfold area2; ring
@[simp] theorem area2_second (a b : Plane) : area2 a b b = 0 := by unfold area2; ring

set_option maxHeartbeats 1500000 in
/-- The middle triangle has its two left vertices on the vertical side. The other
two regions each have a point on their common edge with the middle triangle. -/
theorem seven_layout {u z w l h e f ey fy : ℝ}
    (hu : 0 < u) (hu' : u < 1/2) (hz : 0 < z) (hz' : z < 1)
    (hw : 0 < w) (hl : 0 < l) (hlh : l < h) (hh : h < 1)
    (he : 0 < e) (hew : e < w) (hf : 0 < f) (hfw : f < w)
    (hw_eq : w = u+(1-2*u)*z)
    (hlw : w*l+u*z = 22/45) (hhw : w*(1-h)+(1-u)*(1-z) = 22/45)
    (he0 : u*ey = 5/45) (he1 : e*l = 11/45)
    (he2 : (w-u)*ey - z*(e-u) = 6/45)
    (hf0 : (1-u)*(1-fy) = 18/45) (hf1 : f*(1-h) = 3/45)
    (hf2 : (w-(1-u))*(1-fy) - (1-z)*(f-(1-u)) = 1/45) :
    Equidissectible (trapezoid u (1-u)) := by
  let A := pt 0 0
  let B := pt u 0
  let C := pt (1-u) 1
  let D := pt 0 1
  let U := pt w z
  let L := pt 0 l
  let H := pt 0 h
  let E := pt e ey
  let F := pt f fy
  have h1 : u < 1 := by linarith
  have hh0 : 0 < h := hl.trans hlh
  have hl1 : l < 1 := hlh.trans hh
  have hEline : w*(ey-l) - (z-l)*e = 0 := by
    linear_combination he0 + he1 + he2 - hlw
  have hFline : w*(fy-h) - (z-h)*f = 0 := by
    linear_combination hhw - hf0 - hf1 - hf2
  have hU : U = along B C z := by
    apply ext_plane <;> simp [U, B, C, along]
    linarith [hw_eq]
  have hL : L = along A D l := by
    apply ext_plane <;> simp [L, A, D, along]
  have hH : H = along A D h := by
    apply ext_plane <;> simp [H, A, D, along]
  have hE : E = along L U (e/w) := by
    apply ext_plane <;> simp [E, L, U, along, hw.ne']
    field_simp
    linear_combination hEline
  have hF : F = along H U (f/w) := by
    apply ext_plane <;> simp [F, H, U, along, hw.ne']
    field_simp
    linear_combination hFline
  let Q := trapezoid u (1-u)
  have hQ : Convex ℝ Q := convex_convexHull ℝ _
  have mA : A ∈ Q := subset_convexHull ℝ _ (by simp [A])
  have mB : B ∈ Q := subset_convexHull ℝ _ (by simp [B])
  have mC : C ∈ Q := subset_convexHull ℝ _ (by simp [C])
  have mD : D ∈ Q := subset_convexHull ℝ _ (by simp [D])
  have mU : U ∈ Q := hU ▸ mem_convex_along hQ mB mC hz.le hz'.le
  have mL : L ∈ Q := hL ▸ mem_convex_along hQ mA mD hl.le hl1.le
  have mH : H ∈ Q := hH ▸ mem_convex_along hQ mA mD hh0.le hh.le
  have mew : e/w ≤ 1 := (div_le_one hw).2 hew.le
  have mfw : f/w ≤ 1 := (div_le_one hw).2 hfw.le
  have mE : E ∈ Q := hE ▸ mem_convex_along hQ mL mU (div_nonneg he.le hw.le) mew
  have mF : F ∈ Q := hF ▸ mem_convex_along hQ mH mU (div_nonneg hf.le hw.le) mfw
  have aABE : area2 A B E = 5/45 := by simpa [area2, A, B, E] using he0
  have aAEL : area2 A E L = 11/45 := by simpa [area2, A, E, L] using he1
  have aBUE : area2 B U E = 6/45 := by simpa [area2, B, U, E] using he2
  have aCDF : area2 C D F = 18/45 := by
    simp [area2, C, D, F]
    linear_combination hf0
  have aDHF : area2 D H F = 3/45 := by
    simp [area2, D, H, F]
    linear_combination hf1
  have aCFU : area2 C F U = 1/45 := by
    simp [area2, C, F, U]
    linear_combination hf2
  have aHLU : area2 H L U = 1/45 := by
    simp [area2, H, L, U]
    linear_combination -hlw - hhw + hw_eq
  have adj0 : 0 < area2 A E L := by rw [aAEL]; norm_num
  have adj1 : area2 A E B ≤ 0 := by rw [area2_reverse, aABE]; norm_num
  have adj2 : area2 A E U ≤ 0 := by
    have e' : area2 A E U = l*(e-w) := by
      simp [area2, A, E, U]
      linear_combination -hEline
    rw [e']
    exact mul_nonpos_of_nonneg_of_nonpos hl.le (sub_nonpos.mpr hew.le)
  have adj3 : 0 < area2 B E A := by rw [← area2_cyclic, aABE]; norm_num
  have adj4 : area2 B E U ≤ 0 := by rw [area2_reverse, aBUE]; norm_num
  have adj5 : 0 < area2 D F C := by rw [← area2_cyclic, aCDF]; norm_num
  have adj6 : area2 D F H ≤ 0 := by rw [area2_reverse, aDHF]; norm_num
  have adj7 : 0 ≤ area2 D F U := by
    have f' : area2 D F U = (1-h)*(w-f) := by
      simp [area2, D, F, U]
      linear_combination -hFline
    rw [f']
    exact mul_nonneg (sub_nonneg.mpr hh.le) (sub_nonneg.mpr hfw.le)
  have adj8 : 0 < area2 F C D := by rw [area2_cyclic, aCDF]; norm_num
  have adj9 : area2 F C U ≤ 0 := by rw [area2_swap, aCFU]; norm_num
  have sep0 : 0 < area2 L U H := by rw [← area2_cyclic, aHLU]; norm_num
  have sep1 : area2 L U A ≤ 0 := by
    simpa [area2, L, U, A] using mul_nonpos_of_nonneg_of_nonpos hw.le (neg_nonpos.mpr hl.le)
  have sep2 : area2 L U B ≤ 0 := by
    have H' : area2 L U B = -z*(u+(1-2*u)*l) := by
      simp [area2, L, U, B, hw_eq]
      ring
    rw [H']
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le)
      (add_nonneg hu.le (mul_nonneg (by linarith) hl.le))
  have sep3 : 0 ≤ area2 L U C := by
    have H' : area2 L U C = (1-z)*(u+(1-2*u)*l) := by
      simp [area2, L, U, C, hw_eq]
      ring
    rw [H']
    exact mul_nonneg (by linarith) (add_nonneg hu.le (mul_nonneg (by linarith) hl.le))
  have sep4 : 0 ≤ area2 L U D := by
    simpa [area2, L, U, D] using mul_nonneg hw.le (sub_nonneg.mpr hl1.le)
  have sep5 : area2 L U E = 0 := by simpa [area2, L, U, E] using hEline
  have sep6 : 0 ≤ area2 L U F := by
    rw [hF, area2_along_last, area2_second]
    simpa using mul_nonneg (sub_nonneg.mpr mfw) sep0.le
  have sep7 : 0 < area2 U H L := by rw [area2_cyclic, aHLU]; norm_num
  have sep8 : area2 U H C ≤ 0 := by
    have H' : area2 U H C = -(1-z)*(u+(1-2*u)*h) := by
      simp [area2, U, H, C, hw_eq]
      ring
    rw [H']
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (add_nonneg hu.le (mul_nonneg (by linarith) hh0.le))
  have sep9 : area2 U H D ≤ 0 := by
    have H' : area2 U H D = -w*(1-h) := by simp [area2, U, H, D]; ring
    rw [H']
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw.le) (by linarith)
  have sep10 : area2 U H F = 0 := by
    rw [hF, area2_along_last, area2_second, area2_first, mul_zero, mul_zero, add_zero]
  let a : Fin 7 → Plane := ![A,A,B,C,D,C,H]
  let b : Fin 7 → Plane := ![B,E,U,D,H,F,L]
  let c : Fin 7 → Plane := ![E,L,E,F,F,U,U]
  let m : Fin 7 → ℕ := ![5,11,6,18,3,1,1]
  apply equidis_normalized hu h1 m (by decide) a b c
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> simp [a, b, c, m, aABE, aAEL, aBUE, aCDF, aDHF, aCFU, aHLU]
  · intro i
    fin_cases i <;> apply tri_hull hQ <;> simpa only [a, b, c] using
      (show _ from by assumption)
  · intro i j hij
    wlog hlt : i < j generalizing i j with hsym
    · exact (hsym hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)).symm
    fin_cases i <;> fin_cases j <;> try (exfalso; exact (by decide : ¬ _ ) hlt)
    · exact (tri_separated adj0 (area2_first A E).ge (area2_second A E).ge adj0.le (area2_first A E).le adj1 (area2_second A E).le).symm
    · exact (tri_separated adj3 adj3.le (area2_first B E).ge (area2_second B E).ge (area2_first B E).le adj4 (area2_second B E).le)
    · exact (tri_separated sep0 sep3 sep4 sep6 sep1 sep2 sep5.le).symm
    · exact (tri_separated sep0 sep4 sep0.le sep6 sep1 sep2 sep5.le).symm
    · exact (tri_separated sep0 sep3 sep6 (area2_second L U).ge sep1 sep2 sep5.le).symm
    · exact (tri_separated sep0 sep0.le (area2_first L U).ge (area2_second L U).ge sep1 sep2 sep5.le).symm
    · exact (tri_separated adj0 (area2_first A E).ge (area2_second A E).ge adj0.le adj1 adj2 (area2_second A E).le)
    · exact (tri_separated sep0 sep3 sep4 sep6 sep1 sep5.le (area2_first L U).le).symm
    · exact (tri_separated sep0 sep4 sep0.le sep6 sep1 sep5.le (area2_first L U).le).symm
    · exact (tri_separated sep0 sep3 sep6 (area2_second L U).ge sep1 sep5.le (area2_first L U).le).symm
    · exact (tri_separated sep0 sep0.le (area2_first L U).ge (area2_second L U).ge sep1 sep5.le (area2_first L U).le).symm
    · exact (tri_separated sep0 sep3 sep4 sep6 sep2 (area2_second L U).le sep5.le).symm
    · exact (tri_separated sep0 sep4 sep0.le sep6 sep2 (area2_second L U).le sep5.le).symm
    · exact (tri_separated sep0 sep3 sep6 (area2_second L U).ge sep2 (area2_second L U).le sep5.le).symm
    · exact (tri_separated sep0 sep0.le (area2_first L U).ge (area2_second L U).ge sep2 (area2_second L U).le sep5.le).symm
    · exact (tri_separated adj5 adj5.le (area2_first D F).ge (area2_second D F).ge (area2_first D F).le adj6 (area2_second D F).le)
    · exact (tri_separated adj8 (area2_second F C).ge adj8.le (area2_first F C).ge (area2_second F C).le (area2_first F C).le adj9)
    · exact (tri_separated sep7 (area2_second U H).ge sep7.le (area2_first U H).ge sep8 sep9 sep10.le).symm
    · exact (tri_separated adj5 adj5.le (area2_second D F).ge adj7 (area2_first D F).le adj6 (area2_second D F).le).symm
    · exact (tri_separated sep7 (area2_second U H).ge sep7.le (area2_first U H).ge sep9 (area2_second U H).le sep10.le).symm
    · exact (tri_separated sep7 (area2_second U H).ge sep7.le (area2_first U H).ge sep8 sep10.le (area2_first U H).le).symm

end OMA.Mo26330

namespace OMA.Mo26330
open S_mo_26330 Set

def heightNum (u : ℝ) : ℝ :=
  91125*u^6 - 212625*u^5 + 233010*u^4 - 139322*u^3 + 45696*u^2 - 6400*u

def heightDen (u : ℝ) : ℝ :=
  182250*u^6 - 500175*u^5 + 631125*u^4 - 449634*u^3 + 184974*u^2 - 39696*u + 2640

theorem height_interval {u : ℝ} (hu : u ∈ Icc (141493/1000000) (141494/1000000)) :
    -304 < heightNum u ∧ heightNum u < -302 ∧ -322 < heightDen u ∧ heightDen u < -320 := by
  have lo (n : ℕ) := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 141493/1000000) hu.1 n
  have hi (n : ℕ) := pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 141493/1000000).trans hu.1) hu.2 n
  have l2 := lo 2
  have l3 := lo 3
  have l4 := lo 4
  have l5 := lo 5
  have l6 := lo 6
  have h2 := hi 2
  have h3 := hi 3
  have h4 := hi 4
  have h5 := hi 5
  have h6 := hi 6
  norm_num1 at l2 l3 l4 l5 l6 h2 h3 h4 h5 h6
  unfold heightDen heightNum
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [l6,h5,l4,h3,l2,hu.2]
  · linarith only [h6,l5,h4,l3,h2,hu.1]
  · linarith only [l6,h5,l4,h3,l2,hu.2]
  · linarith only [h6,l5,h4,l3,h2,hu.1]

/-- The constraint on the last triangle of each of the two outer regions,
after the other two doubled areas have been prescribed. -/
def weightEq (t y a b c : ℝ) : ℝ :=
  (45*y*t^2+(1-2*t)*y*a-c*t)*(22-45*t*y)-b*45*t*y*(t+(1-2*t)*y)

set_option maxHeartbeats 1000000 in
theorem weight_eq_root {u : ℝ} (hu : polyVal u = 0) (hd : heightDen u ≠ 0) :
    weightEq u (heightNum u/heightDen u) 5 11 6 = 0 ∧
    weightEq (1-u) (1-heightNum u/heightDen u) 18 3 1 = 0 := by
  have h1 : heightDen u ^ 2 * weightEq u (heightNum u/heightDen u) 5 11 6 =
      -3 * u * (45*u^2-32*u+16) * polyVal u := by
    unfold weightEq
    field_simp
    unfold heightDen heightNum polyVal
    ring
  have h2 : heightDen u ^ 2 * weightEq (1-u) (1-heightNum u/heightDen u) 18 3 1 =
      9 * (u-1) * (15*u^2-16*u+8) * polyVal u := by
    unfold weightEq
    field_simp
    unfold heightDen heightNum polyVal
    ring
  rw [hu, mul_zero] at h1 h2
  exact ⟨(mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hd),
    (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hd)⟩

theorem third_area {t y w x v q a b c : ℝ} (ht : 0 < t) (hw : 0 < w) (hq : 0 < q)
    (hw_eq : w = t+(1-2*t)*y) (hl : w*q+t*y = 22/45)
    (hy : t*v = a/45) (hx : x*q = b/45) (heq : weightEq t y a b c = 0) :
    (w-t)*v - y*(x-t) = c/45 := by
  have hq' : 22-45*t*y = 45*w*q := by linarith only [hl]
  have hx' : (22-45*t*y)*x = b*w := by
    rw [hq']
    linear_combination (45*w)*hx
  have heq' : (45*y*t^2+(w-t)*a-c*t)*(22-45*t*y)-b*45*t*y*w = 0 := by
    convert heq using 1
    rw [hw_eq]
    unfold weightEq
    ring
  have H : (45*t*(22-45*t*y))*((w-t)*v-y*(x-t)-c/45) = 0 := by
    linear_combination heq' + (45*(22-45*t*y)*(w-t))*hy - (45*t*y)*hx'
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp H).resolve_left
  rw [hq']
  positivity

theorem dissection_of_root {u : ℝ}
    (hu : u ∈ Icc (141493/1000000) (141494/1000000)) (hP : polyVal u = 0) :
    Equidissectible (T ((1-u)/u)) := by
  have hu0 : 0 < u := by linarith [hu.1]
  have hu1 : u < 1/2 := by linarith [hu.2]
  obtain ⟨hn0,hn1,hd0,hd1⟩ := height_interval hu
  have hd : heightDen u < 0 := by linarith
  let z := heightNum u/heightDen u
  have hz0 : 9/10 < z := (lt_div_iff_of_neg hd).2 (by linarith)
  have hz1 : z < 1 := (div_lt_iff_of_neg hd).2 (by linarith)
  have hz : 0 < z := by linarith
  obtain ⟨hbottom, htop⟩ := weight_eq_root hP hd.ne
  change weightEq u z 5 11 6 = 0 at hbottom
  change weightEq (1-u) (1-z) 18 3 1 = 0 at htop
  let w := u+(1-2*u)*z
  have hw : 0 < w := add_pos_of_pos_of_nonneg hu0 (mul_nonneg (by linarith) hz.le)
  have hwtop : w = (1-u)+(1-2*(1-u))*(1-z) := by dsimp only [w]; ring
  let l := (22/45-u*z)/w
  let h := 1-(22/45-(1-u)*(1-z))/w
  have huz : u*z < 11/45 := by
    have H := mul_lt_mul_of_pos_left hz1 hu0
    rw [mul_one] at H
    linarith only [H, hu.2]
  have htopz : (1-u)*(1-z) < 1/10 := by
    have H := mul_lt_mul_of_pos_right (show 1-u < 1 by linarith) (sub_pos.mpr hz1)
    rw [one_mul] at H
    linarith only [H, hz0]
  have hl : 0 < l := div_pos (by linarith only [huz]) hw
  have hh : h < 1 := sub_lt_self _ (div_pos (by linarith only [htopz]) hw)
  have hlw : w*l+u*z = 22/45 := by
    dsimp only [l]
    rw [mul_div_cancel₀ _ hw.ne']
    ring
  have hhw : w*(1-h)+(1-u)*(1-z) = 22/45 := by
    dsimp only [h]
    rw [sub_sub_cancel, mul_div_cancel₀ _ hw.ne']
    ring
  have hdiff : w*(h-l) = 1/45 := by
    have he : w = u+(1-2*u)*z := rfl
    linear_combination -hlw - hhw + he
  have hlh : l < h := by
    by_contra! H
    have hp := mul_nonpos_of_nonneg_of_nonpos hw.le (sub_nonpos.mpr H)
    linarith only [hdiff,hp]
  let e := 11/(45*l)
  let f := 3/(45*(1-h))
  let ey := 5/(45*u)
  let fy := 1-18/(45*(1-u))
  have he : 0 < e := div_pos (by norm_num) (mul_pos (by norm_num) hl)
  have hf : 0 < f := div_pos (by norm_num) (mul_pos (by norm_num) (sub_pos.mpr hh))
  have he0 : u*ey = 5/45 := by
    dsimp only [ey]
    field_simp
  have hf0 : (1-u)*(1-fy) = 18/45 := by
    have hz : 1-u ≠ 0 := by linarith
    dsimp only [fy]
    rw [sub_sub_cancel]
    field_simp
  have he1 : e*l = 11/45 := by
    dsimp only [e]
    field_simp
  have hf1 : f*(1-h) = 3/45 := by
    have hn := (sub_pos.mpr hh).ne'
    dsimp only [f]
    field_simp
  have hew : e < w := by
    apply lt_of_mul_lt_mul_right _ hl.le
    linarith only [he1, hlw, huz]
  have hfw : f < w := by
    apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hh.le)
    linarith only [hf1, hhw, htopz]
  have he2 := third_area hu0 hw hl rfl hlw he0 he1 hbottom
  have hf2 := third_area (show 0 < 1-u by linarith) hw (sub_pos.mpr hh)
    hwtop hhw hf0 hf1 htop
  exact equidis_unnormalize hu0
    (seven_layout hu0 hu1 hz hz1 hw hl hlh hh he hew hf hfw rfl hlw hhw he0 he1 he2 hf0 hf1 hf2)

end OMA.Mo26330

open OMA.Mo26330 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_26330.main) := by
  intro h
  obtain ⟨u, hu, hroot⟩ := exists_real_u
  obtain ⟨z, hz, hbad⟩ := exists_bad_u
  obtain ⟨ha, hc⟩ := u_to_ratio hroot hz hbad
  have hu0 : 0 < u := by linarith [hu.1]
  have hu1 : u < 1 := by linarith [hu.2]
  exact h ((1-u)/u) (div_pos (sub_pos.mpr hu1) hu0) ha hc
    (dissection_of_root hu ((aeval_pQ u).symm.trans hroot))
