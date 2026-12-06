import OMAStatements.S_mo_303716
import Mathlib.Tactic

/-!
# Proof of mo-303716

Proves `OMA.S_mo_303716.main` over `F = ZMod 2` using the explicit witness
`w = (X^2 + 1) / (X^3 + X^2 + 1)`, `s = 1 / (X^3 + X + 1)`,
`u = w^2 + X`, `v = s^2 + X⁻¹`, `x = X^2 * (X^3 + X + 1)^4 / (X^3 + X^2 + 1)^4`.
The two polynomial identities in characteristic 2 give `x + X = u^2 + u` and
`x⁻¹ + X⁻¹ = v^2 + v`, while comparing `coeff 6` (when `n = 1`) and `coeff 2`
(when `n ≥ 2`) in `(ZMod 2)[X]` rules out `x = X ^ (2 ^ n)`.
-/

namespace OMA.Proof.mo_303716

open OMA.S_mo_303716

private lemma add_sq_char2 {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (a b : R) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  linear_combination (a * b) * h2

private lemma add_four_char2 {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (a b : R) :
    (a + b) ^ 4 = a ^ 4 + b ^ 4 := by
  have h1 : (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
  rw [h1, add_sq_char2 h2, add_sq_char2 h2]
  ring

end OMA.Proof.mo_303716

open OMA.Proof.mo_303716 OMA.S_mo_303716 in
theorem OMA.solution : type_of% @OMA.S_mo_303716.main := by
  intro hfor
  let t : RatFunc (ZMod 2) := RatFunc.X
  have ht0 : t ≠ 0 := RatFunc.X_ne_zero
  let Ppoly : Polynomial (ZMod 2) := Polynomial.X ^ 3 + Polynomial.X + 1
  let Qpoly : Polynomial (ZMod 2) := Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1
  have hP0 : Ppoly ≠ 0 := by
    intro h
    have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) h
    simp [Ppoly] at hc
  have hQ0 : Qpoly ≠ 0 := by
    intro h
    have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 0) h
    simp [Qpoly] at hc
  let P : RatFunc (ZMod 2) := algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) Ppoly
  let Q : RatFunc (ZMod 2) := algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) Qpoly
  have hP_ne : P ≠ 0 :=
    (map_ne_zero_iff (algebraMap _ (RatFunc (ZMod 2)))
      (IsFractionRing.injective (Polynomial (ZMod 2)) (RatFunc (ZMod 2)))).mpr hP0
  have hQ_ne : Q ≠ 0 :=
    (map_ne_zero_iff (algebraMap _ (RatFunc (ZMod 2)))
      (IsFractionRing.injective (Polynomial (ZMod 2)) (RatFunc (ZMod 2)))).mpr hQ0
  have hchar : (2 : RatFunc (ZMod 2)) = 0 := by
    simpa using (CharP.cast_eq_zero (RatFunc (ZMod 2)) 2)
  have hP_eq : P = t ^ 3 + t + 1 := by simp [P, Ppoly, t, RatFunc.algebraMap_X]
  have hQ_eq : Q = t ^ 3 + t ^ 2 + 1 := by simp [Q, Qpoly, t, RatFunc.algebraMap_X]
  have hP2 : P ^ 2 = t ^ 6 + t ^ 2 + 1 := by
    rw [hP_eq, add_sq_char2 hchar, add_sq_char2 hchar]; ring
  have hP4 : P ^ 4 = t ^ 12 + t ^ 4 + 1 := by
    rw [hP_eq, add_four_char2 hchar, add_four_char2 hchar]; ring
  have hQ2 : Q ^ 2 = t ^ 6 + t ^ 4 + 1 := by
    rw [hQ_eq, add_sq_char2 hchar, add_sq_char2 hchar]; ring
  have hQ4 : Q ^ 4 = t ^ 12 + t ^ 8 + 1 := by
    rw [hQ_eq, add_four_char2 hchar, add_four_char2 hchar]; ring
  let w : RatFunc (ZMod 2) := (t ^ 2 + 1) / Q
  let s : RatFunc (ZMod 2) := 1 / P
  let u : RatFunc (ZMod 2) := w ^ 2 + t
  let v : RatFunc (ZMod 2) := s ^ 2 + t⁻¹
  let x : RatFunc (ZMod 2) := t ^ 2 * P ^ 4 / Q ^ 4
  have heq1 : x + t = u ^ 2 + u := by
    dsimp only [x, u, w]
    have hw2 : ((t ^ 2 + 1) / Q) ^ 2 = (t ^ 4 + 1) / Q ^ 2 := by
      rw [div_pow, add_sq_char2 hchar]; ring
    have hw4 : ((t ^ 2 + 1) / Q) ^ 4 = (t ^ 8 + 1) / Q ^ 4 := by
      rw [div_pow, add_four_char2 hchar]; ring
    have hu2 : (((t ^ 2 + 1) / Q) ^ 2 + t) ^ 2 = ((t ^ 2 + 1) / Q) ^ 4 + t ^ 2 := by
      rw [add_sq_char2 hchar]; ring
    rw [hu2, hw4, hw2]
    field_simp [hQ_ne]
    rw [hP4, hQ2, hQ4]
    linear_combination (-1 - t ^ 4 - t ^ 5 - t ^ 7 - t ^ 8 - t ^ 10 - t ^ 11) * hchar
  have heq3 : x⁻¹ + t⁻¹ = v ^ 2 + v := by
    dsimp only [x, v, s]
    have hv2 : ((1 / P) ^ 2 + t⁻¹) ^ 2 = (1 / P) ^ 4 + t⁻¹ ^ 2 := by
      rw [add_sq_char2 hchar]; ring
    rw [hv2]
    field_simp [ht0, hP_ne, hQ_ne]
    rw [hQ4, hP4, hP2]
    linear_combination (-t ^ 2 - t ^ 3 - t ^ 4 - t ^ 7 - t ^ 9) * hchar
  have hmem := (hfor (ZMod 2) x).mpr ⟨u, v, w, s, heq1, rfl, heq3, rfl⟩
  rcases hmem with ⟨n, hn1, hxn⟩
  have hpoly_rat : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2))
      (Polynomial.X ^ 2 * Ppoly ^ 4) =
      algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2))
      (Polynomial.X ^ (2 ^ n) * Qpoly ^ 4) := by
    have hmul : t ^ 2 * P ^ 4 = t ^ (2 ^ n) * Q ^ 4 := by
      have hx_eq : t ^ 2 * P ^ 4 = x * Q ^ 4 := by
        dsimp only [x]; field_simp [hQ_ne]
      rw [hx_eq, hxn]
    simpa [t, P, Q, RatFunc.algebraMap_X] using hmul
  have hpoly := IsFractionRing.injective (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) hpoly_rat
  have h2p : (2 : Polynomial (ZMod 2)) = 0 := by
    simpa using (CharP.cast_eq_zero (Polynomial (ZMod 2)) 2)
  have hPpoly4 : Ppoly ^ 4 = Polynomial.X ^ 12 + Polynomial.X ^ 4 + 1 := by
    dsimp only [Ppoly]; rw [add_four_char2 h2p, add_four_char2 h2p]; ring
  have hQpoly4 : Qpoly ^ 4 = Polynomial.X ^ 12 + Polynomial.X ^ 8 + 1 := by
    dsimp only [Qpoly]; rw [add_four_char2 h2p, add_four_char2 h2p]; ring
  rw [hPpoly4, hQpoly4] at hpoly
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · have hc6 := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 6) hpoly
    simp [mul_add, ← pow_add, Polynomial.coeff_X_pow] at hc6
  · have h4 : 4 ≤ 2 ^ n := by
      have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn2
      omega
    have hc2 := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 2) hpoly
    simp only [mul_add, mul_one, ← pow_add, Polynomial.coeff_add,
      Polynomial.coeff_X_pow] at hc2
    simp [show 2 ≠ 2 ^ n by omega] at hc2
