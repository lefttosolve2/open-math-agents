import OMAStatements.S_mo_238116
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.NoncommRing

open OMA.S_mo_238116

namespace OMA.P_mo_238116

abbrev ringOf {R : Type} (S : StarRingData R) : Ring R :=
  letI : Add R := ⟨S.add⟩
  letI : Neg R := ⟨S.neg⟩
  letI : Mul R := ⟨S.mul⟩
  letI : Zero R := ⟨S.zero⟩
  letI : One R := ⟨S.one⟩
  Ring.ofMinimalAxioms S.add_assoc S.zero_add
    (fun a => (S.add_comm _ _).trans (S.add_neg a)) S.mul_assoc
    S.one_mul S.mul_one S.left_distrib S.right_distrib

abbrev starOf {R : Type} (S : StarRingData R) :
    letI := ringOf S
    StarRing R := by
  letI := ringOf S
  exact
    { star := S.star
      star_involutive := S.star_invol
      star_mul := S.star_mul
      star_add := S.star_add }

theorem inverseComm {R : Type} [Monoid R] {z i a : R}
    (hi : z * i = 1) (hj : i * z = 1) (h : a * z = z * a) : a * i = i * a := by
  calc
    a * i = (i * z) * a * i := by rw [hj, one_mul]
    _ = i * (z * a) * i := by rw [mul_assoc i z]
    _ = i * a := by rw [← h, ← mul_assoc i a z, mul_assoc (i * a), hi, mul_one]

theorem kap {R : Type} [Ring R] [StarRing R] (e i : R)
    (he : e * e = e)
    (hi : (1 + (e + -star e) * (star e + -e)) * i = 1)
    (hj : i * (1 + (e + -star e) * (star e + -e)) = 1) :
    let z := 1 + (e + -star e) * (star e + -e)
    let p := e * star e * i
    let u := 1 + -e + p
    let v := 1 + -p + e
    star z = z ∧ e * z = z * e ∧ (star p = p ∧ p * p = p) ∧
      e * p = p ∧ p * e = e ∧ (∃ x y, x * y = e ∧ y * x = p) ∧
      u * v = 1 ∧ v * u = 1 ∧ v * e * u = p := by
  intro z p u v
  have hs : star e * star e = star e := by simpa using congrArg star he
  have hz : star z = z := by
    dsimp [z]
    simp only [star_add, star_one, star_mul, star_neg, star_star]
  have hze : z * e = e * star e * e := by
    calc
      z * e = e + e * star e * e - e * (e * e) - star e * star e * e +
          star e * (e * e) := by dsimp [z]; noncomm_ring
      _ = _ := by simp only [he, hs]; noncomm_ring [he]
  have hez : e * z = e * star e * e := by
    calc
      e * z = e + (e * e) * star e - (e * e) * e - e * (star e * star e) +
          e * star e * e := by dsimp [z]; noncomm_ring
      _ = _ := by simp only [he, hs]; noncomm_ring
  have hc : e * z = z * e := hez.trans hze.symm
  have hcs : star e * z = z * star e := by
    simpa only [star_mul, hz] using (congrArg star hc).symm
  have ei : e * i = i * e := inverseComm hi hj hc
  have si : star e * i = i * star e := inverseComm hi hj hcs
  have his : star i = i := by
    have hiz : z * i = 1 := hi
    have hh : star i * z = 1 := by simpa only [star_mul, hz, star_one] using congrArg star hiz
    calc
      star i = star i * (z * i) := by rw [show z * i = 1 from hi, mul_one]
      _ = i := by rw [← mul_assoc, hh, one_mul]
  have hp : star p = p := by
    dsimp [p]
    simp only [star_mul, star_star, his]
    rw [← mul_assoc, ← ei, mul_assoc, ← si, ← mul_assoc]
  have hep : e * p = p := by dsimp [p]; rw [← mul_assoc e (e * star e), ← mul_assoc e e, he]
  have hpe : p * e = e := by
    dsimp [p]
    rw [mul_assoc, ← ei, ← mul_assoc, ← hez, mul_assoc, show z * i = 1 from hi, mul_one]
  have hpp : p * p = p := calc
    p * p = p * (e * p) := congrArg (p * ·) hep.symm
    _ = p := by rw [← mul_assoc, hpe, hep]
  refine ⟨hz, hc, ⟨hp, hpp⟩, hep, hpe, ⟨p, e, hpe, hep⟩, ?_, ?_, ?_⟩
  · change (1 + -e + p) * (1 + -p + e) = 1
    noncomm_ring [he, hep, hpe, hpp]
  · change (1 + -p + e) * (1 + -e + p) = 1
    noncomm_ring [he, hep, hpe, hpp]
  · have hv : v * e = e := by change (1 + -p + e) * e = e; noncomm_ring [he, hpe]
    rw [hv]
    change e * (1 + -e + p) = p
    noncomm_ring [he, hep]

theorem isoAlg {R : Type} (S : StarRingData R) (e f : R)
    (he : IsIdemp S e) (hf : IsIdemp S f) : RightModIso S e f ↔ AlgEquiv S e f := by
  constructor
  · rintro ⟨φ, ψ, hφ', hψ', hφ, hψ, h₁, h₂⟩
    exact ⟨ψ f, φ e, by rw [← hψ, hφ', h₁ e he],
      by rw [← hφ, hψ', h₂ f hf]⟩
  · rintro ⟨x, y, hxy, hyx⟩
    have hy : S.mul f (S.mul y e) = S.mul y e := by
      rw [← hyx, S.mul_assoc, ← S.mul_assoc x y, hxy, he]
    have hx : S.mul e (S.mul x f) = S.mul x f := by
      rw [← hxy, S.mul_assoc, ← S.mul_assoc y x, hyx, hf]
    refine ⟨S.mul (S.mul y e), S.mul (S.mul x f), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r; rw [← S.mul_assoc, hy]
    · intro r; rw [← S.mul_assoc, hx]
    · intro r t; simp only [S.mul_assoc]
    · intro r t; simp only [S.mul_assoc]
    · intro r hr
      have hfy : S.mul f y = S.mul y e := by rw [← hyx, S.mul_assoc, hxy]
      have hh : S.mul (S.mul x f) y = e := by rw [S.mul_assoc, hfy, ← S.mul_assoc, hxy, he]
      rw [S.mul_assoc y e, hr, ← S.mul_assoc, hh, hr]
    · intro r hr
      have hex : S.mul e x = S.mul x f := by rw [← hxy, S.mul_assoc, hyx]
      have hh : S.mul (S.mul y e) x = f := by rw [S.mul_assoc, hex, ← S.mul_assoc, hyx, hf]
      rw [S.mul_assoc x f, hr, ← S.mul_assoc, hh, hr]

theorem rootEquiv {R : Type} (S : StarRingData R) (p q x y b : R)
    (hp : IsProj S p) (hq : IsProj S q) (hxy : S.mul x y = p)
    (hyx : S.mul y x = q) (hpx : S.mul p x = x) (hxq : S.mul x q = x)
    (hb : S.star b = b) (hpb : S.mul p b = b) (hbp : S.mul b p = b)
    (hc : S.mul b (S.mul x (S.star x)) = S.mul (S.mul x (S.star x)) b)
    (hh : S.mul (S.mul b b) (S.mul x (S.star x)) = p) : MvNEquiv S p q := by
  letI := ringOf S
  letI := starOf S
  change x * y = p at hxy
  change y * x = q at hyx
  change p * x = x at hpx
  change x * q = x at hxq
  with_unfolding_all change star b = b at hb
  change b * (x * star x) = x * star x * b at hc
  change b * b * (x * star x) = p at hh
  have hq' : star q = q := by with_unfolding_all exact hq.1
  have hq₂ : q * q = q := hq.2
  have hs : q * star x = star x := by simpa only [star_mul, hq'] using congrArg star hxq
  with_unfolding_all refine ⟨star (b * x), ?_, ?_⟩
  · with_unfolding_all change star (star (b * x)) * star (b * x) = p
    simp only [star_star, star_mul, hb]
    rw [mul_assoc, ← mul_assoc x, ← hc, ← mul_assoc, hh]
  · with_unfolding_all change star (b * x) * star (star (b * x)) = q
    simp only [star_star, star_mul, hb]
    calc
      star x * b * (b * x) = q * (star x * b * (b * x)) := by
        rw [← mul_assoc q, ← mul_assoc q, hs]
      _ = y * (x * star x * b * b) * x := by rw [← hyx]; noncomm_ring
      _ = y * p * x := by
        have hh' : x * star x * b * b = p := calc
          x * star x * b * b = b * (x * star x * b) :=
            (congrArg (· * b) hc.symm).trans (mul_assoc b (x * star x) b)
          _ = p := by rw [← hc, ← mul_assoc, hh]
        rw [hh']
      _ = q := by rw [mul_assoc, hpx, hyx]

theorem zeroMul {R : Type} (S : StarRingData R) (a : R) : S.mul S.zero a = S.zero :=
  letI := ringOf S
  zero_mul a

theorem mulZero {R : Type} (S : StarRingData R) (a : R) : S.mul a S.zero = S.zero :=
  letI := ringOf S
  mul_zero a

theorem addZero {R : Type} (S : StarRingData R) (a : R) : S.add a S.zero = a :=
  letI := ringOf S
  add_zero a

theorem starZero {R : Type} (S : StarRingData R) : S.star S.zero = S.zero := by
  letI := ringOf S
  have h := S.star_add S.zero S.zero
  rw [S.zero_add] at h
  exact left_eq_add.mp h

theorem starOne {R : Type} (S : StarRingData R) : S.star S.one = S.one := by
  have h := S.star_mul S.one (S.star S.one)
  rw [S.one_mul, S.star_invol, S.one_mul] at h
  exact h.symm

theorem mvnTrans {R : Type} (S : StarRingData R) (p q r : R)
    (hp : IsProj S p) (hr : IsProj S r) :
    MvNEquiv S p q → MvNEquiv S q r → MvNEquiv S p r := by
  rintro ⟨v, hv, hv'⟩ ⟨w, hw, hw'⟩
  refine ⟨S.mul w v, ?_, ?_⟩
  · rw [S.star_mul, ← S.mul_assoc, S.mul_assoc (S.star v), hw, ← hv',
      ← S.mul_assoc (S.star v), hv, S.mul_assoc p, hv, hp.2]
  · rw [S.star_mul, S.mul_assoc w, ← S.mul_assoc v, hv', ← hw,
      S.mul_assoc (S.star w), ← S.mul_assoc w, hw', hr.2]

theorem witness {K : Type} (R : CommRingData K) (half : K)
    (hh : R.mul half (R.add R.one R.one) = R.one) (hn : R.one ≠ R.zero) :
    let M := mat2StarRing (commStarRing R)
    let e : Mat2 K := ⟨R.one, R.one, R.zero, R.zero⟩
    let p : Mat2 K := ⟨R.one, R.zero, R.zero, R.zero⟩
    let i : Mat2 K := ⟨half, R.zero, R.zero, half⟩
    IsIdemp M e ∧ M.star e ≠ e ∧ M.mul (kaplanskyZ M e) i = M.one ∧
      M.mul i (kaplanskyZ M e) = M.one ∧ M.mul (M.mul e (M.star e)) i = p ∧
      IsProj M p ∧ AlgEquiv M e p := by
  let S := commStarRing R
  letI := ringOf S
  intro M e p i
  have he : e = ⟨S.one, S.one, S.zero, S.zero⟩ := rfl
  have hp : p = ⟨S.one, S.zero, S.zero, S.zero⟩ := rfl
  have hi : i = ⟨half, S.zero, S.zero, half⟩ := rfl
  have hstar (a : K) : S.star a = a := rfl
  have hneg : S.neg S.zero = S.zero := neg_zero
  have hnm : S.mul (S.neg S.one) (S.neg S.one) = S.one := by
    change (-1 : K) * -1 = 1
    simp
  have hright : S.mul (S.add S.one S.one) half = S.one := (R.mul_comm _ _).trans hh
  have hleft : S.mul half (S.add S.one S.one) = S.one := hh
  have hz : kaplanskyZ (mat2StarRing S) e =
      ⟨S.add S.one S.one, S.zero, S.zero, S.add S.one S.one⟩ := by
    rw [he]
    simp only [kaplanskyZ, mat2StarRing, hstar, hneg, S.add_neg, S.zero_add, addZero,
      zeroMul, mulZero, S.one_mul, S.mul_one, hnm]
  change IsIdemp (mat2StarRing S) e ∧ (mat2StarRing S).star e ≠ e ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, p, e, ?_, ?_⟩
  · simp only [IsIdemp, he, mat2StarRing, zeroMul, mulZero, S.one_mul, S.zero_add, addZero]
  · intro h
    exact hn (congrArg Mat2.a21 h)
  · change (mat2StarRing S).mul (kaplanskyZ (mat2StarRing S) e) i = (mat2StarRing S).one
    rw [hz, hi]
    simp only [mat2StarRing, hright, zeroMul, mulZero, S.zero_add, addZero]
  · change (mat2StarRing S).mul i (kaplanskyZ (mat2StarRing S) e) = (mat2StarRing S).one
    rw [hz, hi]
    simp only [mat2StarRing, hleft, zeroMul, mulZero, S.zero_add, addZero]
  · change (mat2StarRing S).mul ((mat2StarRing S).mul e ((mat2StarRing S).star e)) i = p
    simp only [he, hp, hi, mat2StarRing, hstar, S.one_mul, S.zero_add, addZero,
      zeroMul, mulZero, hright]
  · change IsProj (mat2StarRing S) p
    simp only [IsProj, hp, mat2StarRing, hstar, S.one_mul, S.zero_add, addZero,
      zeroMul, mulZero, and_self]
  · change (mat2StarRing S).mul p e = e
    simp only [he, hp, mat2StarRing, S.one_mul, S.zero_add, addZero, zeroMul, mulZero]
  · change (mat2StarRing S).mul e p = p
    simp only [he, hp, mat2StarRing, S.one_mul, S.zero_add, addZero, zeroMul, mulZero]

end OMA.P_mo_238116

open OMA.P_mo_238116

theorem OMA.solution : type_of% @OMA.S_mo_238116.main := by
  refine ⟨?_, ?_, ?_, @witness⟩
  · intro R S
    intro e i he hi hj
    with_unfolding_all exact @kap R (ringOf S) (starOf S) e i he hi hj
  · intro R S
    refine ⟨isoAlg S, ?_, rootEquiv S⟩
    rintro p q _ _ ⟨v, hv, hv'⟩
    exact ⟨S.star v, v, hv, hv'⟩
  · intro R S
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      exact ⟨p, by rw [hp.1, hp.2], by rw [hp.1, hp.2]⟩
    · rintro p q ⟨v, hv, hv'⟩
      exact ⟨S.star v, by rwa [S.star_invol], by rwa [S.star_invol]⟩
    · intro p q r hp _ hr
      exact mvnTrans S p q r hp hr
    · intro p q hp hq
      simp only [IsProj, mat2StarRing, diag2, hp.1, hp.2, hq.1, hq.2,
        starZero, zeroMul, mulZero, addZero, S.zero_add, and_self]
    · rintro p₁ p₂ q₁ q₂ ⟨v, hv, hv'⟩ ⟨w, hw, hw'⟩
      refine ⟨diag2 S v w, ?_, ?_⟩ <;>
        simp only [mat2StarRing, diag2, starZero, zeroMul, mulZero, addZero,
          S.zero_add, hv, hv', hw, hw']
    · simp only [IsUnitary, mat2StarRing, swapMat2, starZero, starOne, zeroMul,
        mulZero, S.one_mul, S.zero_add, addZero, and_self]
    · intro p q
      constructor
      · simp only [mat2StarRing, swapMat2, diag2, starZero, starOne, zeroMul,
          mulZero, S.one_mul, S.mul_one, S.zero_add, addZero]
      · intro hp hq
        refine ⟨⟨S.zero, q, p, S.zero⟩, ?_, ?_⟩ <;>
          simp only [mat2StarRing, diag2, hp.1, hp.2, hq.1, hq.2, starZero,
            zeroMul, mulZero, addZero, S.zero_add]
