import OMAReductions.R_OeisA231577_conjecture_R1_H1_R1_H2_R1

import Mathlib

/-! Verify primality witnesses for the 1284 remaining indices. -/

-- Credit: @manolosake

-- The Pratt checker is adapted from @ehsanmok’s accepted sibling proof.

-- Elliptic curve certificates were produced with PARI/GP and are replayed in Lean.





/-
Portions adapted from HexECPP and HexECPPTheory.
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0.
Authors of the original proofs: Kim Morrison and contributors.
-/

namespace Hex.ECPP

/-- The equation of the short Weierstrass curve. -/
def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n



/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]




open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)



/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  letI : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne



/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  letI : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)




end Hex.ECPP

open WeierstrassCurve
open Hex.ECPP (shortCurve)

namespace FastJacobian

noncomputable section

abbrev Raw (n : ℕ) := Fin 3 → ZMod n
abbrev Curve (n a b : ℕ) := (shortCurve n a b).toJacobian

def good {n : ℕ} (v : ZMod n) : Bool := v.val.gcd n == 1

def dx {n : ℕ} (P Q : Raw n) : ZMod n := P 0 * Q 2 ^ 2 - Q 0 * P 2 ^ 2
def dy {n : ℕ} (P Q : Raw n) : ZMod n := P 1 * Q 2 ^ 3 - Q 1 * P 2 ^ 3

def forceNat (n : ℕ) (next : ℕ → α) : α :=
  match n with
  | 0 => next 0
  | k+1 => next (k+1)

theorem forceNat_eq (n : ℕ) (next : ℕ → α) : forceNat n next = next n := by
  cases n <;> rfl

def freeze {n : ℕ} (P : Raw n) : Option (Option (Raw n)) :=
  forceNat (P 0).val fun x =>
    forceNat (P 1).val fun y =>
      forceNat (P 2).val fun z =>
        some (some ![(x : ZMod n), (y : ZMod n), (z : ZMod n)])

theorem freeze_eq {n : ℕ} [NeZero n] (P : Raw n) : freeze P = some (some P) := by
  simp only [freeze, forceNat_eq, ZMod.natCast_zmod_val, Option.some.injEq]
  funext i
  fin_cases i <;> rfl

def finish {n : ℕ} (P : Raw n) : Option (Option (Raw n)) :=
  if P 2 = 0 then some none
  else if good (P 2) then freeze P
  else none

def liftRaw {n : ℕ} (P : Raw n) : Fin 3 → ℤ := fun i => (P i).val

def reduceRaw (n : ℕ) (P : Fin 3 → ℤ) : Raw n := fun i => (P i : ZMod n)

theorem reduce_lift {n : ℕ} [NeZero n] (P : Raw n) : reduceRaw n (liftRaw P) = P := by
  funext i
  simp [reduceRaw, liftRaw]

def dblFormula {R : Type*} [CommRing R] (a : R) (P : Fin 3 → R) : Fin 3 → R :=
  let t := 2 * P 1
  let u := 3 * P 0 ^ 2 + a * P 2 ^ 4
  let x := u ^ 2 - 2 * P 0 * t ^ 2
  ![x, u * (P 0 * t ^ 2 - x) - P 1 * t ^ 3, P 2 * t]

def double (n a : ℕ) (P : Raw n) : Raw n := reduceRaw n (dblFormula (a : ℤ) (liftRaw P))

theorem double_eq (n a b : ℕ) [NeZero n] (P : Raw n) :
    double n a P = (Curve n a b).dblXYZ P := by
  have h : double n a P = dblFormula (a : ZMod n) (reduceRaw n (liftRaw P)) := by
    funext i
    fin_cases i <;> simp [double, dblFormula, reduceRaw, Int.cast_add, Int.cast_sub,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [h, reduce_lift]
  funext i
  fin_cases i <;> simp [dblFormula, Jacobian.dblXYZ, Jacobian.dblY, Jacobian.negDblY,
    Jacobian.dblX, Jacobian.dblZ, Jacobian.dblU_eq, Jacobian.negY, Jacobian.negY_eq,
    shortCurve] <;> ring

def integerCurve (a b : ℕ) : WeierstrassCurve.Jacobian ℤ :=
  (⟨0, 0, 0, (a : ℤ), (b : ℤ)⟩ : WeierstrassCurve ℤ).toJacobian

def other (n a b : ℕ) (P Q : Raw n) : Raw n :=
  reduceRaw n ((integerCurve a b).addXYZ (liftRaw P) (liftRaw Q))

theorem other_eq (n a b : ℕ) [NeZero n] (P Q : Raw n) :
    other n a b P Q = (Curve n a b).addXYZ P Q := by
  have hmap : (integerCurve a b).map (Int.castRingHom (ZMod n)) = Curve n a b := by
    change (⟨0, 0, 0, (a : ℤ), (b : ℤ)⟩ : WeierstrassCurve ℤ).map _ = shortCurve n a b
    simp [WeierstrassCurve.map, shortCurve]
  have h := Jacobian.map_addXYZ (W' := integerCurve a b) (Int.castRingHom (ZMod n)) (liftRaw P) (liftRaw Q)
  change ((integerCurve a b).map (Int.castRingHom (ZMod n))).addXYZ
    (reduceRaw n (liftRaw P)) (reduceRaw n (liftRaw Q)) = other n a b P Q at h
  rw [hmap, reduce_lift, reduce_lift] at h
  exact h.symm

def add (n a b : ℕ) (P Q : Option (Raw n)) : Option (Option (Raw n)) :=
  match P, Q with
  | none, Q => some Q
  | P, none => some P
  | some P, some Q =>
    if dx P Q = 0 ∧ dy P Q = 0 then finish (double n a P)
    else if good (dx P Q) || good (dy P Q) then finish (other n a b P Q)
    else none

def replay (n a b q : ℕ) (Q : Raw n) :
    ℕ → Option (Raw n) → Option (Option (Raw n))
  | 0, R => some R
  | k+1, R => do
    let D ← add n a b R R
    let S ← if q.testBit k then add n a b D (some Q) else some D
    replay n a b q Q k S

def reachesInfinity (n a b q x y : ℕ) : Bool :=
  match replay n a b q ![(x : ZMod n), (y : ZMod n), 1] (q.log2+1) none with
  | some none => true
  | _ => false

end

end FastJacobian

open WeierstrassCurve
open scoped WeierstrassCurve.Jacobian
open Hex.ECPP (shortCurve)

namespace FastJacobian

noncomputable section

def reduce {n p : ℕ} (h : p ∣ n) (P : Raw n) : Raw p :=
  ZMod.castHom h (ZMod p) ∘ P

theorem good_ne_zero {n p : ℕ} [NeZero n] [Fact p.Prime]
    (h : p ∣ n) (v : ZMod n) (hv : good v = true) : ZMod.castHom h (ZMod p) v ≠ 0 := by
  intro hz
  have hcast : ZMod.castHom h (ZMod p) v = (v.val : ZMod p) := by
    calc
      _ = (ZMod.castHom h (ZMod p)) (v.val : ZMod n) :=
        congrArg _ (ZMod.natCast_zmod_val v).symm
      _ = _ := map_natCast _ _
  rw [hcast, ZMod.natCast_eq_zero_iff] at hz
  have hd := Nat.dvd_gcd hz h
  simp only [good, beq_iff_eq] at hv
  rw [hv] at hd
  exact (Fact.out : p.Prime).not_dvd_one hd

theorem curve_map {n p : ℕ} (h : p ∣ n) (a b : ℕ) :
    (Curve n a b).map (ZMod.castHom h (ZMod p)) = Curve p a b := by
  change (shortCurve n a b).map (ZMod.castHom h (ZMod p)) = shortCurve p a b
  simp [shortCurve, WeierstrassCurve.map]

def Represents {n p : ℕ} [Fact p.Prime] (h : p ∣ n) (a b : ℕ)
    (P : Option (Raw n)) (V : (Curve p a b).toAffine.Point) : Prop :=
  match P with
  | none => V = 0
  | some P => reduce h P 2 ≠ 0 ∧ (Curve p a b).Nonsingular (reduce h P) ∧
      (Jacobian.Point.toAffine (Curve p a b) (reduce h P)) = V

theorem finish_rep {n p a b : ℕ} [NeZero n] [Fact p.Prime]
    (hp : p ∣ n) (P : Raw n) (hP : (Curve p a b).Nonsingular (reduce hp P))
    {R : Option (Raw n)} (h : finish P = some R) :
    Represents hp a b R ((Jacobian.Point.toAffine (Curve p a b) (reduce hp P))) := by
  unfold finish at h
  split at h
  · next hz =>
    cases h
    exact Jacobian.Point.toAffine_of_Z_eq_zero (by simp [reduce, hz])
  · split at h
    · next hgood =>
      rw [freeze_eq] at h
      cases h
      exact ⟨good_ne_zero hp _ hgood, hP, rfl⟩
    · contradiction

theorem add_rep {n p a b : ℕ} [NeZero n] [Fact p.Prime]
    (hp : p ∣ n) {P Q R : Option (Raw n)} {U V : (Curve p a b).toAffine.Point}
    (hP : Represents hp a b P U) (hQ : Represents hp a b Q V) (h : add n a b P Q = some R) :
    Represents hp a b R (U + V) := by
  classical
  cases P with
  | none =>
    change U = 0 at hP
    subst U
    simp [add] at h
    subst R
    simpa using hQ
  | some P =>
    cases Q with
    | none =>
      change V = 0 at hQ
      subst V
      simp [add] at h
      subst R
      simpa using hP
    | some Q =>
      obtain ⟨hPz, hPn, rfl⟩ := hP
      obtain ⟨hQz, hQn, rfl⟩ := hQ
      let W := Curve p a b
      have hx : ZMod.castHom hp (ZMod p) (dx P Q) =
          reduce hp P 0 * reduce hp Q 2 ^ 2 - reduce hp Q 0 * reduce hp P 2 ^ 2 := by
        simp only [dx, reduce, Function.comp_apply, map_sub, map_mul, map_pow]
      have hy : ZMod.castHom hp (ZMod p) (dy P Q) =
          reduce hp P 1 * reduce hp Q 2 ^ 3 - reduce hp Q 1 * reduce hp P 2 ^ 3 := by
        simp only [dy, reduce, Function.comp_apply, map_sub, map_mul, map_pow]
      have hadd := Jacobian.Point.toAffine_add hPn hQn
      have hnon := Jacobian.nonsingular_add hPn hQn
      simp only [add] at h
      split at h
      · next he =>
        rw [double_eq n a b] at h
        have hxx : reduce hp P 0 * reduce hp Q 2 ^ 2 =
            reduce hp Q 0 * reduce hp P 2 ^ 2 := by
          rw [← sub_eq_zero, ← hx, he.1, map_zero]
        have hyy : reduce hp P 1 * reduce hp Q 2 ^ 3 =
            reduce hp Q 1 * reduce hp P 2 ^ 3 := by
          rw [← sub_eq_zero, ← hy, he.2, map_zero]
        have heq := Jacobian.equiv_of_X_eq_of_Y_eq hPz hQz hxx hyy
        have hmap : (Curve p a b).add (reduce hp P) (reduce hp Q) =
            reduce hp ((Curve n a b).dblXYZ P) := by
          rw [Jacobian.add_of_equiv heq, ← curve_map hp a b]
          exact Jacobian.map_dblXYZ _ _
        rw [hmap] at hadd hnon
        rw [← hadd]
        exact finish_rep hp _ hnon h
      · split at h
        · next he =>
          rw [other_eq n a b] at h
          have hneq : ¬ reduce hp P ≈ reduce hp Q := by
            simp only [Bool.or_eq_true] at he
            rcases he with hxg | hyg
            · apply Jacobian.not_equiv_of_X_ne
              exact sub_ne_zero.mp (hx ▸ good_ne_zero hp _ hxg)
            · apply Jacobian.not_equiv_of_Y_ne
              exact sub_ne_zero.mp (hy ▸ good_ne_zero hp _ hyg)
          have hmap : (Curve p a b).add (reduce hp P) (reduce hp Q) =
              reduce hp ((Curve n a b).addXYZ P Q) := by
            rw [Jacobian.add_of_not_equiv hneq, ← curve_map hp a b]
            exact Jacobian.map_addXYZ _ _ _
          rw [hmap] at hadd hnon
          rw [← hadd]
          exact finish_rep hp _ hnon h
        · contradiction

private theorem fiber_card (p a b : ℕ) [Fact p.Prime] (x : ZMod p) :
    letI := Fintype.ofFinite {y : ZMod p // (shortCurve p a b).toAffine.Equation x y}
    Fintype.card {y : ZMod p // (shortCurve p a b).toAffine.Equation x y} ≤ 2 := by
  classical
  let S := {y : ZMod p // (shortCurve p a b).toAffine.Equation x y}
  by_cases h : Nonempty S
  · letI := h
    let z : S := Classical.choice h
    let f (y : S) : Bool := decide (y = z)
    have hf : Function.Injective f := by
      intro u v huv
      have hz (y : S) : y.val = z.val ∨ y.val = -z.val := by
        have he := y.property
        have hze := z.property
        rw [Affine.equation_iff] at he hze
        simp [shortCurve] at he hze
        have hsq : y.val ^ 2 = z.val ^ 2 := he.trans hze.symm
        have hprod : (y.val - z.val) * (y.val + z.val) = 0 := by
          linear_combination hsq
        rcases mul_eq_zero.mp hprod with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
      by_cases hu : u = z
      · have hv : v = z := by simpa [f, hu] using huv.symm
        exact hu.trans hv.symm
      · have hv : v ≠ z := by simpa [f, hu] using huv.symm
        apply Subtype.ext
        rcases hz u with e | e
        · exact (hu (Subtype.ext e)).elim
        · rcases hz v with d | d
          · exact (hv (Subtype.ext d)).elim
          · exact e.trans d.symm
    simpa using @Fintype.card_le_of_injective S Bool (Fintype.ofFinite S) _ f hf
  · letI : IsEmpty S := not_nonempty_iff.mp h
    simp [S, Fintype.card_of_isEmpty]

private theorem card_bound (p a b : ℕ) [Fact p.Prime]
    [(shortCurve p a b).toAffine.IsElliptic] [Fintype (shortCurve p a b).toAffine.Point] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let W := (shortCurve p a b).toAffine
  let S := Σ x : ZMod p, {y : ZMod p // W.Equation x y}
  let e : W.Point ≃ Option S := W.pointEquiv.trans
    (Equiv.optionCongr
      { toFun := fun xy => ⟨xy.val.1, xy.val.2, xy.property⟩
        invFun := fun xy => ⟨(xy.1, xy.2.val), xy.2.property⟩
        left_inv := by rintro ⟨⟨x,y⟩, h⟩; rfl
        right_inv := by rintro ⟨x,y,h⟩; rfl })
  letI (x : ZMod p) := Fintype.ofFinite {y : ZMod p // W.Equation x y}
  rw [Fintype.card_congr e, Fintype.card_option, Fintype.card_sigma]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => fiber_card p a b x)
  simpa [W, ZMod.card, mul_comm] using Nat.succ_le_succ hsum



theorem replay_rep {n p a b q : ℕ} [NeZero n] [Fact p.Prime]
    (hp : p ∣ n) (Q : Raw n) (V : (Curve p a b).toAffine.Point)
    (hQ : Represents hp a b (some Q) V) :
    ∀ (k : ℕ) {R S : Option (Raw n)} (U : (Curve p a b).toAffine.Point),
      Represents hp a b R U → replay n a b q Q k R = some S →
      Represents hp a b S ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, U, hR, h => by
      simp only [replay, Option.some.injEq] at h
      subst S
      simpa [Nat.mod_one] using hR
  | k+1, R, S, U, hR, h => by
      cases hD : add n a b R R with
      | none => simp [replay, hD] at h
      | some D =>
        have hDrep := add_rep hp hR hR hD
        cases hbit : q.testBit k with
        | false =>
          have hrec : replay n a b q Q k D = some S := by
            simpa [replay, hD, hbit] using h
          have hrecRep := replay_rep hp Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [Hex.ECPP.bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : add n a b D (some Q) with
          | none => simp [replay, hD, hbit, hT] at h
          | some T =>
            have hrec : replay n a b q Q k T = some S := by
              simpa [replay, hD, hbit, hT] using h
            have hTrep := add_rep hp hDrep hQ hT
            have hrecRep := replay_rep hp Q V hQ k ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [Hex.ECPP.bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

open Hex.ECPP (onCurve onCurve_reduced shortCurve_elliptic
  prime_divisor_gt_three prime_order_le_card)

def check (n a b x y d q : ℕ) : Bool :=
  3 < n && (n % 6 == 1 || n % 6 == 5) &&
  onCurve n a b x y &&
  ((4 * a * a * a + 27 * b * b) * d % n == 1) &&
  (4 * n < (q-1)^2) &&
  reachesInfinity n a b q x y

theorem checkPrime {n q a b x y d : ℕ} (hq : q.Prime)
    (h : check n a b x y d q = true) : n.Prime := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn3,hmod⟩,hcurve⟩,hdisc⟩,hsize⟩,hreplay⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hpPrime : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hp : p ∣ n := Nat.minFac_dvd n
  have hpSq : p * p ≤ n := by
    simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  letI : NeZero n := ⟨by omega⟩
  letI : Fact p.Prime := ⟨hpPrime⟩
  have hp3 : 3 < p := prime_divisor_gt_three hpPrime hp hmod
  letI : (shortCurve p a b).toAffine.IsElliptic := shortCurve_elliptic hpPrime hp3 hp hdisc
  let W := Curve p a b
  let Q : Raw n := ![(x : ZMod n), (y : ZMod n), 1]
  have hQeq : reduce hp Q = ![(x : ZMod p), (y : ZMod p), 1] := by
    funext i
    fin_cases i
    · exact map_natCast (ZMod.castHom hp (ZMod p)) x
    · exact map_natCast (ZMod.castHom hp (ZMod p)) y
    · exact map_one (ZMod.castHom hp (ZMod p))
  have hqn : W.Nonsingular (reduce hp Q) := by
    rw [hQeq, Jacobian.nonsingular_some]
    exact Affine.equation_iff_nonsingular.mp (onCurve_reduced hp hcurve)
  let V := Jacobian.Point.toAffine W (reduce hp Q)
  have hV0 : V ≠ 0 := by
    unfold V
    rw [hQeq]
    exact (Jacobian.Point.toAffine_some (hQeq ▸ hqn)).trans_ne
      (Affine.Point.some_ne_zero _)
  have hQrep : Represents hp a b (some Q) V := ⟨by simp [hQeq], hqn, rfl⟩
  have hEnd : replay n a b q Q (q.log2+1) none = some none := by
    unfold reachesInfinity at hreplay
    split at hreplay <;> simp_all [Q]
  have hkill := replay_rep hp Q V hQrep (q.log2+1) (U := 0) (by rfl) hEnd
  have hzero : q • V = 0 := by
    have hqmod := Nat.mod_eq_of_lt (Nat.lt_log2_self (n := q))
    simpa [Represents, hqmod] using hkill
  classical
  letI : Fintype (shortCurve p a b).toAffine.Point := Fintype.ofEquiv
    (Option {xy : ZMod p × ZMod p // (shortCurve p a b).toAffine.Nonsingular xy.1 xy.2})
    (shortCurve p a b).toAffine.nonsingularPointEquiv.symm
  have horder : q ≤ Fintype.card (shortCurve p a b).toAffine.Point :=
    prime_order_le_card hq hV0 hzero
  have guard := card_bound p a b
  have hsmall : q - 1 ≤ 2 * p := by omega
  have hsq := Nat.mul_self_le_mul_self hsmall
  rw [pow_two] at hsize
  nlinarith only [hsize, hsq, hpSq]

end
end FastJacobian

open FastJacobian

theorem stepAuto {q : ℕ} (hq : q.Prime) (n a b x y d : ℕ)
    (h : FastJacobian.check n a b x y d q = true) : n.Prime :=
  FastJacobian.checkPrime hq h


namespace OMA.A231577H1

/-- Modular exponentiation by repeated squaring, with fuel; the fuel-free fallback is exact. -/
def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pmf f (a * a % m) (e / 2) m
    else a * pmf f (a * a % m) (e / 2) m % m

theorem pmf_eq (f a e m : ℕ) : pmf f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [pmf]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega

/-- The computable part of a Lucas (Pratt) certificate. -/
def chk (p a : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (L.map (fun qk => qk.1 ^ qk.2)).prod == p - 1 && pmf (p.log2 + 1) a (p - 1) p == 1 &&
    L.all (fun qk => pmf (p.log2 + 1) a ((p - 1) / qk.1) p != 1)

theorem pratt (p a : ℕ) (L : List (ℕ × ℕ)) (hc : chk p a L = true) (hp : 1 < p)
    (hL : ∀ qk ∈ L, qk.1.Prime) : p.Prime := by
  simp only [chk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    pmf_eq] at hc
  obtain ⟨⟨hprod, hpow⟩, hall⟩ := hc
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 := (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rw [h1] at h2
    exact h2

end OMA.A231577H1

open OMA.A231577H1








namespace OMA.A231577Compact

open OMA.A231577H1

inductive Pratt where
  | two
  | node (p a : ℕ) (factors : List (ℕ × ℕ × Pratt))

def Pratt.subject : Pratt → ℕ
  | .two => 2
  | .node p _ _ => p

def Pratt.check : ℕ → Pratt → Bool
  | 0, _ => false
  | _ + 1, .two => true
  | fuel + 1, .node p a fs =>
    1 < p && chk p a (fs.map (fun (q,e,_) => (q,e))) &&
      fs.all (fun (q,_,child) => child.subject == q && child.check fuel)

theorem Pratt.sound (fuel : ℕ) (c : Pratt) (h : c.check fuel = true) :
    c.subject.Prime := by
  induction fuel generalizing c with
  | zero => simp [Pratt.check] at h
  | succ fuel ih =>
    cases c with
    | two => exact Nat.prime_two
    | node p a fs =>
      simp only [Pratt.check, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true,
        beq_iff_eq] at h
      apply pratt p a _ h.1.2 h.1.1
      intro qe hqe
      obtain ⟨⟨q,e,c⟩, hm, rfl⟩ := List.mem_map.mp hqe
      obtain ⟨hs, hc⟩ := h.2 _ hm
      rw [← hs]
      exact ih c hc

open OMA.R_OeisA231577_conjecture_R1

def checkWitness (n : ℕ) (record : ℕ × Pratt) : Bool :=
  let (x,c) := record
  decide (0 < x) && decide (x < n) &&
  (c.subject == 2^x + (n-x) * (n-x+1) / 2) && c.check 64

theorem checkedWitness (n : ℕ) (record : ℕ × Pratt)
    (h : checkWitness n record = true) : 0 < OeisA231577.a n := by
  obtain ⟨x,c⟩ := record
  simp only [checkWitness, Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at h
  exact pos_of n x h.1.1.1 h.1.1.2 (h.1.2 ▸ c.sound 64 h.2)

end OMA.A231577Compact

namespace OMA.A231577Compact

def checkBlock (start : ℕ) : List (Option (ℕ × Pratt)) → Bool
  | [] => true
  | none :: xs => checkBlock (start+1) xs
  | some r :: xs => checkWitness start r && checkBlock (start+1) xs
termination_by xs => xs.length

theorem blockSound (xs : List (Option (ℕ × Pratt))) (start i : ℕ)
    (h : checkBlock start xs = true) (hr : xs[i]? = some (some r)) :
    0 < OeisA231577.a (start+i) := by
  induction xs generalizing start i with
  | nil => simp at hr
  | cons record xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
      subst record
      simp only [checkBlock, Bool.and_eq_true] at h
      simpa using checkedWitness start r h.1
    | succ i =>
      have htail : checkBlock (start+1) xs = true := by
        cases record <;> simp_all [checkBlock]
      simpa only [Nat.add_assoc, Nat.add_comm i 1] using ih (start+1) i htail hr

theorem blockApply (xs : List (Option (ℕ × Pratt))) (start n : ℕ)
    (h : checkBlock start xs = true) (hlo : start ≤ n)
    (hhi : n-start < xs.length)
    (hne : (xs[n-start]?.join).isSome = true) :
    0 < OeisA231577.a n := by
  have he := List.getElem?_eq_getElem hhi
  cases hk : xs[n-start] with
  | none => simp [he, hk] at hne
  | some r =>
    simpa [Nat.add_sub_of_le hlo] using blockSound xs start (n-start) h
      (he.trans (congrArg some hk))

end OMA.A231577Compact


namespace OMA.A231577Compact

private def c3 : Pratt := .node 3 2 [(2,1,.two)]

private def c37 : Pratt := .node 37 2 [(2,2,.two), (3,2,c3)]

private def c5 : Pratt := .node 5 2 [(2,2,.two)]

private def c41 : Pratt := .node 41 6 [(2,3,.two), (5,1,c5)]

private def c83 : Pratt := .node 83 2 [(2,1,.two), (41,1,c41)]

private def c17 : Pratt := .node 17 3 [(2,4,.two)]

private def c103 : Pratt := .node 103 5 [(2,1,.two), (3,1,c3), (17,1,c17)]

private def c1031 : Pratt := .node 1031 14 [(2,1,.two), (5,1,c5), (103,1,c103)]

private def c2063 : Pratt := .node 2063 5 [(2,1,.two), (1031,1,c1031)]

private def c101367569 : Pratt := .node 101367569 3 [(2,4,.two), (37,1,c37), (83,1,c83), (2063,1,c2063)]

private def c7 : Pratt := .node 7 3 [(2,1,.two), (3,1,c3)]

private def c239 : Pratt := .node 239 7 [(2,1,.two), (7,1,c7), (17,1,c17)]

private def c479 : Pratt := .node 479 13 [(2,1,.two), (239,1,c239)]

private def c3529 : Pratt := .node 3529 17 [(2,3,.two), (3,2,c3), (7,2,c7)]

private def c105871 : Pratt := .node 105871 17 [(2,1,.two), (3,1,c3), (5,1,c5), (3529,1,c3529)]

private def c101424419 : Pratt := .node 101424419 2 [(2,1,.two), (479,1,c479), (105871,1,c105871)]

private def c29 : Pratt := .node 29 2 [(2,2,.two), (7,1,c7)]

private def c59 : Pratt := .node 59 2 [(2,1,.two), (29,1,c29)]

private def c281 : Pratt := .node 281 3 [(2,3,.two), (5,1,c5), (7,1,c7)]

private def c28663 : Pratt := .node 28663 3 [(2,1,.two), (3,1,c3), (17,1,c17), (281,1,c281)]

private def c859891 : Pratt := .node 859891 2 [(2,1,.two), (3,1,c3), (5,1,c5), (28663,1,c28663)]

private def c101467139 : Pratt := .node 101467139 2 [(2,1,.two), (59,1,c59), (859891,1,c859891)]

private def c19 : Pratt := .node 19 2 [(2,1,.two), (3,2,c3)]

private def c43 : Pratt := .node 43 3 [(2,1,.two), (3,1,c3), (7,1,c7)]

private def c173 : Pratt := .node 173 2 [(2,2,.two), (43,1,c43)]

private def c1103 : Pratt := .node 1103 5 [(2,1,.two), (19,1,c19), (29,1,c29)]

private def c101515709 : Pratt := .node 101515709 2 [(2,2,.two), (7,1,c7), (19,1,c19), (173,1,c173), (1103,1,c1103)]

private def c73 : Pratt := .node 73 5 [(2,3,.two), (3,2,c3)]

private def c181 : Pratt := .node 181 2 [(2,2,.two), (3,2,c3), (5,1,c5)]

private def c28961 : Pratt := .node 28961 3 [(2,5,.two), (5,1,c5), (181,1,c181)]

private def c57923 : Pratt := .node 57923 2 [(2,1,.two), (28961,1,c28961)]

private def c347539 : Pratt := .node 347539 3 [(2,1,.two), (3,1,c3), (57923,1,c57923)]

private def c101481389 : Pratt := .node 101481389 2 [(2,2,.two), (73,1,c73), (347539,1,c347539)]

private def c409 : Pratt := .node 409 21 [(2,3,.two), (3,1,c3), (17,1,c17)]

private def c1637 : Pratt := .node 1637 2 [(2,2,.two), (409,1,c409)]

private def c206263 : Pratt := .node 206263 3 [(2,1,.two), (3,2,c3), (7,1,c7), (1637,1,c1637)]

private def c101481397 : Pratt := .node 101481397 2 [(2,2,.two), (3,1,c3), (41,1,c41), (206263,1,c206263)]

private def c11 : Pratt := .node 11 2 [(2,1,.two), (5,1,c5)]

private def c23 : Pratt := .node 23 5 [(2,1,.two), (11,1,c11)]

private def c47 : Pratt := .node 47 5 [(2,1,.two), (23,1,c23)]

private def c137 : Pratt := .node 137 3 [(2,3,.two), (17,1,c17)]

private def c6335977 : Pratt := .node 6335977 5 [(2,3,.two), (3,1,c3), (41,1,c41), (47,1,c47), (137,1,c137)]

private def c101375633 : Pratt := .node 101375633 3 [(2,4,.two), (6335977,1,c6335977)]

private def c71 : Pratt := .node 71 7 [(2,1,.two), (5,1,c5), (7,1,c7)]

private def c113 : Pratt := .node 113 3 [(2,4,.two), (7,1,c7)]

private def c227 : Pratt := .node 227 2 [(2,1,.two), (113,1,c113)]

private def c79451 : Pratt := .node 79451 6 [(2,1,.two), (5,2,c5), (7,1,c7), (227,1,c227)]

private def c101538379 : Pratt := .node 101538379 2 [(2,1,.two), (3,2,c3), (71,1,c71), (79451,1,c79451)]

private def c109 : Pratt := .node 109 6 [(2,2,.two), (3,3,c3)]

private def c3271 : Pratt := .node 3271 3 [(2,1,.two), (3,1,c3), (5,1,c5), (109,1,c109)]

private def c101538383 : Pratt := .node 101538383 5 [(2,1,.two), (11,1,c11), (17,1,c17), (83,1,c83), (3271,1,c3271)]

private def c31 : Pratt := .node 31 3 [(2,1,.two), (3,1,c3), (5,1,c5)]

private def c311 : Pratt := .node 311 17 [(2,1,.two), (5,1,c5), (31,1,c31)]

private def c5441 : Pratt := .node 5441 3 [(2,6,.two), (5,1,c5), (17,1,c17)]

private def c10883 : Pratt := .node 10883 2 [(2,1,.two), (5441,1,c5441)]

private def c101538391 : Pratt := .node 101538391 3 [(2,1,.two), (3,1,c3), (5,1,c5), (311,1,c311), (10883,1,c10883)]

private def c167 : Pratt := .node 167 5 [(2,1,.two), (83,1,c83)]

private def c883 : Pratt := .node 883 2 [(2,1,.two), (3,2,c3), (7,2,c7)]

private def c3533 : Pratt := .node 3533 2 [(2,2,.two), (883,1,c883)]

private def c101481893 : Pratt := .node 101481893 2 [(2,2,.two), (43,1,c43), (167,1,c167), (3533,1,c3533)]

private def c13 : Pratt := .node 13 2 [(2,2,.two), (3,1,c3)]

private def c443 : Pratt := .node 443 2 [(2,1,.two), (13,1,c13), (17,1,c17)]

private def c887 : Pratt := .node 887 5 [(2,1,.two), (443,1,c443)]

private def c251 : Pratt := .node 251 6 [(2,1,.two), (5,3,c5)]

private def c9539 : Pratt := .node 9539 2 [(2,1,.two), (19,1,c19), (251,1,c251)]

private def c19079 : Pratt := .node 19079 7 [(2,1,.two), (9539,1,c9539)]

private def c101538439 : Pratt := .node 101538439 3 [(2,1,.two), (3,1,c3), (887,1,c887), (19079,1,c19079)]

private def c89 : Pratt := .node 89 3 [(2,3,.two), (11,1,c11)]

private def c179 : Pratt := .node 179 2 [(2,1,.two), (89,1,c89)]

private def c359 : Pratt := .node 359 7 [(2,1,.two), (179,1,c179)]

private def c719 : Pratt := .node 719 11 [(2,1,.two), (359,1,c359)]

private def c17257 : Pratt := .node 17257 5 [(2,3,.two), (3,1,c3), (719,1,c719)]

private def c1449589 : Pratt := .node 1449589 6 [(2,2,.two), (3,1,c3), (7,1,c7), (17257,1,c17257)]

private def c101471231 : Pratt := .node 101471231 7 [(2,1,.two), (5,1,c5), (7,1,c7), (1449589,1,c1449589)]

private def c431 : Pratt := .node 431 7 [(2,1,.two), (5,1,c5), (43,1,c43)]

private def c433 : Pratt := .node 433 5 [(2,4,.two), (3,3,c3)]

private def c58889 : Pratt := .node 58889 3 [(2,3,.two), (17,1,c17), (433,1,c433)]

private def c101524637 : Pratt := .node 101524637 2 [(2,2,.two), (431,1,c431), (58889,1,c58889)]

private def c149 : Pratt := .node 149 2 [(2,2,.two), (37,1,c37)]

private def c12517 : Pratt := .node 12517 6 [(2,2,.two), (3,1,c3), (7,1,c7), (149,1,c149)]

private def c876191 : Pratt := .node 876191 7 [(2,1,.two), (5,1,c5), (7,1,c7), (12517,1,c12517)]

private def c101638157 : Pratt := .node 101638157 2 [(2,2,.two), (29,1,c29), (876191,1,c876191)]

private def c929 : Pratt := .node 929 3 [(2,5,.two), (29,1,c29)]

private def c683 : Pratt := .node 683 5 [(2,1,.two), (11,1,c11), (31,1,c31)]

private def c1367 : Pratt := .node 1367 5 [(2,1,.two), (683,1,c683)]

private def c12699431 : Pratt := .node 12699431 23 [(2,1,.two), (5,1,c5), (929,1,c929), (1367,1,c1367)]

private def c101595449 : Pratt := .node 101595449 3 [(2,3,.two), (12699431,1,c12699431)]

private def c53 : Pratt := .node 53 2 [(2,2,.two), (13,1,c13)]

private def c23003 : Pratt := .node 23003 2 [(2,1,.two), (7,1,c7), (31,1,c31), (53,1,c53)]

private def c736097 : Pratt := .node 736097 3 [(2,5,.two), (23003,1,c23003)]

private def c101581387 : Pratt := .node 101581387 3 [(2,1,.two), (3,1,c3), (23,1,c23), (736097,1,c736097)]

private def c101 : Pratt := .node 101 2 [(2,2,.two), (5,2,c5)]

private def c1213 : Pratt := .node 1213 2 [(2,2,.two), (3,1,c3), (101,1,c101)]

private def c151 : Pratt := .node 151 6 [(2,1,.two), (3,1,c3), (5,2,c5)]

private def c1511 : Pratt := .node 1511 11 [(2,1,.two), (5,1,c5), (151,1,c151)]

private def c63463 : Pratt := .node 63463 5 [(2,1,.two), (3,1,c3), (7,1,c7), (1511,1,c1511)]

private def c68820673387 : Pratt := .node 68820673387 5 [(2,1,.two), (3,1,c3), (149,1,c149), (1213,1,c1213), (63463,1,c63463)]

private def c61 : Pratt := .node 61 2 [(2,2,.two), (3,1,c3), (5,1,c5)]

private def c733 : Pratt := .node 733 6 [(2,2,.two), (3,1,c3), (61,1,c61)]

private def c1733 : Pratt := .node 1733 2 [(2,2,.two), (433,1,c433)]

private def c3467 : Pratt := .node 3467 2 [(2,1,.two), (1733,1,c1733)]

private def c50826221 : Pratt := .node 50826221 2 [(2,2,.two), (5,1,c5), (733,1,c733), (3467,1,c3467)]

private def c101652443 : Pratt := .node 101652443 2 [(2,1,.two), (50826221,1,c50826221)]

private def c499 : Pratt := .node 499 7 [(2,1,.two), (3,1,c3), (83,1,c83)]

private def c127 : Pratt := .node 127 3 [(2,1,.two), (3,2,c3), (7,1,c7)]

private def c509 : Pratt := .node 509 2 [(2,2,.two), (127,1,c127)]

private def c12699551 : Pratt := .node 12699551 13 [(2,1,.two), (5,2,c5), (499,1,c499), (509,1,c509)]

private def c101596409 : Pratt := .node 101596409 3 [(2,3,.two), (12699551,1,c12699551)]

private def c661 : Pratt := .node 661 2 [(2,2,.two), (3,1,c3), (5,1,c5), (11,1,c11)]

private def c3967 : Pratt := .node 3967 6 [(2,1,.two), (3,1,c3), (661,1,c661)]

private def c1372583 : Pratt := .node 1372583 5 [(2,1,.two), (173,1,c173), (3967,1,c3967)]

private def c101571143 : Pratt := .node 101571143 5 [(2,1,.two), (37,1,c37), (1372583,1,c1372583)]

private def c193 : Pratt := .node 193 5 [(2,6,.two), (3,1,c3)]

private def c29723 : Pratt := .node 29723 2 [(2,1,.two), (7,1,c7), (11,1,c11), (193,1,c193)]

private def c16942111 : Pratt := .node 16942111 3 [(2,1,.two), (3,1,c3), (5,1,c5), (19,1,c19), (29723,1,c29723)]

private def c101652667 : Pratt := .node 101652667 2 [(2,1,.two), (3,1,c3), (16942111,1,c16942111)]

private def c87481 : Pratt := .node 87481 29 [(2,3,.two), (3,7,c3), (5,1,c5)]

private def c101652923 : Pratt := .node 101652923 2 [(2,1,.two), (7,1,c7), (83,1,c83), (87481,1,c87481)]

private def c4801 : Pratt := .node 4801 7 [(2,6,.two), (3,1,c3), (5,2,c5)]

private def c892987 : Pratt := .node 892987 3 [(2,1,.two), (3,1,c3), (31,1,c31), (4801,1,c4801)]

private def c101800519 : Pratt := .node 101800519 3 [(2,1,.two), (3,1,c3), (19,1,c19), (892987,1,c892987)]

private def c199 : Pratt := .node 199 3 [(2,1,.two), (3,2,c3), (11,1,c11)]

private def c11941 : Pratt := .node 11941 10 [(2,2,.two), (3,1,c3), (5,1,c5), (199,1,c199)]

private def c334349 : Pratt := .node 334349 2 [(2,2,.two), (7,1,c7), (11941,1,c11941)]

private def c668699 : Pratt := .node 668699 2 [(2,1,.two), (334349,1,c334349)]

private def c101642249 : Pratt := .node 101642249 3 [(2,3,.two), (19,1,c19), (668699,1,c668699)]

private def c498577 : Pratt := .node 498577 11 [(2,4,.two), (3,1,c3), (13,1,c13), (17,1,c17), (47,1,c47)]

private def c101709709 : Pratt := .node 101709709 2 [(2,2,.two), (3,1,c3), (17,1,c17), (498577,1,c498577)]

private def c51817763 : Pratt := .node 51817763 2 [(2,1,.two), (167,2,c167), (929,1,c929)]

private def c103635527 : Pratt := .node 103635527 5 [(2,1,.two), (51817763,1,c51817763)]

private def c4759 : Pratt := .node 4759 3 [(2,1,.two), (3,1,c3), (13,1,c13), (61,1,c61)]

private def c5573 : Pratt := .node 5573 2 [(2,2,.two), (7,1,c7), (199,1,c199)]

private def c3210049 : Pratt := .node 3210049 13 [(2,6,.two), (3,2,c3), (5573,1,c5573)]

private def c274979217439 : Pratt := .node 274979217439 3 [(2,1,.two), (3,2,c3), (4759,1,c4759), (3210049,1,c3210049)]

private def c13567 : Pratt := .node 13567 3 [(2,1,.two), (3,1,c3), (7,1,c7), (17,1,c17), (19,1,c19)]

private def c101752501 : Pratt := .node 101752501 2 [(2,2,.two), (3,1,c3), (5,4,c5), (13567,1,c13567)]

private def c191 : Pratt := .node 191 19 [(2,1,.two), (5,1,c5), (19,1,c19)]

private def c383 : Pratt := .node 383 5 [(2,1,.two), (191,1,c191)]

private def c65111 : Pratt := .node 65111 7 [(2,1,.two), (5,1,c5), (17,1,c17), (383,1,c383)]

private def c101703383 : Pratt := .node 101703383 5 [(2,1,.two), (11,1,c11), (71,1,c71), (65111,1,c65111)]

private def c379 : Pratt := .node 379 2 [(2,1,.two), (3,3,c3), (7,1,c7)]

private def c2857 : Pratt := .node 2857 11 [(2,3,.two), (3,1,c3), (7,1,c7), (17,1,c17)]

private def c101783483 : Pratt := .node 101783483 2 [(2,1,.two), (47,1,c47), (379,1,c379), (2857,1,c2857)]

private def c11369 : Pratt := .node 11369 3 [(2,3,.two), (7,2,c7), (29,1,c29)]

private def c909521 : Pratt := .node 909521 6 [(2,4,.two), (5,1,c5), (11369,1,c11369)]

private def c1819043 : Pratt := .node 1819043 2 [(2,1,.two), (909521,1,c909521)]

private def c101866409 : Pratt := .node 101866409 6 [(2,3,.two), (7,1,c7), (1819043,1,c1819043)]

private def c283 : Pratt := .node 283 3 [(2,1,.two), (3,1,c3), (47,1,c47)]

private def c163 : Pratt := .node 163 2 [(2,1,.two), (3,4,c3)]

private def c7499 : Pratt := .node 7499 2 [(2,1,.two), (23,1,c23), (163,1,c163)]

private def c101866417 : Pratt := .node 101866417 17 [(2,4,.two), (3,1,c3), (283,1,c283), (7499,1,c7499)]

private def c419 : Pratt := .node 419 2 [(2,1,.two), (11,1,c11), (19,1,c19)]

private def c839 : Pratt := .node 839 11 [(2,1,.two), (419,1,c419)]

private def c7349 : Pratt := .node 7349 2 [(2,2,.two), (11,1,c11), (167,1,c167)]

private def c14699 : Pratt := .node 14699 2 [(2,1,.two), (7349,1,c7349)]

private def c369973831 : Pratt := .node 369973831 3 [(2,1,.two), (3,1,c3), (5,1,c5), (839,1,c839), (14699,1,c14699)]

private def c67 : Pratt := .node 67 2 [(2,1,.two), (3,1,c3), (11,1,c11)]

private def c269 : Pratt := .node 269 2 [(2,2,.two), (67,1,c67)]

private def c2153 : Pratt := .node 2153 3 [(2,3,.two), (269,1,c269)]

private def c12919 : Pratt := .node 12919 6 [(2,1,.two), (3,1,c3), (2153,1,c2153)]

private def c13229057 : Pratt := .node 13229057 3 [(2,10,.two), (12919,1,c12919)]

private def c105832457 : Pratt := .node 105832457 3 [(2,3,.two), (13229057,1,c13229057)]

private def c8179 : Pratt := .node 8179 2 [(2,1,.two), (3,1,c3), (29,1,c29), (47,1,c47)]

private def c32717 : Pratt := .node 32717 2 [(2,2,.two), (8179,1,c8179)]

private def c101880739 : Pratt := .node 101880739 2 [(2,1,.two), (3,2,c3), (173,1,c173), (32717,1,c32717)]

private def c79 : Pratt := .node 79 3 [(2,1,.two), (3,1,c3), (13,1,c13)]

private def c47717 : Pratt := .node 47717 2 [(2,2,.two), (79,1,c79), (151,1,c151)]

private def c16987253 : Pratt := .node 16987253 2 [(2,2,.two), (89,1,c89), (47717,1,c47717)]

private def c101923519 : Pratt := .node 101923519 3 [(2,1,.two), (3,1,c3), (16987253,1,c16987253)]

private def c2953 : Pratt := .node 2953 13 [(2,3,.two), (3,2,c3), (41,1,c41)]

private def c454763 : Pratt := .node 454763 5 [(2,1,.two), (7,1,c7), (11,1,c11), (2953,1,c2953)]

private def c101866913 : Pratt := .node 101866913 3 [(2,5,.two), (7,1,c7), (454763,1,c454763)]

private def c2333 : Pratt := .node 2333 2 [(2,2,.two), (11,1,c11), (53,1,c53)]

private def c102653 : Pratt := .node 102653 2 [(2,2,.two), (11,1,c11), (2333,1,c2333)]

private def c101831777 : Pratt := .node 101831777 3 [(2,5,.two), (31,1,c31), (102653,1,c102653)]

private def c5003 : Pratt := .node 5003 2 [(2,1,.two), (41,1,c41), (61,1,c61)]

private def c420253 : Pratt := .node 420253 2 [(2,2,.two), (3,1,c3), (7,1,c7), (5003,1,c5003)]

private def c105903757 : Pratt := .node 105903757 2 [(2,2,.two), (3,2,c3), (7,1,c7), (420253,1,c420253)]

private def c10979 : Pratt := .node 10979 2 [(2,1,.two), (11,1,c11), (499,1,c499)]

private def c101994911 : Pratt := .node 101994911 7 [(2,1,.two), (5,1,c5), (929,1,c929), (10979,1,c10979)]

private def c97 : Pratt := .node 97 5 [(2,5,.two), (3,1,c3)]

private def c2917 : Pratt := .node 2917 5 [(2,2,.two), (3,6,c3)]

private def c135249623 : Pratt := .node 135249623 5 [(2,1,.two), (97,1,c97), (239,1,c239), (2917,1,c2917)]

private def c17006293 : Pratt := .node 17006293 2 [(2,2,.two), (3,2,c3), (19,1,c19), (23,2,c23), (47,1,c47)]

private def c102037759 : Pratt := .node 102037759 3 [(2,1,.two), (3,1,c3), (17006293,1,c17006293)]

private def c1811 : Pratt := .node 1811 6 [(2,1,.two), (5,1,c5), (181,1,c181)]

private def c3623 : Pratt := .node 3623 5 [(2,1,.two), (1811,1,c1811)]

private def c7247 : Pratt := .node 7247 5 [(2,1,.two), (3623,1,c3623)]

private def c51018881 : Pratt := .node 51018881 3 [(2,7,.two), (5,1,c5), (11,1,c11), (7247,1,c7247)]

private def c102037763 : Pratt := .node 102037763 2 [(2,1,.two), (51018881,1,c51018881)]

private def c202343 : Pratt := .node 202343 5 [(2,1,.two), (7,1,c7), (97,1,c97), (149,1,c149)]

private def c25495219 : Pratt := .node 25495219 3 [(2,1,.two), (3,2,c3), (7,1,c7), (202343,1,c202343)]

private def c101980877 : Pratt := .node 101980877 2 [(2,2,.two), (25495219,1,c25495219)]

private def c23371 : Pratt := .node 23371 2 [(2,1,.two), (3,1,c3), (5,1,c5), (19,1,c19), (41,1,c41)]

private def c102037787 : Pratt := .node 102037787 2 [(2,1,.two), (37,1,c37), (59,1,c59), (23371,1,c23371)]

private def c223 : Pratt := .node 223 3 [(2,1,.two), (3,1,c3), (37,1,c37)]

private def c809 : Pratt := .node 809 3 [(2,3,.two), (101,1,c101)]

private def c1082443 : Pratt := .node 1082443 3 [(2,1,.two), (3,1,c3), (223,1,c223), (809,1,c809)]

private def c168861109 : Pratt := .node 168861109 2 [(2,2,.two), (3,1,c3), (13,1,c13), (1082443,1,c1082443)]

private def c98561 : Pratt := .node 98561 3 [(2,8,.two), (5,1,c5), (7,1,c7), (11,1,c11)]

private def c51054599 : Pratt := .node 51054599 7 [(2,1,.two), (7,1,c7), (37,1,c37), (98561,1,c98561)]

private def c102109199 : Pratt := .node 102109199 11 [(2,1,.two), (51054599,1,c51054599)]

private def c6917 : Pratt := .node 6917 2 [(2,2,.two), (7,1,c7), (13,1,c13), (19,1,c19)]

private def c102094921 : Pratt := .node 102094921 7 [(2,3,.two), (3,2,c3), (5,1,c5), (41,1,c41), (6917,1,c6917)]

private def c1567 : Pratt := .node 1567 3 [(2,1,.two), (3,3,c3), (29,1,c29)]

private def c25073 : Pratt := .node 25073 3 [(2,4,.two), (1567,1,c1567)]

private def c50147 : Pratt := .node 50147 2 [(2,1,.two), (25073,1,c25073)]

private def c101998999 : Pratt := .node 101998999 11 [(2,1,.two), (3,2,c3), (113,1,c113), (50147,1,c50147)]

private def c69737 : Pratt := .node 69737 3 [(2,3,.two), (23,1,c23), (379,1,c379)]

private def c102094969 : Pratt := .node 102094969 13 [(2,3,.two), (3,1,c3), (61,1,c61), (69737,1,c69737)]

private def c2221 : Pratt := .node 2221 2 [(2,2,.two), (3,1,c3), (5,1,c5), (37,1,c37)]

private def c981683 : Pratt := .node 981683 2 [(2,1,.two), (13,1,c13), (17,1,c17), (2221,1,c2221)]

private def c102095033 : Pratt := .node 102095033 5 [(2,3,.two), (13,1,c13), (981683,1,c981683)]

private def c10657 : Pratt := .node 10657 7 [(2,5,.two), (3,2,c3), (37,1,c37)]

private def c181273 : Pratt := .node 181273 10 [(2,3,.two), (3,1,c3), (7,1,c7), (13,1,c13), (83,1,c83)]

private def c449 : Pratt := .node 449 3 [(2,6,.two), (7,1,c7)]

private def c844121 : Pratt := .node 844121 3 [(2,3,.two), (5,1,c5), (47,1,c47), (449,1,c449)]

private def c1688243 : Pratt := .node 1688243 2 [(2,1,.two), (844121,1,c844121)]

private def c3376487 : Pratt := .node 3376487 5 [(2,1,.two), (1688243,1,c1688243)]

private def c373 : Pratt := .node 373 2 [(2,2,.two), (3,1,c3), (31,1,c31)]

private def c757 : Pratt := .node 757 2 [(2,2,.two), (3,3,c3), (7,1,c7)]

private def c28800823 : Pratt := .node 28800823 3 [(2,1,.two), (3,1,c3), (17,1,c17), (373,1,c373), (757,1,c757)]

private def c5563 : Pratt := .node 5563 2 [(2,1,.two), (3,3,c3), (103,1,c103)]

private def c2369839 : Pratt := .node 2369839 3 [(2,1,.two), (3,1,c3), (71,1,c71), (5563,1,c5563)]

private def c1004811737 : Pratt := .node 1004811737 3 [(2,3,.two), (53,1,c53), (2369839,1,c2369839)]

private def c953 : Pratt := .node 953 3 [(2,3,.two), (7,1,c7), (17,1,c17)]

private def c1907 : Pratt := .node 1907 2 [(2,1,.two), (953,1,c953)]

private def c4874293 : Pratt := .node 4874293 2 [(2,2,.two), (3,2,c3), (71,1,c71), (1907,1,c1907)]

private def c3148793279 : Pratt := .node 3148793279 7 [(2,1,.two), (17,1,c17), (19,1,c19), (4874293,1,c4874293)]

private def c730750818665451459101842416358141509828066220079 : Pratt := .node 730750818665451459101842416358141509828066220079 7 [(2,1,.two), (11,1,c11), (29,1,c29), (41,1,c41), (47,1,c47), (10657,1,c10657), (181273,1,c181273), (3376487,1,c3376487), (28800823,1,c28800823), (1004811737,1,c1004811737), (3148793279,1,c3148793279)]

private def c1381 : Pratt := .node 1381 2 [(2,2,.two), (3,1,c3), (5,1,c5), (23,1,c23)]

private def c102166381 : Pratt := .node 102166381 2 [(2,2,.two), (3,3,c3), (5,1,c5), (137,1,c137), (1381,1,c1381)]

private def c139 : Pratt := .node 139 2 [(2,1,.two), (3,1,c3), (23,1,c23)]

private def c2281 : Pratt := .node 2281 7 [(2,3,.two), (3,1,c3), (5,1,c5), (19,1,c19)]

private def c13687 : Pratt := .node 13687 3 [(2,1,.two), (3,1,c3), (2281,1,c2281)]

private def c2269 : Pratt := .node 2269 2 [(2,2,.two), (3,4,c3), (7,1,c7)]

private def c326737 : Pratt := .node 326737 5 [(2,4,.two), (3,2,c3), (2269,1,c2269)]

private def c8782690561 : Pratt := .node 8782690561 13 [(2,8,.two), (3,1,c3), (5,1,c5), (7,1,c7), (326737,1,c326737)]

private def c404003765807 : Pratt := .node 404003765807 5 [(2,1,.two), (23,1,c23), (8782690561,1,c8782690561)]

private def c4611686018528741107 : Pratt := .node 4611686018528741107 7 [(2,1,.two), (3,1,c3), (139,1,c139), (13687,1,c13687), (404003765807,1,c404003765807)]

private def c503 : Pratt := .node 503 5 [(2,1,.two), (251,1,c251)]

private def c93559 : Pratt := .node 93559 3 [(2,1,.two), (3,1,c3), (31,1,c31), (503,1,c503)]

private def c102166429 : Pratt := .node 102166429 10 [(2,2,.two), (3,1,c3), (7,1,c7), (13,1,c13), (93559,1,c93559)]

private def c337 : Pratt := .node 337 10 [(2,4,.two), (3,1,c3), (7,1,c7)]

private def c677 : Pratt := .node 677 2 [(2,2,.two), (13,2,c13)]

private def c9479 : Pratt := .node 9479 7 [(2,1,.two), (7,1,c7), (677,1,c677)]

private def c75833 : Pratt := .node 75833 3 [(2,3,.two), (9479,1,c9479)]

private def c151667 : Pratt := .node 151667 2 [(2,1,.two), (75833,1,c75833)]

private def c102223559 : Pratt := .node 102223559 7 [(2,1,.two), (337,1,c337), (151667,1,c151667)]

private def c1423 : Pratt := .node 1423 3 [(2,1,.two), (3,2,c3), (79,1,c79)]

private def c8969 : Pratt := .node 8969 3 [(2,3,.two), (19,1,c19), (59,1,c59)]

private def c102103097 : Pratt := .node 102103097 3 [(2,3,.two), (1423,1,c1423), (8969,1,c8969)]

private def c421 : Pratt := .node 421 2 [(2,2,.two), (3,1,c3), (5,1,c5), (7,1,c7)]

private def c8761853 : Pratt := .node 8761853 2 [(2,2,.two), (11,2,c11), (43,1,c43), (421,1,c421)]

private def c8691758177 : Pratt := .node 8691758177 3 [(2,5,.two), (31,1,c31), (8761853,1,c8761853)]

private def c169339 : Pratt := .node 169339 2 [(2,1,.two), (3,1,c3), (13,2,c13), (167,1,c167)]

private def c102280757 : Pratt := .node 102280757 2 [(2,2,.two), (151,1,c151), (169339,1,c169339)]

private def c102223679 : Pratt := .node 102223679 17 [(2,1,.two), (31,1,c31), (61,1,c61), (151,1,c151), (179,1,c179)]

private def c3917 : Pratt := .node 3917 2 [(2,2,.two), (11,1,c11), (89,1,c89)]

private def c1598137 : Pratt := .node 1598137 5 [(2,3,.two), (3,1,c3), (17,1,c17), (3917,1,c3917)]

private def c102280769 : Pratt := .node 102280769 3 [(2,6,.two), (1598137,1,c1598137)]

private def c2969 : Pratt := .node 2969 3 [(2,3,.two), (7,1,c7), (53,1,c53)]

private def c5939 : Pratt := .node 5939 2 [(2,1,.two), (2969,1,c2969)]

private def c102174557 : Pratt := .node 102174557 2 [(2,2,.two), (11,1,c11), (17,1,c17), (23,1,c23), (5939,1,c5939)]

private def c42901 : Pratt := .node 42901 6 [(2,2,.two), (3,1,c3), (5,2,c5), (11,1,c11), (13,1,c13)]

private def c102619193 : Pratt := .node 102619193 3 [(2,3,.two), (13,1,c13), (23,1,c23), (42901,1,c42901)]

private def c2687 : Pratt := .node 2687 5 [(2,1,.two), (17,1,c17), (79,1,c79)]

private def c37619 : Pratt := .node 37619 2 [(2,1,.two), (7,1,c7), (2687,1,c2687)]

private def c102323681 : Pratt := .node 102323681 3 [(2,5,.two), (5,1,c5), (17,1,c17), (37619,1,c37619)]

private def c131 : Pratt := .node 131 2 [(2,1,.two), (5,1,c5), (13,1,c13)]

private def c130201 : Pratt := .node 130201 13 [(2,3,.two), (3,1,c3), (5,2,c5), (7,1,c7), (31,1,c31)]

private def c102337987 : Pratt := .node 102337987 2 [(2,1,.two), (3,1,c3), (131,1,c131), (130201,1,c130201)]

private def c1481 : Pratt := .node 1481 3 [(2,3,.two), (5,1,c5), (37,1,c37)]

private def c2963 : Pratt := .node 2963 2 [(2,1,.two), (1481,1,c1481)]

private def c5927 : Pratt := .node 5927 5 [(2,1,.two), (2963,1,c2963)]

private def c102323729 : Pratt := .node 102323729 3 [(2,4,.two), (13,1,c13), (83,1,c83), (5927,1,c5927)]

private def c125329 : Pratt := .node 125329 22 [(2,4,.two), (3,1,c3), (7,1,c7), (373,1,c373)]

private def c3007897 : Pratt := .node 3007897 5 [(2,3,.two), (3,1,c3), (125329,1,c125329)]

private def c102268499 : Pratt := .node 102268499 2 [(2,1,.two), (17,1,c17), (3007897,1,c3007897)]

private def c6689 : Pratt := .node 6689 3 [(2,5,.two), (11,1,c11), (19,1,c19)]

private def c102395213 : Pratt := .node 102395213 2 [(2,2,.two), (43,1,c43), (89,1,c89), (6689,1,c6689)]

private def c1789 : Pratt := .node 1789 6 [(2,2,.two), (3,1,c3), (149,1,c149)]

private def c51219071 : Pratt := .node 51219071 7 [(2,1,.two), (5,1,c5), (7,1,c7), (409,1,c409), (1789,1,c1789)]

private def c102438143 : Pratt := .node 102438143 5 [(2,1,.two), (51219071,1,c51219071)]

private def c3691 : Pratt := .node 3691 2 [(2,1,.two), (3,2,c3), (5,1,c5), (41,1,c41)]

private def c102380959 : Pratt := .node 102380959 3 [(2,1,.two), (3,2,c3), (23,1,c23), (67,1,c67), (3691,1,c3691)]

private def c5987 : Pratt := .node 5987 2 [(2,1,.two), (41,1,c41), (73,1,c73)]

private def c35923 : Pratt := .node 35923 2 [(2,1,.two), (3,1,c3), (5987,1,c5987)]

private def c1652459 : Pratt := .node 1652459 2 [(2,1,.two), (23,1,c23), (35923,1,c35923)]

private def c102452459 : Pratt := .node 102452459 2 [(2,1,.two), (31,1,c31), (1652459,1,c1652459)]

private def c4933 : Pratt := .node 4933 2 [(2,2,.two), (3,2,c3), (137,1,c137)]

private def c102340019 : Pratt := .node 102340019 2 [(2,1,.two), (11,1,c11), (23,1,c23), (41,1,c41), (4933,1,c4933)]

private def c233 : Pratt := .node 233 3 [(2,3,.two), (29,1,c29)]

private def c467 : Pratt := .node 467 2 [(2,1,.two), (233,1,c233)]

private def c1651313 : Pratt := .node 1651313 3 [(2,4,.two), (13,1,c13), (17,1,c17), (467,1,c467)]

private def c102381407 : Pratt := .node 102381407 5 [(2,1,.two), (31,1,c31), (1651313,1,c1651313)]

private def c31219 : Pratt := .node 31219 10 [(2,1,.two), (3,1,c3), (11,2,c11), (43,1,c43)]

private def c18679 : Pratt := .node 18679 6 [(2,1,.two), (3,1,c3), (11,1,c11), (283,1,c283)]

private def c224149 : Pratt := .node 224149 2 [(2,2,.two), (3,1,c3), (18679,1,c18679)]

private def c41986245787 : Pratt := .node 41986245787 2 [(2,1,.two), (3,1,c3), (31219,1,c31219), (224149,1,c224149)]

private def c35184473969507 : Pratt := .node 35184473969507 2 [(2,1,.two), (419,1,c419), (41986245787,1,c41986245787)]

private def c3593 : Pratt := .node 3593 3 [(2,3,.two), (449,1,c449)]

private def c93419 : Pratt := .node 93419 2 [(2,1,.two), (13,1,c13), (3593,1,c3593)]

private def c169275229 : Pratt := .node 169275229 2 [(2,2,.two), (3,1,c3), (151,1,c151), (93419,1,c93419)]

private def c709 : Pratt := .node 709 2 [(2,2,.two), (3,1,c3), (59,1,c59)]

private def c2837 : Pratt := .node 2837 2 [(2,2,.two), (709,1,c709)]

private def c102438397 : Pratt := .node 102438397 2 [(2,2,.two), (3,2,c3), (17,1,c17), (59,1,c59), (2837,1,c2837)]

private def c102452711 : Pratt := .node 102452711 7 [(2,1,.two), (5,1,c5), (17,1,c17), (53,1,c53), (83,1,c83), (137,1,c137)]

private def c12811933 : Pratt := .node 12811933 6 [(2,2,.two), (3,5,c3), (7,2,c7), (269,1,c269)]

private def c51247733 : Pratt := .node 51247733 2 [(2,2,.two), (12811933,1,c12811933)]

private def c102495467 : Pratt := .node 102495467 2 [(2,1,.two), (51247733,1,c51247733)]

private def c277 : Pratt := .node 277 5 [(2,2,.two), (3,1,c3), (23,1,c23)]

private def c107 : Pratt := .node 107 2 [(2,1,.two), (53,1,c53)]

private def c857 : Pratt := .node 857 3 [(2,3,.two), (107,1,c107)]

private def c6857 : Pratt := .node 6857 3 [(2,3,.two), (857,1,c857)]

private def c102567007 : Pratt := .node 102567007 3 [(2,1,.two), (3,3,c3), (277,1,c277), (6857,1,c6857)]

private def c102567011 : Pratt := .node 102567011 2 [(2,1,.two), (5,1,c5), (7,1,c7), (13,1,c13), (269,1,c269), (419,1,c419)]

private def c2228521 : Pratt := .node 2228521 31 [(2,3,.two), (3,1,c3), (5,1,c5), (7,2,c7), (379,1,c379)]

private def c102511967 : Pratt := .node 102511967 10 [(2,1,.two), (23,1,c23), (2228521,1,c2228521)]

private def c14323 : Pratt := .node 14323 5 [(2,1,.two), (3,1,c3), (7,1,c7), (11,1,c11), (31,1,c31)]

private def c17101663 : Pratt := .node 17101663 3 [(2,1,.two), (3,1,c3), (199,1,c199), (14323,1,c14323)]

private def c102609979 : Pratt := .node 102609979 2 [(2,1,.two), (3,1,c3), (17101663,1,c17101663)]

private def c1097 : Pratt := .node 1097 3 [(2,3,.two), (137,1,c137)]

private def c102905183 : Pratt := .node 102905183 5 [(2,1,.two), (17,1,c17), (31,1,c31), (89,1,c89), (1097,1,c1097)]

private def c102567131 : Pratt := .node 102567131 2 [(2,1,.two), (5,1,c5), (19,1,c19), (149,1,c149), (3623,1,c3623)]

private def c21991 : Pratt := .node 21991 3 [(2,1,.two), (3,1,c3), (5,1,c5), (733,1,c733)]

private def c102610007 : Pratt := .node 102610007 5 [(2,1,.two), (2333,1,c2333), (21991,1,c21991)]

private def c331 : Pratt := .node 331 3 [(2,1,.two), (3,1,c3), (5,1,c5), (11,1,c11)]

private def c1987 : Pratt := .node 1987 2 [(2,1,.two), (3,1,c3), (331,1,c331)]

private def c313 : Pratt := .node 313 10 [(2,3,.two), (3,1,c3), (13,1,c13)]

private def c13147 : Pratt := .node 13147 2 [(2,1,.two), (3,1,c3), (7,1,c7), (313,1,c313)]

private def c104492357 : Pratt := .node 104492357 2 [(2,2,.two), (1987,1,c1987), (13147,1,c13147)]

private def c14627 : Pratt := .node 14627 2 [(2,1,.two), (71,1,c71), (103,1,c103)]

private def c1316431 : Pratt := .node 1316431 3 [(2,1,.two), (3,2,c3), (5,1,c5), (14627,1,c14627)]

private def c102681619 : Pratt := .node 102681619 2 [(2,1,.two), (3,1,c3), (13,1,c13), (1316431,1,c1316431)]

private def c3420341 : Pratt := .node 3420341 10 [(2,2,.two), (5,1,c5), (7,1,c7), (11,1,c11), (2221,1,c2221)]

private def c102610231 : Pratt := .node 102610231 3 [(2,1,.two), (3,1,c3), (5,1,c5), (3420341,1,c3420341)]

private def c619 : Pratt := .node 619 2 [(2,1,.two), (3,1,c3), (103,1,c103)]

private def c102560873 : Pratt := .node 102560873 3 [(2,3,.two), (139,1,c139), (149,1,c149), (619,1,c619)]

private def c317 : Pratt := .node 317 2 [(2,2,.two), (79,1,c79)]

private def c367 : Pratt := .node 367 6 [(2,1,.two), (3,1,c3), (61,1,c61)]

private def c102610999 : Pratt := .node 102610999 12 [(2,1,.two), (3,2,c3), (7,2,c7), (317,1,c317), (367,1,c367)]

private def c2677 : Pratt := .node 2677 2 [(2,2,.two), (3,1,c3), (223,1,c223)]

private def c16063 : Pratt := .node 16063 5 [(2,1,.two), (3,1,c3), (2677,1,c2677)]

private def c102738949 : Pratt := .node 102738949 7 [(2,2,.two), (3,1,c3), (13,1,c13), (41,1,c41), (16063,1,c16063)]

private def c241 : Pratt := .node 241 7 [(2,4,.two), (3,1,c3), (5,1,c5)]

private def c142673 : Pratt := .node 142673 3 [(2,4,.two), (37,1,c37), (241,1,c241)]

private def c1712077 : Pratt := .node 1712077 2 [(2,2,.two), (3,1,c3), (142673,1,c142673)]

private def c17120771 : Pratt := .node 17120771 2 [(2,1,.two), (5,1,c5), (1712077,1,c1712077)]

private def c102724627 : Pratt := .node 102724627 2 [(2,1,.two), (3,1,c3), (17120771,1,c17120771)]

private def c257 : Pratt := .node 257 3 [(2,8,.two)]

private def c853 : Pratt := .node 853 2 [(2,2,.two), (3,1,c3), (71,1,c71)]

private def c10321 : Pratt := .node 10321 7 [(2,4,.two), (3,1,c3), (5,1,c5), (43,1,c43)]

private def c1099613851327 : Pratt := .node 1099613851327 3 [(2,1,.two), (3,5,c3), (257,1,c257), (853,1,c853), (10321,1,c10321)]

private def c19183 : Pratt := .node 19183 3 [(2,1,.two), (3,1,c3), (23,1,c23), (139,1,c139)]

private def c115099 : Pratt := .node 115099 3 [(2,1,.two), (3,1,c3), (19183,1,c19183)]

private def c102668309 : Pratt := .node 102668309 3 [(2,2,.two), (223,1,c223), (115099,1,c115099)]

private def c743 : Pratt := .node 743 5 [(2,1,.two), (7,1,c7), (53,1,c53)]

private def c1487 : Pratt := .node 1487 5 [(2,1,.two), (743,1,c743)]

private def c214129 : Pratt := .node 214129 7 [(2,4,.two), (3,2,c3), (1487,1,c1487)]

private def c2569549 : Pratt := .node 2569549 2 [(2,2,.two), (3,1,c3), (214129,1,c214129)]

private def c102781961 : Pratt := .node 102781961 6 [(2,3,.two), (5,1,c5), (2569549,1,c2569549)]

private def c102675511 : Pratt := .node 102675511 7 [(2,1,.two), (3,2,c3), (5,1,c5), (7,1,c7), (79,1,c79), (2063,1,c2063)]

private def c439 : Pratt := .node 439 15 [(2,1,.two), (3,1,c3), (73,1,c73)]

private def c102725123 : Pratt := .node 102725123 2 [(2,1,.two), (79,1,c79), (439,1,c439), (1481,1,c1481)]

private def c6473 : Pratt := .node 6473 3 [(2,3,.two), (809,1,c809)]

private def c102739457 : Pratt := .node 102739457 5 [(2,9,.two), (31,1,c31), (6473,1,c6473)]

private def c102739969 : Pratt := .node 102739969 14 [(2,12,.two), (3,3,c3), (929,1,c929)]

private def c911 : Pratt := .node 911 17 [(2,1,.two), (5,1,c5), (7,1,c7), (13,1,c13)]

private def c1823 : Pratt := .node 1823 5 [(2,1,.two), (911,1,c911)]

private def c102853661 : Pratt := .node 102853661 2 [(2,2,.two), (5,1,c5), (7,1,c7), (13,1,c13), (31,1,c31), (1823,1,c1823)]

private def c20983 : Pratt := .node 20983 3 [(2,1,.two), (3,1,c3), (13,1,c13), (269,1,c269)]

private def c3021553 : Pratt := .node 3021553 5 [(2,4,.two), (3,2,c3), (20983,1,c20983)]

private def c102732803 : Pratt := .node 102732803 2 [(2,1,.two), (17,1,c17), (3021553,1,c3021553)]

private def c5281 : Pratt := .node 5281 7 [(2,5,.two), (3,1,c3), (5,1,c5), (11,1,c11)]

private def c102747137 : Pratt := .node 102747137 5 [(2,10,.two), (19,1,c19), (5281,1,c5281)]

private def c461 : Pratt := .node 461 2 [(2,2,.two), (5,1,c5), (23,1,c23)]

private def c69151 : Pratt := .node 69151 11 [(2,1,.two), (3,1,c3), (5,2,c5), (461,1,c461)]

private def c25724173 : Pratt := .node 25724173 2 [(2,2,.two), (3,1,c3), (31,1,c31), (69151,1,c69151)]

private def c102896693 : Pratt := .node 102896693 2 [(2,2,.two), (25724173,1,c25724173)]

private def c7547 : Pratt := .node 7547 2 [(2,1,.two), (7,3,c7), (11,1,c11)]

private def c17131691 : Pratt := .node 17131691 2 [(2,1,.two), (5,1,c5), (227,1,c227), (7547,1,c7547)]

private def c102790147 : Pratt := .node 102790147 2 [(2,1,.two), (3,1,c3), (17131691,1,c17131691)]

private def c3557 : Pratt := .node 3557 2 [(2,2,.two), (7,1,c7), (127,1,c127)]

private def c384157 : Pratt := .node 384157 2 [(2,2,.two), (3,3,c3), (3557,1,c3557)]

private def c102954077 : Pratt := .node 102954077 2 [(2,2,.two), (67,1,c67), (384157,1,c384157)]

private def c33391 : Pratt := .node 33391 6 [(2,1,.two), (3,2,c3), (5,1,c5), (7,1,c7), (53,1,c53)]

private def c102911063 : Pratt := .node 102911063 5 [(2,1,.two), (23,1,c23), (67,1,c67), (33391,1,c33391)]

private def c3571 : Pratt := .node 3571 2 [(2,1,.two), (3,1,c3), (5,1,c5), (7,1,c7), (17,1,c17)]

private def c1176308827 : Pratt := .node 1176308827 2 [(2,1,.two), (3,1,c3), (7,1,c7), (11,1,c11), (23,1,c23), (31,1,c31), (3571,1,c3571)]

private def c6491 : Pratt := .node 6491 2 [(2,1,.two), (5,1,c5), (11,1,c11), (59,1,c59)]

private def c51421703 : Pratt := .node 51421703 7 [(2,1,.two), (17,1,c17), (233,1,c233), (6491,1,c6491)]

private def c102843407 : Pratt := .node 102843407 5 [(2,1,.two), (51421703,1,c51421703)]

private def c1619 : Pratt := .node 1619 2 [(2,1,.two), (809,1,c809)]

private def c2574211 : Pratt := .node 2574211 14 [(2,1,.two), (3,1,c3), (5,1,c5), (53,1,c53), (1619,1,c1619)]

private def c102968441 : Pratt := .node 102968441 3 [(2,3,.two), (5,1,c5), (2574211,1,c2574211)]

private def c1459 : Pratt := .node 1459 3 [(2,1,.two), (3,6,c3)]

private def c14591 : Pratt := .node 14591 11 [(2,1,.two), (5,1,c5), (1459,1,c1459)]

private def c2451289 : Pratt := .node 2451289 41 [(2,3,.two), (3,1,c3), (7,1,c7), (14591,1,c14591)]

private def c102954139 : Pratt := .node 102954139 2 [(2,1,.two), (3,1,c3), (7,1,c7), (2451289,1,c2451289)]

private def c20177 : Pratt := .node 20177 3 [(2,4,.two), (13,1,c13), (97,1,c97)]

private def c103306241 : Pratt := .node 103306241 3 [(2,10,.two), (5,1,c5), (20177,1,c20177)]

private def c2521 : Pratt := .node 2521 17 [(2,3,.two), (3,2,c3), (5,1,c5), (7,1,c7)]

private def c1889 : Pratt := .node 1889 3 [(2,5,.two), (59,1,c59)]

private def c3779 : Pratt := .node 3779 2 [(2,1,.two), (1889,1,c1889)]

private def c68822029417 : Pratt := .node 68822029417 5 [(2,3,.two), (3,1,c3), (7,1,c7), (43,1,c43), (2521,1,c2521), (3779,1,c3779)]

private def c52183 : Pratt := .node 52183 3 [(2,1,.two), (3,2,c3), (13,1,c13), (223,1,c223)]

private def c102904877 : Pratt := .node 102904877 2 [(2,2,.two), (17,1,c17), (29,1,c29), (52183,1,c52183)]

private def c967 : Pratt := .node 967 5 [(2,1,.two), (3,1,c3), (7,1,c7), (23,1,c23)]

private def c5167 : Pratt := .node 5167 6 [(2,1,.two), (3,2,c3), (7,1,c7), (41,1,c41)]

private def c330689 : Pratt := .node 330689 3 [(2,6,.two), (5167,1,c5167)]

private def c639552527 : Pratt := .node 639552527 5 [(2,1,.two), (967,1,c967), (330689,1,c330689)]

private def c21713 : Pratt := .node 21713 3 [(2,4,.two), (23,1,c23), (59,1,c59)]

private def c111170561 : Pratt := .node 111170561 6 [(2,10,.two), (5,1,c5), (21713,1,c21713)]

private def c157 : Pratt := .node 157 5 [(2,2,.two), (3,1,c3), (13,1,c13)]

private def c4397 : Pratt := .node 4397 2 [(2,2,.two), (7,1,c7), (157,1,c157)]

private def c293 : Pratt := .node 293 2 [(2,2,.two), (73,1,c73)]

private def c5861 : Pratt := .node 5861 3 [(2,2,.two), (5,1,c5), (293,1,c293)]

private def c103083269 : Pratt := .node 103083269 2 [(2,2,.two), (4397,1,c4397), (5861,1,c5861)]

private def c563 : Pratt := .node 563 2 [(2,1,.two), (281,1,c281)]

private def c203807 : Pratt := .node 203807 5 [(2,1,.two), (181,1,c181), (563,1,c563)]

private def c103126343 : Pratt := .node 103126343 10 [(2,1,.two), (11,1,c11), (23,1,c23), (203807,1,c203807)]

private def c1982371 : Pratt := .node 1982371 3 [(2,1,.two), (3,1,c3), (5,1,c5), (13,2,c13), (17,1,c17), (23,1,c23)]

private def c103083293 : Pratt := .node 103083293 2 [(2,2,.two), (13,1,c13), (1982371,1,c1982371)]

private def c1451 : Pratt := .node 1451 2 [(2,1,.two), (5,2,c5), (29,1,c29)]

private def c2903 : Pratt := .node 2903 5 [(2,1,.two), (1451,1,c1451)]

private def c7356203 : Pratt := .node 7356203 2 [(2,1,.two), (7,1,c7), (181,1,c181), (2903,1,c2903)]

private def c102986843 : Pratt := .node 102986843 2 [(2,1,.two), (7,1,c7), (7356203,1,c7356203)]

private def c21341 : Pratt := .node 21341 2 [(2,2,.two), (5,1,c5), (11,1,c11), (97,1,c97)]

private def c2609 : Pratt := .node 2609 3 [(2,4,.two), (163,1,c163)]

private def c36527 : Pratt := .node 36527 5 [(2,1,.two), (7,1,c7), (2609,1,c2609)]

private def c1152921504709170641 : Pratt := .node 1152921504709170641 6 [(2,4,.two), (5,1,c5), (17,3,c17), (53,1,c53), (71,1,c71), (21341,1,c21341), (36527,1,c36527)]

private def c1424177 : Pratt := .node 1424177 3 [(2,4,.two), (13,1,c13), (41,1,c41), (167,1,c167)]

private def c119630869 : Pratt := .node 119630869 2 [(2,2,.two), (3,1,c3), (7,1,c7), (1424177,1,c1424177)]

private def c4339 : Pratt := .node 4339 10 [(2,1,.two), (3,2,c3), (241,1,c241)]

private def c43391 : Pratt := .node 43391 17 [(2,1,.two), (5,1,c5), (4339,1,c4339)]

private def c103183799 : Pratt := .node 103183799 11 [(2,1,.two), (29,1,c29), (41,1,c41), (43391,1,c43391)]

private def c25577 : Pratt := .node 25577 3 [(2,3,.two), (23,1,c23), (139,1,c139)]

private def c25781617 : Pratt := .node 25781617 5 [(2,4,.two), (3,2,c3), (7,1,c7), (25577,1,c25577)]

private def c103126469 : Pratt := .node 103126469 2 [(2,2,.two), (25781617,1,c25781617)]

private def c101573 : Pratt := .node 101573 2 [(2,2,.two), (67,1,c67), (379,1,c379)]

private def c103198169 : Pratt := .node 103198169 3 [(2,3,.two), (127,1,c127), (101573,1,c101573)]

private def c1039 : Pratt := .node 1039 3 [(2,1,.two), (3,1,c3), (173,1,c173)]

private def c7503659 : Pratt := .node 7503659 2 [(2,1,.two), (23,1,c23), (157,1,c157), (1039,1,c1039)]

private def c105051227 : Pratt := .node 105051227 2 [(2,1,.two), (7,1,c7), (7503659,1,c7503659)]

private def c2851 : Pratt := .node 2851 2 [(2,1,.two), (3,1,c3), (5,2,c5), (19,1,c19)]

private def c222379 : Pratt := .node 222379 2 [(2,1,.two), (3,1,c3), (13,1,c13), (2851,1,c2851)]

private def c51591929 : Pratt := .node 51591929 3 [(2,3,.two), (29,1,c29), (222379,1,c222379)]

private def c103183859 : Pratt := .node 103183859 2 [(2,1,.two), (51591929,1,c51591929)]

private def c1597 : Pratt := .node 1597 11 [(2,2,.two), (3,1,c3), (7,1,c7), (19,1,c19)]

private def c17209273 : Pratt := .node 17209273 10 [(2,3,.two), (3,1,c3), (449,1,c449), (1597,1,c1597)]

private def c103255639 : Pratt := .node 103255639 3 [(2,1,.two), (3,1,c3), (17209273,1,c17209273)]

private def c373661 : Pratt := .node 373661 2 [(2,2,.two), (5,1,c5), (7,1,c7), (17,1,c17), (157,1,c157)]

private def c103130437 : Pratt := .node 103130437 2 [(2,2,.two), (3,1,c3), (23,1,c23), (373661,1,c373661)]

private def c389 : Pratt := .node 389 2 [(2,2,.two), (97,1,c97)]

private def c1163 : Pratt := .node 1163 5 [(2,1,.two), (7,1,c7), (83,1,c83)]

private def c103148797 : Pratt := .node 103148797 2 [(2,2,.two), (3,1,c3), (19,1,c19), (389,1,c389), (1163,1,c1163)]

private def c633271 : Pratt := .node 633271 6 [(2,1,.two), (3,1,c3), (5,1,c5), (11,1,c11), (19,1,c19), (101,1,c101)]

private def c105122987 : Pratt := .node 105122987 2 [(2,1,.two), (83,1,c83), (633271,1,c633271)]

private def c1117 : Pratt := .node 1117 2 [(2,2,.two), (3,2,c3), (31,1,c31)]

private def c53617 : Pratt := .node 53617 5 [(2,4,.two), (3,1,c3), (1117,1,c1117)]

private def c103159109 : Pratt := .node 103159109 2 [(2,2,.two), (13,1,c13), (37,1,c37), (53617,1,c53617)]

private def c34511 : Pratt := .node 34511 7 [(2,1,.two), (5,1,c5), (7,1,c7), (17,1,c17), (29,1,c29)]

private def c103187891 : Pratt := .node 103187891 2 [(2,1,.two), (5,1,c5), (13,1,c13), (23,1,c23), (34511,1,c34511)]

private def c1327 : Pratt := .node 1327 3 [(2,1,.two), (3,1,c3), (13,1,c13), (17,1,c17)]

private def c5309 : Pratt := .node 5309 2 [(2,2,.two), (1327,1,c1327)]

private def c103313141 : Pratt := .node 103313141 11 [(2,2,.two), (5,1,c5), (7,1,c7), (139,1,c139), (5309,1,c5309)]

private def c2683 : Pratt := .node 2683 2 [(2,1,.two), (3,2,c3), (149,1,c149)]

private def c12921329 : Pratt := .node 12921329 3 [(2,4,.two), (7,1,c7), (43,1,c43), (2683,1,c2683)]

private def c103370633 : Pratt := .node 103370633 3 [(2,3,.two), (12921329,1,c12921329)]

private def c3163 : Pratt := .node 3163 3 [(2,1,.two), (3,1,c3), (17,1,c17), (31,1,c31)]

private def c37957 : Pratt := .node 37957 2 [(2,2,.two), (3,1,c3), (3163,1,c3163)]

private def c379571 : Pratt := .node 379571 2 [(2,1,.two), (5,1,c5), (37957,1,c37957)]

private def c103243313 : Pratt := .node 103243313 3 [(2,4,.two), (17,1,c17), (379571,1,c379571)]

private def c587 : Pratt := .node 587 2 [(2,1,.two), (293,1,c293)]

private def c22307 : Pratt := .node 22307 2 [(2,1,.two), (19,1,c19), (587,1,c587)]

private def c103370639 : Pratt := .node 103370639 7 [(2,1,.two), (7,1,c7), (331,1,c331), (22307,1,c22307)]

private def c13933 : Pratt := .node 13933 2 [(2,2,.two), (3,4,c3), (43,1,c43)]

private def c103299263 : Pratt := .node 103299263 5 [(2,1,.two), (11,1,c11), (337,1,c337), (13933,1,c13933)]

private def c1447 : Pratt := .node 1447 3 [(2,1,.two), (3,1,c3), (241,1,c241)]

private def c2551 : Pratt := .node 2551 6 [(2,1,.two), (3,1,c3), (5,2,c5), (17,1,c17)]

private def c103356317 : Pratt := .node 103356317 2 [(2,2,.two), (7,1,c7), (1447,1,c1447), (2551,1,c2551)]

private def c1223 : Pratt := .node 1223 5 [(2,1,.two), (13,1,c13), (47,1,c47)]

private def c103314149 : Pratt := .node 103314149 2 [(2,2,.two), (7,2,c7), (431,1,c431), (1223,1,c1223)]

private def c29383 : Pratt := .node 29383 6 [(2,1,.two), (3,1,c3), (59,1,c59), (83,1,c83)]

private def c103428161 : Pratt := .node 103428161 6 [(2,6,.two), (5,1,c5), (11,1,c11), (29383,1,c29383)]

private def c7193 : Pratt := .node 7193 3 [(2,3,.two), (29,1,c29), (31,1,c31)]

private def c14387 : Pratt := .node 14387 2 [(2,1,.two), (7193,1,c7193)]

private def c51735653 : Pratt := .node 51735653 2 [(2,2,.two), (29,1,c29), (31,1,c31), (14387,1,c14387)]

private def c103471307 : Pratt := .node 103471307 2 [(2,1,.two), (51735653,1,c51735653)]

private def c397 : Pratt := .node 397 5 [(2,2,.two), (3,2,c3), (11,1,c11)]

private def c11497 : Pratt := .node 11497 7 [(2,3,.two), (3,1,c3), (479,1,c479)]

private def c237344069 : Pratt := .node 237344069 2 [(2,2,.two), (13,1,c13), (397,1,c397), (11497,1,c11497)]

private def c653 : Pratt := .node 653 2 [(2,2,.two), (163,1,c163)]

private def c1013 : Pratt := .node 1013 3 [(2,2,.two), (11,1,c11), (23,1,c23)]

private def c180749 : Pratt := .node 180749 2 [(2,2,.two), (73,1,c73), (619,1,c619)]

private def c361499 : Pratt := .node 361499 2 [(2,1,.two), (180749,1,c180749)]

private def c613 : Pratt := .node 613 2 [(2,2,.two), (3,2,c3), (17,1,c17)]

private def c485497 : Pratt := .node 485497 5 [(2,3,.two), (3,2,c3), (11,1,c11), (613,1,c613)]

private def c17901681360307 : Pratt := .node 17901681360307 2 [(2,1,.two), (3,1,c3), (17,1,c17), (361499,1,c361499), (485497,1,c485497)]

private def c1208925819614629277087071 : Pratt := .node 1208925819614629277087071 12 [(2,1,.two), (3,1,c3), (5,1,c5), (41,1,c41), (83,1,c83), (653,1,c653), (1013,1,c1013), (17901681360307,1,c17901681360307)]

private def c40801 : Pratt := .node 40801 13 [(2,5,.two), (3,1,c3), (5,2,c5), (17,1,c17)]

private def c103471337 : Pratt := .node 103471337 3 [(2,3,.two), (317,1,c317), (40801,1,c40801)]

private def c347 : Pratt := .node 347 2 [(2,1,.two), (173,1,c173)]

private def c17282938087 : Pratt := .node 17282938087 3 [(2,1,.two), (3,7,c3), (59,1,c59), (193,1,c193), (347,1,c347)]

private def c197 : Pratt := .node 197 2 [(2,2,.two), (7,2,c7)]

private def c2157151 : Pratt := .node 2157151 12 [(2,1,.two), (3,1,c3), (5,2,c5), (73,1,c73), (197,1,c197)]

private def c103543249 : Pratt := .node 103543249 7 [(2,4,.two), (3,1,c3), (2157151,1,c2157151)]

private def c5351 : Pratt := .node 5351 11 [(2,1,.two), (5,2,c5), (107,1,c107)]

private def c171233 : Pratt := .node 171233 3 [(2,5,.two), (5351,1,c5351)]

private def c342467 : Pratt := .node 342467 2 [(2,1,.two), (171233,1,c171233)]

private def c111644243 : Pratt := .node 111644243 2 [(2,1,.two), (163,1,c163), (342467,1,c342467)]

private def c12689 : Pratt := .node 12689 3 [(2,4,.two), (13,1,c13), (61,1,c61)]

private def c101513 : Pratt := .node 101513 3 [(2,3,.two), (12689,1,c12689)]

private def c103543261 : Pratt := .node 103543261 2 [(2,2,.two), (3,1,c3), (5,1,c5), (17,1,c17), (101513,1,c101513)]

private def c118423 : Pratt := .node 118423 3 [(2,1,.two), (3,4,c3), (17,1,c17), (43,1,c43)]

private def c103501703 : Pratt := .node 103501703 5 [(2,1,.two), (19,1,c19), (23,1,c23), (118423,1,c118423)]

private def c5653 : Pratt := .node 5653 5 [(2,2,.two), (3,2,c3), (157,1,c157)]

private def c124367 : Pratt := .node 124367 5 [(2,1,.two), (11,1,c11), (5653,1,c5653)]

private def c12934169 : Pratt := .node 12934169 3 [(2,3,.two), (13,1,c13), (124367,1,c124367)]

private def c103473353 : Pratt := .node 103473353 3 [(2,3,.two), (12934169,1,c12934169)]

private def c353 : Pratt := .node 353 3 [(2,5,.two), (11,1,c11)]

private def c7333 : Pratt := .node 7333 6 [(2,2,.two), (3,1,c3), (13,1,c13), (47,1,c47)]

private def c73331 : Pratt := .node 73331 2 [(2,1,.two), (5,1,c5), (7333,1,c7333)]

private def c103543373 : Pratt := .node 103543373 2 [(2,2,.two), (353,1,c353), (73331,1,c73331)]

private def c5641 : Pratt := .node 5641 14 [(2,3,.two), (3,1,c3), (5,1,c5), (47,1,c47)]

private def c2293 : Pratt := .node 2293 2 [(2,2,.two), (3,1,c3), (191,1,c191)]

private def c9173 : Pratt := .node 9173 2 [(2,2,.two), (2293,1,c2293)]

private def c103489787 : Pratt := .node 103489787 2 [(2,1,.two), (5641,1,c5641), (9173,1,c9173)]

private def c19423 : Pratt := .node 19423 3 [(2,1,.two), (3,2,c3), (13,1,c13), (83,1,c83)]

private def c12119953 : Pratt := .node 12119953 5 [(2,4,.two), (3,1,c3), (13,1,c13), (19423,1,c19423)]

private def c17283052979 : Pratt := .node 17283052979 2 [(2,1,.two), (23,1,c23), (31,1,c31), (12119953,1,c12119953)]

private def c1277 : Pratt := .node 1277 2 [(2,2,.two), (11,1,c11), (29,1,c29)]

private def c103544269 : Pratt := .node 103544269 2 [(2,2,.two), (3,1,c3), (29,1,c29), (233,1,c233), (1277,1,c1277)]

private def c821 : Pratt := .node 821 2 [(2,2,.two), (5,1,c5), (41,1,c41)]

private def c21347 : Pratt := .node 21347 2 [(2,1,.two), (13,1,c13), (821,1,c821)]

private def c103532951 : Pratt := .node 103532951 7 [(2,1,.two), (5,2,c5), (97,1,c97), (21347,1,c21347)]

private def c103658417 : Pratt := .node 103658417 3 [(2,4,.two), (127,1,c127), (139,1,c139), (367,1,c367)]

private def c1249 : Pratt := .node 1249 7 [(2,5,.two), (3,1,c3), (13,1,c13)]

private def c12491 : Pratt := .node 12491 2 [(2,1,.two), (5,1,c5), (1249,1,c1249)]

private def c107622457 : Pratt := .node 107622457 7 [(2,3,.two), (3,1,c3), (359,1,c359), (12491,1,c12491)]

private def c1999 : Pratt := .node 1999 3 [(2,1,.two), (3,3,c3), (37,1,c37)]

private def c19991 : Pratt := .node 19991 11 [(2,1,.two), (5,1,c5), (1999,1,c1999)]

private def c607 : Pratt := .node 607 3 [(2,1,.two), (3,1,c3), (101,1,c101)]

private def c29137 : Pratt := .node 29137 5 [(2,4,.two), (3,1,c3), (607,1,c607)]

private def c549859012049 : Pratt := .node 549859012049 3 [(2,4,.two), (59,1,c59), (19991,1,c19991), (29137,1,c29137)]

private def c701 : Pratt := .node 701 2 [(2,2,.two), (5,2,c5), (7,1,c7)]

private def c103759217 : Pratt := .node 103759217 3 [(2,4,.two), (11,1,c11), (29,2,c29), (701,1,c701)]

private def c6863 : Pratt := .node 6863 5 [(2,1,.two), (47,1,c47), (73,1,c73)]

private def c103645027 : Pratt := .node 103645027 2 [(2,1,.two), (3,2,c3), (839,1,c839), (6863,1,c6863)]

private def c6581 : Pratt := .node 6581 14 [(2,2,.two), (5,1,c5), (7,1,c7), (47,1,c47)]

private def c13163 : Pratt := .node 13163 2 [(2,1,.two), (6581,1,c6581)]

private def c2158733 : Pratt := .node 2158733 2 [(2,2,.two), (41,1,c41), (13163,1,c13163)]

private def c25904797 : Pratt := .node 25904797 11 [(2,2,.two), (3,1,c3), (2158733,1,c2158733)]

private def c103619189 : Pratt := .node 103619189 2 [(2,2,.two), (25904797,1,c25904797)]

private def c4651 : Pratt := .node 4651 3 [(2,1,.two), (3,1,c3), (5,2,c5), (31,1,c31)]

private def c103633583 : Pratt := .node 103633583 5 [(2,1,.two), (13,1,c13), (857,1,c857), (4651,1,c4651)]

private def c1063 : Pratt := .node 1063 3 [(2,1,.two), (3,2,c3), (59,1,c59)]

private def c7415489 : Pratt := .node 7415489 3 [(2,6,.two), (109,1,c109), (1063,1,c1063)]

private def c103816847 : Pratt := .node 103816847 5 [(2,1,.two), (7,1,c7), (7415489,1,c7415489)]

private def c271 : Pratt := .node 271 6 [(2,1,.two), (3,3,c3), (5,1,c5)]

private def c103816849 : Pratt := .node 103816849 14 [(2,4,.two), (3,1,c3), (23,1,c23), (271,1,c271), (347,1,c347)]

private def c2557 : Pratt := .node 2557 2 [(2,2,.two), (3,2,c3), (71,1,c71)]

private def c301127663 : Pratt := .node 301127663 5 [(2,1,.two), (11,1,c11), (53,1,c53), (101,1,c101), (2557,1,c2557)]

private def c549859112639 : Pratt := .node 549859112639 7 [(2,1,.two), (11,1,c11), (83,1,c83), (301127663,1,c301127663)]

private def c51859 : Pratt := .node 51859 3 [(2,1,.two), (3,2,c3), (43,1,c43), (67,1,c67)]

private def c2074361 : Pratt := .node 2074361 6 [(2,3,.two), (5,1,c5), (51859,1,c51859)]

private def c103718051 : Pratt := .node 103718051 2 [(2,1,.two), (5,2,c5), (2074361,1,c2074361)]

private def c829 : Pratt := .node 829 2 [(2,2,.two), (3,2,c3), (23,1,c23)]

private def c49741 : Pratt := .node 49741 2 [(2,2,.two), (3,1,c3), (5,1,c5), (829,1,c829)]

private def c103759727 : Pratt := .node 103759727 5 [(2,1,.two), (7,1,c7), (149,1,c149), (49741,1,c49741)]

private def c601 : Pratt := .node 601 7 [(2,3,.two), (3,1,c3), (5,2,c5)]

private def c6011 : Pratt := .node 6011 2 [(2,1,.two), (5,1,c5), (601,1,c601)]

private def c103906147 : Pratt := .node 103906147 2 [(2,1,.two), (3,1,c3), (43,1,c43), (67,1,c67), (6011,1,c6011)]

private def c117529 : Pratt := .node 117529 7 [(2,3,.two), (3,1,c3), (59,1,c59), (83,1,c83)]

private def c170652109 : Pratt := .node 170652109 6 [(2,2,.two), (3,1,c3), (11,2,c11), (117529,1,c117529)]

private def c1493 : Pratt := .node 1493 2 [(2,2,.two), (373,1,c373)]

private def c1087 : Pratt := .node 1087 3 [(2,1,.two), (3,1,c3), (181,1,c181)]

private def c4349 : Pratt := .node 4349 2 [(2,2,.two), (1087,1,c1087)]

private def c103888913 : Pratt := .node 103888913 3 [(2,4,.two), (1493,1,c1493), (4349,1,c4349)]

private def c17159 : Pratt := .node 17159 7 [(2,1,.two), (23,1,c23), (373,1,c373)]

private def c1235449 : Pratt := .node 1235449 11 [(2,3,.two), (3,2,c3), (17159,1,c17159)]

private def c103777717 : Pratt := .node 103777717 5 [(2,2,.two), (3,1,c3), (7,1,c7), (1235449,1,c1235449)]

private def c174407 : Pratt := .node 174407 5 [(2,1,.two), (29,1,c29), (31,1,c31), (97,1,c97)]

private def c103946573 : Pratt := .node 103946573 2 [(2,2,.two), (149,1,c149), (174407,1,c174407)]

private def c14947 : Pratt := .node 14947 2 [(2,1,.two), (3,1,c3), (47,1,c47), (53,1,c53)]

private def c7413713 : Pratt := .node 7413713 3 [(2,4,.two), (31,1,c31), (14947,1,c14947)]

private def c103791983 : Pratt := .node 103791983 5 [(2,1,.two), (7,1,c7), (7413713,1,c7413713)]

private def c1787 : Pratt := .node 1787 2 [(2,1,.two), (19,1,c19), (47,1,c47)]

private def c103889033 : Pratt := .node 103889033 3 [(2,3,.two), (13,2,c13), (43,1,c43), (1787,1,c1787)]

private def c2617 : Pratt := .node 2617 5 [(2,3,.two), (3,1,c3), (109,1,c109)]

private def c125617 : Pratt := .node 125617 5 [(2,4,.two), (3,1,c3), (2617,1,c2617)]

private def c104764579 : Pratt := .node 104764579 17 [(2,1,.two), (3,1,c3), (139,1,c139), (125617,1,c125617)]

private def c683483 : Pratt := .node 683483 2 [(2,1,.two), (563,1,c563), (607,1,c607)]

private def c103889417 : Pratt := .node 103889417 3 [(2,3,.two), (19,1,c19), (683483,1,c683483)]

private def c136753 : Pratt := .node 136753 5 [(2,4,.two), (3,1,c3), (7,1,c7), (11,1,c11), (37,1,c37)]

private def c103932281 : Pratt := .node 103932281 3 [(2,3,.two), (5,1,c5), (19,1,c19), (136753,1,c136753)]

private def c1753 : Pratt := .node 1753 7 [(2,3,.two), (3,1,c3), (73,1,c73)]

private def c7013 : Pratt := .node 7013 2 [(2,2,.two), (1753,1,c1753)]

private def c182339 : Pratt := .node 182339 2 [(2,1,.two), (13,1,c13), (7013,1,c7013)]

private def c104297909 : Pratt := .node 104297909 2 [(2,2,.two), (11,1,c11), (13,1,c13), (182339,1,c182339)]

private def c1732447 : Pratt := .node 1732447 3 [(2,1,.two), (3,2,c3), (109,1,c109), (883,1,c883)]

private def c17324471 : Pratt := .node 17324471 19 [(2,1,.two), (5,1,c5), (1732447,1,c1732447)]

private def c103946827 : Pratt := .node 103946827 2 [(2,1,.two), (3,1,c3), (17324471,1,c17324471)]

private def c1583 : Pratt := .node 1583 5 [(2,1,.two), (7,1,c7), (113,1,c113)]

private def c1000457 : Pratt := .node 1000457 3 [(2,3,.two), (79,1,c79), (1583,1,c1583)]

private def c104047529 : Pratt := .node 104047529 3 [(2,3,.two), (13,1,c13), (1000457,1,c1000457)]

private def c1231 : Pratt := .node 1231 3 [(2,1,.two), (3,1,c3), (5,1,c5), (41,1,c41)]

private def c51994979 : Pratt := .node 51994979 2 [(2,1,.two), (7,2,c7), (431,1,c431), (1231,1,c1231)]

private def c103989959 : Pratt := .node 103989959 13 [(2,1,.two), (51994979,1,c51994979)]

private def c3527 : Pratt := .node 3527 5 [(2,1,.two), (41,1,c41), (43,1,c43)]

private def c5777227 : Pratt := .node 5777227 3 [(2,1,.two), (3,2,c3), (7,1,c7), (13,1,c13), (3527,1,c3527)]

private def c103990087 : Pratt := .node 103990087 5 [(2,1,.two), (3,2,c3), (5777227,1,c5777227)]

private def c28309 : Pratt := .node 28309 2 [(2,2,.two), (3,1,c3), (7,1,c7), (337,1,c337)]

private def c5775037 : Pratt := .node 5775037 2 [(2,2,.two), (3,1,c3), (17,1,c17), (28309,1,c28309)]

private def c103950667 : Pratt := .node 103950667 3 [(2,1,.two), (3,2,c3), (5775037,1,c5775037)]

private def c1019 : Pratt := .node 1019 2 [(2,1,.two), (509,1,c509)]

private def c61141 : Pratt := .node 61141 6 [(2,2,.two), (3,1,c3), (5,1,c5), (1019,1,c1019)]

private def c104061983 : Pratt := .node 104061983 5 [(2,1,.two), (23,1,c23), (37,1,c37), (61141,1,c61141)]

private def c1009 : Pratt := .node 1009 11 [(2,4,.two), (3,2,c3), (7,1,c7)]

private def c108025559 : Pratt := .node 108025559 11 [(2,1,.two), (199,1,c199), (269,1,c269), (1009,1,c1009)]

private def c36109 : Pratt := .node 36109 2 [(2,2,.two), (3,2,c3), (17,1,c17), (59,1,c59)]

private def c17332321 : Pratt := .node 17332321 7 [(2,5,.two), (3,1,c3), (5,1,c5), (36109,1,c36109)]

private def c103993927 : Pratt := .node 103993927 6 [(2,1,.two), (3,1,c3), (17332321,1,c17332321)]

private def c463 : Pratt := .node 463 3 [(2,1,.two), (3,1,c3), (7,1,c7), (11,1,c11)]

private def c571 : Pratt := .node 571 3 [(2,1,.two), (3,1,c3), (5,1,c5), (19,1,c19)]

private def c104162963 : Pratt := .node 104162963 2 [(2,1,.two), (197,1,c197), (463,1,c463), (571,1,c571)]

private def c229 : Pratt := .node 229 6 [(2,2,.two), (3,1,c3), (19,1,c19)]

private def c1577353 : Pratt := .node 1577353 10 [(2,3,.two), (3,1,c3), (7,1,c7), (41,1,c41), (229,1,c229)]

private def c104105299 : Pratt := .node 104105299 3 [(2,1,.two), (3,1,c3), (11,1,c11), (1577353,1,c1577353)]

private def c797 : Pratt := .node 797 2 [(2,2,.two), (199,1,c199)]

private def c128393 : Pratt := .node 128393 3 [(2,3,.two), (11,1,c11), (1459,1,c1459)]

private def c2251242863 : Pratt := .node 2251242863 7 [(2,1,.two), (11,1,c11), (797,1,c797), (128393,1,c128393)]

private def c3889 : Pratt := .node 3889 11 [(2,4,.two), (3,5,c3)]

private def c104162977 : Pratt := .node 104162977 5 [(2,5,.two), (3,3,c3), (31,1,c31), (3889,1,c3889)]

private def c26839 : Pratt := .node 26839 3 [(2,1,.two), (3,3,c3), (7,1,c7), (71,1,c71)]

private def c107357 : Pratt := .node 107357 2 [(2,2,.two), (26839,1,c26839)]

private def c104995147 : Pratt := .node 104995147 5 [(2,1,.two), (3,1,c3), (163,1,c163), (107357,1,c107357)]

private def c1609 : Pratt := .node 1609 7 [(2,3,.two), (3,1,c3), (67,1,c67)]

private def c4730461 : Pratt := .node 4730461 11 [(2,2,.two), (3,1,c3), (5,1,c5), (7,2,c7), (1609,1,c1609)]

private def c104070143 : Pratt := .node 104070143 5 [(2,1,.two), (11,1,c11), (4730461,1,c4730461)]

private def c10433 : Pratt := .node 10433 3 [(2,6,.two), (163,1,c163)]

private def c6510193 : Pratt := .node 6510193 5 [(2,4,.two), (3,1,c3), (13,1,c13), (10433,1,c10433)]

private def c104163089 : Pratt := .node 104163089 3 [(2,4,.two), (6510193,1,c6510193)]

private def c1193 : Pratt := .node 1193 3 [(2,3,.two), (149,1,c149)]

private def c104163217 : Pratt := .node 104163217 5 [(2,4,.two), (3,1,c3), (17,1,c17), (107,1,c107), (1193,1,c1193)]

private def c2083553 : Pratt := .node 2083553 3 [(2,5,.two), (65111,1,c65111)]

private def c104177651 : Pratt := .node 104177651 6 [(2,1,.two), (5,2,c5), (2083553,1,c2083553)]

private def c46229 : Pratt := .node 46229 2 [(2,2,.two), (7,1,c7), (13,1,c13), (127,1,c127)]

private def c369833 : Pratt := .node 369833 3 [(2,3,.two), (46229,1,c46229)]

private def c104292907 : Pratt := .node 104292907 2 [(2,1,.two), (3,1,c3), (47,1,c47), (369833,1,c369833)]

private def c104235269 : Pratt := .node 104235269 2 [(2,2,.two), (31,1,c31), (43,1,c43), (113,1,c113), (173,1,c173)]

private def c271279 : Pratt := .node 271279 3 [(2,1,.two), (3,2,c3), (7,1,c7), (2153,1,c2153)]

private def c6510697 : Pratt := .node 6510697 5 [(2,3,.two), (3,1,c3), (271279,1,c271279)]

private def c104171153 : Pratt := .node 104171153 3 [(2,4,.two), (6510697,1,c6510697)]

private def c1373 : Pratt := .node 1373 2 [(2,2,.two), (7,3,c7)]

private def c19709 : Pratt := .node 19709 2 [(2,2,.two), (13,1,c13), (379,1,c379)]

private def c108241829 : Pratt := .node 108241829 2 [(2,2,.two), (1373,1,c1373), (19709,1,c19709)]

private def c263 : Pratt := .node 263 5 [(2,1,.two), (131,1,c131)]

private def c5261 : Pratt := .node 5261 2 [(2,2,.two), (5,1,c5), (263,1,c263)]

private def c22639 : Pratt := .node 22639 6 [(2,1,.two), (3,1,c3), (7,3,c7), (11,1,c11)]

private def c238207559 : Pratt := .node 238207559 7 [(2,1,.two), (5261,1,c5261), (22639,1,c22639)]

private def c4637 : Pratt := .node 4637 2 [(2,2,.two), (19,1,c19), (61,1,c61)]

private def c27823 : Pratt := .node 27823 6 [(2,1,.two), (3,1,c3), (4637,1,c4637)]

private def c104336251 : Pratt := .node 104336251 10 [(2,1,.two), (3,1,c3), (5,4,c5), (27823,1,c27823)]

private def c12697 : Pratt := .node 12697 7 [(2,3,.two), (3,1,c3), (23,2,c23)]

private def c104293159 : Pratt := .node 104293159 11 [(2,1,.two), (3,1,c3), (37,2,c37), (12697,1,c12697)]

private def c2803 : Pratt := .node 2803 2 [(2,1,.two), (3,1,c3), (467,1,c467)]

private def c67273 : Pratt := .node 67273 7 [(2,3,.two), (3,1,c3), (2803,1,c2803)]

private def c54401 : Pratt := .node 54401 3 [(2,7,.two), (5,2,c5), (17,1,c17)]

private def c108803 : Pratt := .node 108803 2 [(2,1,.two), (54401,1,c54401)]

private def c2533081 : Pratt := .node 2533081 7 [(2,3,.two), (3,1,c3), (5,1,c5), (11,1,c11), (19,1,c19), (101,1,c101)]

private def c322587865351 : Pratt := .node 322587865351 6 [(2,1,.two), (3,2,c3), (5,2,c5), (283,1,c283), (2533081,1,c2533081)]

private def c70197055027569707 : Pratt := .node 70197055027569707 2 [(2,1,.two), (108803,1,c108803), (322587865351,1,c322587865351)]

private def c9444732965739393798023 : Pratt := .node 9444732965739393798023 5 [(2,1,.two), (67273,1,c67273), (70197055027569707,1,c70197055027569707)]

private def c4783 : Pratt := .node 4783 6 [(2,1,.two), (3,1,c3), (797,1,c797)]

private def c104336363 : Pratt := .node 104336363 2 [(2,1,.two), (13,1,c13), (839,1,c839), (4783,1,c4783)]

private def c20887 : Pratt := .node 20887 3 [(2,1,.two), (3,1,c3), (59,2,c59)]

private def c26066977 : Pratt := .node 26066977 5 [(2,5,.two), (3,1,c3), (13,1,c13), (20887,1,c20887)]

private def c104267909 : Pratt := .node 104267909 2 [(2,2,.two), (26066977,1,c26066977)]

private def c567673 : Pratt := .node 567673 10 [(2,3,.two), (3,1,c3), (7,1,c7), (31,1,c31), (109,1,c109)]

private def c104451833 : Pratt := .node 104451833 3 [(2,3,.two), (23,1,c23), (567673,1,c567673)]

private def c178757 : Pratt := .node 178757 2 [(2,2,.two), (23,1,c23), (29,1,c29), (67,1,c67)]

private def c104394089 : Pratt := .node 104394089 3 [(2,3,.two), (73,1,c73), (178757,1,c178757)]

private def c102967 : Pratt := .node 102967 3 [(2,1,.two), (3,1,c3), (131,2,c131)]

private def c104408539 : Pratt := .node 104408539 3 [(2,1,.two), (3,1,c3), (13,2,c13), (102967,1,c102967)]

private def c424601 : Pratt := .node 424601 3 [(2,3,.two), (5,2,c5), (11,1,c11), (193,1,c193)]

private def c104451847 : Pratt := .node 104451847 3 [(2,1,.two), (3,1,c3), (41,1,c41), (424601,1,c424601)]

private def c348221 : Pratt := .node 348221 3 [(2,2,.two), (5,1,c5), (23,1,c23), (757,1,c757)]

private def c104466301 : Pratt := .node 104466301 10 [(2,2,.two), (3,1,c3), (5,2,c5), (348221,1,c348221)]

private def c773 : Pratt := .node 773 2 [(2,2,.two), (193,1,c193)]

private def c1877 : Pratt := .node 1877 2 [(2,2,.two), (7,1,c7), (67,1,c67)]

private def c26116579 : Pratt := .node 26116579 2 [(2,1,.two), (3,2,c3), (773,1,c773), (1877,1,c1877)]

private def c104466317 : Pratt := .node 104466317 2 [(2,2,.two), (26116579,1,c26116579)]

private def c129593 : Pratt := .node 129593 3 [(2,3,.two), (97,1,c97), (167,1,c167)]

private def c104451959 : Pratt := .node 104451959 23 [(2,1,.two), (13,1,c13), (31,1,c31), (129593,1,c129593)]

private def c105327037 : Pratt := .node 105327037 2 [(2,2,.two), (3,2,c3), (17,1,c17), (59,1,c59), (2917,1,c2917)]

private def c21187 : Pratt := .node 21187 2 [(2,1,.two), (3,2,c3), (11,1,c11), (107,1,c107)]

private def c641033873 : Pratt := .node 641033873 3 [(2,4,.two), (31,1,c31), (61,1,c61), (21187,1,c21187)]

private def c2129 : Pratt := .node 2129 3 [(2,4,.two), (7,1,c7), (19,1,c19)]

private def c4259 : Pratt := .node 4259 2 [(2,1,.two), (2129,1,c2129)]

private def c51109 : Pratt := .node 51109 10 [(2,2,.two), (3,1,c3), (4259,1,c4259)]

private def c104466797 : Pratt := .node 104466797 2 [(2,2,.two), (7,1,c7), (73,1,c73), (51109,1,c51109)]

private def c307 : Pratt := .node 307 5 [(2,1,.two), (3,2,c3), (17,1,c17)]

private def c185429 : Pratt := .node 185429 2 [(2,2,.two), (151,1,c151), (307,1,c307)]

private def c104581957 : Pratt := .node 104581957 2 [(2,2,.two), (3,1,c3), (47,1,c47), (185429,1,c185429)]

private def c739 : Pratt := .node 739 3 [(2,1,.two), (3,2,c3), (41,1,c41)]

private def c2957 : Pratt := .node 2957 2 [(2,2,.two), (739,1,c739)]

private def c52220621 : Pratt := .node 52220621 2 [(2,2,.two), (5,1,c5), (883,1,c883), (2957,1,c2957)]

private def c104441243 : Pratt := .node 104441243 2 [(2,1,.two), (52220621,1,c52220621)]

private def c907 : Pratt := .node 907 2 [(2,1,.two), (3,1,c3), (151,1,c151)]

private def c5443 : Pratt := .node 5443 2 [(2,1,.two), (3,1,c3), (907,1,c907)]

private def c104625347 : Pratt := .node 104625347 2 [(2,1,.two), (7,1,c7), (1373,1,c1373), (5443,1,c5443)]

private def c1861 : Pratt := .node 1861 2 [(2,2,.two), (3,1,c3), (5,1,c5), (31,1,c31)]

private def c2311363 : Pratt := .node 2311363 2 [(2,1,.two), (3,3,c3), (23,1,c23), (1861,1,c1861)]

private def c787 : Pratt := .node 787 2 [(2,1,.two), (3,1,c3), (131,1,c131)]

private def c77369 : Pratt := .node 77369 3 [(2,3,.two), (19,1,c19), (509,1,c509)]

private def c121778807 : Pratt := .node 121778807 5 [(2,1,.two), (787,1,c787), (77369,1,c77369)]

private def c562950057367883 : Pratt := .node 562950057367883 2 [(2,1,.two), (2311363,1,c2311363), (121778807,1,c121778807)]

private def c7937 : Pratt := .node 7937 3 [(2,8,.two), (31,1,c31)]

private def c104482669 : Pratt := .node 104482669 6 [(2,2,.two), (3,1,c3), (1097,1,c1097), (7937,1,c7937)]

private def c3539 : Pratt := .node 3539 2 [(2,1,.two), (29,1,c29), (61,1,c61)]

private def c104513749 : Pratt := .node 104513749 6 [(2,2,.two), (3,1,c3), (23,1,c23), (107,1,c107), (3539,1,c3539)]

private def c353293 : Pratt := .node 353293 5 [(2,2,.two), (3,1,c3), (59,1,c59), (499,1,c499)]

private def c7963 : Pratt := .node 7963 5 [(2,1,.two), (3,1,c3), (1327,1,c1327)]

private def c31963483 : Pratt := .node 31963483 14 [(2,1,.two), (3,2,c3), (223,1,c223), (7963,1,c7963)]

private def c7305791 : Pratt := .node 7305791 11 [(2,1,.two), (5,1,c5), (41,1,c41), (103,1,c103), (173,1,c173)]

private def c2498580523 : Pratt := .node 2498580523 5 [(2,1,.two), (3,2,c3), (19,1,c19), (7305791,1,c7305791)]

private def c8120386699751 : Pratt := .node 8120386699751 7 [(2,1,.two), (5,3,c5), (13,1,c13), (2498580523,1,c2498580523)]

private def c4951760157141521099699867527 : Pratt := .node 4951760157141521099699867527 3 [(2,1,.two), (3,3,c3), (353293,1,c353293), (31963483,1,c31963483), (8120386699751,1,c8120386699751)]

private def c211 : Pratt := .node 211 2 [(2,1,.two), (3,1,c3), (5,1,c5), (7,1,c7)]

private def c252383 : Pratt := .node 252383 5 [(2,1,.two), (13,1,c13), (17,1,c17), (571,1,c571)]

private def c106505627 : Pratt := .node 106505627 2 [(2,1,.two), (211,1,c211), (252383,1,c252383)]

private def c2003 : Pratt := .node 2003 5 [(2,1,.two), (7,1,c7), (11,1,c11), (13,1,c13)]

private def c4007 : Pratt := .node 4007 5 [(2,1,.two), (2003,1,c2003)]

private def c24043 : Pratt := .node 24043 2 [(2,1,.two), (3,1,c3), (4007,1,c4007)]

private def c104683223 : Pratt := .node 104683223 5 [(2,1,.two), (7,1,c7), (311,1,c311), (24043,1,c24043)]

private def c104625601 : Pratt := .node 104625601 7 [(2,6,.two), (3,1,c3), (5,2,c5), (71,1,c71), (307,1,c307)]

private def c1046977 : Pratt := .node 1046977 11 [(2,6,.two), (3,1,c3), (7,1,c7), (19,1,c19), (41,1,c41)]

private def c104697701 : Pratt := .node 104697701 2 [(2,2,.two), (5,2,c5), (1046977,1,c1046977)]

private def c13094447 : Pratt := .node 13094447 5 [(2,1,.two), (43,1,c43), (107,1,c107), (1423,1,c1423)]

private def c104755577 : Pratt := .node 104755577 3 [(2,3,.two), (13094447,1,c13094447)]

private def c17459263 : Pratt := .node 17459263 5 [(2,1,.two), (3,2,c3), (31,1,c31), (67,1,c67), (467,1,c467)]

private def c104755579 : Pratt := .node 104755579 2 [(2,1,.two), (3,1,c3), (17459263,1,c17459263)]

private def c22111 : Pratt := .node 22111 6 [(2,1,.two), (3,1,c3), (5,1,c5), (11,1,c11), (67,1,c67)]

private def c486443 : Pratt := .node 486443 2 [(2,1,.two), (11,1,c11), (22111,1,c22111)]

private def c972887 : Pratt := .node 972887 5 [(2,1,.two), (486443,1,c486443)]

private def c112854893 : Pratt := .node 112854893 2 [(2,2,.two), (29,1,c29), (972887,1,c972887)]

private def c1217 : Pratt := .node 1217 3 [(2,6,.two), (19,1,c19)]

private def c58417 : Pratt := .node 58417 5 [(2,4,.two), (3,1,c3), (1217,1,c1217)]

private def c233669 : Pratt := .node 233669 2 [(2,2,.two), (58417,1,c58417)]

private def c7477409 : Pratt := .node 7477409 3 [(2,5,.two), (233669,1,c233669)]

private def c104683727 : Pratt := .node 104683727 5 [(2,1,.two), (7,1,c7), (7477409,1,c7477409)]

private def c447859 : Pratt := .node 447859 2 [(2,1,.two), (3,2,c3), (139,1,c139), (179,1,c179)]

private def c104799007 : Pratt := .node 104799007 10 [(2,1,.two), (3,2,c3), (13,1,c13), (447859,1,c447859)]

private def c5171 : Pratt := .node 5171 2 [(2,1,.two), (5,1,c5), (11,1,c11), (47,1,c47)]

private def c1178150299 : Pratt := .node 1178150299 2 [(2,1,.two), (3,1,c3), (13,1,c13), (23,1,c23), (127,1,c127), (5171,1,c5171)]

private def c1237 : Pratt := .node 1237 2 [(2,2,.two), (3,1,c3), (103,1,c103)]

private def c104687311 : Pratt := .node 104687311 11 [(2,1,.two), (3,1,c3), (5,1,c5), (7,1,c7), (13,1,c13), (31,1,c31), (1237,1,c1237)]

private def c104813497 : Pratt := .node 104813497 10 [(2,3,.two), (3,2,c3), (929,1,c929), (1567,1,c1567)]

private def c54647 : Pratt := .node 54647 5 [(2,1,.two), (89,1,c89), (307,1,c307)]

private def c160334299 : Pratt := .node 160334299 2 [(2,1,.two), (3,2,c3), (163,1,c163), (54647,1,c54647)]

private def c641337197 : Pratt := .node 641337197 2 [(2,2,.two), (160334299,1,c160334299)]

private def c104799131 : Pratt := .node 104799131 6 [(2,1,.two), (5,1,c5), (127,1,c127), (179,1,c179), (461,1,c461)]

private def c5381 : Pratt := .node 5381 3 [(2,2,.two), (5,1,c5), (269,1,c269)]

private def c333623 : Pratt := .node 333623 5 [(2,1,.two), (31,1,c31), (5381,1,c5381)]

private def c104757623 : Pratt := .node 104757623 5 [(2,1,.two), (157,1,c157), (333623,1,c333623)]

private def c823 : Pratt := .node 823 3 [(2,1,.two), (3,1,c3), (137,1,c137)]

private def c4243 : Pratt := .node 4243 2 [(2,1,.two), (3,1,c3), (7,1,c7), (101,1,c101)]

private def c104759671 : Pratt := .node 104759671 6 [(2,1,.two), (3,1,c3), (5,1,c5), (823,1,c823), (4243,1,c4243)]

private def c4391 : Pratt := .node 4391 14 [(2,1,.two), (5,1,c5), (439,1,c439)]

private def c8783 : Pratt := .node 8783 5 [(2,1,.two), (4391,1,c4391)]

private def c737773 : Pratt := .node 737773 2 [(2,2,.two), (3,1,c3), (7,1,c7), (8783,1,c8783)]

private def c104763767 : Pratt := .node 104763767 5 [(2,1,.two), (71,1,c71), (737773,1,c737773)]

private def c15622933 : Pratt := .node 15622933 5 [(2,2,.two), (3,1,c3), (13,1,c13), (17,1,c17), (43,1,c43), (137,1,c137)]

private def c34464190199 : Pratt := .node 34464190199 17 [(2,1,.two), (1103,1,c1103), (15622933,1,c15622933)]

private def c26227 : Pratt := .node 26227 3 [(2,1,.two), (3,2,c3), (31,1,c31), (47,1,c47)]

private def c17467183 : Pratt := .node 17467183 5 [(2,1,.two), (3,2,c3), (37,1,c37), (26227,1,c26227)]

private def c104803099 : Pratt := .node 104803099 2 [(2,1,.two), (3,1,c3), (17467183,1,c17467183)]

private def c122497 : Pratt := .node 122497 15 [(2,7,.two), (3,1,c3), (11,1,c11), (29,1,c29)]

private def c104857433 : Pratt := .node 104857433 3 [(2,3,.two), (107,1,c107), (122497,1,c122497)]

private def c401 : Pratt := .node 401 3 [(2,4,.two), (5,2,c5)]

private def c3209 : Pratt := .node 3209 3 [(2,3,.two), (401,1,c401)]

private def c104972809 : Pratt := .node 104972809 26 [(2,3,.two), (3,1,c3), (29,1,c29), (47,1,c47), (3209,1,c3209)]

private def c13107371 : Pratt := .node 13107371 2 [(2,1,.two), (5,1,c5), (719,1,c719), (1823,1,c1823)]

private def c104858969 : Pratt := .node 104858969 3 [(2,3,.two), (13107371,1,c13107371)]

private def c104987303 : Pratt := .node 104987303 5 [(2,1,.two), (7,2,c7), (709,1,c709), (1511,1,c1511)]

private def c104879017 : Pratt := .node 104879017 5 [(2,3,.two), (3,3,c3), (11,1,c11), (37,1,c37), (1193,1,c1193)]

private def c971 : Pratt := .node 971 6 [(2,1,.two), (5,1,c5), (97,1,c97)]

private def c53426363 : Pratt := .node 53426363 2 [(2,1,.two), (11,1,c11), (41,1,c41), (61,1,c61), (971,1,c971)]

private def c106852727 : Pratt := .node 106852727 5 [(2,1,.two), (53426363,1,c53426363)]

private def c73141 : Pratt := .node 73141 7 [(2,2,.two), (3,1,c3), (5,1,c5), (23,1,c23), (53,1,c53)]

private def c438847 : Pratt := .node 438847 3 [(2,1,.two), (3,1,c3), (73141,1,c73141)]

private def c10532329 : Pratt := .node 10532329 7 [(2,3,.two), (3,1,c3), (438847,1,c438847)]

private def c105323291 : Pratt := .node 105323291 6 [(2,1,.two), (5,1,c5), (10532329,1,c10532329)]

private def c48091 : Pratt := .node 48091 7 [(2,1,.two), (3,1,c3), (5,1,c5), (7,1,c7), (229,1,c229)]

private def c2500733 : Pratt := .node 2500733 2 [(2,2,.two), (13,1,c13), (48091,1,c48091)]

private def c105030787 : Pratt := .node 105030787 2 [(2,1,.two), (3,1,c3), (7,1,c7), (2500733,1,c2500733)]

private def c659 : Pratt := .node 659 2 [(2,1,.two), (7,1,c7), (47,1,c47)]

private def c11863 : Pratt := .node 11863 3 [(2,1,.two), (3,2,c3), (659,1,c659)]

private def c104987551 : Pratt := .node 104987551 3 [(2,1,.two), (3,1,c3), (5,2,c5), (59,1,c59), (11863,1,c11863)]

private def c82889 : Pratt := .node 82889 3 [(2,3,.two), (13,1,c13), (797,1,c797)]

private def c105103253 : Pratt := .node 105103253 2 [(2,2,.two), (317,1,c317), (82889,1,c82889)]

private def c105030899 : Pratt := .node 105030899 6 [(2,1,.two), (7,1,c7), (19,1,c19), (61,1,c61), (6473,1,c6473)]

private def c45233 : Pratt := .node 45233 3 [(2,4,.two), (11,1,c11), (257,1,c257)]

private def c105031027 : Pratt := .node 105031027 2 [(2,1,.two), (3,3,c3), (43,1,c43), (45233,1,c45233)]

private def c1319 : Pratt := .node 1319 13 [(2,1,.two), (659,1,c659)]

private def c121590697 : Pratt := .node 121590697 5 [(2,3,.two), (3,1,c3), (23,1,c23), (167,1,c167), (1319,1,c1319)]

private def c62423 : Pratt := .node 62423 5 [(2,1,.two), (23,2,c23), (59,1,c59)]

private def c104995487 : Pratt := .node 104995487 5 [(2,1,.two), (29,2,c29), (62423,1,c62423)]

private def c345547 : Pratt := .node 345547 3 [(2,1,.two), (3,7,c3), (79,1,c79)]

private def c105046289 : Pratt := .node 105046289 3 [(2,4,.two), (19,1,c19), (345547,1,c345547)]

private def c161201 : Pratt := .node 161201 3 [(2,4,.two), (5,2,c5), (13,1,c13), (31,1,c31)]

private def c322403 : Pratt := .node 322403 2 [(2,1,.two), (161201,1,c161201)]

private def c105103379 : Pratt := .node 105103379 2 [(2,1,.two), (163,1,c163), (322403,1,c322403)]

private def c1049 : Pratt := .node 1049 3 [(2,3,.two), (131,1,c131)]

private def c16699 : Pratt := .node 16699 3 [(2,1,.two), (3,1,c3), (11,2,c11), (23,1,c23)]

private def c105103507 : Pratt := .node 105103507 2 [(2,1,.two), (3,1,c3), (1049,1,c1049), (16699,1,c16699)]

private def c105234949 : Pratt := .node 105234949 10 [(2,2,.two), (3,2,c3), (7,2,c7), (13,2,c13), (353,1,c353)]

private def c105161317 : Pratt := .node 105161317 2 [(2,2,.two), (3,1,c3), (13,1,c13), (43,1,c43), (61,1,c61), (257,1,c257)]

private def c3181 : Pratt := .node 3181 7 [(2,2,.two), (3,1,c3), (5,1,c5), (53,1,c53)]

private def c1564186769 : Pratt := .node 1564186769 3 [(2,4,.two), (73,1,c73), (421,1,c421), (3181,1,c3181)]

private def c68824217837 : Pratt := .node 68824217837 2 [(2,2,.two), (11,1,c11), (1564186769,1,c1564186769)]

private def c641581 : Pratt := .node 641581 6 [(2,2,.two), (3,1,c3), (5,1,c5), (17,2,c17), (37,1,c37)]

private def c52609643 : Pratt := .node 52609643 2 [(2,1,.two), (41,1,c41), (641581,1,c641581)]

private def c105219287 : Pratt := .node 105219287 5 [(2,1,.two), (52609643,1,c52609643)]

private def c1119817 : Pratt := .node 1119817 5 [(2,3,.two), (3,2,c3), (103,1,c103), (151,1,c151)]

private def c105262799 : Pratt := .node 105262799 11 [(2,1,.two), (47,1,c47), (1119817,1,c1119817)]

private def c2549 : Pratt := .node 2549 2 [(2,2,.two), (7,2,c7), (13,1,c13)]

private def c5099 : Pratt := .node 5099 2 [(2,1,.two), (2549,1,c2549)]

private def c4414159 : Pratt := .node 4414159 7 [(2,1,.two), (3,2,c3), (7,1,c7), (53,1,c53), (661,1,c661)]

private def c17209 : Pratt := .node 17209 14 [(2,3,.two), (3,2,c3), (239,1,c239)]

private def c585107 : Pratt := .node 585107 2 [(2,1,.two), (17,1,c17), (17209,1,c17209)]

private def c22234067 : Pratt := .node 22234067 2 [(2,1,.two), (19,1,c19), (585107,1,c585107)]

private def c22397 : Pratt := .node 22397 2 [(2,2,.two), (11,1,c11), (509,1,c509)]

private def c47571229 : Pratt := .node 47571229 2 [(2,2,.two), (3,2,c3), (59,1,c59), (22397,1,c22397)]

private def c1237940039285380275003128477 : Pratt := .node 1237940039285380275003128477 2 [(2,2,.two), (13,1,c13), (5099,1,c5099), (4414159,1,c4414159), (22234067,1,c22234067), (47571229,1,c47571229)]

private def c1753417 : Pratt := .node 1753417 5 [(2,3,.two), (3,2,c3), (7,3,c7), (71,1,c71)]

private def c105205021 : Pratt := .node 105205021 2 [(2,2,.two), (3,1,c3), (5,1,c5), (1753417,1,c1753417)]

private def c105205277 : Pratt := .node 105205277 2 [(2,2,.two), (11,1,c11), (67,1,c67), (127,1,c127), (281,1,c281)]

private def c156749 : Pratt := .node 156749 2 [(2,2,.two), (149,1,c149), (263,1,c263)]

private def c3761977 : Pratt := .node 3761977 5 [(2,3,.two), (3,1,c3), (156749,1,c156749)]

private def c105335357 : Pratt := .node 105335357 2 [(2,2,.two), (7,1,c7), (3761977,1,c3761977)]

private def c1613 : Pratt := .node 1613 3 [(2,2,.two), (13,1,c13), (31,1,c31)]

private def c17555893 : Pratt := .node 17555893 5 [(2,2,.two), (3,1,c3), (907,1,c907), (1613,1,c1613)]

private def c105335359 : Pratt := .node 105335359 3 [(2,1,.two), (3,1,c3), (17555893,1,c17555893)]

private def c2707 : Pratt := .node 2707 2 [(2,1,.two), (3,1,c3), (11,1,c11), (41,1,c41)]

private def c105194021 : Pratt := .node 105194021 3 [(2,2,.two), (5,1,c5), (29,1,c29), (67,1,c67), (2707,1,c2707)]

private def c55733 : Pratt := .node 55733 2 [(2,2,.two), (13933,1,c13933)]

private def c105335371 : Pratt := .node 105335371 3 [(2,1,.two), (3,3,c3), (5,1,c5), (7,1,c7), (55733,1,c55733)]

private def c47059 : Pratt := .node 47059 2 [(2,1,.two), (3,1,c3), (11,1,c11), (23,1,c23), (31,1,c31)]

private def c107200403 : Pratt := .node 107200403 5 [(2,1,.two), (17,1,c17), (67,1,c67), (47059,1,c47059)]

private def c599 : Pratt := .node 599 7 [(2,1,.two), (13,1,c13), (23,1,c23)]

private def c549860670809 : Pratt := .node 549860670809 3 [(2,3,.two), (227,1,c227), (499,1,c499), (599,1,c599), (1013,1,c1013)]

private def c7121 : Pratt := .node 7121 3 [(2,4,.two), (5,1,c5), (89,1,c89)]

private def c42727 : Pratt := .node 42727 3 [(2,1,.two), (3,1,c3), (7121,1,c7121)]

private def c6579959 : Pratt := .node 6579959 7 [(2,1,.two), (7,1,c7), (11,1,c11), (42727,1,c42727)]

private def c13159919 : Pratt := .node 13159919 11 [(2,1,.two), (6579959,1,c6579959)]

private def c105279353 : Pratt := .node 105279353 3 [(2,3,.two), (13159919,1,c13159919)]

private def c3581 : Pratt := .node 3581 2 [(2,2,.two), (5,1,c5), (179,1,c179)]

private def c105281401 : Pratt := .node 105281401 23 [(2,3,.two), (3,1,c3), (5,2,c5), (7,2,c7), (3581,1,c3581)]

private def c247603 : Pratt := .node 247603 2 [(2,1,.two), (3,1,c3), (29,1,c29), (1423,1,c1423)]

private def c69328841 : Pratt := .node 69328841 3 [(2,3,.two), (5,1,c5), (7,1,c7), (247603,1,c247603)]

private def c138657683 : Pratt := .node 138657683 2 [(2,1,.two), (69328841,1,c69328841)]

private def c1021 : Pratt := .node 1021 10 [(2,2,.two), (3,1,c3), (5,1,c5), (17,1,c17)]

private def c4297 : Pratt := .node 4297 5 [(2,3,.two), (3,1,c3), (179,1,c179)]

private def c105293689 : Pratt := .node 105293689 22 [(2,3,.two), (3,1,c3), (1021,1,c1021), (4297,1,c4297)]

private def c4388539 : Pratt := .node 4388539 2 [(2,1,.two), (3,1,c3), (7,2,c7), (11,1,c11), (23,1,c23), (59,1,c59)]

private def c105324937 : Pratt := .node 105324937 5 [(2,3,.two), (3,1,c3), (4388539,1,c4388539)]

private def c977 : Pratt := .node 977 3 [(2,4,.two), (61,1,c61)]

private def c1499 : Pratt := .node 1499 2 [(2,1,.two), (7,1,c7), (107,1,c107)]

private def c17989 : Pratt := .node 17989 2 [(2,2,.two), (3,1,c3), (1499,1,c1499)]

private def c105451519 : Pratt := .node 105451519 6 [(2,1,.two), (3,1,c3), (977,1,c977), (17989,1,c17989)]

private def c5659 : Pratt := .node 5659 2 [(2,1,.two), (3,1,c3), (23,1,c23), (41,1,c41)]

private def c105495079 : Pratt := .node 105495079 6 [(2,1,.two), (3,1,c3), (13,1,c13), (239,1,c239), (5659,1,c5659)]

private def c105495083 : Pratt := .node 105495083 2 [(2,1,.two), (7,1,c7), (11,1,c11), (43,1,c43), (89,1,c89), (179,1,c179)]

private def c26359309 : Pratt := .node 26359309 2 [(2,2,.two), (3,2,c3), (19,1,c19), (89,1,c89), (433,1,c433)]

private def c105437237 : Pratt := .node 105437237 2 [(2,2,.two), (26359309,1,c26359309)]

private def c105509617 : Pratt := .node 105509617 5 [(2,4,.two), (3,1,c3), (17,1,c17), (31,1,c31), (43,1,c43), (97,1,c97)]

private def c37511 : Pratt := .node 37511 11 [(2,1,.two), (5,1,c5), (11,2,c11), (31,1,c31)]

private def c109457099 : Pratt := .node 109457099 2 [(2,1,.two), (1459,1,c1459), (37511,1,c37511)]

private def c115837 : Pratt := .node 115837 11 [(2,2,.two), (3,1,c3), (7,2,c7), (197,1,c197)]

private def c105411671 : Pratt := .node 105411671 7 [(2,1,.two), (5,1,c5), (7,1,c7), (13,1,c13), (115837,1,c115837)]

private def c14208239 : Pratt := .node 14208239 11 [(2,1,.two), (11,1,c11), (19,2,c19), (1789,1,c1789)]

private def c113665913 : Pratt := .node 113665913 3 [(2,3,.two), (14208239,1,c14208239)]

private def c105509857 : Pratt := .node 105509857 7 [(2,5,.two), (3,1,c3), (53,1,c53), (89,1,c89), (233,1,c233)]

private def c577 : Pratt := .node 577 5 [(2,6,.two), (3,2,c3)]

private def c467371 : Pratt := .node 467371 2 [(2,1,.two), (3,4,c3), (5,1,c5), (577,1,c577)]

private def c105625847 : Pratt := .node 105625847 5 [(2,1,.two), (113,1,c113), (467371,1,c467371)]

private def c1429 : Pratt := .node 1429 6 [(2,2,.two), (3,1,c3), (7,1,c7), (17,1,c17)]

private def c7411 : Pratt := .node 7411 2 [(2,1,.two), (3,1,c3), (5,1,c5), (13,1,c13), (19,1,c19)]

private def c105903191 : Pratt := .node 105903191 7 [(2,1,.two), (5,1,c5), (1429,1,c1429), (7411,1,c7411)]

private def c1109 : Pratt := .node 1109 2 [(2,2,.two), (277,1,c277)]

private def c105499171 : Pratt := .node 105499171 3 [(2,1,.two), (3,2,c3), (5,1,c5), (7,1,c7), (151,1,c151), (1109,1,c1109)]

private def c937 : Pratt := .node 937 5 [(2,3,.two), (3,2,c3), (13,1,c13)]

private def c105513697 : Pratt := .node 105513697 5 [(2,5,.two), (3,2,c3), (17,1,c17), (23,1,c23), (937,1,c937)]

private def c457 : Pratt := .node 457 13 [(2,3,.two), (3,1,c3), (19,1,c19)]

private def c105683993 : Pratt := .node 105683993 3 [(2,3,.two), (137,1,c137), (211,1,c211), (457,1,c457)]

private def c2797 : Pratt := .node 2797 2 [(2,2,.two), (3,1,c3), (233,1,c233)]

private def c105625909 : Pratt := .node 105625909 2 [(2,2,.two), (3,2,c3), (1049,1,c1049), (2797,1,c2797)]

private def c2777 : Pratt := .node 2777 3 [(2,3,.two), (347,1,c347)]

private def c105625973 : Pratt := .node 105625973 2 [(2,2,.two), (37,1,c37), (257,1,c257), (2777,1,c2777)]

private def c10557181 : Pratt := .node 10557181 11 [(2,2,.two), (3,2,c3), (5,1,c5), (89,1,c89), (659,1,c659)]

private def c105571811 : Pratt := .node 105571811 2 [(2,1,.two), (5,1,c5), (10557181,1,c10557181)]

private def c22637 : Pratt := .node 22637 2 [(2,2,.two), (5659,1,c5659)]

private def c105669517 : Pratt := .node 105669517 2 [(2,2,.two), (3,1,c3), (389,1,c389), (22637,1,c22637)]

private def c5419 : Pratt := .node 5419 3 [(2,1,.two), (3,2,c3), (7,1,c7), (43,1,c43)]

private def c73611697 : Pratt := .node 73611697 5 [(2,4,.two), (3,1,c3), (283,1,c283), (5419,1,c5419)]

private def c4398151672357 : Pratt := .node 4398151672357 2 [(2,2,.two), (3,1,c3), (13,1,c13), (383,1,c383), (73611697,1,c73611697)]

private def c373501 : Pratt := .node 373501 2 [(2,2,.two), (3,2,c3), (5,3,c5), (83,1,c83)]

private def c129978349 : Pratt := .node 129978349 6 [(2,2,.two), (3,1,c3), (29,1,c29), (373501,1,c373501)]

private def c1099616832541 : Pratt := .node 1099616832541 2 [(2,2,.two), (3,2,c3), (5,1,c5), (47,1,c47), (129978349,1,c129978349)]

private def c1571 : Pratt := .node 1571 2 [(2,1,.two), (5,1,c5), (157,1,c157)]

private def c373828877 : Pratt := .node 373828877 2 [(2,2,.two), (19,1,c19), (31,1,c31), (101,1,c101), (1571,1,c1571)]

private def c26446447 : Pratt := .node 26446447 3 [(2,1,.two), (3,3,c3), (13,1,c13), (101,1,c101), (373,1,c373)]

private def c105785789 : Pratt := .node 105785789 2 [(2,2,.two), (26446447,1,c26446447)]

private def c1427 : Pratt := .node 1427 2 [(2,1,.two), (23,1,c23), (31,1,c31)]

private def c106077473 : Pratt := .node 106077473 3 [(2,5,.two), (23,1,c23), (101,1,c101), (1427,1,c1427)]

private def c154753 : Pratt := .node 154753 5 [(2,7,.two), (3,1,c3), (13,1,c13), (31,1,c31)]

private def c113898209 : Pratt := .node 113898209 3 [(2,5,.two), (23,1,c23), (154753,1,c154753)]

private def c3637 : Pratt := .node 3637 2 [(2,2,.two), (3,2,c3), (101,1,c101)]

private def c14549 : Pratt := .node 14549 2 [(2,2,.two), (3637,1,c3637)]

private def c5877797 : Pratt := .node 5877797 2 [(2,2,.two), (101,1,c101), (14549,1,c14549)]

private def c105800347 : Pratt := .node 105800347 2 [(2,1,.two), (3,2,c3), (5877797,1,c5877797)]

private def c25237 : Pratt := .node 25237 2 [(2,2,.two), (3,2,c3), (701,1,c701)]

private def c105843979 : Pratt := .node 105843979 3 [(2,1,.two), (3,2,c3), (233,1,c233), (25237,1,c25237)]

private def c105743177 : Pratt := .node 105743177 3 [(2,3,.two), (7,2,c7), (11,1,c11), (137,1,c137), (179,1,c179)]

private def c17621951 : Pratt := .node 17621951 7 [(2,1,.two), (5,2,c5), (31,1,c31), (11369,1,c11369)]

private def c105731707 : Pratt := .node 105731707 2 [(2,1,.two), (3,1,c3), (17621951,1,c17621951)]

private def c863 : Pratt := .node 863 5 [(2,1,.two), (431,1,c431)]

private def c5113 : Pratt := .node 5113 19 [(2,3,.two), (3,2,c3), (71,1,c71)]

private def c61357 : Pratt := .node 61357 6 [(2,2,.two), (3,1,c3), (5113,1,c5113)]

private def c105902183 : Pratt := .node 105902183 5 [(2,1,.two), (863,1,c863), (61357,1,c61357)]

private def c1783 : Pratt := .node 1783 10 [(2,1,.two), (3,4,c3), (11,1,c11)]

private def c4951 : Pratt := .node 4951 6 [(2,1,.two), (3,2,c3), (5,2,c5), (11,1,c11)]

private def c105931597 : Pratt := .node 105931597 2 [(2,2,.two), (3,1,c3), (1783,1,c1783), (4951,1,c4951)]

private def c801959 : Pratt := .node 801959 7 [(2,1,.two), (17,1,c17), (103,1,c103), (229,1,c229)]

private def c105858589 : Pratt := .node 105858589 2 [(2,2,.two), (3,1,c3), (11,1,c11), (801959,1,c801959)]

private def c1433 : Pratt := .node 1433 3 [(2,3,.two), (179,1,c179)]

private def c1392877 : Pratt := .node 1392877 2 [(2,2,.two), (3,5,c3), (1433,1,c1433)]

private def c105858653 : Pratt := .node 105858653 2 [(2,2,.two), (19,1,c19), (1392877,1,c1392877)]

private def c1471 : Pratt := .node 1471 6 [(2,1,.two), (3,1,c3), (5,1,c5), (7,2,c7)]

private def c23537 : Pratt := .node 23537 3 [(2,4,.two), (1471,1,c1471)]

private def c423667 : Pratt := .node 423667 2 [(2,1,.two), (3,2,c3), (23537,1,c23537)]

private def c105916751 : Pratt := .node 105916751 13 [(2,1,.two), (5,3,c5), (423667,1,c423667)]

private def c6067 : Pratt := .node 6067 2 [(2,1,.two), (3,2,c3), (337,1,c337)]

private def c2645213 : Pratt := .node 2645213 2 [(2,2,.two), (109,1,c109), (6067,1,c6067)]

private def c52904261 : Pratt := .node 52904261 3 [(2,2,.two), (5,1,c5), (2645213,1,c2645213)]

private def c105808523 : Pratt := .node 105808523 2 [(2,1,.two), (52904261,1,c52904261)]

private def c53604979 : Pratt := .node 53604979 2 [(2,1,.two), (3,1,c3), (7,1,c7), (17,1,c17), (193,1,c193), (389,1,c389)]

private def c1179309539 : Pratt := .node 1179309539 2 [(2,1,.two), (11,1,c11), (53604979,1,c53604979)]

private def c20431 : Pratt := .node 20431 3 [(2,1,.two), (3,2,c3), (5,1,c5), (227,1,c227)]

private def c204311 : Pratt := .node 204311 14 [(2,1,.two), (5,1,c5), (20431,1,c20431)]

private def c105833099 : Pratt := .node 105833099 6 [(2,1,.two), (7,1,c7), (37,1,c37), (204311,1,c204311)]

private def c7561 : Pratt := .node 7561 13 [(2,3,.two), (3,3,c3), (5,1,c5), (7,1,c7)]

private def c105974977 : Pratt := .node 105974977 7 [(2,6,.two), (3,1,c3), (73,1,c73), (7561,1,c7561)]

private def c8539 : Pratt := .node 8539 2 [(2,1,.two), (3,1,c3), (1423,1,c1423)]

private def c52958879 : Pratt := .node 52958879 7 [(2,1,.two), (7,1,c7), (443,1,c443), (8539,1,c8539)]

private def c105917759 : Pratt := .node 105917759 17 [(2,1,.two), (52958879,1,c52958879)]

private def c8429 : Pratt := .node 8429 2 [(2,2,.two), (7,2,c7), (43,1,c43)]

private def c2200289303 : Pratt := .node 2200289303 5 [(2,1,.two), (47,1,c47), (2777,1,c2777), (8429,1,c8429)]

private def c4400578607 : Pratt := .node 4400578607 5 [(2,1,.two), (2200289303,1,c2200289303)]

private def c327263 : Pratt := .node 327263 10 [(2,1,.two), (13,1,c13), (41,1,c41), (307,1,c307)]

private def c17672203 : Pratt := .node 17672203 2 [(2,1,.two), (3,3,c3), (327263,1,c327263)]

private def c106033219 : Pratt := .node 106033219 2 [(2,1,.two), (3,1,c3), (17672203,1,c17672203)]

private def c1964387 : Pratt := .node 1964387 2 [(2,1,.two), (421,1,c421), (2333,1,c2333)]

private def c106076899 : Pratt := .node 106076899 3 [(2,1,.two), (3,3,c3), (1964387,1,c1964387)]

private def c3783391 : Pratt := .node 3783391 12 [(2,1,.two), (3,1,c3), (5,1,c5), (13,1,c13), (89,1,c89), (109,1,c109)]

private def c105934949 : Pratt := .node 105934949 2 [(2,2,.two), (7,1,c7), (3783391,1,c3783391)]

private def c106033331 : Pratt := .node 106033331 2 [(2,1,.two), (5,1,c5), (13,1,c13), (31,1,c31), (83,1,c83), (317,1,c317)]

private def c8461 : Pratt := .node 8461 6 [(2,2,.two), (3,2,c3), (5,1,c5), (47,1,c47)]

private def c106033253 : Pratt := .node 106033253 2 [(2,2,.two), (13,1,c13), (241,1,c241), (8461,1,c8461)]

private def c105983153 : Pratt := .node 105983153 3 [(2,4,.two), (11,1,c11), (73,2,c73), (113,1,c113)]

private def c179089 : Pratt := .node 179089 17 [(2,4,.two), (3,1,c3), (7,1,c7), (13,1,c13), (41,1,c41)]

private def c106020689 : Pratt := .node 106020689 3 [(2,4,.two), (37,1,c37), (179089,1,c179089)]

private def c154081 : Pratt := .node 154081 19 [(2,5,.two), (3,2,c3), (5,1,c5), (107,1,c107)]

private def c106007729 : Pratt := .node 106007729 3 [(2,4,.two), (43,1,c43), (154081,1,c154081)]

private def c26548363 : Pratt := .node 26548363 3 [(2,1,.two), (3,2,c3), (911,1,c911), (1619,1,c1619)]

private def c106193453 : Pratt := .node 106193453 2 [(2,2,.two), (26548363,1,c26548363)]

private def c19237 : Pratt := .node 19237 2 [(2,2,.two), (3,1,c3), (7,1,c7), (229,1,c229)]

private def c106149767 : Pratt := .node 106149767 5 [(2,1,.two), (31,1,c31), (89,1,c89), (19237,1,c19237)]

private def c106499249 : Pratt := .node 106499249 3 [(2,4,.two), (59,1,c59), (101,1,c101), (1117,1,c1117)]

private def c21481 : Pratt := .node 21481 13 [(2,3,.two), (3,1,c3), (5,1,c5), (179,1,c179)]

private def c214811 : Pratt := .node 214811 2 [(2,1,.two), (5,1,c5), (21481,1,c21481)]

private def c1718489 : Pratt := .node 1718489 3 [(2,3,.two), (214811,1,c214811)]

private def c642714887 : Pratt := .node 642714887 5 [(2,1,.two), (11,1,c11), (17,1,c17), (1718489,1,c1718489)]

private def c106251757 : Pratt := .node 106251757 2 [(2,2,.two), (3,1,c3), (13,1,c13), (31,1,c31), (127,1,c127), (173,1,c173)]

private def c991 : Pratt := .node 991 6 [(2,1,.two), (3,2,c3), (5,1,c5), (11,1,c11)]

private def c106193579 : Pratt := .node 106193579 2 [(2,1,.two), (131,1,c131), (409,1,c409), (991,1,c991)]

private def c3511 : Pratt := .node 3511 7 [(2,1,.two), (3,3,c3), (5,1,c5), (13,1,c13)]

private def c106193707 : Pratt := .node 106193707 5 [(2,1,.two), (3,1,c3), (71,2,c71), (3511,1,c3511)]

private def c811 : Pratt := .node 811 3 [(2,1,.two), (3,4,c3), (5,1,c5)]

private def c106193963 : Pratt := .node 106193963 2 [(2,1,.two), (7,1,c7), (47,1,c47), (199,1,c199), (811,1,c811)]

private def c541 : Pratt := .node 541 2 [(2,2,.two), (3,3,c3), (5,1,c5)]

private def c1363321 : Pratt := .node 1363321 13 [(2,3,.two), (3,2,c3), (5,1,c5), (7,1,c7), (541,1,c541)]

private def c106339039 : Pratt := .node 106339039 6 [(2,1,.two), (3,1,c3), (13,1,c13), (1363321,1,c1363321)]

private def c106166119 : Pratt := .node 106166119 3 [(2,1,.two), (3,1,c3), (911,1,c911), (19423,1,c19423)]

private def c106324661 : Pratt := .node 106324661 2 [(2,2,.two), (5,1,c5), (13,2,c13), (83,1,c83), (379,1,c379)]

private def c53184203 : Pratt := .node 53184203 2 [(2,1,.two), (29,1,c29), (503,1,c503), (1823,1,c1823)]

private def c106368407 : Pratt := .node 106368407 5 [(2,1,.two), (53184203,1,c53184203)]

private def c2531 : Pratt := .node 2531 2 [(2,1,.two), (5,1,c5), (11,1,c11), (23,1,c23)]

private def c106382993 : Pratt := .node 106382993 3 [(2,4,.two), (37,1,c37), (71,1,c71), (2531,1,c2531)]

private def c5477 : Pratt := .node 5477 2 [(2,2,.two), (37,2,c37)]

private def c106253801 : Pratt := .node 106253801 3 [(2,3,.two), (5,2,c5), (97,1,c97), (5477,1,c5477)]

private def c31231 : Pratt := .node 31231 6 [(2,1,.two), (3,2,c3), (5,1,c5), (347,1,c347)]

private def c53155163 : Pratt := .node 53155163 2 [(2,1,.two), (23,1,c23), (37,1,c37), (31231,1,c31231)]

private def c106310327 : Pratt := .node 106310327 5 [(2,1,.two), (53155163,1,c53155163)]

private def c17929 : Pratt := .node 17929 11 [(2,3,.two), (3,3,c3), (83,1,c83)]

private def c502013 : Pratt := .node 502013 2 [(2,2,.two), (7,1,c7), (17929,1,c17929)]

private def c106426757 : Pratt := .node 106426757 2 [(2,2,.two), (53,1,c53), (502013,1,c502013)]

private def c1627 : Pratt := .node 1627 3 [(2,1,.two), (3,1,c3), (271,1,c271)]

private def c32693 : Pratt := .node 32693 2 [(2,2,.two), (11,1,c11), (743,1,c743)]

private def c106383023 : Pratt := .node 106383023 5 [(2,1,.two), (1627,1,c1627), (32693,1,c32693)]

private def c108233 : Pratt := .node 108233 3 [(2,3,.two), (83,1,c83), (163,1,c163)]

private def c106717739 : Pratt := .node 106717739 2 [(2,1,.two), (17,1,c17), (29,1,c29), (108233,1,c108233)]

private def c60251 : Pratt := .node 60251 6 [(2,1,.two), (5,3,c5), (241,1,c241)]

private def c361507 : Pratt := .node 361507 2 [(2,1,.two), (3,1,c3), (60251,1,c60251)]

private def c122912381 : Pratt := .node 122912381 2 [(2,2,.two), (5,1,c5), (17,1,c17), (361507,1,c361507)]

private def c647 : Pratt := .node 647 5 [(2,1,.two), (17,1,c17), (19,1,c19)]

private def c12941 : Pratt := .node 12941 2 [(2,2,.two), (5,1,c5), (647,1,c647)]

private def c53213393 : Pratt := .node 53213393 3 [(2,4,.two), (257,1,c257), (12941,1,c12941)]

private def c106426787 : Pratt := .node 106426787 2 [(2,1,.two), (53213393,1,c53213393)]

private def c526651 : Pratt := .node 526651 2 [(2,1,.two), (3,1,c3), (5,2,c5), (3511,1,c3511)]

private def c106383503 : Pratt := .node 106383503 7 [(2,1,.two), (101,1,c101), (526651,1,c526651)]

private def c106499719 : Pratt := .node 106499719 3 [(2,1,.two), (3,3,c3), (13,1,c13), (211,1,c211), (719,1,c719)]

private def c3329 : Pratt := .node 3329 3 [(2,8,.two), (13,1,c13)]

private def c107300329 : Pratt := .node 107300329 7 [(2,3,.two), (3,1,c3), (17,1,c17), (79,1,c79), (3329,1,c3329)]

private def c10771 : Pratt := .node 10771 3 [(2,1,.two), (3,1,c3), (5,1,c5), (359,1,c359)]

private def c7211 : Pratt := .node 7211 2 [(2,1,.two), (5,1,c5), (7,1,c7), (103,1,c103)]

private def c249774619 : Pratt := .node 249774619 2 [(2,1,.two), (3,1,c3), (23,1,c23), (251,1,c251), (7211,1,c7211)]

private def c4503599733170827 : Pratt := .node 4503599733170827 3 [(2,1,.two), (3,3,c3), (31,1,c31), (10771,1,c10771), (249774619,1,c249774619)]

private def c7351 : Pratt := .node 7351 6 [(2,1,.two), (3,1,c3), (5,2,c5), (7,2,c7)]

private def c106427779 : Pratt := .node 106427779 2 [(2,1,.two), (3,1,c3), (19,1,c19), (127,1,c127), (7351,1,c7351)]

private def c1931 : Pratt := .node 1931 2 [(2,1,.two), (5,1,c5), (193,1,c193)]

private def c3863 : Pratt := .node 3863 5 [(2,1,.two), (1931,1,c1931)]

private def c54083 : Pratt := .node 54083 2 [(2,1,.two), (7,1,c7), (3863,1,c3863)]

private def c106543511 : Pratt := .node 106543511 7 [(2,1,.two), (5,1,c5), (197,1,c197), (54083,1,c54083)]

private def c106430851 : Pratt := .node 106430851 3 [(2,1,.two), (3,2,c3), (5,2,c5), (163,1,c163), (1451,1,c1451)]

private def c112687 : Pratt := .node 112687 5 [(2,1,.two), (3,1,c3), (7,1,c7), (2683,1,c2683)]

private def c106601903 : Pratt := .node 106601903 5 [(2,1,.two), (11,1,c11), (43,1,c43), (112687,1,c112687)]

private def c631 : Pratt := .node 631 3 [(2,1,.two), (3,2,c3), (5,1,c5), (7,1,c7)]

private def c84401 : Pratt := .node 84401 3 [(2,4,.two), (5,2,c5), (211,1,c211)]

private def c106514063 : Pratt := .node 106514063 5 [(2,1,.two), (631,1,c631), (84401,1,c84401)]

private def c10861 : Pratt := .node 10861 2 [(2,2,.two), (3,1,c3), (5,1,c5), (181,1,c181)]

private def c106459523 : Pratt := .node 106459523 2 [(2,1,.two), (13,2,c13), (29,1,c29), (10861,1,c10861)]

private def c2383 : Pratt := .node 2383 5 [(2,1,.two), (3,1,c3), (397,1,c397)]

private def c106558229 : Pratt := .node 106558229 2 [(2,2,.two), (7,1,c7), (1597,1,c1597), (2383,1,c2383)]

private def c1657 : Pratt := .node 1657 11 [(2,3,.two), (3,2,c3), (23,1,c23)]

private def c106558357 : Pratt := .node 106558357 2 [(2,2,.two), (3,1,c3), (23,1,c23), (233,1,c233), (1657,1,c1657)]

private def c5807 : Pratt := .node 5807 5 [(2,1,.two), (2903,1,c2903)]

private def c116141 : Pratt := .node 116141 2 [(2,2,.two), (5,1,c5), (5807,1,c5807)]

private def c4398152587999 : Pratt := .node 4398152587999 3 [(2,1,.two), (3,1,c3), (13,1,c13), (293,1,c293), (1657,1,c1657), (116141,1,c116141)]

private def c14452793 : Pratt := .node 14452793 3 [(2,3,.two), (37,1,c37), (157,1,c157), (311,1,c311)]

private def c173433517 : Pratt := .node 173433517 2 [(2,2,.two), (3,1,c3), (14452793,1,c14452793)]

private def c7151 : Pratt := .node 7151 7 [(2,1,.two), (5,2,c5), (11,1,c11), (13,1,c13)]

private def c14303 : Pratt := .node 14303 5 [(2,1,.two), (7151,1,c7151)]

private def c28607 : Pratt := .node 28607 5 [(2,1,.two), (14303,1,c14303)]

private def c7609463 : Pratt := .node 7609463 7 [(2,1,.two), (7,1,c7), (19,1,c19), (28607,1,c28607)]

private def c106532483 : Pratt := .node 106532483 2 [(2,1,.two), (7,1,c7), (7609463,1,c7609463)]

private def c84751 : Pratt := .node 84751 6 [(2,1,.two), (3,1,c3), (5,3,c5), (113,1,c113)]

private def c106616759 : Pratt := .node 106616759 7 [(2,1,.two), (17,1,c17), (37,1,c37), (84751,1,c84751)]

private def c8893229 : Pratt := .node 8893229 2 [(2,2,.two), (41,1,c41), (211,1,c211), (257,1,c257)]

private def c106718749 : Pratt := .node 106718749 2 [(2,2,.two), (3,1,c3), (8893229,1,c8893229)]

private def c751 : Pratt := .node 751 3 [(2,1,.two), (3,1,c3), (5,3,c5)]

private def c4507 : Pratt := .node 4507 2 [(2,1,.two), (3,1,c3), (751,1,c751)]

private def c2541949 : Pratt := .node 2541949 2 [(2,2,.two), (3,1,c3), (47,1,c47), (4507,1,c4507)]

private def c106761859 : Pratt := .node 106761859 2 [(2,1,.two), (3,1,c3), (7,1,c7), (2541949,1,c2541949)]

private def c487 : Pratt := .node 487 3 [(2,1,.two), (3,5,c3)]

private def c7793 : Pratt := .node 7793 3 [(2,4,.two), (487,1,c487)]

private def c155861 : Pratt := .node 155861 7 [(2,2,.two), (5,1,c5), (7793,1,c7793)]

private def c935167 : Pratt := .node 935167 5 [(2,1,.two), (3,1,c3), (155861,1,c155861)]

private def c106609039 : Pratt := .node 106609039 11 [(2,1,.two), (3,1,c3), (19,1,c19), (935167,1,c935167)]

private def c3557779 : Pratt := .node 3557779 7 [(2,1,.two), (3,1,c3), (7,1,c7), (23,1,c23), (29,1,c29), (127,1,c127)]

private def c106733371 : Pratt := .node 106733371 3 [(2,1,.two), (3,1,c3), (5,1,c5), (3557779,1,c3557779)]

private def c2320291 : Pratt := .node 2320291 12 [(2,1,.two), (3,2,c3), (5,1,c5), (7,1,c7), (29,1,c29), (127,1,c127)]

private def c106733387 : Pratt := .node 106733387 2 [(2,1,.two), (23,1,c23), (2320291,1,c2320291)]

private def c4853509 : Pratt := .node 4853509 18 [(2,2,.two), (3,1,c3), (11,1,c11), (83,1,c83), (443,1,c443)]

private def c106777199 : Pratt := .node 106777199 11 [(2,1,.two), (11,1,c11), (4853509,1,c4853509)]

private def c1723 : Pratt := .node 1723 3 [(2,1,.two), (3,1,c3), (7,1,c7), (41,1,c41)]

private def c654053 : Pratt := .node 654053 2 [(2,2,.two), (7,2,c7), (47,1,c47), (71,1,c71)]

private def c2253866639 : Pratt := .node 2253866639 13 [(2,1,.two), (1723,1,c1723), (654053,1,c654053)]

private def c5903 : Pratt := .node 5903 5 [(2,1,.two), (13,1,c13), (227,1,c227)]

private def c106679017 : Pratt := .node 106679017 5 [(2,3,.two), (3,2,c3), (251,1,c251), (5903,1,c5903)]

private def c8669 : Pratt := .node 8669 2 [(2,2,.two), (11,1,c11), (197,1,c197)]

private def c110737807 : Pratt := .node 110737807 5 [(2,1,.two), (3,1,c3), (2129,1,c2129), (8669,1,c8669)]

private def c4021 : Pratt := .node 4021 2 [(2,2,.two), (3,1,c3), (5,1,c5), (67,1,c67)]

private def c112589 : Pratt := .node 112589 2 [(2,2,.two), (7,1,c7), (4021,1,c4021)]

private def c17789063 : Pratt := .node 17789063 5 [(2,1,.two), (79,1,c79), (112589,1,c112589)]

private def c106734379 : Pratt := .node 106734379 3 [(2,1,.two), (3,1,c3), (17789063,1,c17789063)]

private def c27143 : Pratt := .node 27143 5 [(2,1,.two), (41,1,c41), (331,1,c331)]

private def c162859 : Pratt := .node 162859 10 [(2,1,.two), (3,1,c3), (27143,1,c27143)]

private def c651437 : Pratt := .node 651437 2 [(2,2,.two), (162859,1,c162859)]

private def c106835669 : Pratt := .node 106835669 2 [(2,2,.two), (41,1,c41), (651437,1,c651437)]

private def c711583 : Pratt := .node 711583 3 [(2,1,.two), (3,1,c3), (233,1,c233), (509,1,c509)]

private def c106737451 : Pratt := .node 106737451 2 [(2,1,.two), (3,1,c3), (5,2,c5), (711583,1,c711583)]

private def c491 : Pratt := .node 491 2 [(2,1,.two), (5,1,c5), (7,2,c7)]

private def c14731 : Pratt := .node 14731 10 [(2,1,.two), (3,1,c3), (5,1,c5), (491,1,c491)]

private def c125813 : Pratt := .node 125813 2 [(2,2,.two), (71,1,c71), (443,1,c443)]

private def c70111 : Pratt := .node 70111 6 [(2,1,.two), (3,2,c3), (5,1,c5), (19,1,c19), (41,1,c41)]

private def c997 : Pratt := .node 997 7 [(2,2,.two), (3,1,c3), (83,1,c83)]

private def c50073329 : Pratt := .node 50073329 3 [(2,4,.two), (43,1,c43), (73,1,c73), (997,1,c997)]

private def c1502199871 : Pratt := .node 1502199871 3 [(2,1,.two), (3,1,c3), (5,1,c5), (50073329,1,c50073329)]

private def c2087246329315286059 : Pratt := .node 2087246329315286059 2 [(2,1,.two), (3,3,c3), (367,1,c367), (70111,1,c70111), (1502199871,1,c1502199871)]

private def c308425847083314507186825977633 : Pratt := .node 308425847083314507186825977633 3 [(2,5,.two), (17,2,c17), (127,1,c127), (125813,1,c125813), (2087246329315286059,1,c2087246329315286059)]

private def c9169714308606341752276199947635019827521 : Pratt := .node 9169714308606341752276199947635019827521 24 [(2,6,.two), (5,1,c5), (7,1,c7), (17,1,c17), (53,1,c53), (14731,1,c14731), (308425847083314507186825977633,1,c308425847083314507186825977633)]

private def c348449143727040986586495598010130753445799 : Pratt := .node 348449143727040986586495598010130753445799 7 [(2,1,.two), (19,1,c19), (9169714308606341752276199947635019827521,1,c9169714308606341752276199947635019827521)]

private def c240761231 : Pratt := .node 240761231 14 [(2,1,.two), (5,1,c5), (191,1,c191), (233,1,c233), (541,1,c541)]

private def c11467 : Pratt := .node 11467 5 [(2,1,.two), (3,2,c3), (7,2,c7), (13,1,c13)]

private def c183473 : Pratt := .node 183473 3 [(2,4,.two), (11467,1,c11467)]

private def c106781287 : Pratt := .node 106781287 3 [(2,1,.two), (3,1,c3), (97,1,c97), (183473,1,c183473)]

private def c123393719 : Pratt := .node 123393719 11 [(2,1,.two), (7,1,c7), (17,1,c17), (499,1,c499), (1039,1,c1039)]

private def c941 : Pratt := .node 941 2 [(2,2,.two), (5,1,c5), (47,1,c47)]

private def c14449 : Pratt := .node 14449 22 [(2,4,.two), (3,1,c3), (7,1,c7), (43,1,c43)]

private def c108772073 : Pratt := .node 108772073 3 [(2,3,.two), (941,1,c941), (14449,1,c14449)]

private def c50833 : Pratt := .node 50833 7 [(2,4,.two), (3,2,c3), (353,1,c353)]

private def c106952633 : Pratt := .node 106952633 3 [(2,3,.two), (263,1,c263), (50833,1,c50833)]

private def c102797 : Pratt := .node 102797 2 [(2,2,.two), (31,1,c31), (829,1,c829)]

private def c106908881 : Pratt := .node 106908881 3 [(2,4,.two), (5,1,c5), (13,1,c13), (102797,1,c102797)]

private def c2399 : Pratt := .node 2399 11 [(2,1,.two), (11,1,c11), (109,1,c109)]

private def c22279 : Pratt := .node 22279 3 [(2,1,.two), (3,1,c3), (47,1,c47), (79,1,c79)]

private def c106894643 : Pratt := .node 106894643 2 [(2,1,.two), (2399,1,c2399), (22279,1,c22279)]

private def c4337 : Pratt := .node 4337 3 [(2,4,.two), (271,1,c271)]

private def c107011139 : Pratt := .node 107011139 2 [(2,1,.two), (13,2,c13), (73,1,c73), (4337,1,c4337)]

private def c31627 : Pratt := .node 31627 3 [(2,1,.two), (3,2,c3), (7,1,c7), (251,1,c251)]

private def c107025769 : Pratt := .node 107025769 13 [(2,3,.two), (3,2,c3), (47,1,c47), (31627,1,c31627)]

private def c3822349 : Pratt := .node 3822349 13 [(2,2,.two), (3,1,c3), (17,1,c17), (41,1,c41), (457,1,c457)]

private def c107025773 : Pratt := .node 107025773 2 [(2,2,.two), (7,1,c7), (3822349,1,c3822349)]

private def c11087 : Pratt := .node 11087 5 [(2,1,.two), (23,1,c23), (241,1,c241)]

private def c54437171 : Pratt := .node 54437171 2 [(2,1,.two), (5,1,c5), (491,1,c491), (11087,1,c11087)]

private def c108874343 : Pratt := .node 108874343 5 [(2,1,.two), (54437171,1,c54437171)]

private def c622243 : Pratt := .node 622243 2 [(2,1,.two), (3,4,c3), (23,1,c23), (167,1,c167)]

private def c107025797 : Pratt := .node 107025797 2 [(2,2,.two), (43,1,c43), (622243,1,c622243)]

private def c4112573 : Pratt := .node 4112573 2 [(2,2,.two), (17,1,c17), (197,1,c197), (307,1,c307)]

private def c106926899 : Pratt := .node 106926899 2 [(2,1,.two), (13,1,c13), (4112573,1,c4112573)]

private def c4118627 : Pratt := .node 4118627 2 [(2,1,.two), (43,1,c43), (83,1,c83), (577,1,c577)]

private def c107084303 : Pratt := .node 107084303 5 [(2,1,.two), (13,1,c13), (4118627,1,c4118627)]

private def c14629 : Pratt := .node 14629 2 [(2,2,.two), (3,1,c3), (23,1,c23), (53,1,c53)]

private def c3569477 : Pratt := .node 3569477 2 [(2,2,.two), (61,1,c61), (14629,1,c14629)]

private def c107084311 : Pratt := .node 107084311 3 [(2,1,.two), (3,1,c3), (5,1,c5), (3569477,1,c3569477)]

private def c30211 : Pratt := .node 30211 2 [(2,1,.two), (3,1,c3), (5,1,c5), (19,1,c19), (53,1,c53)]

private def c107128207 : Pratt := .node 107128207 5 [(2,1,.two), (3,2,c3), (197,1,c197), (30211,1,c30211)]

private def c643 : Pratt := .node 643 11 [(2,1,.two), (3,1,c3), (107,1,c107)]

private def c107069789 : Pratt := .node 107069789 2 [(2,2,.two), (7,1,c7), (19,1,c19), (313,1,c313), (643,1,c643)]

private def c127399 : Pratt := .node 127399 3 [(2,1,.two), (3,1,c3), (17,1,c17), (1249,1,c1249)]

private def c1528789 : Pratt := .node 1528789 6 [(2,2,.two), (3,1,c3), (127399,1,c127399)]

private def c107015231 : Pratt := .node 107015231 7 [(2,1,.two), (5,1,c5), (7,1,c7), (1528789,1,c1528789)]

private def c2111 : Pratt := .node 2111 7 [(2,1,.two), (5,1,c5), (211,1,c211)]

private def c16889 : Pratt := .node 16889 3 [(2,3,.two), (2111,1,c2111)]

private def c20604581 : Pratt := .node 20604581 2 [(2,2,.two), (5,1,c5), (61,1,c61), (16889,1,c16889)]

private def c123627487 : Pratt := .node 123627487 5 [(2,1,.two), (3,1,c3), (20604581,1,c20604581)]

private def c4099 : Pratt := .node 4099 2 [(2,1,.two), (3,1,c3), (683,1,c683)]

private def c139367 : Pratt := .node 139367 5 [(2,1,.two), (17,1,c17), (4099,1,c4099)]

private def c1114937 : Pratt := .node 1114937 3 [(2,3,.two), (139367,1,c139367)]

private def c26758489 : Pratt := .node 26758489 11 [(2,3,.two), (3,1,c3), (1114937,1,c1114937)]

private def c107033957 : Pratt := .node 107033957 2 [(2,2,.two), (26758489,1,c26758489)]

private def c10712833 : Pratt := .node 10712833 5 [(2,8,.two), (3,1,c3), (13,1,c13), (29,1,c29), (37,1,c37)]

private def c107128331 : Pratt := .node 107128331 2 [(2,1,.two), (5,1,c5), (10712833,1,c10712833)]

private def c11527 : Pratt := .node 11527 5 [(2,1,.two), (3,1,c3), (17,1,c17), (113,1,c113)]

private def c345811 : Pratt := .node 345811 3 [(2,1,.two), (3,1,c3), (5,1,c5), (11527,1,c11527)]

private def c107201411 : Pratt := .node 107201411 6 [(2,1,.two), (5,1,c5), (31,1,c31), (345811,1,c345811)]

private def c8761 : Pratt := .node 8761 23 [(2,3,.two), (3,1,c3), (5,1,c5), (73,1,c73)]

private def c45121 : Pratt := .node 45121 7 [(2,6,.two), (3,1,c3), (5,1,c5), (47,1,c47)]

private def c8696711783 : Pratt := .node 8696711783 5 [(2,1,.two), (11,1,c11), (8761,1,c8761), (45121,1,c45121)]

private def c1831 : Pratt := .node 1831 3 [(2,1,.two), (3,1,c3), (5,1,c5), (61,1,c61)]

private def c53629991 : Pratt := .node 53629991 7 [(2,1,.two), (5,1,c5), (29,1,c29), (101,1,c101), (1831,1,c1831)]

private def c107259983 : Pratt := .node 107259983 5 [(2,1,.two), (53629991,1,c53629991)]

private def c100943 : Pratt := .node 100943 5 [(2,1,.two), (41,1,c41), (1231,1,c1231)]

private def c107201467 : Pratt := .node 107201467 2 [(2,1,.two), (3,2,c3), (59,1,c59), (100943,1,c100943)]

private def c881 : Pratt := .node 881 3 [(2,4,.two), (5,1,c5), (11,1,c11)]

private def c2767 : Pratt := .node 2767 3 [(2,1,.two), (3,1,c3), (461,1,c461)]

private def c107259989 : Pratt := .node 107259989 2 [(2,2,.two), (11,1,c11), (881,1,c881), (2767,1,c2767)]

private def c827 : Pratt := .node 827 2 [(2,1,.two), (7,1,c7), (59,1,c59)]

private def c54583 : Pratt := .node 54583 5 [(2,1,.two), (3,1,c3), (11,1,c11), (827,1,c827)]

private def c108074341 : Pratt := .node 108074341 14 [(2,2,.two), (3,2,c3), (5,1,c5), (11,1,c11), (54583,1,c54583)]

private def c1777 : Pratt := .node 1777 5 [(2,4,.two), (3,1,c3), (37,1,c37)]

private def c1741 : Pratt := .node 1741 2 [(2,2,.two), (3,1,c3), (5,1,c5), (29,1,c29)]

private def c13451 : Pratt := .node 13451 2 [(2,1,.two), (5,2,c5), (269,1,c269)]

private def c2309 : Pratt := .node 2309 2 [(2,2,.two), (577,1,c577)]

private def c32327 : Pratt := .node 32327 5 [(2,1,.two), (7,1,c7), (2309,1,c2309)]

private def c1149186508173727 : Pratt := .node 1149186508173727 3 [(2,1,.two), (3,1,c3), (11,1,c11), (23,1,c23), (1741,1,c1741), (13451,1,c13451), (32327,1,c32327)]

private def c510526106256178219751 : Pratt := .node 510526106256178219751 11 [(2,1,.two), (5,3,c5), (1777,1,c1777), (1149186508173727,1,c1149186508173727)]

private def c151115727451828753046297 : Pratt := .node 151115727451828753046297 3 [(2,3,.two), (37,1,c37), (510526106256178219751,1,c510526106256178219751)]

private def c2243 : Pratt := .node 2243 2 [(2,1,.two), (19,1,c19), (59,1,c59)]

private def c107318579 : Pratt := .node 107318579 2 [(2,1,.two), (47,1,c47), (509,1,c509), (2243,1,c2243)]

private def c13339 : Pratt := .node 13339 2 [(2,1,.two), (3,3,c3), (13,1,c13), (19,1,c19)]

private def c3574853 : Pratt := .node 3574853 2 [(2,2,.two), (67,1,c67), (13339,1,c13339)]

private def c107245591 : Pratt := .node 107245591 3 [(2,1,.two), (3,1,c3), (5,1,c5), (3574853,1,c3574853)]

private def c133723 : Pratt := .node 133723 2 [(2,1,.two), (3,2,c3), (17,1,c17), (19,1,c19), (23,1,c23)]

private def c107245847 : Pratt := .node 107245847 5 [(2,1,.two), (401,1,c401), (133723,1,c133723)]

private def c1607 : Pratt := .node 1607 5 [(2,1,.two), (11,1,c11), (73,1,c73)]

private def c5059 : Pratt := .node 5059 2 [(2,1,.two), (3,2,c3), (281,1,c281)]

private def c141653 : Pratt := .node 141653 2 [(2,2,.two), (7,1,c7), (5059,1,c5059)]

private def c42779207 : Pratt := .node 42779207 5 [(2,1,.two), (151,1,c151), (141653,1,c141653)]

private def c274984742597 : Pratt := .node 274984742597 2 [(2,2,.two), (1607,1,c1607), (42779207,1,c42779207)]

private def c11597 : Pratt := .node 11597 3 [(2,2,.two), (13,1,c13), (223,1,c223)]

private def c107318639 : Pratt := .node 107318639 7 [(2,1,.two), (7,1,c7), (661,1,c661), (11597,1,c11597)]

private def c107249431 : Pratt := .node 107249431 6 [(2,1,.two), (3,1,c3), (5,1,c5), (17,1,c17), (113,1,c113), (1861,1,c1861)]

private def c4261 : Pratt := .node 4261 2 [(2,2,.two), (3,1,c3), (5,1,c5), (71,1,c71)]

private def c107377201 : Pratt := .node 107377201 11 [(2,4,.two), (3,2,c3), (5,2,c5), (7,1,c7), (4261,1,c4261)]

private def c9413 : Pratt := .node 9413 3 [(2,2,.two), (13,1,c13), (181,1,c181)]

private def c107421157 : Pratt := .node 107421157 2 [(2,2,.two), (3,2,c3), (317,1,c317), (9413,1,c9413)]

private def c1453 : Pratt := .node 1453 2 [(2,2,.two), (3,1,c3), (11,2,c11)]

private def c8719 : Pratt := .node 8719 3 [(2,1,.two), (3,1,c3), (1453,1,c1453)]

private def c34877 : Pratt := .node 34877 2 [(2,2,.two), (8719,1,c8719)]

private def c107421161 : Pratt := .node 107421161 3 [(2,3,.two), (5,1,c5), (7,1,c7), (11,1,c11), (34877,1,c34877)]

private def c1847 : Pratt := .node 1847 5 [(2,1,.two), (13,1,c13), (71,1,c71)]

private def c33247 : Pratt := .node 33247 5 [(2,1,.two), (3,2,c3), (1847,1,c1847)]

private def c1289 : Pratt := .node 1289 6 [(2,3,.two), (7,1,c7), (23,1,c23)]

private def c54139 : Pratt := .node 54139 2 [(2,1,.two), (3,1,c3), (7,1,c7), (1289,1,c1289)]

private def c6397 : Pratt := .node 6397 2 [(2,2,.two), (3,1,c3), (13,1,c13), (41,1,c41)]

private def c19296023699 : Pratt := .node 19296023699 2 [(2,1,.two), (7,2,c7), (37,1,c37), (2281,1,c2281), (2333,1,c2333)]

private def c3569788311384386761 : Pratt := .node 3569788311384386761 11 [(2,3,.two), (3,1,c3), (5,1,c5), (241,1,c241), (6397,1,c6397), (19296023699,1,c19296023699)]

private def c49925931332065650274331697509011 : Pratt := .node 49925931332065650274331697509011 2 [(2,1,.two), (3,1,c3), (5,1,c5), (7,1,c7), (37,1,c37), (33247,1,c33247), (54139,1,c54139), (3569788311384386761,1,c3569788311384386761)]

private def c2596148429267413814265248270468573 : Pratt := .node 2596148429267413814265248270468573 2 [(2,2,.two), (13,1,c13), (49925931332065650274331697509011,1,c49925931332065650274331697509011)]

private def c107479793 : Pratt := .node 107479793 3 [(2,4,.two), (7,1,c7), (67,1,c67), (14323,1,c14323)]

private def c93979 : Pratt := .node 93979 3 [(2,1,.two), (3,2,c3), (23,1,c23), (227,1,c227)]

private def c174237067 : Pratt := .node 174237067 2 [(2,1,.two), (3,2,c3), (103,1,c103), (93979,1,c93979)]

private def c107378209 : Pratt := .node 107378209 38 [(2,5,.two), (3,2,c3), (7,3,c7), (1087,1,c1087)]

private def c372871 : Pratt := .node 372871 6 [(2,1,.two), (3,3,c3), (5,1,c5), (1381,1,c1381)]

private def c115590011 : Pratt := .node 115590011 6 [(2,1,.two), (5,1,c5), (31,1,c31), (372871,1,c372871)]

private def c1580801 : Pratt := .node 1580801 6 [(2,8,.two), (5,2,c5), (13,1,c13), (19,1,c19)]

private def c107494469 : Pratt := .node 107494469 2 [(2,2,.two), (17,1,c17), (1580801,1,c1580801)]

private def c1093 : Pratt := .node 1093 5 [(2,2,.two), (3,1,c3), (7,1,c7), (13,1,c13)]

private def c4373 : Pratt := .node 4373 2 [(2,2,.two), (1093,1,c1093)]

private def c8747 : Pratt := .node 8747 2 [(2,1,.two), (4373,1,c4373)]

private def c107553113 : Pratt := .node 107553113 3 [(2,3,.two), (29,1,c29), (53,1,c53), (8747,1,c8747)]

private def c107828213 : Pratt := .node 107828213 2 [(2,2,.two), (17,2,c17), (37,1,c37), (2521,1,c2521)]

private def c35543 : Pratt := .node 35543 5 [(2,1,.two), (13,1,c13), (1367,1,c1367)]

private def c107553119 : Pratt := .node 107553119 7 [(2,1,.two), (17,1,c17), (89,1,c89), (35543,1,c35543)]

private def c2558093 : Pratt := .node 2558093 2 [(2,2,.two), (17,1,c17), (37619,1,c37619)]

private def c107439907 : Pratt := .node 107439907 7 [(2,1,.two), (3,1,c3), (7,1,c7), (2558093,1,c2558093)]

private def c6211 : Pratt := .node 6211 2 [(2,1,.two), (3,3,c3), (5,1,c5), (23,1,c23)]

private def c8663 : Pratt := .node 8663 5 [(2,1,.two), (61,1,c61), (71,1,c71)]

private def c107611787 : Pratt := .node 107611787 2 [(2,1,.two), (6211,1,c6211), (8663,1,c8663)]

private def c617 : Pratt := .node 617 3 [(2,3,.two), (7,1,c7), (11,1,c11)]

private def c3929 : Pratt := .node 3929 3 [(2,3,.two), (491,1,c491)]

private def c111512879 : Pratt := .node 111512879 7 [(2,1,.two), (23,1,c23), (617,1,c617), (3929,1,c3929)]

private def c107901473 : Pratt := .node 107901473 3 [(2,5,.two), (7,1,c7), (37,1,c37), (47,1,c47), (277,1,c277)]

private def c1991729 : Pratt := .node 1991729 3 [(2,4,.two), (281,1,c281), (443,1,c443)]

private def c107553367 : Pratt := .node 107553367 3 [(2,1,.two), (3,3,c3), (1991729,1,c1991729)]

private def c1414993 : Pratt := .node 1414993 7 [(2,4,.two), (3,1,c3), (41,1,c41), (719,1,c719)]

private def c107539469 : Pratt := .node 107539469 2 [(2,2,.two), (19,1,c19), (1414993,1,c1414993)]

private def c1014113 : Pratt := .node 1014113 3 [(2,5,.two), (11,1,c11), (43,1,c43), (67,1,c67)]

private def c87213719 : Pratt := .node 87213719 13 [(2,1,.two), (43,1,c43), (1014113,1,c1014113)]

private def c174427439 : Pratt := .node 174427439 7 [(2,1,.two), (87213719,1,c87213719)]

private def c22541 : Pratt := .node 22541 3 [(2,2,.two), (5,1,c5), (7,2,c7), (23,1,c23)]

private def c107655817 : Pratt := .node 107655817 7 [(2,3,.two), (3,1,c3), (199,1,c199), (22541,1,c22541)]

private def c4903 : Pratt := .node 4903 3 [(2,1,.two), (3,1,c3), (19,1,c19), (43,1,c43)]

private def c176509 : Pratt := .node 176509 10 [(2,2,.two), (3,2,c3), (4903,1,c4903)]

private def c107670491 : Pratt := .node 107670491 2 [(2,1,.two), (5,1,c5), (61,1,c61), (176509,1,c176509)]

private def c109532963 : Pratt := .node 109532963 2 [(2,1,.two), (7,1,c7), (11,1,c11), (167,1,c167), (4259,1,c4259)]

private def c1601 : Pratt := .node 1601 3 [(2,6,.two), (5,2,c5)]

private def c1251983 : Pratt := .node 1251983 5 [(2,1,.two), (17,1,c17), (23,1,c23), (1601,1,c1601)]

private def c107670539 : Pratt := .node 107670539 2 [(2,1,.two), (43,1,c43), (1251983,1,c1251983)]

private def c569 : Pratt := .node 569 3 [(2,3,.two), (71,1,c71)]

private def c107613833 : Pratt := .node 107613833 3 [(2,3,.two), (47,1,c47), (503,1,c503), (569,1,c569)]

private def c547 : Pratt := .node 547 2 [(2,1,.two), (3,1,c3), (7,1,c7), (13,1,c13)]

private def c107773223 : Pratt := .node 107773223 5 [(2,1,.two), (29,1,c29), (43,1,c43), (79,1,c79), (547,1,c547)]

private def c2081 : Pratt := .node 2081 3 [(2,5,.two), (5,1,c5), (13,1,c13)]

private def c26932303 : Pratt := .node 26932303 3 [(2,1,.two), (3,2,c3), (719,1,c719), (2081,1,c2081)]

private def c107729213 : Pratt := .node 107729213 2 [(2,2,.two), (26932303,1,c26932303)]

private def c26449 : Pratt := .node 26449 7 [(2,4,.two), (3,1,c3), (19,1,c19), (29,1,c29)]

private def c1110859 : Pratt := .node 1110859 2 [(2,1,.two), (3,1,c3), (7,1,c7), (26449,1,c26449)]

private def c17287187759 : Pratt := .node 17287187759 7 [(2,1,.two), (31,1,c31), (251,1,c251), (1110859,1,c1110859)]

private def c4127 : Pratt := .node 4127 5 [(2,1,.two), (2063,1,c2063)]

private def c1857151 : Pratt := .node 1857151 6 [(2,1,.two), (3,2,c3), (5,2,c5), (4127,1,c4127)]

private def c107714759 : Pratt := .node 107714759 11 [(2,1,.two), (29,1,c29), (1857151,1,c1857151)]

private def c1531 : Pratt := .node 1531 2 [(2,1,.two), (3,2,c3), (5,1,c5), (17,1,c17)]

private def c9187 : Pratt := .node 9187 3 [(2,1,.two), (3,1,c3), (1531,1,c1531)]

private def c36749 : Pratt := .node 36749 2 [(2,2,.two), (9187,1,c9187)]

private def c107674571 : Pratt := .node 107674571 6 [(2,1,.two), (5,1,c5), (293,1,c293), (36749,1,c36749)]

private def c11587 : Pratt := .node 11587 2 [(2,1,.two), (3,1,c3), (1931,1,c1931)]

private def c13901 : Pratt := .node 13901 2 [(2,2,.two), (5,2,c5), (139,1,c139)]

private def c27803 : Pratt := .node 27803 2 [(2,1,.two), (13901,1,c13901)]

private def c644306723 : Pratt := .node 644306723 2 [(2,1,.two), (11587,1,c11587), (27803,1,c27803)]

private def c2393 : Pratt := .node 2393 3 [(2,3,.two), (13,1,c13), (23,1,c23)]

private def c4787 : Pratt := .node 4787 2 [(2,1,.two), (2393,1,c2393)]

private def c107831963 : Pratt := .node 107831963 5 [(2,1,.two), (7,1,c7), (1609,1,c1609), (4787,1,c4787)]

private def c612109 : Pratt := .node 612109 2 [(2,2,.two), (3,2,c3), (7,2,c7), (347,1,c347)]

private def c2448437 : Pratt := .node 2448437 2 [(2,2,.two), (612109,1,c612109)]

private def c107731229 : Pratt := .node 107731229 2 [(2,2,.two), (11,1,c11), (2448437,1,c2448437)]

private def c2381 : Pratt := .node 2381 3 [(2,2,.two), (5,1,c5), (7,1,c7), (17,1,c17)]

private def c85717 : Pratt := .node 85717 2 [(2,2,.two), (3,2,c3), (2381,1,c2381)]

private def c107831987 : Pratt := .node 107831987 2 [(2,1,.two), (17,1,c17), (37,1,c37), (85717,1,c85717)]

private def c3105317 : Pratt := .node 3105317 2 [(2,2,.two), (67,1,c67), (11587,1,c11587)]

private def c18631903 : Pratt := .node 18631903 3 [(2,1,.two), (3,1,c3), (3105317,1,c3105317)]

private def c111791419 : Pratt := .node 111791419 3 [(2,1,.two), (3,1,c3), (18631903,1,c18631903)]

private def c6793 : Pratt := .node 6793 10 [(2,3,.two), (3,1,c3), (283,1,c283)]

private def c107832083 : Pratt := .node 107832083 2 [(2,1,.two), (6793,1,c6793), (7937,1,c7937)]

private def c3079 : Pratt := .node 3079 6 [(2,1,.two), (3,4,c3), (19,1,c19)]

private def c107777317 : Pratt := .node 107777317 6 [(2,2,.two), (3,1,c3), (2917,1,c2917), (3079,1,c3079)]

private def c26945353 : Pratt := .node 26945353 5 [(2,3,.two), (3,3,c3), (7,1,c7), (71,1,c71), (251,1,c251)]

private def c107781413 : Pratt := .node 107781413 2 [(2,2,.two), (26945353,1,c26945353)]

private def c181537 : Pratt := .node 181537 5 [(2,5,.two), (3,1,c3), (31,1,c31), (61,1,c61)]

private def c107832979 : Pratt := .node 107832979 2 [(2,1,.two), (3,3,c3), (11,1,c11), (181537,1,c181537)]

private def c346039 : Pratt := .node 346039 3 [(2,1,.two), (3,1,c3), (7,2,c7), (11,1,c11), (107,1,c107)]

private def c107964169 : Pratt := .node 107964169 7 [(2,3,.two), (3,1,c3), (13,1,c13), (346039,1,c346039)]

private def c102701 : Pratt := .node 102701 2 [(2,2,.two), (5,2,c5), (13,1,c13), (79,1,c79)]

private def c107836051 : Pratt := .node 107836051 7 [(2,1,.two), (3,1,c3), (5,2,c5), (7,1,c7), (102701,1,c102701)]

private def c107840147 : Pratt := .node 107840147 2 [(2,1,.two), (17,1,c17), (23,1,c23), (239,1,c239), (577,1,c577)]

private def c53952953 : Pratt := .node 53952953 3 [(2,3,.two), (97,1,c97), (251,1,c251), (277,1,c277)]

private def c107905907 : Pratt := .node 107905907 2 [(2,1,.two), (53952953,1,c53952953)]

private def c3943 : Pratt := .node 3943 3 [(2,1,.two), (3,3,c3), (73,1,c73)]

private def c7704623 : Pratt := .node 7704623 5 [(2,1,.two), (977,1,c977), (3943,1,c3943)]

private def c107864723 : Pratt := .node 107864723 2 [(2,1,.two), (7,1,c7), (7704623,1,c7704623)]

private def c3049 : Pratt := .node 3049 11 [(2,3,.two), (3,1,c3), (127,1,c127)]

private def c219529 : Pratt := .node 219529 11 [(2,3,.two), (3,2,c3), (3049,1,c3049)]

private def c108008269 : Pratt := .node 108008269 6 [(2,2,.two), (3,1,c3), (41,1,c41), (219529,1,c219529)]

private def c14281 : Pratt := .node 14281 19 [(2,3,.two), (3,1,c3), (5,1,c5), (7,1,c7), (17,1,c17)]

private def c1799407 : Pratt := .node 1799407 3 [(2,1,.two), (3,2,c3), (7,1,c7), (14281,1,c14281)]

private def c107964421 : Pratt := .node 107964421 6 [(2,2,.two), (3,1,c3), (5,1,c5), (1799407,1,c1799407)]

private def c641 : Pratt := .node 641 3 [(2,7,.two), (5,1,c5)]

private def c12821 : Pratt := .node 12821 2 [(2,2,.two), (5,1,c5), (641,1,c641)]

private def c25643 : Pratt := .node 25643 2 [(2,1,.two), (12821,1,c12821)]

private def c108008317 : Pratt := .node 108008317 2 [(2,2,.two), (3,4,c3), (13,1,c13), (25643,1,c25643)]

private def c1669 : Pratt := .node 1669 2 [(2,2,.two), (3,1,c3), (139,1,c139)]

private def c84449 : Pratt := .node 84449 3 [(2,5,.two), (7,1,c7), (13,1,c13), (29,1,c29)]

private def c168899 : Pratt := .node 168899 2 [(2,1,.two), (84449,1,c84449)]

private def c2255139449 : Pratt := .node 2255139449 3 [(2,3,.two), (1669,1,c1669), (168899,1,c168899)]

private def c22381 : Pratt := .node 22381 10 [(2,2,.two), (3,1,c3), (5,1,c5), (373,1,c373)]

private def c402859 : Pratt := .node 402859 2 [(2,1,.two), (3,2,c3), (22381,1,c22381)]

private def c107966213 : Pratt := .node 107966213 2 [(2,2,.two), (67,1,c67), (402859,1,c402859)]

private def c35461 : Pratt := .node 35461 6 [(2,2,.two), (3,2,c3), (5,1,c5), (197,1,c197)]

private def c8697590393 : Pratt := .node 8697590393 5 [(2,3,.two), (23,1,c23), (31,1,c31), (43,1,c43), (35461,1,c35461)]

private def c14879 : Pratt := .node 14879 7 [(2,1,.two), (43,1,c43), (173,1,c173)]

private def c108140573 : Pratt := .node 108140573 2 [(2,2,.two), (23,1,c23), (79,1,c79), (14879,1,c14879)]

private def c19139 : Pratt := .node 19139 2 [(2,1,.two), (7,1,c7), (1367,1,c1367)]

private def c107982239 : Pratt := .node 107982239 7 [(2,1,.two), (7,1,c7), (13,1,c13), (31,1,c31), (19139,1,c19139)]

private def c22853 : Pratt := .node 22853 2 [(2,2,.two), (29,1,c29), (197,1,c197)]

private def c594179 : Pratt := .node 594179 2 [(2,1,.two), (13,1,c13), (22853,1,c22853)]

private def c108140579 : Pratt := .node 108140579 2 [(2,1,.two), (7,1,c7), (13,1,c13), (594179,1,c594179)]

private def c12959 : Pratt := .node 12959 7 [(2,1,.two), (11,1,c11), (19,1,c19), (31,1,c31)]

private def c20241959 : Pratt := .node 20241959 11 [(2,1,.two), (11,1,c11), (71,1,c71), (12959,1,c12959)]

private def c4503599734806307 : Pratt := .node 4503599734806307 2 [(2,1,.two), (3,2,c3), (2521,1,c2521), (4903,1,c4903), (20241959,1,c20241959)]

private def c9629 : Pratt := .node 9629 2 [(2,2,.two), (29,1,c29), (83,1,c83)]

private def c134807 : Pratt := .node 134807 5 [(2,1,.two), (7,1,c7), (9629,1,c9629)]

private def c3235369 : Pratt := .node 3235369 13 [(2,3,.two), (3,1,c3), (134807,1,c134807)]

private def c110002547 : Pratt := .node 110002547 2 [(2,1,.two), (17,1,c17), (3235369,1,c3235369)]

private def c1051 : Pratt := .node 1051 7 [(2,1,.two), (3,1,c3), (5,2,c5), (7,1,c7)]

private def c7062721 : Pratt := .node 7062721 11 [(2,6,.two), (3,1,c3), (5,1,c5), (7,1,c7), (1051,1,c1051)]

private def c4398154122889 : Pratt := .node 4398154122889 13 [(2,3,.two), (3,4,c3), (31,2,c31), (7062721,1,c7062721)]

private def c12211 : Pratt := .node 12211 2 [(2,1,.two), (3,1,c3), (5,1,c5), (11,1,c11), (37,1,c37)]

private def c1318789 : Pratt := .node 1318789 6 [(2,2,.two), (3,3,c3), (12211,1,c12211)]

private def c108140699 : Pratt := .node 108140699 2 [(2,1,.two), (41,1,c41), (1318789,1,c1318789)]

private def c108126377 : Pratt := .node 108126377 3 [(2,3,.two), (163,1,c163), (283,1,c283), (293,1,c293)]

private def c3719 : Pratt := .node 3719 7 [(2,1,.two), (11,1,c11), (13,2,c13)]

private def c108141083 : Pratt := .node 108141083 2 [(2,1,.two), (7,1,c7), (31,1,c31), (67,1,c67), (3719,1,c3719)]

private def c27631 : Pratt := .node 27631 6 [(2,1,.two), (3,2,c3), (5,1,c5), (307,1,c307)]

private def c108258259 : Pratt := .node 108258259 2 [(2,1,.two), (3,1,c3), (653,1,c653), (27631,1,c27631)]

private def c37019 : Pratt := .node 37019 2 [(2,1,.two), (83,1,c83), (223,1,c223)]

private def c108243557 : Pratt := .node 108243557 2 [(2,2,.two), (17,1,c17), (43,1,c43), (37019,1,c37019)]

private def c329677 : Pratt := .node 329677 2 [(2,2,.two), (3,1,c3), (83,1,c83), (331,1,c331)]

private def c108134057 : Pratt := .node 108134057 3 [(2,3,.two), (41,1,c41), (329677,1,c329677)]

private def c14717 : Pratt := .node 14717 2 [(2,2,.two), (13,1,c13), (283,1,c283)]

private def c54158561 : Pratt := .node 54158561 3 [(2,5,.two), (5,1,c5), (23,1,c23), (14717,1,c14717)]

private def c108317123 : Pratt := .node 108317123 2 [(2,1,.two), (54158561,1,c54158561)]

private def c2089 : Pratt := .node 2089 7 [(2,3,.two), (3,2,c3), (29,1,c29)]

private def c2161 : Pratt := .node 2161 23 [(2,4,.two), (3,3,c3), (5,1,c5)]

private def c108343897 : Pratt := .node 108343897 10 [(2,3,.two), (3,1,c3), (2089,1,c2089), (2161,1,c2161)]

private def c15641 : Pratt := .node 15641 3 [(2,3,.two), (5,1,c5), (17,1,c17), (23,1,c23)]

private def c594359 : Pratt := .node 594359 17 [(2,1,.two), (19,1,c19), (15641,1,c15641)]

private def c108173339 : Pratt := .node 108173339 6 [(2,1,.two), (7,1,c7), (13,1,c13), (594359,1,c594359)]

private def c1973 : Pratt := .node 1973 2 [(2,2,.two), (17,1,c17), (29,1,c29)]

private def c108258511 : Pratt := .node 108258511 7 [(2,1,.two), (3,1,c3), (5,1,c5), (31,1,c31), (59,1,c59), (1973,1,c1973)]

private def c79231 : Pratt := .node 79231 3 [(2,1,.two), (3,1,c3), (5,1,c5), (19,1,c19), (139,1,c139)]

private def c108388009 : Pratt := .node 108388009 13 [(2,3,.two), (3,2,c3), (19,1,c19), (79231,1,c79231)]

private def c27817 : Pratt := .node 27817 5 [(2,3,.two), (3,1,c3), (19,1,c19), (61,1,c61)]

private def c111269 : Pratt := .node 111269 2 [(2,2,.two), (27817,1,c27817)]

private def c108376007 : Pratt := .node 108376007 5 [(2,1,.two), (487,1,c487), (111269,1,c111269)]

private def c2711 : Pratt := .node 2711 7 [(2,1,.two), (5,1,c5), (271,1,c271)]

private def c108250231 : Pratt := .node 108250231 3 [(2,1,.two), (3,1,c3), (5,1,c5), (11,3,c11), (2711,1,c2711)]

private def c34369 : Pratt := .node 34369 7 [(2,6,.two), (3,1,c3), (179,1,c179)]

private def c108262351 : Pratt := .node 108262351 3 [(2,1,.two), (3,2,c3), (5,2,c5), (7,1,c7), (34369,1,c34369)]

private def c108317633 : Pratt := .node 108317633 3 [(2,6,.two), (19,1,c19), (281,1,c281), (317,1,c317)]

private def c7723 : Pratt := .node 7723 3 [(2,1,.two), (3,3,c3), (11,1,c11), (13,1,c13)]

private def c3197323 : Pratt := .node 3197323 2 [(2,1,.two), (3,2,c3), (23,1,c23), (7723,1,c7723)]

private def c108708983 : Pratt := .node 108708983 5 [(2,1,.two), (17,1,c17), (3197323,1,c3197323)]

private def c33199 : Pratt := .node 33199 3 [(2,1,.two), (3,1,c3), (11,1,c11), (503,1,c503)]

private def c108361537 : Pratt := .node 108361537 5 [(2,6,.two), (3,1,c3), (17,1,c17), (33199,1,c33199)]

private def c6037 : Pratt := .node 6037 5 [(2,2,.two), (3,1,c3), (503,1,c503)]

private def c3187537 : Pratt := .node 3187537 5 [(2,4,.two), (3,1,c3), (11,1,c11), (6037,1,c6037)]

private def c108376259 : Pratt := .node 108376259 2 [(2,1,.two), (17,1,c17), (3187537,1,c3187537)]

private def c2131 : Pratt := .node 2131 2 [(2,1,.two), (3,1,c3), (5,1,c5), (71,1,c71)]

private def c315389 : Pratt := .node 315389 2 [(2,2,.two), (37,1,c37), (2131,1,c2131)]

private def c108493817 : Pratt := .node 108493817 3 [(2,3,.two), (43,1,c43), (315389,1,c315389)]

private def c557 : Pratt := .node 557 2 [(2,2,.two), (139,1,c139)]

private def c108479093 : Pratt := .node 108479093 2 [(2,2,.two), (181,1,c181), (269,1,c269), (557,1,c557)]

private def c108479101 : Pratt := .node 108479101 2 [(2,2,.two), (3,1,c3), (5,2,c5), (419,1,c419), (863,1,c863)]

private def c9397 : Pratt := .node 9397 2 [(2,2,.two), (3,4,c3), (29,1,c29)]

private def c732967 : Pratt := .node 732967 3 [(2,1,.two), (3,1,c3), (13,1,c13), (9397,1,c9397)]

private def c108479117 : Pratt := .node 108479117 2 [(2,2,.two), (37,1,c37), (732967,1,c732967)]

private def c16414829 : Pratt := .node 16414829 2 [(2,2,.two), (37,1,c37), (197,1,c197), (563,1,c563)]

private def c1181867689 : Pratt := .node 1181867689 11 [(2,3,.two), (3,2,c3), (16414829,1,c16414829)]

private def c241951 : Pratt := .node 241951 3 [(2,1,.two), (3,1,c3), (5,2,c5), (1613,1,c1613)]

private def c108394049 : Pratt := .node 108394049 3 [(2,6,.two), (7,1,c7), (241951,1,c241951)]

private def c141637 : Pratt := .node 141637 7 [(2,2,.two), (3,1,c3), (11,1,c11), (29,1,c29), (37,1,c37)]

private def c108493943 : Pratt := .node 108493943 5 [(2,1,.two), (383,1,c383), (141637,1,c141637)]

private def c284131 : Pratt := .node 284131 10 [(2,1,.two), (3,2,c3), (5,1,c5), (7,1,c7), (11,1,c11), (41,1,c41)]

private def c108538043 : Pratt := .node 108538043 2 [(2,1,.two), (191,1,c191), (284131,1,c284131)]

private def c7753 : Pratt := .node 7753 10 [(2,3,.two), (3,1,c3), (17,1,c17), (19,1,c19)]

private def c821819 : Pratt := .node 821819 2 [(2,1,.two), (53,1,c53), (7753,1,c7753)]

private def c108480109 : Pratt := .node 108480109 6 [(2,2,.two), (3,1,c3), (11,1,c11), (821819,1,c821819)]

private def c46663 : Pratt := .node 46663 5 [(2,1,.two), (3,1,c3), (7,1,c7), (11,1,c11), (101,1,c101)]

private def c108538139 : Pratt := .node 108538139 2 [(2,1,.two), (1163,1,c1163), (46663,1,c46663)]

private def c6329 : Pratt := .node 6329 3 [(2,3,.two), (7,1,c7), (113,1,c113)]

private def c12659 : Pratt := .node 12659 2 [(2,1,.two), (6329,1,c6329)]

private def c108538267 : Pratt := .node 108538267 2 [(2,1,.two), (3,1,c3), (1429,1,c1429), (12659,1,c12659)]

private def c4523 : Pratt := .node 4523 5 [(2,1,.two), (7,1,c7), (17,1,c17), (19,1,c19)]

private def c108553 : Pratt := .node 108553 5 [(2,3,.two), (3,1,c3), (4523,1,c4523)]

private def c108553001 : Pratt := .node 108553001 3 [(2,3,.two), (5,3,c5), (108553,1,c108553)]

private def c2860061 : Pratt := .node 2860061 2 [(2,2,.two), (5,1,c5), (7,1,c7), (31,1,c31), (659,1,c659)]

private def c108682319 : Pratt := .node 108682319 7 [(2,1,.two), (19,1,c19), (2860061,1,c2860061)]

private def c58237 : Pratt := .node 58237 15 [(2,2,.two), (3,1,c3), (23,1,c23), (211,1,c211)]

private def c108553769 : Pratt := .node 108553769 3 [(2,3,.two), (233,1,c233), (58237,1,c58237)]

private def c108544621 : Pratt := .node 108544621 7 [(2,2,.two), (3,1,c3), (5,1,c5), (47,1,c47), (61,1,c61), (631,1,c631)]

private def c32491 : Pratt := .node 32491 2 [(2,1,.two), (3,2,c3), (5,1,c5), (19,2,c19)]

private def c108714887 : Pratt := .node 108714887 5 [(2,1,.two), (7,1,c7), (239,1,c239), (32491,1,c32491)]

private def c1997 : Pratt := .node 1997 2 [(2,2,.two), (499,1,c499)]

private def c770843 : Pratt := .node 770843 2 [(2,1,.two), (193,1,c193), (1997,1,c1997)]

private def c20041919 : Pratt := .node 20041919 7 [(2,1,.two), (13,1,c13), (770843,1,c770843)]

private def c8698192847 : Pratt := .node 8698192847 5 [(2,1,.two), (7,1,c7), (31,1,c31), (20041919,1,c20041919)]

private def c558869 : Pratt := .node 558869 2 [(2,2,.two), (31,1,c31), (4507,1,c4507)]

private def c175484867 : Pratt := .node 175484867 2 [(2,1,.two), (157,1,c157), (558869,1,c558869)]

private def c61051 : Pratt := .node 61051 3 [(2,1,.two), (3,1,c3), (5,2,c5), (11,1,c11), (37,1,c37)]

private def c108670781 : Pratt := .node 108670781 2 [(2,2,.two), (5,1,c5), (89,1,c89), (61051,1,c61051)]

private def c1739057 : Pratt := .node 1739057 5 [(2,4,.two), (11,1,c11), (41,1,c41), (241,1,c241)]

private def c10434343 : Pratt := .node 10434343 5 [(2,1,.two), (3,1,c3), (1739057,1,c1739057)]

private def c125212117 : Pratt := .node 125212117 2 [(2,2,.two), (3,1,c3), (10434343,1,c10434343)]

private def c12637 : Pratt := .node 12637 2 [(2,2,.two), (3,5,c3), (13,1,c13)]

private def c141989333 : Pratt := .node 141989333 2 [(2,2,.two), (53,2,c53), (12637,1,c12637)]

private def c108814889 : Pratt := .node 108814889 3 [(2,3,.two), (7,2,c7), (13,1,c13), (131,1,c131), (163,1,c163)]

private def c19483 : Pratt := .node 19483 2 [(2,1,.two), (3,1,c3), (17,1,c17), (191,1,c191)]

private def c108715141 : Pratt := .node 108715141 2 [(2,2,.two), (3,2,c3), (5,1,c5), (31,1,c31), (19483,1,c19483)]

private def c30113 : Pratt := .node 30113 3 [(2,5,.two), (941,1,c941)]

private def c110635163 : Pratt := .node 110635163 2 [(2,1,.two), (11,1,c11), (167,1,c167), (30113,1,c30113)]

private def c5869 : Pratt := .node 5869 2 [(2,2,.two), (3,2,c3), (163,1,c163)]

private def c70429 : Pratt := .node 70429 10 [(2,2,.two), (3,1,c3), (5869,1,c5869)]

private def c281717 : Pratt := .node 281717 2 [(2,2,.two), (70429,1,c70429)]

private def c108742763 : Pratt := .node 108742763 2 [(2,1,.two), (193,1,c193), (281717,1,c281717)]

private def c108847639 : Pratt := .node 108847639 3 [(2,1,.two), (3,4,c3), (23,1,c23), (131,1,c131), (223,1,c223)]

private def c6661 : Pratt := .node 6661 6 [(2,2,.two), (3,2,c3), (5,1,c5), (37,1,c37)]

private def c108774131 : Pratt := .node 108774131 2 [(2,1,.two), (5,1,c5), (23,1,c23), (71,1,c71), (6661,1,c6661)]

private def c12251 : Pratt := .node 12251 2 [(2,1,.two), (5,3,c5), (7,2,c7)]

private def c108788881 : Pratt := .node 108788881 7 [(2,4,.two), (3,1,c3), (5,1,c5), (37,1,c37), (12251,1,c12251)]

private def c101537 : Pratt := .node 101537 3 [(2,5,.two), (19,1,c19), (167,1,c167)]

private def c54423833 : Pratt := .node 54423833 3 [(2,3,.two), (67,1,c67), (101537,1,c101537)]

private def c108847667 : Pratt := .node 108847667 2 [(2,1,.two), (54423833,1,c54423833)]

private def c3469 : Pratt := .node 3469 2 [(2,2,.two), (3,1,c3), (17,2,c17)]

private def c108891911 : Pratt := .node 108891911 7 [(2,1,.two), (5,1,c5), (43,1,c43), (73,1,c73), (3469,1,c3469)]

private def c2267 : Pratt := .node 2267 2 [(2,1,.two), (11,1,c11), (103,1,c103)]

private def c125374169 : Pratt := .node 125374169 3 [(2,3,.two), (31,1,c31), (223,1,c223), (2267,1,c2267)]

private def c521 : Pratt := .node 521 3 [(2,3,.two), (5,1,c5), (13,1,c13)]

private def c1229 : Pratt := .node 1229 2 [(2,2,.two), (307,1,c307)]

private def c2459 : Pratt := .node 2459 2 [(2,1,.two), (1229,1,c1229)]

private def c68827911637 : Pratt := .node 68827911637 6 [(2,2,.two), (3,1,c3), (11,2,c11), (37,1,c37), (521,1,c521), (2459,1,c2459)]

private def c3659 : Pratt := .node 3659 2 [(2,1,.two), (31,1,c31), (59,1,c59)]

private def c907433 : Pratt := .node 907433 3 [(2,3,.two), (31,1,c31), (3659,1,c3659)]

private def c18148661 : Pratt := .node 18148661 2 [(2,2,.two), (5,1,c5), (907433,1,c907433)]

private def c108891967 : Pratt := .node 108891967 3 [(2,1,.two), (3,1,c3), (18148661,1,c18148661)]

private def c4639 : Pratt := .node 4639 3 [(2,1,.two), (3,1,c3), (773,1,c773)]

private def c109239173 : Pratt := .node 109239173 2 [(2,2,.two), (7,1,c7), (29,2,c29), (4639,1,c4639)]

private def c4217 : Pratt := .node 4217 3 [(2,3,.two), (17,1,c17), (31,1,c31)]

private def c227719 : Pratt := .node 227719 3 [(2,1,.two), (3,3,c3), (4217,1,c4217)]

private def c108849683 : Pratt := .node 108849683 2 [(2,1,.two), (239,1,c239), (227719,1,c227719)]

private def c1283 : Pratt := .node 1283 2 [(2,1,.two), (641,1,c641)]

private def c7699 : Pratt := .node 7699 3 [(2,1,.two), (3,1,c3), (1283,1,c1283)]

private def c4403520041 : Pratt := .node 4403520041 3 [(2,3,.two), (5,1,c5), (79,1,c79), (181,1,c181), (7699,1,c7699)]

private def c108855827 : Pratt := .node 108855827 6 [(2,1,.two), (19,1,c19), (23,1,c23), (59,1,c59), (2111,1,c2111)]

private def c108893951 : Pratt := .node 108893951 19 [(2,1,.two), (5,2,c5), (11,2,c11), (41,1,c41), (439,1,c439)]

private def c68749 : Pratt := .node 68749 6 [(2,2,.two), (3,1,c3), (17,1,c17), (337,1,c337)]

private def c108898417 : Pratt := .node 108898417 19 [(2,4,.two), (3,2,c3), (11,1,c11), (68749,1,c68749)]

private def c216319 : Pratt := .node 216319 3 [(2,1,.two), (3,1,c3), (31,1,c31), (1163,1,c1163)]

private def c109024777 : Pratt := .node 109024777 5 [(2,3,.two), (3,2,c3), (7,1,c7), (216319,1,c216319)]

private def c8363 : Pratt := .node 8363 2 [(2,1,.two), (37,1,c37), (113,1,c113)]

private def c4883993 : Pratt := .node 4883993 3 [(2,3,.two), (73,1,c73), (8363,1,c8363)]

private def c175823749 : Pratt := .node 175823749 2 [(2,2,.two), (3,2,c3), (4883993,1,c4883993)]

private def c524087 : Pratt := .node 524087 5 [(2,1,.two), (31,1,c31), (79,1,c79), (107,1,c107)]

private def c4192697 : Pratt := .node 4192697 3 [(2,3,.two), (524087,1,c524087)]

private def c109010123 : Pratt := .node 109010123 6 [(2,1,.two), (13,1,c13), (4192697,1,c4192697)]

private def c5393 : Pratt := .node 5393 3 [(2,4,.two), (337,1,c337)]

private def c109024889 : Pratt := .node 109024889 3 [(2,3,.two), (7,1,c7), (19,2,c19), (5393,1,c5393)]

private def c12611 : Pratt := .node 12611 2 [(2,1,.two), (5,1,c5), (13,1,c13), (97,1,c97)]

private def c1099620180521 : Pratt := .node 1099620180521 3 [(2,3,.two), (5,1,c5), (101,1,c101), (113,1,c113), (191,1,c191), (12611,1,c12611)]

private def c54571463 : Pratt := .node 54571463 5 [(2,1,.two), (11,1,c11), (17,1,c17), (79,1,c79), (1847,1,c1847)]

private def c109142927 : Pratt := .node 109142927 5 [(2,1,.two), (54571463,1,c54571463)]

private def c841663 : Pratt := .node 841663 5 [(2,1,.two), (3,2,c3), (19,1,c19), (23,1,c23), (107,1,c107)]

private def c109416191 : Pratt := .node 109416191 22 [(2,1,.two), (5,1,c5), (13,1,c13), (841663,1,c841663)]

private def c147073 : Pratt := .node 147073 5 [(2,7,.two), (3,1,c3), (383,1,c383)]

private def c109128167 : Pratt := .node 109128167 5 [(2,1,.two), (7,1,c7), (53,1,c53), (147073,1,c147073)]

private def c2239 : Pratt := .node 2239 3 [(2,1,.two), (3,1,c3), (373,1,c373)]

private def c10908409 : Pratt := .node 10908409 11 [(2,3,.two), (3,1,c3), (7,1,c7), (29,1,c29), (2239,1,c2239)]

private def c109084091 : Pratt := .node 109084091 2 [(2,1,.two), (5,1,c5), (10908409,1,c10908409)]

private def c197803 : Pratt := .node 197803 2 [(2,1,.two), (3,5,c3), (11,1,c11), (37,1,c37)]

private def c109187257 : Pratt := .node 109187257 10 [(2,3,.two), (3,1,c3), (23,1,c23), (197803,1,c197803)]

private def c109142989 : Pratt := .node 109142989 2 [(2,2,.two), (3,1,c3), (2557,1,c2557), (3557,1,c3557)]

private def c3347 : Pratt := .node 3347 2 [(2,1,.two), (7,1,c7), (239,1,c239)]

private def c26777 : Pratt := .node 26777 3 [(2,3,.two), (3347,1,c3347)]

private def c109143053 : Pratt := .node 109143053 2 [(2,2,.two), (1019,1,c1019), (26777,1,c26777)]

private def c14779 : Pratt := .node 14779 3 [(2,1,.two), (3,2,c3), (821,1,c821)]

private def c27311593 : Pratt := .node 27311593 5 [(2,3,.two), (3,1,c3), (7,1,c7), (11,1,c11), (14779,1,c14779)]

private def c109246373 : Pratt := .node 109246373 2 [(2,2,.two), (27311593,1,c27311593)]

private def c7103 : Pratt := .node 7103 5 [(2,1,.two), (53,1,c53), (67,1,c67)]

private def c109187317 : Pratt := .node 109187317 6 [(2,2,.two), (3,2,c3), (7,1,c7), (61,1,c61), (7103,1,c7103)]

private def c17291 : Pratt := .node 17291 6 [(2,1,.two), (5,1,c5), (7,1,c7), (13,1,c13), (19,1,c19)]

private def c34583 : Pratt := .node 34583 5 [(2,1,.two), (17291,1,c17291)]

private def c109143949 : Pratt := .node 109143949 2 [(2,2,.two), (3,1,c3), (263,1,c263), (34583,1,c34583)]

private def c11839 : Pratt := .node 11839 3 [(2,1,.two), (3,1,c3), (1973,1,c1973)]

private def c94849 : Pratt := .node 94849 7 [(2,7,.two), (3,1,c3), (13,1,c13), (19,1,c19)]

private def c22717 : Pratt := .node 22717 2 [(2,2,.two), (3,2,c3), (631,1,c631)]

private def c48796117 : Pratt := .node 48796117 5 [(2,2,.two), (3,1,c3), (179,1,c179), (22717,1,c22717)]

private def c168655945816776909187 : Pratt := .node 168655945816776909187 2 [(2,1,.two), (3,4,c3), (19,1,c19), (11839,1,c11839), (94849,1,c94849), (48796117,1,c48796117)]

private def c4722366482869753457237 : Pratt := .node 4722366482869753457237 2 [(2,2,.two), (7,1,c7), (168655945816776909187,1,c168655945816776909187)]

private def c13888393 : Pratt := .node 13888393 10 [(2,3,.two), (3,1,c3), (7,1,c7), (19,2,c19), (229,1,c229)]

private def c55553573 : Pratt := .node 55553573 2 [(2,2,.two), (13888393,1,c13888393)]

private def c111107147 : Pratt := .node 111107147 2 [(2,1,.two), (55553573,1,c55553573)]

private def c2753 : Pratt := .node 2753 3 [(2,6,.two), (43,1,c43)]

private def c649709 : Pratt := .node 649709 2 [(2,2,.two), (59,1,c59), (2753,1,c2753)]

private def c27287779 : Pratt := .node 27287779 2 [(2,1,.two), (3,1,c3), (7,1,c7), (649709,1,c649709)]

private def c109151117 : Pratt := .node 109151117 2 [(2,2,.two), (27287779,1,c27287779)]

private def c92269 : Pratt := .node 92269 10 [(2,2,.two), (3,2,c3), (11,1,c11), (233,1,c233)]

private def c54623249 : Pratt := .node 54623249 3 [(2,4,.two), (37,1,c37), (92269,1,c92269)]

private def c109246499 : Pratt := .node 109246499 2 [(2,1,.two), (54623249,1,c54623249)]

private def c108769 : Pratt := .node 108769 7 [(2,5,.two), (3,1,c3), (11,1,c11), (103,1,c103)]

private def c54602039 : Pratt := .node 54602039 7 [(2,1,.two), (251,1,c251), (108769,1,c108769)]

private def c109204079 : Pratt := .node 109204079 17 [(2,1,.two), (54602039,1,c54602039)]

private def c1549 : Pratt := .node 1549 2 [(2,2,.two), (3,2,c3), (43,1,c43)]

private def c6197 : Pratt := .node 6197 2 [(2,2,.two), (1549,1,c1549)]

private def c109364657 : Pratt := .node 109364657 3 [(2,4,.two), (1103,1,c1103), (6197,1,c6197)]

private def c8273 : Pratt := .node 8273 3 [(2,4,.two), (11,1,c11), (47,1,c47)]

private def c16547 : Pratt := .node 16547 2 [(2,1,.two), (8273,1,c8273)]

private def c4964101 : Pratt := .node 4964101 10 [(2,2,.two), (3,1,c3), (5,2,c5), (16547,1,c16547)]

private def c109210223 : Pratt := .node 109210223 5 [(2,1,.two), (11,1,c11), (4964101,1,c4964101)]

private def c1301 : Pratt := .node 1301 2 [(2,2,.two), (5,2,c5), (13,1,c13)]

private def c3821 : Pratt := .node 3821 3 [(2,2,.two), (5,1,c5), (191,1,c191)]

private def c109364663 : Pratt := .node 109364663 5 [(2,1,.two), (11,1,c11), (1301,1,c1301), (3821,1,c3821)]

private def c300493 : Pratt := .node 300493 2 [(2,2,.two), (3,2,c3), (17,1,c17), (491,1,c491)]

private def c109379453 : Pratt := .node 109379453 2 [(2,2,.two), (7,1,c7), (13,1,c13), (300493,1,c300493)]

private def c109379461 : Pratt := .node 109379461 2 [(2,2,.two), (3,1,c3), (5,1,c5), (1019,1,c1019), (1789,1,c1789)]

private def c434323 : Pratt := .node 434323 3 [(2,1,.two), (3,4,c3), (7,1,c7), (383,1,c383)]

private def c109449397 : Pratt := .node 109449397 2 [(2,2,.two), (3,2,c3), (7,1,c7), (434323,1,c434323)]

private def c42677 : Pratt := .node 42677 2 [(2,2,.two), (47,1,c47), (227,1,c227)]

private def c109423829 : Pratt := .node 109423829 2 [(2,2,.two), (641,1,c641), (42677,1,c42677)]

private def c983 : Pratt := .node 983 5 [(2,1,.two), (491,1,c491)]

private def c109309601 : Pratt := .node 109309601 3 [(2,5,.two), (5,2,c5), (139,1,c139), (983,1,c983)]

private def c2734129 : Pratt := .node 2734129 11 [(2,4,.two), (3,3,c3), (6329,1,c6329)]

private def c27341291 : Pratt := .node 27341291 2 [(2,1,.two), (5,1,c5), (2734129,1,c2734129)]

private def c54682583 : Pratt := .node 54682583 5 [(2,1,.two), (27341291,1,c27341291)]

private def c109365167 : Pratt := .node 109365167 5 [(2,1,.two), (54682583,1,c54682583)]

private def c2207 : Pratt := .node 2207 5 [(2,1,.two), (1103,1,c1103)]

private def c109365679 : Pratt := .node 109365679 6 [(2,1,.two), (3,2,c3), (2207,1,c2207), (2753,1,c2753)]

private def c2741 : Pratt := .node 2741 2 [(2,2,.two), (5,1,c5), (137,1,c137)]

private def c5483 : Pratt := .node 5483 2 [(2,1,.two), (2741,1,c2741)]

private def c1182825659 : Pratt := .node 1182825659 2 [(2,1,.two), (7,1,c7), (19,1,c19), (811,1,c811), (5483,1,c5483)]

private def c9137 : Pratt := .node 9137 3 [(2,4,.two), (571,1,c571)]

private def c109497809 : Pratt := .node 109497809 3 [(2,4,.two), (7,1,c7), (107,1,c107), (9137,1,c9137)]

private def c4971493 : Pratt := .node 4971493 2 [(2,2,.two), (3,2,c3), (197,1,c197), (701,1,c701)]

private def c109372847 : Pratt := .node 109372847 5 [(2,1,.two), (11,1,c11), (4971493,1,c4971493)]

private def c4937 : Pratt := .node 4937 3 [(2,3,.two), (617,1,c617)]

private def c710929 : Pratt := .node 710929 11 [(2,4,.two), (3,2,c3), (4937,1,c4937)]

private def c109483067 : Pratt := .node 109483067 5 [(2,1,.two), (7,1,c7), (11,1,c11), (710929,1,c710929)]

private def c21617 : Pratt := .node 21617 3 [(2,4,.two), (7,1,c7), (193,1,c193)]

private def c518809 : Pratt := .node 518809 13 [(2,3,.two), (3,1,c3), (21617,1,c21617)]

private def c5188091 : Pratt := .node 5188091 2 [(2,1,.two), (5,1,c5), (518809,1,c518809)]

private def c1182884749 : Pratt := .node 1182884749 2 [(2,2,.two), (3,1,c3), (19,1,c19), (5188091,1,c5188091)]

private def c31468559 : Pratt := .node 31468559 11 [(2,1,.two), (11,1,c11), (61,1,c61), (131,1,c131), (179,1,c179)]

private def c377622709 : Pratt := .node 377622709 2 [(2,2,.two), (3,1,c3), (31468559,1,c31468559)]

private def c4723 : Pratt := .node 4723 2 [(2,1,.two), (3,1,c3), (787,1,c787)]

private def c4562419 : Pratt := .node 4562419 2 [(2,1,.two), (3,1,c3), (7,1,c7), (23,1,c23), (4723,1,c4723)]

private def c109498057 : Pratt := .node 109498057 5 [(2,3,.two), (3,1,c3), (4562419,1,c4562419)]

private def c1307 : Pratt := .node 1307 2 [(2,1,.two), (653,1,c653)]

private def c2423 : Pratt := .node 2423 5 [(2,1,.two), (7,1,c7), (173,1,c173)]

private def c130843 : Pratt := .node 130843 2 [(2,1,.two), (3,3,c3), (2423,1,c2423)]

private def c274986976009 : Pratt := .node 274986976009 13 [(2,3,.two), (3,1,c3), (67,1,c67), (1307,1,c1307), (130843,1,c130843)]

private def c1553 : Pratt := .node 1553 3 [(2,4,.two), (97,1,c97)]

private def c109601423 : Pratt := .node 109601423 5 [(2,1,.two), (7,1,c7), (71,2,c71), (1553,1,c1553)]

private def c245881 : Pratt := .node 245881 14 [(2,3,.two), (3,2,c3), (5,1,c5), (683,1,c683)]

private def c535937 : Pratt := .node 535937 3 [(2,7,.two), (53,1,c53), (79,1,c79)]

private def c70368771415399 : Pratt := .node 70368771415399 3 [(2,1,.two), (3,1,c3), (89,1,c89), (245881,1,c245881), (535937,1,c535937)]

private def c281475085661597 : Pratt := .node 281475085661597 2 [(2,2,.two), (70368771415399,1,c70368771415399)]

private def c1667 : Pratt := .node 1667 2 [(2,1,.two), (7,2,c7), (17,1,c17)]

private def c109501897 : Pratt := .node 109501897 5 [(2,3,.two), (3,1,c3), (7,1,c7), (17,1,c17), (23,1,c23), (1667,1,c1667)]

private def c76147 : Pratt := .node 76147 2 [(2,1,.two), (3,1,c3), (7,3,c7), (37,1,c37)]

private def c109499387 : Pratt := .node 109499387 2 [(2,1,.two), (719,1,c719), (76147,1,c76147)]

private def c21839 : Pratt := .node 21839 11 [(2,1,.two), (61,1,c61), (179,1,c179)]

private def c109675459 : Pratt := .node 109675459 2 [(2,1,.two), (3,4,c3), (31,1,c31), (21839,1,c21839)]

private def c12953 : Pratt := .node 12953 3 [(2,3,.two), (1619,1,c1619)]

private def c109530569 : Pratt := .node 109530569 3 [(2,3,.two), (7,1,c7), (151,1,c151), (12953,1,c12953)]

private def c109601927 : Pratt := .node 109601927 7 [(2,1,.two), (7,2,c7), (31,1,c31), (43,1,c43), (839,1,c839)]

private def c3167 : Pratt := .node 3167 5 [(2,1,.two), (1583,1,c1583)]

private def c4327 : Pratt := .node 4327 3 [(2,1,.two), (3,1,c3), (7,1,c7), (103,1,c103)]

private def c109628873 : Pratt := .node 109628873 3 [(2,3,.two), (3167,1,c3167), (4327,1,c4327)]

private def c64591 : Pratt := .node 64591 3 [(2,1,.two), (3,1,c3), (5,1,c5), (2153,1,c2153)]

private def c109675519 : Pratt := .node 109675519 7 [(2,1,.two), (3,1,c3), (283,1,c283), (64591,1,c64591)]

private def c10958977 : Pratt := .node 10958977 5 [(2,7,.two), (3,4,c3), (7,1,c7), (151,1,c151)]

private def c109589771 : Pratt := .node 109589771 2 [(2,1,.two), (5,1,c5), (10958977,1,c10958977)]

private def c109734721 : Pratt := .node 109734721 7 [(2,6,.two), (3,1,c3), (5,1,c5), (151,1,c151), (757,1,c757)]

private def c3049421 : Pratt := .node 3049421 2 [(2,2,.two), (5,1,c5), (11,1,c11), (83,1,c83), (167,1,c167)]

private def c109779157 : Pratt := .node 109779157 2 [(2,2,.two), (3,2,c3), (3049421,1,c3049421)]

private def c21013 : Pratt := .node 21013 2 [(2,2,.two), (3,1,c3), (17,1,c17), (103,1,c103)]

private def c84053 : Pratt := .node 84053 2 [(2,2,.two), (21013,1,c21013)]

private def c4832554361 : Pratt := .node 4832554361 3 [(2,3,.two), (5,1,c5), (311,1,c311), (479,1,c479), (811,1,c811)]

private def c28995326167 : Pratt := .node 28995326167 3 [(2,1,.two), (3,1,c3), (4832554361,1,c4832554361)]

private def c5045186753059 : Pratt := .node 5045186753059 2 [(2,1,.two), (3,1,c3), (29,1,c29), (28995326167,1,c28995326167)]

private def c73786976294947054099 : Pratt := .node 73786976294947054099 2 [(2,1,.two), (3,1,c3), (29,1,c29), (84053,1,c84053), (5045186753059,1,c5045186753059)]

private def c152389 : Pratt := .node 152389 7 [(2,2,.two), (3,3,c3), (17,1,c17), (83,1,c83)]

private def c1828669 : Pratt := .node 1828669 2 [(2,2,.two), (3,1,c3), (152389,1,c152389)]

private def c18286691 : Pratt := .node 18286691 2 [(2,1,.two), (5,1,c5), (1828669,1,c1828669)]

private def c109720147 : Pratt := .node 109720147 2 [(2,1,.two), (3,1,c3), (18286691,1,c18286691)]

private def c6217 : Pratt := .node 6217 5 [(2,3,.two), (3,1,c3), (7,1,c7), (37,1,c37)]

private def c62171 : Pratt := .node 62171 2 [(2,1,.two), (5,1,c5), (6217,1,c6217)]

private def c109793987 : Pratt := .node 109793987 2 [(2,1,.two), (883,1,c883), (62171,1,c62171)]

private def c1123 : Pratt := .node 1123 2 [(2,1,.two), (3,1,c3), (11,1,c11), (17,1,c17)]

private def c15923 : Pratt := .node 15923 2 [(2,1,.two), (19,1,c19), (419,1,c419)]

private def c143052233 : Pratt := .node 143052233 3 [(2,3,.two), (1123,1,c1123), (15923,1,c15923)]

private def c22679 : Pratt := .node 22679 13 [(2,1,.two), (17,1,c17), (23,1,c23), (29,1,c29)]

private def c14741351 : Pratt := .node 14741351 7 [(2,1,.two), (5,2,c5), (13,1,c13), (22679,1,c22679)]

private def c117930809 : Pratt := .node 117930809 3 [(2,3,.two), (14741351,1,c14741351)]

private def c20693 : Pratt := .node 20693 2 [(2,2,.two), (7,1,c7), (739,1,c739)]

private def c54919223 : Pratt := .node 54919223 5 [(2,1,.two), (1327,1,c1327), (20693,1,c20693)]

private def c109838447 : Pratt := .node 109838447 5 [(2,1,.two), (54919223,1,c54919223)]

private def c9551 : Pratt := .node 9551 11 [(2,1,.two), (5,2,c5), (191,1,c191)]

private def c109740991 : Pratt := .node 109740991 6 [(2,1,.two), (3,1,c3), (5,1,c5), (383,1,c383), (9551,1,c9551)]

private def c6827399 : Pratt := .node 6827399 13 [(2,1,.two), (73,1,c73), (101,1,c101), (463,1,c463)]

private def c4398155816609 : Pratt := .node 4398155816609 3 [(2,5,.two), (41,1,c41), (491,1,c491), (6827399,1,c6827399)]

private def c44533 : Pratt := .node 44533 2 [(2,2,.two), (3,2,c3), (1237,1,c1237)]

private def c3919 : Pratt := .node 3919 3 [(2,1,.two), (3,1,c3), (653,1,c653)]

private def c164599 : Pratt := .node 164599 7 [(2,1,.two), (3,1,c3), (7,1,c7), (3919,1,c3919)]

private def c4937971 : Pratt := .node 4937971 2 [(2,1,.two), (3,1,c3), (5,1,c5), (164599,1,c164599)]

private def c49379711 : Pratt := .node 49379711 29 [(2,1,.two), (5,1,c5), (4937971,1,c4937971)]

private def c70368853438817 : Pratt := .node 70368853438817 3 [(2,5,.two), (44533,1,c44533), (49379711,1,c49379711)]

private def c182579 : Pratt := .node 182579 2 [(2,1,.two), (11,1,c11), (43,1,c43), (193,1,c193)]

private def c109912559 : Pratt := .node 109912559 7 [(2,1,.two), (7,1,c7), (43,1,c43), (182579,1,c182579)]

private def c9601 : Pratt := .node 9601 13 [(2,7,.two), (3,1,c3), (5,2,c5)]

private def c345637 : Pratt := .node 345637 2 [(2,2,.two), (3,2,c3), (9601,1,c9601)]

private def c109912567 : Pratt := .node 109912567 3 [(2,1,.two), (3,1,c3), (53,1,c53), (345637,1,c345637)]

private def c109897789 : Pratt := .node 109897789 2 [(2,2,.two), (3,1,c3), (7,2,c7), (11,1,c11), (13,1,c13), (1307,1,c1307)]

private def c5011099 : Pratt := .node 5011099 2 [(2,1,.two), (3,1,c3), (19,1,c19), (113,1,c113), (389,1,c389)]

private def c110244179 : Pratt := .node 110244179 2 [(2,1,.two), (11,1,c11), (5011099,1,c5011099)]

private def c109957051 : Pratt := .node 109957051 2 [(2,1,.two), (3,2,c3), (5,2,c5), (7,1,c7), (67,1,c67), (521,1,c521)]

private def c11287 : Pratt := .node 11287 3 [(2,1,.two), (3,3,c3), (11,1,c11), (19,1,c19)]

private def c109912807 : Pratt := .node 109912807 3 [(2,1,.two), (3,2,c3), (541,1,c541), (11287,1,c11287)]

private def c35089 : Pratt := .node 35089 11 [(2,4,.two), (3,1,c3), (17,1,c17), (43,1,c43)]

private def c109898749 : Pratt := .node 109898749 2 [(2,2,.two), (3,3,c3), (29,1,c29), (35089,1,c35089)]

private def c691 : Pratt := .node 691 3 [(2,1,.two), (3,1,c3), (5,1,c5), (23,1,c23)]

private def c172751 : Pratt := .node 172751 13 [(2,1,.two), (5,3,c5), (691,1,c691)]

private def c109869637 : Pratt := .node 109869637 2 [(2,2,.two), (3,1,c3), (53,1,c53), (172751,1,c172751)]

private def c54957299 : Pratt := .node 54957299 2 [(2,1,.two), (11,1,c11), (79,1,c79), (103,1,c103), (307,1,c307)]

private def c109914599 : Pratt := .node 109914599 7 [(2,1,.two), (54957299,1,c54957299)]

private def c1787783 : Pratt := .node 1787783 5 [(2,1,.two), (173,1,c173), (5167,1,c5167)]

private def c110842547 : Pratt := .node 110842547 2 [(2,1,.two), (31,1,c31), (1787783,1,c1787783)]

private def c4483 : Pratt := .node 4483 2 [(2,1,.two), (3,3,c3), (83,1,c83)]

private def c233117 : Pratt := .node 233117 3 [(2,2,.two), (13,1,c13), (4483,1,c4483)]

private def c55015613 : Pratt := .node 55015613 2 [(2,2,.two), (59,1,c59), (233117,1,c233117)]

private def c110031227 : Pratt := .node 110031227 2 [(2,1,.two), (55015613,1,c55015613)]

private def c23321 : Pratt := .node 23321 3 [(2,3,.two), (5,1,c5), (11,1,c11), (53,1,c53)]

private def c186569 : Pratt := .node 186569 3 [(2,3,.two), (23321,1,c23321)]

private def c110075711 : Pratt := .node 110075711 7 [(2,1,.two), (5,1,c5), (59,1,c59), (186569,1,c186569)]

private def c109963261 : Pratt := .node 109963261 2 [(2,2,.two), (3,2,c3), (5,1,c5), (11,1,c11), (19,1,c19), (37,1,c37), (79,1,c79)]

private def c19603 : Pratt := .node 19603 2 [(2,1,.two), (3,4,c3), (11,2,c11)]

private def c1019357 : Pratt := .node 1019357 2 [(2,2,.two), (13,1,c13), (19603,1,c19603)]

private def c110090557 : Pratt := .node 110090557 2 [(2,2,.two), (3,3,c3), (1019357,1,c1019357)]

private def c2801 : Pratt := .node 2801 3 [(2,4,.two), (5,2,c5), (7,1,c7)]

private def c1618979 : Pratt := .node 1618979 2 [(2,1,.two), (17,2,c17), (2801,1,c2801)]

private def c110090573 : Pratt := .node 110090573 2 [(2,2,.two), (17,1,c17), (1618979,1,c1618979)]

private def c21294373 : Pratt := .node 21294373 2 [(2,2,.two), (3,1,c3), (11,1,c11), (353,1,c353), (457,1,c457)]

private def c2257203539 : Pratt := .node 2257203539 2 [(2,1,.two), (53,1,c53), (21294373,1,c21294373)]

private def c13591 : Pratt := .node 13591 3 [(2,1,.two), (3,2,c3), (5,1,c5), (151,1,c151)]

private def c217457 : Pratt := .node 217457 3 [(2,4,.two), (13591,1,c13591)]

private def c110033243 : Pratt := .node 110033243 2 [(2,1,.two), (11,1,c11), (23,1,c23), (217457,1,c217457)]

private def c6521 : Pratt := .node 6521 6 [(2,3,.two), (5,1,c5), (163,1,c163)]

private def c13043 : Pratt := .node 13043 2 [(2,1,.two), (6521,1,c6521)]

private def c110135093 : Pratt := .node 110135093 2 [(2,2,.two), (2111,1,c2111), (13043,1,c13043)]

private def c1151 : Pratt := .node 1151 17 [(2,1,.two), (5,2,c5), (23,1,c23)]

private def c3989 : Pratt := .node 3989 2 [(2,2,.two), (997,1,c997)]

private def c47869 : Pratt := .node 47869 2 [(2,2,.two), (3,1,c3), (3989,1,c3989)]

private def c110194439 : Pratt := .node 110194439 11 [(2,1,.two), (1151,1,c1151), (47869,1,c47869)]

private def c5449 : Pratt := .node 5449 7 [(2,3,.two), (3,1,c3), (227,1,c227)]

private def c110135189 : Pratt := .node 110135189 2 [(2,2,.two), (31,1,c31), (163,1,c163), (5449,1,c5449)]

private def c8269 : Pratt := .node 8269 2 [(2,2,.two), (3,1,c3), (13,1,c13), (53,1,c53)]

private def c1968023 : Pratt := .node 1968023 5 [(2,1,.two), (7,1,c7), (17,1,c17), (8269,1,c8269)]

private def c110209289 : Pratt := .node 110209289 3 [(2,3,.two), (7,1,c7), (1968023,1,c1968023)]

private def c31253 : Pratt := .node 31253 2 [(2,2,.two), (13,1,c13), (601,1,c601)]

private def c110135573 : Pratt := .node 110135573 2 [(2,2,.two), (881,1,c881), (31253,1,c31253)]

private def c822347 : Pratt := .node 822347 2 [(2,1,.two), (7,1,c7), (151,1,c151), (389,1,c389)]

private def c110194499 : Pratt := .node 110194499 2 [(2,1,.two), (67,1,c67), (822347,1,c822347)]

private def c4271 : Pratt := .node 4271 7 [(2,1,.two), (5,1,c5), (7,1,c7), (61,1,c61)]

private def c110268679 : Pratt := .node 110268679 3 [(2,1,.two), (3,1,c3), (13,1,c13), (331,1,c331), (4271,1,c4271)]

private def c3793 : Pratt := .node 3793 5 [(2,4,.two), (3,1,c3), (79,1,c79)]

private def c110209409 : Pratt := .node 110209409 3 [(2,7,.two), (227,1,c227), (3793,1,c3793)]

private def c110313233 : Pratt := .node 110313233 3 [(2,4,.two), (43,1,c43), (109,1,c109), (1471,1,c1471)]

private def c191413 : Pratt := .node 191413 2 [(2,2,.two), (3,2,c3), (13,1,c13), (409,1,c409)]

private def c110253889 : Pratt := .node 110253889 26 [(2,6,.two), (3,2,c3), (191413,1,c191413)]

private def c463501 : Pratt := .node 463501 2 [(2,2,.two), (3,2,c3), (5,3,c5), (103,1,c103)]

private def c110313239 : Pratt := .node 110313239 7 [(2,1,.two), (7,1,c7), (17,1,c17), (463501,1,c463501)]

private def c430513 : Pratt := .node 430513 7 [(2,4,.two), (3,1,c3), (8969,1,c8969)]

private def c110211329 : Pratt := .node 110211329 3 [(2,8,.two), (430513,1,c430513)]

private def c110213377 : Pratt := .node 110213377 11 [(2,8,.two), (3,1,c3), (7,1,c7), (13,1,c13), (19,1,c19), (83,1,c83)]

private def c568097 : Pratt := .node 568097 3 [(2,5,.two), (41,1,c41), (433,1,c433)]

private def c110210819 : Pratt := .node 110210819 2 [(2,1,.two), (97,1,c97), (568097,1,c568097)]

private def c28136265109 : Pratt := .node 28136265109 11 [(2,2,.two), (3,1,c3), (7,2,c7), (211,1,c211), (241,1,c241), (941,1,c941)]

private def c140737598075219 : Pratt := .node 140737598075219 2 [(2,1,.two), (41,1,c41), (61,1,c61), (28136265109,1,c28136265109)]

private def c10253 : Pratt := .node 10253 2 [(2,2,.two), (11,1,c11), (233,1,c233)]

private def c61519 : Pratt := .node 61519 3 [(2,1,.two), (3,1,c3), (10253,1,c10253)]

private def c110242049 : Pratt := .node 110242049 3 [(2,8,.two), (7,1,c7), (61519,1,c61519)]

private def c38329 : Pratt := .node 38329 13 [(2,3,.two), (3,1,c3), (1597,1,c1597)]

private def c18397921 : Pratt := .node 18397921 7 [(2,5,.two), (3,1,c3), (5,1,c5), (38329,1,c38329)]

private def c110387527 : Pratt := .node 110387527 3 [(2,1,.two), (3,1,c3), (18397921,1,c18397921)]

private def c53951 : Pratt := .node 53951 7 [(2,1,.two), (5,2,c5), (13,1,c13), (83,1,c83)]

private def c107903 : Pratt := .node 107903 5 [(2,1,.two), (53951,1,c53951)]

private def c110276867 : Pratt := .node 110276867 5 [(2,1,.two), (7,1,c7), (73,1,c73), (107903,1,c107903)]

private def c14009 : Pratt := .node 14009 3 [(2,3,.two), (17,1,c17), (103,1,c103)]

private def c110446957 : Pratt := .node 110446957 5 [(2,2,.two), (3,3,c3), (73,1,c73), (14009,1,c14009)]

private def c110432107 : Pratt := .node 110432107 5 [(2,1,.two), (3,3,c3), (31,1,c31), (41,1,c41), (1609,1,c1609)]

private def c1150489 : Pratt := .node 1150489 11 [(2,3,.two), (3,2,c3), (19,1,c19), (29,2,c29)]

private def c4601957 : Pratt := .node 4601957 2 [(2,2,.two), (1150489,1,c1150489)]

private def c110446969 : Pratt := .node 110446969 7 [(2,3,.two), (3,1,c3), (4601957,1,c4601957)]

private def c149173 : Pratt := .node 149173 2 [(2,2,.two), (3,1,c3), (31,1,c31), (401,1,c401)]

private def c55194011 : Pratt := .node 55194011 6 [(2,1,.two), (5,1,c5), (37,1,c37), (149173,1,c149173)]

private def c110388023 : Pratt := .node 110388023 5 [(2,1,.two), (55194011,1,c55194011)]

private def c18701 : Pratt := .node 18701 2 [(2,2,.two), (5,2,c5), (11,1,c11), (17,1,c17)]

private def c10581799 : Pratt := .node 10581799 6 [(2,1,.two), (3,1,c3), (1013,1,c1013), (1741,1,c1741)]

private def c44711 : Pratt := .node 44711 7 [(2,1,.two), (5,1,c5), (17,1,c17), (263,1,c263)]

private def c357689 : Pratt := .node 357689 3 [(2,3,.two), (44711,1,c44711)]

private def c4292269 : Pratt := .node 4292269 2 [(2,2,.two), (3,1,c3), (357689,1,c357689)]

private def c38011 : Pratt := .node 38011 2 [(2,1,.two), (3,1,c3), (5,1,c5), (7,1,c7), (181,1,c181)]

private def c193793 : Pratt := .node 193793 3 [(2,8,.two), (757,1,c757)]

private def c1281730235803 : Pratt := .node 1281730235803 2 [(2,1,.two), (3,1,c3), (29,1,c29), (38011,1,c38011), (193793,1,c193793)]

private def c55015309574999070071 : Pratt := .node 55015309574999070071 13 [(2,1,.two), (5,1,c5), (4292269,1,c4292269), (1281730235803,1,c1281730235803)]

private def c39918776193760146641386761077531 : Pratt := .node 39918776193760146641386761077531 2 [(2,1,.two), (5,1,c5), (6857,1,c6857), (10581799,1,c10581799), (55015309574999070071,1,c55015309574999070071)]

private def c174224571863520493293247799005065351385243 : Pratt := .node 174224571863520493293247799005065351385243 2 [(2,1,.two), (3,1,c3), (97,1,c97), (401,1,c401), (18701,1,c18701), (39918776193760146641386761077531,1,c39918776193760146641386761077531)]

private def c696898287454081973172991196020261405540973 : Pratt := .node 696898287454081973172991196020261405540973 2 [(2,2,.two), (174224571863520493293247799005065351385243,1,c174224571863520493293247799005065351385243)]

private def c110491561 : Pratt := .node 110491561 7 [(2,3,.two), (3,3,c3), (5,1,c5), (263,1,c263), (389,1,c389)]

private def c110432603 : Pratt := .node 110432603 2 [(2,1,.two), (7,1,c7), (31,1,c31), (53,1,c53), (4801,1,c4801)]

private def c26209 : Pratt := .node 26209 11 [(2,5,.two), (3,2,c3), (7,1,c7), (13,1,c13)]

private def c8700025133 : Pratt := .node 8700025133 2 [(2,2,.two), (31,1,c31), (2677,1,c2677), (26209,1,c26209)]

private def c593 : Pratt := .node 593 3 [(2,4,.two), (37,1,c37)]

private def c1187 : Pratt := .node 1187 2 [(2,1,.two), (593,1,c593)]

private def c3877 : Pratt := .node 3877 2 [(2,2,.two), (3,1,c3), (17,1,c17), (19,1,c19)]

private def c110447977 : Pratt := .node 110447977 7 [(2,3,.two), (3,1,c3), (1187,1,c1187), (3877,1,c3877)]

private def c5273 : Pratt := .node 5273 3 [(2,3,.two), (659,1,c659)]

private def c232013 : Pratt := .node 232013 2 [(2,2,.two), (11,1,c11), (5273,1,c5273)]

private def c110438189 : Pratt := .node 110438189 2 [(2,2,.two), (7,1,c7), (17,1,c17), (232013,1,c232013)]

private def c489427 : Pratt := .node 489427 2 [(2,1,.two), (3,1,c3), (7,1,c7), (43,1,c43), (271,1,c271)]

private def c110610503 : Pratt := .node 110610503 5 [(2,1,.two), (113,1,c113), (489427,1,c489427)]

private def c1174669 : Pratt := .node 1174669 2 [(2,2,.two), (3,1,c3), (11,2,c11), (809,1,c809)]

private def c49336099 : Pratt := .node 49336099 2 [(2,1,.two), (3,1,c3), (7,1,c7), (1174669,1,c1174669)]

private def c137549044013 : Pratt := .node 137549044013 2 [(2,2,.two), (17,1,c17), (41,1,c41), (49336099,1,c49336099)]

private def c18437563 : Pratt := .node 18437563 2 [(2,1,.two), (3,2,c3), (11,1,c11), (13,2,c13), (19,1,c19), (29,1,c29)]

private def c110625379 : Pratt := .node 110625379 2 [(2,1,.two), (3,1,c3), (18437563,1,c18437563)]

private def c4093 : Pratt := .node 4093 2 [(2,2,.two), (3,1,c3), (11,1,c11), (31,1,c31)]

private def c101301751 : Pratt := .node 101301751 3 [(2,1,.two), (3,2,c3), (5,3,c5), (11,1,c11), (4093,1,c4093)]

private def c549865904429 : Pratt := .node 549865904429 2 [(2,2,.two), (23,1,c23), (59,1,c59), (101301751,1,c101301751)]

private def c45779 : Pratt := .node 45779 2 [(2,1,.two), (47,1,c47), (487,1,c487)]

private def c110510507 : Pratt := .node 110510507 2 [(2,1,.two), (17,1,c17), (71,1,c71), (45779,1,c45779)]

private def c588433 : Pratt := .node 588433 5 [(2,4,.two), (3,1,c3), (13,1,c13), (23,1,c23), (41,1,c41)]

private def c55312703 : Pratt := .node 55312703 5 [(2,1,.two), (47,1,c47), (588433,1,c588433)]

private def c110625407 : Pratt := .node 110625407 5 [(2,1,.two), (55312703,1,c55312703)]

private def c100609 : Pratt := .node 100609 7 [(2,8,.two), (3,1,c3), (131,1,c131)]

private def c1006091 : Pratt := .node 1006091 2 [(2,1,.two), (5,1,c5), (100609,1,c100609)]

private def c110670011 : Pratt := .node 110670011 2 [(2,1,.two), (5,1,c5), (11,1,c11), (1006091,1,c1006091)]

private def c56929 : Pratt := .node 56929 14 [(2,5,.two), (3,1,c3), (593,1,c593)]

private def c3074167 : Pratt := .node 3074167 5 [(2,1,.two), (3,3,c3), (56929,1,c56929)]

private def c18445003 : Pratt := .node 18445003 2 [(2,1,.two), (3,1,c3), (3074167,1,c3074167)]

private def c110670019 : Pratt := .node 110670019 2 [(2,1,.two), (3,1,c3), (18445003,1,c18445003)]

private def c494129 : Pratt := .node 494129 3 [(2,4,.two), (89,1,c89), (347,1,c347)]

private def c110684897 : Pratt := .node 110684897 3 [(2,5,.two), (7,1,c7), (494129,1,c494129)]

private def c1559 : Pratt := .node 1559 19 [(2,1,.two), (19,1,c19), (41,1,c41)]

private def c110567399 : Pratt := .node 110567399 13 [(2,1,.two), (1559,1,c1559), (35461,1,c35461)]

private def c82301 : Pratt := .node 82301 2 [(2,2,.two), (5,2,c5), (823,1,c823)]

private def c27653137 : Pratt := .node 27653137 10 [(2,4,.two), (3,1,c3), (7,1,c7), (82301,1,c82301)]

private def c110612549 : Pratt := .node 110612549 2 [(2,2,.two), (27653137,1,c27653137)]

private def c1730149 : Pratt := .node 1730149 2 [(2,2,.two), (3,1,c3), (7,1,c7), (43,1,c43), (479,1,c479)]

private def c110729537 : Pratt := .node 110729537 3 [(2,6,.two), (1730149,1,c1730149)]

private def c3299 : Pratt := .node 3299 2 [(2,1,.two), (17,1,c17), (97,1,c97)]

private def c6599 : Pratt := .node 6599 13 [(2,1,.two), (3299,1,c3299)]

private def c110744419 : Pratt := .node 110744419 2 [(2,1,.two), (3,1,c3), (2797,1,c2797), (6599,1,c6599)]

private def c2999 : Pratt := .node 2999 17 [(2,1,.two), (1499,1,c1499)]

private def c110789059 : Pratt := .node 110789059 3 [(2,1,.two), (3,1,c3), (47,1,c47), (131,1,c131), (2999,1,c2999)]

private def c17474987 : Pratt := .node 17474987 2 [(2,1,.two), (23,2,c23), (83,1,c83), (199,1,c199)]

private def c244649819 : Pratt := .node 244649819 2 [(2,1,.two), (7,1,c7), (17474987,1,c17474987)]

private def c21881 : Pratt := .node 21881 3 [(2,3,.two), (5,1,c5), (547,1,c547)]

private def c110674099 : Pratt := .node 110674099 2 [(2,1,.two), (3,2,c3), (281,1,c281), (21881,1,c21881)]

private def c383101 : Pratt := .node 383101 7 [(2,2,.two), (3,1,c3), (5,2,c5), (1277,1,c1277)]

private def c144045977 : Pratt := .node 144045977 3 [(2,3,.two), (47,1,c47), (383101,1,c383101)]

private def c1621 : Pratt := .node 1621 2 [(2,2,.two), (3,4,c3), (5,1,c5)]

private def c110756447 : Pratt := .node 110756447 5 [(2,1,.two), (127,1,c127), (269,1,c269), (1621,1,c1621)]

private def c673 : Pratt := .node 673 5 [(2,5,.two), (3,1,c3), (7,1,c7)]

private def c3923 : Pratt := .node 3923 2 [(2,1,.two), (37,1,c37), (53,1,c53)]

private def c110887519 : Pratt := .node 110887519 6 [(2,1,.two), (3,1,c3), (7,1,c7), (673,1,c673), (3923,1,c3923)]

private def c27701017 : Pratt := .node 27701017 5 [(2,3,.two), (3,1,c3), (7,1,c7), (23,1,c23), (67,1,c67), (107,1,c107)]

private def c110804069 : Pratt := .node 110804069 2 [(2,2,.two), (27701017,1,c27701017)]

private def c37139 : Pratt := .node 37139 2 [(2,1,.two), (31,1,c31), (599,1,c599)]

private def c110748499 : Pratt := .node 110748499 2 [(2,1,.two), (3,1,c3), (7,1,c7), (71,1,c71), (37139,1,c37139)]

private def c376837 : Pratt := .node 376837 2 [(2,2,.two), (3,1,c3), (31,1,c31), (1013,1,c1013)]

private def c110790079 : Pratt := .node 110790079 15 [(2,1,.two), (3,1,c3), (7,2,c7), (376837,1,c376837)]

private def c99241 : Pratt := .node 99241 11 [(2,3,.two), (3,1,c3), (5,1,c5), (827,1,c827)]

private def c3947 : Pratt := .node 3947 2 [(2,1,.two), (1973,1,c1973)]

private def c173669 : Pratt := .node 173669 2 [(2,2,.two), (11,1,c11), (3947,1,c3947)]

private def c34470170459 : Pratt := .node 34470170459 2 [(2,1,.two), (99241,1,c99241), (173669,1,c173669)]

private def c133321 : Pratt := .node 133321 28 [(2,3,.two), (3,1,c3), (5,1,c5), (11,1,c11), (101,1,c101)]

private def c110923073 : Pratt := .node 110923073 3 [(2,6,.two), (13,1,c13), (133321,1,c133321)]

private def c2861 : Pratt := .node 2861 2 [(2,2,.two), (5,1,c5), (11,1,c11), (13,1,c13)]

private def c110863751 : Pratt := .node 110863751 11 [(2,1,.two), (5,4,c5), (31,1,c31), (2861,1,c2861)]

private def c110923097 : Pratt := .node 110923097 3 [(2,3,.two), (17,1,c17), (227,1,c227), (3593,1,c3593)]

private def c110967761 : Pratt := .node 110967761 3 [(2,4,.two), (5,1,c5), (751,1,c751), (1847,1,c1847)]

private def c111268691 : Pratt := .node 111268691 2 [(2,1,.two), (5,1,c5), (13,1,c13), (59,1,c59), (89,1,c89), (163,1,c163)]

private def c169249 : Pratt := .node 169249 13 [(2,5,.two), (3,1,c3), (41,1,c41), (43,1,c43)]

private def c13878419 : Pratt := .node 13878419 2 [(2,1,.two), (41,1,c41), (169249,1,c169249)]

private def c111027353 : Pratt := .node 111027353 3 [(2,3,.two), (13878419,1,c13878419)]

private def c23689 : Pratt := .node 23689 11 [(2,3,.two), (3,2,c3), (7,1,c7), (47,1,c47)]

private def c236891 : Pratt := .node 236891 2 [(2,1,.two), (5,1,c5), (23689,1,c23689)]

private def c110864989 : Pratt := .node 110864989 2 [(2,2,.two), (3,2,c3), (13,1,c13), (236891,1,c236891)]

private def c3960049 : Pratt := .node 3960049 13 [(2,4,.two), (3,1,c3), (17,1,c17), (23,1,c23), (211,1,c211)]

private def c110881373 : Pratt := .node 110881373 2 [(2,2,.two), (7,1,c7), (3960049,1,c3960049)]

private def c2713 : Pratt := .node 2713 5 [(2,3,.two), (3,1,c3), (113,1,c113)]

private def c10853 : Pratt := .node 10853 2 [(2,2,.two), (2713,1,c2713)]

private def c110982779 : Pratt := .node 110982779 2 [(2,1,.two), (5113,1,c5113), (10853,1,c10853)]

private def c13397 : Pratt := .node 13397 2 [(2,2,.two), (17,1,c17), (197,1,c197)]

private def c110927161 : Pratt := .node 110927161 13 [(2,3,.two), (3,2,c3), (5,1,c5), (23,1,c23), (13397,1,c13397)]

private def c35801 : Pratt := .node 35801 3 [(2,3,.two), (5,2,c5), (179,1,c179)]

private def c1790051 : Pratt := .node 1790051 2 [(2,1,.two), (5,2,c5), (35801,1,c35801)]

private def c110983163 : Pratt := .node 110983163 2 [(2,1,.two), (31,1,c31), (1790051,1,c1790051)]

private def c6679 : Pratt := .node 6679 7 [(2,1,.two), (3,2,c3), (7,1,c7), (53,1,c53)]

private def c15619 : Pratt := .node 15619 7 [(2,1,.two), (3,1,c3), (19,1,c19), (137,1,c137)]

private def c164624261 : Pratt := .node 164624261 11 [(2,2,.two), (5,1,c5), (17,1,c17), (31,1,c31), (15619,1,c15619)]

private def c8796203513753 : Pratt := .node 8796203513753 3 [(2,3,.two), (6679,1,c6679), (164624261,1,c164624261)]

private def c12487 : Pratt := .node 12487 3 [(2,1,.two), (3,1,c3), (2081,1,c2081)]

private def c13311143 : Pratt := .node 13311143 5 [(2,1,.two), (13,1,c13), (41,1,c41), (12487,1,c12487)]

private def c10861892689 : Pratt := .node 10861892689 11 [(2,4,.two), (3,1,c3), (17,1,c17), (13311143,1,c13311143)]

private def c281475087142747 : Pratt := .node 281475087142747 2 [(2,1,.two), (3,1,c3), (7,1,c7), (617,1,c617), (10861892689,1,c10861892689)]

private def c111146597 : Pratt := .node 111146597 2 [(2,2,.two), (11,1,c11), (991,1,c991), (2549,1,c2549)]

private def c9586909 : Pratt := .node 9586909 7 [(2,2,.two), (3,2,c3), (283,1,c283), (941,1,c941)]

private def c115042909 : Pratt := .node 115042909 10 [(2,2,.two), (3,1,c3), (9586909,1,c9586909)]

private def c4877 : Pratt := .node 4877 2 [(2,2,.two), (23,1,c23), (53,1,c53)]

private def c111000521 : Pratt := .node 111000521 6 [(2,3,.two), (5,1,c5), (569,1,c569), (4877,1,c4877)]

private def c3704887 : Pratt := .node 3704887 3 [(2,1,.two), (3,3,c3), (19,1,c19), (23,1,c23), (157,1,c157)]

private def c111146611 : Pratt := .node 111146611 3 [(2,1,.two), (3,1,c3), (5,1,c5), (3704887,1,c3704887)]

private def c111102127 : Pratt := .node 111102127 5 [(2,1,.two), (3,1,c3), (2333,1,c2333), (7937,1,c7937)]

private def c27701 : Pratt := .node 27701 2 [(2,2,.two), (5,2,c5), (277,1,c277)]

private def c831031 : Pratt := .node 831031 6 [(2,1,.two), (3,1,c3), (5,1,c5), (27701,1,c27701)]

private def c113020217 : Pratt := .node 113020217 3 [(2,3,.two), (17,1,c17), (831031,1,c831031)]

private def c1993 : Pratt := .node 1993 5 [(2,3,.two), (3,1,c3), (83,1,c83)]

private def c111161569 : Pratt := .node 111161569 11 [(2,5,.two), (3,1,c3), (7,1,c7), (83,1,c83), (1993,1,c1993)]

private def c111206257 : Pratt := .node 111206257 5 [(2,4,.two), (3,1,c3), (7,1,c7), (43,2,c43), (179,1,c179)]

private def c7757 : Pratt := .node 7757 2 [(2,2,.two), (7,1,c7), (277,1,c277)]

private def c62057 : Pratt := .node 62057 3 [(2,3,.two), (7757,1,c7757)]

private def c868799 : Pratt := .node 868799 7 [(2,1,.two), (7,1,c7), (62057,1,c62057)]

private def c111206273 : Pratt := .node 111206273 3 [(2,7,.two), (868799,1,c868799)]

private def c15269 : Pratt := .node 15269 2 [(2,2,.two), (11,1,c11), (347,1,c347)]

private def c28627 : Pratt := .node 28627 5 [(2,1,.two), (3,1,c3), (13,1,c13), (367,1,c367)]

private def c4398157181107 : Pratt := .node 4398157181107 2 [(2,1,.two), (3,2,c3), (13,1,c13), (43,1,c43), (15269,1,c15269), (28627,1,c28627)]

private def c48953 : Pratt := .node 48953 3 [(2,3,.two), (29,1,c29), (211,1,c211)]

private def c55610609 : Pratt := .node 55610609 3 [(2,4,.two), (71,1,c71), (48953,1,c48953)]

private def c111221219 : Pratt := .node 111221219 2 [(2,1,.two), (55610609,1,c55610609)]

private def c111163553 : Pratt := .node 111163553 3 [(2,5,.two), (59,1,c59), (97,1,c97), (607,1,c607)]

private def c520213 : Pratt := .node 520213 2 [(2,2,.two), (3,1,c3), (7,1,c7), (11,1,c11), (563,1,c563)]

private def c111325583 : Pratt := .node 111325583 5 [(2,1,.two), (107,1,c107), (520213,1,c520213)]

private def c3851 : Pratt := .node 3851 2 [(2,1,.two), (5,2,c5), (7,1,c7), (11,1,c11)]

private def c7703 : Pratt := .node 7703 5 [(2,1,.two), (3851,1,c3851)]

private def c111169697 : Pratt := .node 111169697 3 [(2,5,.two), (11,1,c11), (41,1,c41), (7703,1,c7703)]

private def c103669 : Pratt := .node 103669 6 [(2,2,.two), (3,1,c3), (53,1,c53), (163,1,c163)]

private def c111340507 : Pratt := .node 111340507 2 [(2,1,.two), (3,1,c3), (179,1,c179), (103669,1,c103669)]

private def c10459 : Pratt := .node 10459 2 [(2,1,.two), (3,2,c3), (7,1,c7), (83,1,c83)]

private def c111325597 : Pratt := .node 111325597 2 [(2,2,.two), (3,1,c3), (887,1,c887), (10459,1,c10459)]

private def c25747 : Pratt := .node 25747 2 [(2,1,.two), (3,1,c3), (7,1,c7), (613,1,c613)]

private def c111227041 : Pratt := .node 111227041 22 [(2,5,.two), (3,3,c3), (5,1,c5), (25747,1,c25747)]

private def c4177 : Pratt := .node 4177 5 [(2,4,.two), (3,2,c3), (29,1,c29)]

private def c111266927 : Pratt := .node 111266927 5 [(2,1,.two), (19,1,c19), (701,1,c701), (4177,1,c4177)]

private def c192961 : Pratt := .node 192961 11 [(2,6,.two), (3,2,c3), (5,1,c5), (67,1,c67)]

private def c46678861 : Pratt := .node 46678861 6 [(2,2,.two), (3,2,c3), (5,1,c5), (173,1,c173), (1499,1,c1499)]

private def c2251799924355251 : Pratt := .node 2251799924355251 2 [(2,1,.two), (5,3,c5), (192961,1,c192961), (46678861,1,c46678861)]

private def c111685793 : Pratt := .node 111685793 3 [(2,5,.two), (23,1,c23), (43,1,c43), (3529,1,c3529)]

private def c2029 : Pratt := .node 2029 2 [(2,2,.two), (3,1,c3), (13,2,c13)]

private def c111400217 : Pratt := .node 111400217 3 [(2,3,.two), (2029,1,c2029), (6863,1,c6863)]

private def c4409 : Pratt := .node 4409 3 [(2,3,.two), (19,1,c19), (29,1,c29)]

private def c8819 : Pratt := .node 8819 2 [(2,1,.two), (4409,1,c4409)]

private def c7566703 : Pratt := .node 7566703 3 [(2,1,.two), (3,1,c3), (11,1,c11), (13,1,c13), (8819,1,c8819)]

private def c63857 : Pratt := .node 63857 3 [(2,4,.two), (13,1,c13), (307,1,c307)]

private def c315662264677 : Pratt := .node 315662264677 2 [(2,2,.two), (3,4,c3), (11,1,c11), (19,1,c19), (73,1,c73), (63857,1,c63857)]

private def c3184498781363625871 : Pratt := .node 3184498781363625871 3 [(2,1,.two), (3,1,c3), (5,1,c5), (17,1,c17), (131,1,c131), (151,1,c151), (315662264677,1,c315662264677)]

private def c19807040628566084398496063287 : Pratt := .node 19807040628566084398496063287 6 [(2,1,.two), (3,1,c3), (137,1,c137), (7566703,1,c7566703), (3184498781363625871,1,c3184498781363625871)]

private def c21803 : Pratt := .node 21803 2 [(2,1,.two), (11,1,c11), (991,1,c991)]

private def c43607 : Pratt := .node 43607 5 [(2,1,.two), (21803,1,c21803)]

private def c261643 : Pratt := .node 261643 2 [(2,1,.two), (3,1,c3), (43607,1,c43607)]

private def c111459919 : Pratt := .node 111459919 7 [(2,1,.two), (3,1,c3), (71,1,c71), (261643,1,c261643)]

private def c111445001 : Pratt := .node 111445001 3 [(2,3,.two), (5,4,c5), (31,1,c31), (719,1,c719)]

private def c128621 : Pratt := .node 128621 2 [(2,2,.two), (5,1,c5), (59,1,c59), (109,1,c109)]

private def c111385787 : Pratt := .node 111385787 2 [(2,1,.two), (433,1,c433), (128621,1,c128621)]

private def c111519647 : Pratt := .node 111519647 7 [(2,1,.two), (7,1,c7), (149,1,c149), (193,1,c193), (277,1,c277)]

private def c5279 : Pratt := .node 5279 7 [(2,1,.two), (7,1,c7), (13,1,c13), (29,1,c29)]

private def c263951 : Pratt := .node 263951 7 [(2,1,.two), (5,2,c5), (5279,1,c5279)]

private def c111387323 : Pratt := .node 111387323 2 [(2,1,.two), (211,1,c211), (263951,1,c263951)]

private def c9001 : Pratt := .node 9001 7 [(2,3,.two), (3,2,c3), (5,3,c5)]

private def c112314479 : Pratt := .node 112314479 14 [(2,1,.two), (17,1,c17), (367,1,c367), (9001,1,c9001)]

private def c501829 : Pratt := .node 501829 17 [(2,2,.two), (3,1,c3), (19,1,c19), (31,1,c31), (71,1,c71)]

private def c111406039 : Pratt := .node 111406039 3 [(2,1,.two), (3,1,c3), (37,1,c37), (501829,1,c501829)]

private def c163841 : Pratt := .node 163841 3 [(2,15,.two), (5,1,c5)]

private def c113377973 : Pratt := .node 113377973 2 [(2,2,.two), (173,1,c173), (163841,1,c163841)]

private def c55752419 : Pratt := .node 55752419 2 [(2,1,.two), (17,1,c17), (461,1,c461), (3557,1,c3557)]

private def c111504839 : Pratt := .node 111504839 17 [(2,1,.two), (55752419,1,c55752419)]

private def c33569 : Pratt := .node 33569 3 [(2,5,.two), (1049,1,c1049)]

private def c111449081 : Pratt := .node 111449081 3 [(2,3,.two), (5,1,c5), (83,1,c83), (33569,1,c33569)]

private def c439289 : Pratt := .node 439289 3 [(2,3,.two), (43,1,c43), (1277,1,c1277)]

private def c111579407 : Pratt := .node 111579407 5 [(2,1,.two), (127,1,c127), (439289,1,c439289)]

private def c111468107 : Pratt := .node 111468107 2 [(2,1,.two), (61,1,c61), (107,1,c107), (8539,1,c8539)]

private def c1489 : Pratt := .node 1489 14 [(2,4,.two), (3,1,c3), (31,1,c31)]

private def c363317 : Pratt := .node 363317 2 [(2,2,.two), (61,1,c61), (1489,1,c1489)]

private def c115534807 : Pratt := .node 115534807 5 [(2,1,.two), (3,1,c3), (53,1,c53), (363317,1,c363317)]

private def c14221 : Pratt := .node 14221 2 [(2,2,.two), (3,2,c3), (5,1,c5), (79,1,c79)]

private def c3981881 : Pratt := .node 3981881 3 [(2,3,.two), (5,1,c5), (7,1,c7), (14221,1,c14221)]

private def c7963763 : Pratt := .node 7963763 2 [(2,1,.two), (3981881,1,c3981881)]

private def c111492683 : Pratt := .node 111492683 2 [(2,1,.two), (7,1,c7), (7963763,1,c7963763)]

private def c763787 : Pratt := .node 763787 2 [(2,1,.two), (521,1,c521), (733,1,c733)]

private def c111512903 : Pratt := .node 111512903 5 [(2,1,.two), (73,1,c73), (763787,1,c763787)]

private def c27924733 : Pratt := .node 27924733 5 [(2,2,.two), (3,2,c3), (11,1,c11), (151,1,c151), (467,1,c467)]

private def c111698933 : Pratt := .node 111698933 2 [(2,2,.two), (27924733,1,c27924733)]

private def c17551 : Pratt := .node 17551 3 [(2,1,.two), (3,3,c3), (5,2,c5), (13,1,c13)]

private def c1053061 : Pratt := .node 1053061 2 [(2,2,.two), (3,1,c3), (5,1,c5), (17551,1,c17551)]

private def c111624467 : Pratt := .node 111624467 2 [(2,1,.two), (53,1,c53), (1053061,1,c1053061)]

private def c111743777 : Pratt := .node 111743777 3 [(2,5,.two), (71,1,c71), (137,1,c137), (359,1,c359)]

private def c2213 : Pratt := .node 2213 2 [(2,2,.two), (7,1,c7), (79,1,c79)]

private def c111698963 : Pratt := .node 111698963 2 [(2,1,.two), (2213,1,c2213), (25237,1,c25237)]

private def c13969841 : Pratt := .node 13969841 6 [(2,4,.two), (5,1,c5), (31,1,c31), (43,1,c43), (131,1,c131)]

private def c111758729 : Pratt := .node 111758729 3 [(2,3,.two), (13969841,1,c13969841)]

private def c111743791 : Pratt := .node 111743791 21 [(2,1,.two), (3,1,c3), (5,1,c5), (631,1,c631), (5903,1,c5903)]

private def c111684497 : Pratt := .node 111684497 6 [(2,4,.two), (7,1,c7), (11,1,c11), (269,1,c269), (337,1,c337)]

private def c2326771 : Pratt := .node 2326771 2 [(2,1,.two), (3,2,c3), (5,1,c5), (103,1,c103), (251,1,c251)]

private def c111685009 : Pratt := .node 111685009 11 [(2,4,.two), (3,1,c3), (2326771,1,c2326771)]

private def c14197 : Pratt := .node 14197 11 [(2,2,.two), (3,1,c3), (7,1,c7), (13,2,c13)]

private def c27939697 : Pratt := .node 27939697 5 [(2,4,.two), (3,1,c3), (41,1,c41), (14197,1,c14197)]

private def c111758789 : Pratt := .node 111758789 2 [(2,2,.two), (27939697,1,c27939697)]

private def c28081 : Pratt := .node 28081 19 [(2,4,.two), (3,3,c3), (5,1,c5), (13,1,c13)]

private def c111818543 : Pratt := .node 111818543 5 [(2,1,.two), (11,1,c11), (181,1,c181), (28081,1,c28081)]

private def c39097 : Pratt := .node 39097 5 [(2,3,.two), (3,3,c3), (181,1,c181)]

private def c4019 : Pratt := .node 4019 2 [(2,1,.two), (7,2,c7), (41,1,c41)]

private def c6848377 : Pratt := .node 6848377 5 [(2,3,.two), (3,1,c3), (71,1,c71), (4019,1,c4019)]

private def c192836599567 : Pratt := .node 192836599567 5 [(2,1,.two), (3,1,c3), (13,1,c13), (19,2,c19), (6848377,1,c6848377)]

private def c4722366482869756017637 : Pratt := .node 4722366482869756017637 5 [(2,2,.two), (3,2,c3), (127,1,c127), (137,1,c137), (39097,1,c39097), (192836599567,1,c192836599567)]

private def c1693103 : Pratt := .node 1693103 5 [(2,1,.two), (839,1,c839), (1009,1,c1009)]

private def c111744799 : Pratt := .node 111744799 3 [(2,1,.two), (3,1,c3), (11,1,c11), (1693103,1,c1693103)]

private def c1933 : Pratt := .node 1933 5 [(2,2,.two), (3,1,c3), (7,1,c7), (23,1,c23)]

private def c23197 : Pratt := .node 23197 2 [(2,2,.two), (3,1,c3), (1933,1,c1933)]

private def c111716753 : Pratt := .node 111716753 3 [(2,4,.two), (7,1,c7), (43,1,c43), (23197,1,c23197)]

private def c111747871 : Pratt := .node 111747871 6 [(2,1,.two), (3,3,c3), (5,1,c5), (13,2,c13), (31,1,c31), (79,1,c79)]

private def c5179 : Pratt := .node 5179 2 [(2,1,.two), (3,1,c3), (863,1,c863)]

private def c111762821 : Pratt := .node 111762821 2 [(2,2,.two), (5,1,c5), (13,1,c13), (83,1,c83), (5179,1,c5179)]

private def c16879 : Pratt := .node 16879 3 [(2,1,.two), (3,1,c3), (29,1,c29), (97,1,c97)]

private def c15277182901 : Pratt := .node 15277182901 2 [(2,2,.two), (3,1,c3), (5,2,c5), (7,1,c7), (431,1,c431), (16879,1,c16879)]

private def c274989292219 : Pratt := .node 274989292219 3 [(2,1,.two), (3,2,c3), (15277182901,1,c15277182901)]

private def c769 : Pratt := .node 769 11 [(2,8,.two), (3,1,c3)]

private def c18457 : Pratt := .node 18457 5 [(2,3,.two), (3,1,c3), (769,1,c769)]

private def c111923249 : Pratt := .node 111923249 3 [(2,4,.two), (379,1,c379), (18457,1,c18457)]

private def c111807677 : Pratt := .node 111807677 2 [(2,2,.two), (71,1,c71), (73,1,c73), (5393,1,c5393)]

private def c41621 : Pratt := .node 41621 3 [(2,2,.two), (5,1,c5), (2081,1,c2081)]

private def c83243 : Pratt := .node 83243 2 [(2,1,.two), (41621,1,c41621)]

private def c4661609 : Pratt := .node 4661609 3 [(2,3,.two), (7,1,c7), (83243,1,c83243)]

private def c111878617 : Pratt := .node 111878617 5 [(2,3,.two), (3,1,c3), (4661609,1,c4661609)]

private def c111983099 : Pratt := .node 111983099 2 [(2,1,.two), (31,1,c31), (1013,1,c1013), (1783,1,c1783)]

private def c1153 : Pratt := .node 1153 5 [(2,7,.two), (3,2,c3)]

private def c112020869 : Pratt := .node 112020869 2 [(2,2,.two), (107,1,c107), (227,1,c227), (1153,1,c1153)]

private def c74161 : Pratt := .node 74161 7 [(2,4,.two), (3,2,c3), (5,1,c5), (103,1,c103)]

private def c111983111 : Pratt := .node 111983111 13 [(2,1,.two), (5,1,c5), (151,1,c151), (74161,1,c74161)]

private def c2000767 : Pratt := .node 2000767 6 [(2,1,.two), (3,1,c3), (139,1,c139), (2399,1,c2399)]

private def c8003069 : Pratt := .node 8003069 2 [(2,2,.two), (2000767,1,c2000767)]

private def c112042967 : Pratt := .node 112042967 5 [(2,1,.two), (7,1,c7), (8003069,1,c8003069)]

private def c42967 : Pratt := .node 42967 3 [(2,1,.two), (3,2,c3), (7,1,c7), (11,1,c11), (31,1,c31)]

private def c112057937 : Pratt := .node 112057937 3 [(2,4,.two), (163,1,c163), (42967,1,c42967)]

private def c6257 : Pratt := .node 6257 3 [(2,4,.two), (17,1,c17), (23,1,c23)]

private def c1402201 : Pratt := .node 1402201 7 [(2,3,.two), (3,2,c3), (5,2,c5), (19,1,c19), (41,1,c41)]

private def c288230376262932899 : Pratt := .node 288230376262932899 2 [(2,1,.two), (197,1,c197), (199,1,c199), (419,1,c419), (6257,1,c6257), (1402201,1,c1402201)]

private def c4993 : Pratt := .node 4993 5 [(2,7,.two), (3,1,c3), (13,1,c13)]

private def c109847 : Pratt := .node 109847 5 [(2,1,.two), (11,1,c11), (4993,1,c4993)]

private def c128520991 : Pratt := .node 128520991 3 [(2,1,.two), (3,2,c3), (5,1,c5), (13,1,c13), (109847,1,c109847)]

private def c111931433 : Pratt := .node 111931433 3 [(2,3,.two), (19,1,c19), (23,1,c23), (101,1,c101), (317,1,c317)]

private def c28183 : Pratt := .node 28183 3 [(2,1,.two), (3,1,c3), (7,1,c7), (11,1,c11), (61,1,c61)]

private def c113915687 : Pratt := .node 113915687 5 [(2,1,.two), (43,1,c43), (47,1,c47), (28183,1,c28183)]

private def c112117829 : Pratt := .node 112117829 2 [(2,2,.two), (29,1,c29), (317,1,c317), (3049,1,c3049)]

private def c5711 : Pratt := .node 5711 19 [(2,1,.two), (5,1,c5), (571,1,c571)]

private def c11423 : Pratt := .node 11423 5 [(2,1,.two), (5711,1,c5711)]

private def c342691 : Pratt := .node 342691 3 [(2,1,.two), (3,1,c3), (5,1,c5), (11423,1,c11423)]

private def c112402649 : Pratt := .node 112402649 3 [(2,3,.two), (41,1,c41), (342691,1,c342691)]

private def c947 : Pratt := .node 947 2 [(2,1,.two), (11,1,c11), (43,1,c43)]

private def c727297 : Pratt := .node 727297 11 [(2,8,.two), (3,1,c3), (947,1,c947)]

private def c112003739 : Pratt := .node 112003739 6 [(2,1,.two), (7,1,c7), (11,1,c11), (727297,1,c727297)]

private def c54679 : Pratt := .node 54679 7 [(2,1,.two), (3,1,c3), (13,1,c13), (701,1,c701)]

private def c4398158075557 : Pratt := .node 4398158075557 5 [(2,2,.two), (3,1,c3), (7,1,c7), (83,2,c83), (139,1,c139), (54679,1,c54679)]

private def c3607 : Pratt := .node 3607 5 [(2,1,.two), (3,1,c3), (601,1,c601)]

private def c55243 : Pratt := .node 55243 2 [(2,1,.two), (3,4,c3), (11,1,c11), (31,1,c31)]

private def c220973 : Pratt := .node 220973 2 [(2,2,.two), (55243,1,c55243)]

private def c47417 : Pratt := .node 47417 3 [(2,3,.two), (5927,1,c5927)]

private def c337798709 : Pratt := .node 337798709 2 [(2,2,.two), (13,1,c13), (137,1,c137), (47417,1,c47417)]

private def c5358273187786950889 : Pratt := .node 5358273187786950889 11 [(2,3,.two), (3,2,c3), (997,1,c997), (220973,1,c220973), (337798709,1,c337798709)]

private def c15589413595279232785965491 : Pratt := .node 15589413595279232785965491 2 [(2,1,.two), (5,1,c5), (7,1,c7), (89,1,c89), (467,1,c467), (5358273187786950889,1,c5358273187786950889)]

private def c20580551430771022513185774529543 : Pratt := .node 20580551430771022513185774529543 3 [(2,1,.two), (3,1,c3), (61,1,c61), (3607,1,c3607), (15589413595279232785965491,1,c15589413595279232785965491)]

private def c1361129467683753853853498429727183114499 : Pratt := .node 1361129467683753853853498429727183114499 3 [(2,1,.two), (3,1,c3), (7,1,c7), (11,1,c11), (37,1,c37), (53,1,c53), (73,1,c73), (20580551430771022513185774529543,1,c20580551430771022513185774529543)]

private def c1033 : Pratt := .node 1033 5 [(2,3,.two), (3,1,c3), (43,1,c43)]

private def c4001 : Pratt := .node 4001 3 [(2,5,.two), (5,3,c5)]

private def c380239037 : Pratt := .node 380239037 2 [(2,2,.two), (23,1,c23), (1033,1,c1033), (4001,1,c4001)]

private def c112118081 : Pratt := .node 112118081 6 [(2,6,.two), (5,1,c5), (101,1,c101), (3469,1,c3469)]

private def c9901 : Pratt := .node 9901 2 [(2,2,.two), (3,2,c3), (5,2,c5), (11,1,c11)]

private def c69463 : Pratt := .node 69463 6 [(2,1,.two), (3,2,c3), (17,1,c17), (227,1,c227)]

private def c6946301 : Pratt := .node 6946301 2 [(2,2,.two), (5,2,c5), (69463,1,c69463)]

private def c137550652403 : Pratt := .node 137550652403 2 [(2,1,.two), (9901,1,c9901), (6946301,1,c6946301)]

private def c1297 : Pratt := .node 1297 10 [(2,4,.two), (3,4,c3)]

private def c1879 : Pratt := .node 1879 6 [(2,1,.two), (3,1,c3), (313,1,c313)]

private def c112104899 : Pratt := .node 112104899 2 [(2,1,.two), (23,1,c23), (1297,1,c1297), (1879,1,c1879)]

private def c2069 : Pratt := .node 2069 2 [(2,2,.two), (11,1,c11), (47,1,c47)]

private def c935189 : Pratt := .node 935189 2 [(2,2,.two), (113,1,c113), (2069,1,c2069)]

private def c18703781 : Pratt := .node 18703781 2 [(2,2,.two), (5,1,c5), (935189,1,c935189)]

private def c112222687 : Pratt := .node 112222687 3 [(2,1,.two), (3,1,c3), (18703781,1,c18703781)]

private def c79817 : Pratt := .node 79817 3 [(2,3,.two), (11,1,c11), (907,1,c907)]

private def c112222703 : Pratt := .node 112222703 5 [(2,1,.two), (19,1,c19), (37,1,c37), (79817,1,c79817)]

private def c8053 : Pratt := .node 8053 2 [(2,2,.two), (3,1,c3), (11,1,c11), (61,1,c61)]

private def c370439 : Pratt := .node 370439 11 [(2,1,.two), (23,1,c23), (8053,1,c8053)]

private def c114095213 : Pratt := .node 114095213 2 [(2,2,.two), (7,1,c7), (11,1,c11), (370439,1,c370439)]

private def c2159281 : Pratt := .node 2159281 7 [(2,4,.two), (3,2,c3), (5,1,c5), (2999,1,c2999)]

private def c112282613 : Pratt := .node 112282613 2 [(2,2,.two), (13,1,c13), (2159281,1,c2159281)]

private def c40763 : Pratt := .node 40763 2 [(2,1,.two), (89,1,c89), (229,1,c229)]

private def c56089889 : Pratt := .node 56089889 3 [(2,5,.two), (43,1,c43), (40763,1,c40763)]

private def c112179779 : Pratt := .node 112179779 2 [(2,1,.two), (56089889,1,c56089889)]

private def c1369483 : Pratt := .node 1369483 3 [(2,1,.two), (3,1,c3), (19,1,c19), (41,1,c41), (293,1,c293)]

private def c112297607 : Pratt := .node 112297607 5 [(2,1,.two), (41,1,c41), (1369483,1,c1369483)]

private def c2053 : Pratt := .node 2053 2 [(2,2,.two), (3,3,c3), (19,1,c19)]

private def c9461 : Pratt := .node 9461 3 [(2,2,.two), (5,1,c5), (11,1,c11), (43,1,c43)]

private def c75689 : Pratt := .node 75689 3 [(2,3,.two), (9461,1,c9461)]

private def c8701812953 : Pratt := .node 8701812953 3 [(2,3,.two), (7,1,c7), (2053,1,c2053), (75689,1,c75689)]

private def c4229 : Pratt := .node 4229 2 [(2,2,.two), (7,1,c7), (151,1,c151)]

private def c76123 : Pratt := .node 76123 3 [(2,1,.two), (3,2,c3), (4229,1,c4229)]

private def c112357549 : Pratt := .node 112357549 2 [(2,2,.two), (3,2,c3), (41,1,c41), (76123,1,c76123)]

private def c3083 : Pratt := .node 3083 2 [(2,1,.two), (23,1,c23), (67,1,c67)]

private def c112282861 : Pratt := .node 112282861 6 [(2,2,.two), (3,1,c3), (5,1,c5), (607,1,c607), (3083,1,c3083)]

private def c79259 : Pratt := .node 79259 2 [(2,1,.two), (23,1,c23), (1723,1,c1723)]

private def c951109 : Pratt := .node 951109 7 [(2,2,.two), (3,1,c3), (79259,1,c79259)]

private def c112230863 : Pratt := .node 112230863 5 [(2,1,.two), (59,1,c59), (951109,1,c951109)]

private def c610639 : Pratt := .node 610639 3 [(2,1,.two), (3,1,c3), (7,2,c7), (31,1,c31), (67,1,c67)]

private def c112357577 : Pratt := .node 112357577 3 [(2,3,.two), (23,1,c23), (610639,1,c610639)]

private def c673579 : Pratt := .node 673579 3 [(2,1,.two), (3,2,c3), (23,1,c23), (1627,1,c1627)]

private def c15271383089 : Pratt := .node 15271383089 6 [(2,4,.two), (13,1,c13), (109,1,c109), (673579,1,c673579)]

private def c733026388273 : Pratt := .node 733026388273 5 [(2,4,.two), (3,1,c3), (15271383089,1,c15271383089)]

private def c4398158329639 : Pratt := .node 4398158329639 3 [(2,1,.two), (3,1,c3), (733026388273,1,c733026388273)]

private def c13711 : Pratt := .node 13711 6 [(2,1,.two), (3,1,c3), (5,1,c5), (457,1,c457)]

private def c82267 : Pratt := .node 82267 2 [(2,1,.two), (3,1,c3), (13711,1,c13711)]

private def c458621 : Pratt := .node 458621 2 [(2,2,.two), (5,1,c5), (23,1,c23), (997,1,c997)]

private def c3668969 : Pratt := .node 3668969 3 [(2,3,.two), (458621,1,c458621)]

private def c15217 : Pratt := .node 15217 10 [(2,4,.two), (3,1,c3), (317,1,c317)]

private def c1917343 : Pratt := .node 1917343 3 [(2,1,.two), (3,2,c3), (7,1,c7), (15217,1,c15217)]

private def c30677489 : Pratt := .node 30677489 3 [(2,4,.two), (1917343,1,c1917343)]

private def c4722366482869756598971 : Pratt := .node 4722366482869756598971 10 [(2,1,.two), (3,1,c3), (5,1,c5), (17,1,c17), (82267,1,c82267), (3668969,1,c3668969), (30677489,1,c30677489)]

private def c20807 : Pratt := .node 20807 5 [(2,1,.two), (101,1,c101), (103,1,c103)]

private def c112357801 : Pratt := .node 112357801 7 [(2,3,.two), (3,3,c3), (5,2,c5), (20807,1,c20807)]

private def c14923 : Pratt := .node 14923 2 [(2,1,.two), (3,2,c3), (829,1,c829)]

private def c59693 : Pratt := .node 59693 2 [(2,2,.two), (14923,1,c14923)]

private def c685123 : Pratt := .node 685123 3 [(2,1,.two), (3,1,c3), (89,1,c89), (1283,1,c1283)]

private def c39103 : Pratt := .node 39103 5 [(2,1,.two), (3,1,c3), (7,3,c7), (19,1,c19)]

private def c4692361 : Pratt := .node 4692361 31 [(2,3,.two), (3,1,c3), (5,1,c5), (39103,1,c39103)]

private def c1180591620717522748409 : Pratt := .node 1180591620717522748409 3 [(2,3,.two), (769,1,c769), (59693,1,c59693), (685123,1,c685123), (4692361,1,c4692361)]

private def c112348141 : Pratt := .node 112348141 2 [(2,2,.two), (3,1,c3), (5,1,c5), (19,1,c19), (139,1,c139), (709,1,c709)]

private def c4159 : Pratt := .node 4159 3 [(2,1,.two), (3,3,c3), (7,1,c7), (11,1,c11)]

private def c112417771 : Pratt := .node 112417771 2 [(2,1,.two), (3,1,c3), (5,1,c5), (17,1,c17), (53,1,c53), (4159,1,c4159)]

private def c1042081 : Pratt := .node 1042081 14 [(2,5,.two), (3,1,c3), (5,1,c5), (13,1,c13), (167,1,c167)]

private def c112544749 : Pratt := .node 112544749 2 [(2,2,.two), (3,3,c3), (1042081,1,c1042081)]

private def c7069 : Pratt := .node 7069 2 [(2,2,.two), (3,1,c3), (19,1,c19), (31,1,c31)]

private def c120611279 : Pratt := .node 120611279 19 [(2,1,.two), (19,1,c19), (449,1,c449), (7069,1,c7069)]

private def c26731 : Pratt := .node 26731 3 [(2,1,.two), (3,5,c3), (5,1,c5), (11,1,c11)]

private def c112537511 : Pratt := .node 112537511 7 [(2,1,.two), (5,1,c5), (421,1,c421), (26731,1,c26731)]

private def c4597 : Pratt := .node 4597 5 [(2,2,.two), (3,1,c3), (383,1,c383)]

private def c45971 : Pratt := .node 45971 2 [(2,1,.two), (5,1,c5), (4597,1,c4597)]

private def c275827 : Pratt := .node 275827 3 [(2,1,.two), (3,1,c3), (45971,1,c45971)]

private def c1103309 : Pratt := .node 1103309 2 [(2,2,.two), (275827,1,c275827)]

private def c112537519 : Pratt := .node 112537519 6 [(2,1,.two), (3,1,c3), (17,1,c17), (1103309,1,c1103309)]

private def c3001 : Pratt := .node 3001 14 [(2,3,.two), (3,1,c3), (5,3,c5)]

private def c56298761 : Pratt := .node 56298761 3 [(2,3,.two), (5,1,c5), (7,1,c7), (67,1,c67), (3001,1,c3001)]

private def c112597523 : Pratt := .node 112597523 2 [(2,1,.two), (56298761,1,c56298761)]

private def c4813 : Pratt := .node 4813 2 [(2,2,.two), (3,1,c3), (401,1,c401)]

private def c112537567 : Pratt := .node 112537567 6 [(2,1,.two), (3,3,c3), (433,1,c433), (4813,1,c4813)]

private def c11253763 : Pratt := .node 11253763 5 [(2,1,.two), (3,3,c3), (13,1,c13), (17,1,c17), (23,1,c23), (41,1,c41)]

private def c112537631 : Pratt := .node 112537631 19 [(2,1,.two), (5,1,c5), (11253763,1,c11253763)]

private def c2448751 : Pratt := .node 2448751 3 [(2,1,.two), (3,1,c3), (5,4,c5), (653,1,c653)]

private def c112642547 : Pratt := .node 112642547 2 [(2,1,.two), (23,1,c23), (2448751,1,c2448751)]

private def c69317 : Pratt := .node 69317 3 [(2,2,.two), (13,1,c13), (31,1,c31), (43,1,c43)]

private def c9288479 : Pratt := .node 9288479 7 [(2,1,.two), (67,1,c67), (69317,1,c69317)]

private def c278654371 : Pratt := .node 278654371 7 [(2,1,.two), (3,1,c3), (5,1,c5), (9288479,1,c9288479)]

private def c9007199366619353 : Pratt := .node 9007199366619353 3 [(2,3,.two), (1031,1,c1031), (3919,1,c3919), (278654371,1,c278654371)]

private def c112642553 : Pratt := .node 112642553 3 [(2,3,.two), (11,1,c11), (179,1,c179), (7151,1,c7151)]

private def c370387 : Pratt := .node 370387 5 [(2,1,.two), (3,3,c3), (19,3,c19)]

private def c112597649 : Pratt := .node 112597649 3 [(2,4,.two), (19,1,c19), (370387,1,c370387)]

private def c112597777 : Pratt := .node 112597777 5 [(2,4,.two), (3,4,c3), (283,1,c283), (307,1,c307)]

private def c112642609 : Pratt := .node 112642609 22 [(2,4,.two), (3,1,c3), (13,1,c13), (97,1,c97), (1861,1,c1861)]

private def c11887 : Pratt := .node 11887 3 [(2,1,.two), (3,1,c3), (7,1,c7), (283,1,c283)]

private def c564941563 : Pratt := .node 564941563 3 [(2,1,.two), (3,1,c3), (89,2,c89), (11887,1,c11887)]

private def c2259766253 : Pratt := .node 2259766253 2 [(2,2,.two), (564941563,1,c564941563)]

private def c112642801 : Pratt := .node 112642801 7 [(2,4,.two), (3,1,c3), (5,2,c5), (37,1,c37), (43,1,c43), (59,1,c59)]

private def c20029 : Pratt := .node 20029 2 [(2,2,.two), (3,1,c3), (1669,1,c1669)]

private def c112603039 : Pratt := .node 112603039 3 [(2,1,.two), (3,1,c3), (937,1,c937), (20029,1,c20029)]

private def c265819 : Pratt := .node 265819 2 [(2,1,.two), (3,1,c3), (7,1,c7), (6329,1,c6329)]

private def c1186084379 : Pratt := .node 1186084379 2 [(2,1,.two), (23,1,c23), (97,1,c97), (265819,1,c265819)]

private def c246620249 : Pratt := .node 246620249 3 [(2,3,.two), (7,1,c7), (41,1,c41), (233,1,c233), (461,1,c461)]

private def c5923 : Pratt := .node 5923 2 [(2,1,.two), (3,2,c3), (7,1,c7), (47,1,c47)]

private def c56351423 : Pratt := .node 56351423 5 [(2,1,.two), (67,1,c67), (71,1,c71), (5923,1,c5923)]

private def c112702847 : Pratt := .node 112702847 5 [(2,1,.two), (56351423,1,c56351423)]

private def c1579 : Pratt := .node 1579 3 [(2,1,.two), (3,1,c3), (263,1,c263)]

private def c112661651 : Pratt := .node 112661651 2 [(2,1,.two), (5,2,c5), (1427,1,c1427), (1579,1,c1579)]

private def c5051 : Pratt := .node 5051 2 [(2,1,.two), (5,2,c5), (101,1,c101)]

private def c112718117 : Pratt := .node 112718117 2 [(2,2,.two), (7,1,c7), (797,1,c797), (5051,1,c5051)]

private def c112837757 : Pratt := .node 112837757 2 [(2,2,.two), (1987,1,c1987), (14197,1,c14197)]

private def c2351 : Pratt := .node 2351 13 [(2,1,.two), (5,2,c5), (47,1,c47)]

private def c4703 : Pratt := .node 4703 5 [(2,1,.two), (2351,1,c2351)]

private def c28219 : Pratt := .node 28219 3 [(2,1,.two), (3,1,c3), (4703,1,c4703)]

private def c112706687 : Pratt := .node 112706687 5 [(2,1,.two), (1997,1,c1997), (28219,1,c28219)]

private def c112777927 : Pratt := .node 112777927 3 [(2,1,.two), (3,1,c3), (29,1,c29), (593,1,c593), (1093,1,c1093)]

private def c16381 : Pratt := .node 16381 2 [(2,2,.two), (3,2,c3), (5,1,c5), (7,1,c7), (13,1,c13)]

private def c112897853 : Pratt := .node 112897853 2 [(2,2,.two), (1723,1,c1723), (16381,1,c16381)]

private def c112837817 : Pratt := .node 112837817 5 [(2,3,.two), (7,1,c7), (13,1,c13), (23,2,c23), (293,1,c293)]

private def c9833 : Pratt := .node 9833 3 [(2,3,.two), (1229,1,c1229)]

private def c112882841 : Pratt := .node 112882841 6 [(2,3,.two), (5,1,c5), (7,1,c7), (41,1,c41), (9833,1,c9833)]

private def c112838009 : Pratt := .node 112838009 3 [(2,3,.two), (101,1,c101), (359,1,c359), (389,1,c389)]

private def c12973 : Pratt := .node 12973 14 [(2,2,.two), (3,1,c3), (23,1,c23), (47,1,c47)]

private def c112942939 : Pratt := .node 112942939 7 [(2,1,.two), (3,1,c3), (1451,1,c1451), (12973,1,c12973)]

private def c25579 : Pratt := .node 25579 2 [(2,1,.two), (3,2,c3), (7,2,c7), (29,1,c29)]

private def c102317 : Pratt := .node 102317 2 [(2,2,.two), (25579,1,c25579)]

private def c112957969 : Pratt := .node 112957969 7 [(2,4,.two), (3,1,c3), (23,1,c23), (102317,1,c102317)]

private def c122449 : Pratt := .node 122449 7 [(2,4,.two), (3,1,c3), (2551,1,c2551)]

private def c112897979 : Pratt := .node 112897979 2 [(2,1,.two), (461,1,c461), (122449,1,c122449)]

private def c28099 : Pratt := .node 28099 2 [(2,1,.two), (3,2,c3), (7,1,c7), (223,1,c223)]

private def c112957981 : Pratt := .node 112957981 2 [(2,2,.two), (3,1,c3), (5,1,c5), (67,1,c67), (28099,1,c28099)]

private def c16447 : Pratt := .node 16447 3 [(2,1,.two), (3,1,c3), (2741,1,c2741)]

private def c112957997 : Pratt := .node 112957997 2 [(2,2,.two), (17,1,c17), (101,1,c101), (16447,1,c16447)]

private def c503819 : Pratt := .node 503819 2 [(2,1,.two), (7,2,c7), (53,1,c53), (97,1,c97)]

private def c4030553 : Pratt := .node 4030553 3 [(2,3,.two), (503819,1,c503819)]

private def c8061107 : Pratt := .node 8061107 2 [(2,1,.two), (4030553,1,c4030553)]

private def c112855499 : Pratt := .node 112855499 2 [(2,1,.two), (7,1,c7), (8061107,1,c8061107)]

private def c112958093 : Pratt := .node 112958093 5 [(2,2,.two), (13,1,c13), (61,1,c61), (149,1,c149), (239,1,c239)]

private def c30608089 : Pratt := .node 30608089 11 [(2,3,.two), (3,1,c3), (7,1,c7), (19,1,c19), (43,1,c43), (223,1,c223)]

private def c4407564817 : Pratt := .node 4407564817 7 [(2,4,.two), (3,2,c3), (30608089,1,c30608089)]

private def c528403 : Pratt := .node 528403 5 [(2,1,.two), (3,1,c3), (7,1,c7), (23,1,c23), (547,1,c547)]

private def c113078243 : Pratt := .node 113078243 2 [(2,1,.two), (107,1,c107), (528403,1,c528403)]

private def c83829209 : Pratt := .node 83829209 3 [(2,3,.two), (31,1,c31), (157,1,c157), (2153,1,c2153)]

private def c2647 : Pratt := .node 2647 3 [(2,1,.two), (3,3,c3), (7,2,c7)]

private def c53723513 : Pratt := .node 53723513 3 [(2,3,.two), (43,1,c43), (59,1,c59), (2647,1,c2647)]

private def c107447027 : Pratt := .node 107447027 2 [(2,1,.two), (53723513,1,c53723513)]

private def c36028797131246573 : Pratt := .node 36028797131246573 2 [(2,2,.two), (83829209,1,c83829209), (107447027,1,c107447027)]

private def c41641 : Pratt := .node 41641 13 [(2,3,.two), (3,1,c3), (5,1,c5), (347,1,c347)]

private def c499693 : Pratt := .node 499693 5 [(2,2,.two), (3,1,c3), (41641,1,c41641)]

private def c112930619 : Pratt := .node 112930619 2 [(2,1,.two), (113,1,c113), (499693,1,c499693)]

private def c44449 : Pratt := .node 44449 13 [(2,5,.two), (3,1,c3), (463,1,c463)]

private def c113078257 : Pratt := .node 113078257 5 [(2,4,.two), (3,1,c3), (53,1,c53), (44449,1,c44449)]

private def c72229 : Pratt := .node 72229 2 [(2,2,.two), (3,1,c3), (13,1,c13), (463,1,c463)]

private def c112966157 : Pratt := .node 112966157 2 [(2,2,.two), (17,1,c17), (23,1,c23), (72229,1,c72229)]

private def c328847 : Pratt := .node 328847 7 [(2,1,.two), (7,1,c7), (83,1,c83), (283,1,c283)]

private def c113123369 : Pratt := .node 113123369 3 [(2,3,.two), (43,1,c43), (328847,1,c328847)]

private def c326773 : Pratt := .node 326773 2 [(2,2,.two), (3,2,c3), (29,1,c29), (313,1,c313)]

private def c113063459 : Pratt := .node 113063459 2 [(2,1,.two), (173,1,c173), (326773,1,c326773)]

private def c627901 : Pratt := .node 627901 2 [(2,2,.two), (3,1,c3), (5,2,c5), (7,1,c7), (13,1,c13), (23,1,c23)]

private def c11302219 : Pratt := .node 11302219 2 [(2,1,.two), (3,2,c3), (627901,1,c627901)]

private def c113022191 : Pratt := .node 113022191 7 [(2,1,.two), (5,1,c5), (11302219,1,c11302219)]

private def c12101 : Pratt := .node 12101 3 [(2,2,.two), (5,2,c5), (11,2,c11)]

private def c24203 : Pratt := .node 24203 2 [(2,1,.two), (12101,1,c12101)]

private def c48407 : Pratt := .node 48407 5 [(2,1,.two), (24203,1,c24203)]

private def c113078753 : Pratt := .node 113078753 3 [(2,5,.two), (73,1,c73), (48407,1,c48407)]

private def c10753 : Pratt := .node 10753 11 [(2,9,.two), (3,1,c3), (7,1,c7)]

private def c387109 : Pratt := .node 387109 2 [(2,2,.two), (3,2,c3), (10753,1,c10753)]

private def c113035829 : Pratt := .node 113035829 2 [(2,2,.two), (73,1,c73), (387109,1,c387109)]

private def c1091 : Pratt := .node 1091 2 [(2,1,.two), (5,1,c5), (109,1,c109)]

private def c13093 : Pratt := .node 13093 6 [(2,2,.two), (3,1,c3), (1091,1,c1091)]

private def c1178371 : Pratt := .node 1178371 2 [(2,1,.two), (3,2,c3), (5,1,c5), (13093,1,c13093)]

private def c113123617 : Pratt := .node 113123617 10 [(2,5,.two), (3,1,c3), (1178371,1,c1178371)]

private def c5689 : Pratt := .node 5689 11 [(2,3,.two), (3,2,c3), (79,1,c79)]

private def c129675067 : Pratt := .node 129675067 2 [(2,1,.two), (3,1,c3), (29,1,c29), (131,1,c131), (5689,1,c5689)]

private def c1181 : Pratt := .node 1181 7 [(2,2,.two), (5,1,c5), (59,1,c59)]

private def c113243729 : Pratt := .node 113243729 3 [(2,4,.two), (13,1,c13), (461,1,c461), (1181,1,c1181)]

private def c1321 : Pratt := .node 1321 13 [(2,3,.two), (3,1,c3), (5,1,c5), (11,1,c11)]

private def c314399 : Pratt := .node 314399 13 [(2,1,.two), (7,1,c7), (17,1,c17), (1321,1,c1321)]

private def c5659183 : Pratt := .node 5659183 31 [(2,1,.two), (3,2,c3), (314399,1,c314399)]

private def c56591831 : Pratt := .node 56591831 7 [(2,1,.two), (5,1,c5), (5659183,1,c5659183)]

private def c113183663 : Pratt := .node 113183663 5 [(2,1,.two), (56591831,1,c56591831)]

private def c2659 : Pratt := .node 2659 2 [(2,1,.two), (3,1,c3), (443,1,c443)]

private def c113140451 : Pratt := .node 113140451 2 [(2,1,.two), (5,2,c5), (23,1,c23), (37,1,c37), (2659,1,c2659)]

private def c23509 : Pratt := .node 23509 2 [(2,2,.two), (3,2,c3), (653,1,c653)]

private def c799307 : Pratt := .node 799307 2 [(2,1,.two), (17,1,c17), (23509,1,c23509)]

private def c28775053 : Pratt := .node 28775053 5 [(2,2,.two), (3,2,c3), (799307,1,c799307)]

private def c115100213 : Pratt := .node 115100213 2 [(2,2,.two), (28775053,1,c28775053)]

private def c20341 : Pratt := .node 20341 2 [(2,2,.two), (3,2,c3), (5,1,c5), (113,1,c113)]

private def c976369 : Pratt := .node 976369 29 [(2,4,.two), (3,1,c3), (20341,1,c20341)]

private def c56629403 : Pratt := .node 56629403 2 [(2,1,.two), (29,1,c29), (976369,1,c976369)]

private def c113258807 : Pratt := .node 113258807 5 [(2,1,.two), (56629403,1,c56629403)]

private def c727 : Pratt := .node 727 5 [(2,1,.two), (3,1,c3), (11,2,c11)]

private def c3536129 : Pratt := .node 3536129 3 [(2,8,.two), (19,1,c19), (727,1,c727)]

private def c113156129 : Pratt := .node 113156129 3 [(2,5,.two), (3536129,1,c3536129)]

private def c5119 : Pratt := .node 5119 3 [(2,1,.two), (3,1,c3), (853,1,c853)]

private def c113303947 : Pratt := .node 113303947 5 [(2,1,.two), (3,1,c3), (7,1,c7), (17,1,c17), (31,1,c31), (5119,1,c5119)]

private def c2939 : Pratt := .node 2939 2 [(2,1,.two), (13,1,c13), (113,1,c113)]

private def c5879 : Pratt := .node 5879 11 [(2,1,.two), (2939,1,c2939)]

private def c82307 : Pratt := .node 82307 2 [(2,1,.two), (7,1,c7), (5879,1,c5879)]

private def c113254433 : Pratt := .node 113254433 3 [(2,5,.two), (43,1,c43), (82307,1,c82307)]

private def c10427 : Pratt := .node 10427 2 [(2,1,.two), (13,1,c13), (401,1,c401)]

private def c62563 : Pratt := .node 62563 3 [(2,1,.two), (3,1,c3), (10427,1,c10427)]

private def c113364157 : Pratt := .node 113364157 5 [(2,2,.two), (3,1,c3), (151,1,c151), (62563,1,c62563)]

private def c56608151 : Pratt := .node 56608151 13 [(2,1,.two), (5,2,c5), (37,2,c37), (827,1,c827)]

private def c113216303 : Pratt := .node 113216303 5 [(2,1,.two), (56608151,1,c56608151)]

private def c125353 : Pratt := .node 125353 10 [(2,3,.two), (3,2,c3), (1741,1,c1741)]

private def c113319113 : Pratt := .node 113319113 5 [(2,3,.two), (113,1,c113), (125353,1,c125353)]

private def c327331 : Pratt := .node 327331 2 [(2,1,.two), (3,2,c3), (5,1,c5), (3637,1,c3637)]

private def c115220513 : Pratt := .node 115220513 3 [(2,5,.two), (11,1,c11), (327331,1,c327331)]

private def c2456371 : Pratt := .node 2456371 7 [(2,1,.two), (3,2,c3), (5,1,c5), (7,2,c7), (557,1,c557)]

private def c461983 : Pratt := .node 461983 6 [(2,1,.two), (3,1,c3), (37,1,c37), (2081,1,c2081)]

private def c1847933 : Pratt := .node 1847933 2 [(2,2,.two), (461983,1,c461983)]

private def c1145718461 : Pratt := .node 1145718461 2 [(2,2,.two), (5,1,c5), (31,1,c31), (1847933,1,c1847933)]

private def c75617418427 : Pratt := .node 75617418427 2 [(2,1,.two), (3,1,c3), (11,1,c11), (1145718461,1,c1145718461)]

private def c590295810358818069227 : Pratt := .node 590295810358818069227 2 [(2,1,.two), (7,1,c7), (227,1,c227), (2456371,1,c2456371), (75617418427,1,c75617418427)]

private def c845567 : Pratt := .node 845567 5 [(2,1,.two), (127,1,c127), (3329,1,c3329)]

private def c113305979 : Pratt := .node 113305979 2 [(2,1,.two), (67,1,c67), (845567,1,c845567)]

private def c168697 : Pratt := .node 168697 5 [(2,3,.two), (3,3,c3), (11,1,c11), (71,1,c71)]

private def c4723517 : Pratt := .node 4723517 3 [(2,2,.two), (7,1,c7), (168697,1,c168697)]

private def c113364409 : Pratt := .node 113364409 13 [(2,3,.two), (3,1,c3), (4723517,1,c4723517)]

private def c1361 : Pratt := .node 1361 3 [(2,4,.two), (5,1,c5), (17,1,c17)]

private def c113379467 : Pratt := .node 113379467 2 [(2,1,.two), (23,1,c23), (1361,1,c1361), (1811,1,c1811)]

private def c162881 : Pratt := .node 162881 6 [(2,6,.two), (5,1,c5), (509,1,c509)]

private def c113365177 : Pratt := .node 113365177 15 [(2,3,.two), (3,1,c3), (29,1,c29), (162881,1,c162881)]

private def c1201 : Pratt := .node 1201 11 [(2,4,.two), (3,1,c3), (5,2,c5)]

private def c12011 : Pratt := .node 12011 2 [(2,1,.two), (5,1,c5), (1201,1,c1201)]

private def c24023 : Pratt := .node 24023 5 [(2,1,.two), (12011,1,c12011)]

private def c113484653 : Pratt := .node 113484653 2 [(2,2,.two), (1181,1,c1181), (24023,1,c24023)]

private def c113499719 : Pratt := .node 113499719 7 [(2,1,.two), (17,1,c17), (599,1,c599), (5573,1,c5573)]

private def c39199 : Pratt := .node 39199 17 [(2,1,.two), (3,1,c3), (47,1,c47), (139,1,c139)]

private def c877267 : Pratt := .node 877267 12 [(2,1,.two), (3,2,c3), (13,1,c13), (23,1,c23), (163,1,c163)]

private def c137551956533 : Pratt := .node 137551956533 2 [(2,2,.two), (39199,1,c39199), (877267,1,c877267)]

private def c217519 : Pratt := .node 217519 6 [(2,1,.two), (3,1,c3), (7,1,c7), (5179,1,c5179)]

private def c113544919 : Pratt := .node 113544919 3 [(2,1,.two), (3,2,c3), (29,1,c29), (217519,1,c217519)]

private def c5827 : Pratt := .node 5827 2 [(2,1,.two), (3,1,c3), (971,1,c971)]

private def c4871 : Pratt := .node 4871 11 [(2,1,.two), (5,1,c5), (487,1,c487)]

private def c9743 : Pratt := .node 9743 5 [(2,1,.two), (4871,1,c4871)]

private def c113544923 : Pratt := .node 113544923 2 [(2,1,.two), (5827,1,c5827), (9743,1,c9743)]

private def c378283 : Pratt := .node 378283 2 [(2,1,.two), (3,1,c3), (67,1,c67), (941,1,c941)]

private def c113484901 : Pratt := .node 113484901 2 [(2,2,.two), (3,1,c3), (5,2,c5), (378283,1,c378283)]

private def c2017 : Pratt := .node 2017 5 [(2,5,.two), (3,2,c3), (7,1,c7)]

private def c130035991 : Pratt := .node 130035991 3 [(2,1,.two), (3,1,c3), (5,1,c5), (7,1,c7), (307,1,c307), (2017,1,c2017)]

private def c3643 : Pratt := .node 3643 2 [(2,1,.two), (3,1,c3), (607,1,c607)]

private def c21859 : Pratt := .node 21859 2 [(2,1,.two), (3,1,c3), (3643,1,c3643)]

private def c218591 : Pratt := .node 218591 7 [(2,1,.two), (5,1,c5), (21859,1,c21859)]

private def c1311547 : Pratt := .node 1311547 2 [(2,1,.two), (3,1,c3), (218591,1,c218591)]

private def c115416137 : Pratt := .node 115416137 5 [(2,3,.two), (11,1,c11), (1311547,1,c1311547)]

private def c144847 : Pratt := .node 144847 3 [(2,1,.two), (3,2,c3), (13,1,c13), (619,1,c619)]

private def c113560049 : Pratt := .node 113560049 3 [(2,4,.two), (7,2,c7), (144847,1,c144847)]

private def c4729 : Pratt := .node 4729 17 [(2,3,.two), (3,1,c3), (197,1,c197)]

private def c68832600097 : Pratt := .node 68832600097 5 [(2,5,.two), (3,1,c3), (13,1,c13), (107,1,c107), (109,1,c109), (4729,1,c4729)]

private def c2633 : Pratt := .node 2633 3 [(2,3,.two), (7,1,c7), (47,1,c47)]

private def c28373209 : Pratt := .node 28373209 11 [(2,3,.two), (3,1,c3), (449,1,c449), (2633,1,c2633)]

private def c113492837 : Pratt := .node 113492837 2 [(2,2,.two), (28373209,1,c28373209)]

private def c113665507 : Pratt := .node 113665507 7 [(2,1,.two), (3,1,c3), (59,1,c59), (547,1,c547), (587,1,c587)]

private def c645233 : Pratt := .node 645233 3 [(2,4,.two), (7,2,c7), (823,1,c823)]

private def c113561009 : Pratt := .node 113561009 3 [(2,4,.two), (11,1,c11), (645233,1,c645233)]

private def c2237 : Pratt := .node 2237 2 [(2,2,.two), (13,1,c13), (43,1,c43)]

private def c1892503 : Pratt := .node 1892503 3 [(2,1,.two), (3,2,c3), (47,1,c47), (2237,1,c2237)]

private def c113550181 : Pratt := .node 113550181 7 [(2,2,.two), (3,1,c3), (5,1,c5), (1892503,1,c1892503)]

private def c113564081 : Pratt := .node 113564081 3 [(2,4,.two), (5,1,c5), (7,1,c7), (17,1,c17), (79,1,c79), (151,1,c151)]

private def c21523 : Pratt := .node 21523 2 [(2,1,.two), (3,1,c3), (17,1,c17), (211,1,c211)]

private def c3678840299 : Pratt := .node 3678840299 6 [(2,1,.two), (7,1,c7), (29,1,c29), (421,1,c421), (21523,1,c21523)]

private def c44146083589 : Pratt := .node 44146083589 2 [(2,2,.two), (3,1,c3), (3678840299,1,c3678840299)]

private def c70368857240867 : Pratt := .node 70368857240867 2 [(2,1,.two), (797,1,c797), (44146083589,1,c44146083589)]

private def c61129 : Pratt := .node 61129 7 [(2,3,.two), (3,3,c3), (283,1,c283)]

private def c113577683 : Pratt := .node 113577683 2 [(2,1,.two), (929,1,c929), (61129,1,c61129)]

private def c150431 : Pratt := .node 150431 7 [(2,1,.two), (5,1,c5), (7,2,c7), (307,1,c307)]

private def c113725837 : Pratt := .node 113725837 2 [(2,2,.two), (3,3,c3), (7,1,c7), (150431,1,c150431)]

private def c185753 : Pratt := .node 185753 3 [(2,3,.two), (7,1,c7), (31,1,c31), (107,1,c107)]

private def c113680837 : Pratt := .node 113680837 2 [(2,2,.two), (3,2,c3), (17,1,c17), (185753,1,c185753)]

private def c6199 : Pratt := .node 6199 3 [(2,1,.two), (3,1,c3), (1033,1,c1033)]

private def c113801243 : Pratt := .node 113801243 2 [(2,1,.two), (67,1,c67), (137,1,c137), (6199,1,c6199)]

private def c106417 : Pratt := .node 106417 7 [(2,4,.two), (3,2,c3), (739,1,c739)]

private def c17293188169 : Pratt := .node 17293188169 7 [(2,3,.two), (3,2,c3), (37,1,c37), (61,1,c61), (106417,1,c106417)]

private def c264619 : Pratt := .node 264619 3 [(2,1,.two), (3,2,c3), (61,1,c61), (241,1,c241)]

private def c113786171 : Pratt := .node 113786171 2 [(2,1,.two), (5,1,c5), (43,1,c43), (264619,1,c264619)]

private def c541361 : Pratt := .node 541361 3 [(2,4,.two), (5,1,c5), (67,1,c67), (101,1,c101)]

private def c113685811 : Pratt := .node 113685811 3 [(2,1,.two), (3,1,c3), (5,1,c5), (7,1,c7), (541361,1,c541361)]

private def c76511 : Pratt := .node 76511 7 [(2,1,.two), (5,1,c5), (7,1,c7), (1093,1,c1093)]

private def c147054143 : Pratt := .node 147054143 5 [(2,1,.two), (31,2,c31), (76511,1,c76511)]

private def c82499 : Pratt := .node 82499 6 [(2,1,.two), (13,1,c13), (19,1,c19), (167,1,c167)]

private def c121933523 : Pratt := .node 121933523 2 [(2,1,.two), (739,1,c739), (82499,1,c82499)]

private def c340903 : Pratt := .node 340903 5 [(2,1,.two), (3,3,c3), (59,1,c59), (107,1,c107)]

private def c113861603 : Pratt := .node 113861603 2 [(2,1,.two), (167,1,c167), (340903,1,c340903)]

private def c152959 : Pratt := .node 152959 15 [(2,1,.two), (3,1,c3), (13,1,c13), (37,1,c37), (53,1,c53)]

private def c113801497 : Pratt := .node 113801497 5 [(2,3,.two), (3,1,c3), (31,1,c31), (152959,1,c152959)]

private def c8807 : Pratt := .node 8807 5 [(2,1,.two), (7,1,c7), (17,1,c17), (37,1,c37)]

private def c387509 : Pratt := .node 387509 2 [(2,2,.two), (11,1,c11), (8807,1,c8807)]

private def c113927647 : Pratt := .node 113927647 6 [(2,1,.two), (3,1,c3), (7,2,c7), (387509,1,c387509)]

private def c4561 : Pratt := .node 4561 11 [(2,4,.two), (3,1,c3), (5,1,c5), (19,1,c19)]

private def c247762643 : Pratt := .node 247762643 2 [(2,1,.two), (157,1,c157), (173,1,c173), (4561,1,c4561)]

private def c113906887 : Pratt := .node 113906887 3 [(2,1,.two), (3,1,c3), (61,1,c61), (139,1,c139), (2239,1,c2239)]

private def c14230877 : Pratt := .node 14230877 2 [(2,2,.two), (11,1,c11), (503,1,c503), (643,1,c643)]

private def c113847017 : Pratt := .node 113847017 3 [(2,3,.two), (14230877,1,c14230877)]

private def c3061 : Pratt := .node 3061 6 [(2,2,.two), (3,2,c3), (5,1,c5), (17,1,c17)]

private def c1095839 : Pratt := .node 1095839 23 [(2,1,.two), (179,1,c179), (3061,1,c3061)]

private def c113967257 : Pratt := .node 113967257 3 [(2,3,.two), (13,1,c13), (1095839,1,c1095839)]

private def c16007 : Pratt := .node 16007 5 [(2,1,.two), (53,1,c53), (151,1,c151)]

private def c96043 : Pratt := .node 96043 2 [(2,1,.two), (3,1,c3), (16007,1,c16007)]

private def c113906999 : Pratt := .node 113906999 13 [(2,1,.two), (593,1,c593), (96043,1,c96043)]

private def c113863643 : Pratt := .node 113863643 2 [(2,1,.two), (41,1,c41), (739,1,c739), (1879,1,c1879)]

private def c3795523 : Pratt := .node 3795523 2 [(2,1,.two), (3,1,c3), (17,1,c17), (127,1,c127), (293,1,c293)]

private def c113865691 : Pratt := .node 113865691 2 [(2,1,.two), (3,1,c3), (5,1,c5), (3795523,1,c3795523)]

private def c4463 : Pratt := .node 4463 5 [(2,1,.two), (23,1,c23), (97,1,c97)]

private def c1187159 : Pratt := .node 1187159 7 [(2,1,.two), (7,1,c7), (19,1,c19), (4463,1,c4463)]

private def c2374319 : Pratt := .node 2374319 17 [(2,1,.two), (1187159,1,c1187159)]

private def c28491829 : Pratt := .node 28491829 6 [(2,2,.two), (3,1,c3), (2374319,1,c2374319)]

private def c113967317 : Pratt := .node 113967317 2 [(2,2,.two), (28491829,1,c28491829)]

private def c13259 : Pratt := .node 13259 6 [(2,1,.two), (7,1,c7), (947,1,c947)]

private def c662951 : Pratt := .node 662951 7 [(2,1,.two), (5,2,c5), (13259,1,c13259)]

private def c1325903 : Pratt := .node 1325903 5 [(2,1,.two), (662951,1,c662951)]

private def c114027659 : Pratt := .node 114027659 2 [(2,1,.two), (43,1,c43), (1325903,1,c1325903)]

private def c1483 : Pratt := .node 1483 2 [(2,1,.two), (3,1,c3), (13,1,c13), (19,1,c19)]

private def c8853511 : Pratt := .node 8853511 7 [(2,1,.two), (3,1,c3), (5,1,c5), (199,1,c199), (1483,1,c1483)]

private def c247898309 : Pratt := .node 247898309 2 [(2,2,.two), (7,1,c7), (8853511,1,c8853511)]

private def c15107 : Pratt := .node 15107 2 [(2,1,.two), (7,1,c7), (13,1,c13), (83,1,c83)]

private def c57044033 : Pratt := .node 57044033 3 [(2,6,.two), (59,1,c59), (15107,1,c15107)]

private def c114088067 : Pratt := .node 114088067 2 [(2,1,.two), (57044033,1,c57044033)]

private def c113982863 : Pratt := .node 113982863 5 [(2,1,.two), (7,1,c7), (19,3,c19), (1187,1,c1187)]

private def c114370793 : Pratt := .node 114370793 3 [(2,3,.two), (59,1,c59), (293,1,c293), (827,1,c827)]

private def c237683 : Pratt := .node 237683 2 [(2,1,.two), (23,1,c23), (5167,1,c5167)]

private def c475367 : Pratt := .node 475367 5 [(2,1,.two), (237683,1,c237683)]

private def c114088081 : Pratt := .node 114088081 11 [(2,4,.two), (3,1,c3), (5,1,c5), (475367,1,c475367)]

private def c113986447 : Pratt := .node 113986447 3 [(2,1,.two), (3,1,c3), (7,3,c7), (97,1,c97), (571,1,c571)]

private def c18523 : Pratt := .node 18523 3 [(2,1,.two), (3,3,c3), (7,3,c7)]

private def c113990543 : Pratt := .node 113990543 5 [(2,1,.two), (17,1,c17), (181,1,c181), (18523,1,c18523)]

private def c3432031 : Pratt := .node 3432031 3 [(2,1,.two), (3,1,c3), (5,1,c5), (7,1,c7), (59,1,c59), (277,1,c277)]

private def c1187482727 : Pratt := .node 1187482727 5 [(2,1,.two), (173,1,c173), (3432031,1,c3432031)]

private def c114148511 : Pratt := .node 114148511 7 [(2,1,.two), (5,1,c5), (7,1,c7), (31,1,c31), (41,1,c41), (1283,1,c1283)]

private def c127331 : Pratt := .node 127331 6 [(2,1,.two), (5,1,c5), (7,1,c7), (17,1,c17), (107,1,c107)]

private def c114088577 : Pratt := .node 114088577 3 [(2,7,.two), (7,1,c7), (127331,1,c127331)]

private def c4423 : Pratt := .node 4423 3 [(2,1,.two), (3,1,c3), (11,1,c11), (67,1,c67)]

private def c5705671 : Pratt := .node 5705671 3 [(2,1,.two), (3,1,c3), (5,1,c5), (43,1,c43), (4423,1,c4423)]

private def c57056711 : Pratt := .node 57056711 23 [(2,1,.two), (5,1,c5), (5705671,1,c5705671)]

private def c114113423 : Pratt := .node 114113423 5 [(2,1,.two), (57056711,1,c57056711)]

private def c4078891 : Pratt := .node 4078891 3 [(2,1,.two), (3,3,c3), (5,1,c5), (15107,1,c15107)]

private def c114208949 : Pratt := .node 114208949 2 [(2,2,.two), (7,1,c7), (4078891,1,c4078891)]

private def c114092161 : Pratt := .node 114092161 11 [(2,7,.two), (3,1,c3), (5,1,c5), (7,1,c7), (13,1,c13), (653,1,c653)]

private def c2357 : Pratt := .node 2357 2 [(2,2,.two), (19,1,c19), (31,1,c31)]

private def c626963 : Pratt := .node 626963 2 [(2,1,.two), (7,1,c7), (19,1,c19), (2357,1,c2357)]

private def c114107267 : Pratt := .node 114107267 2 [(2,1,.two), (7,1,c7), (13,1,c13), (626963,1,c626963)]

private def c49277 : Pratt := .node 49277 2 [(2,2,.two), (97,1,c97), (127,1,c127)]

private def c114224087 : Pratt := .node 114224087 5 [(2,1,.two), (19,1,c19), (61,1,c61), (49277,1,c49277)]

private def c21683 : Pratt := .node 21683 2 [(2,1,.two), (37,1,c37), (293,1,c293)]

private def c114269411 : Pratt := .node 114269411 2 [(2,1,.two), (5,1,c5), (17,1,c17), (31,1,c31), (21683,1,c21683)]

private def c257371 : Pratt := .node 257371 2 [(2,1,.two), (3,1,c3), (5,1,c5), (23,1,c23), (373,1,c373)]

private def c130744469 : Pratt := .node 130744469 2 [(2,2,.two), (127,1,c127), (257371,1,c257371)]

private def c2699 : Pratt := .node 2699 2 [(2,1,.two), (19,1,c19), (71,1,c71)]

private def c114167701 : Pratt := .node 114167701 6 [(2,2,.two), (3,2,c3), (5,2,c5), (47,1,c47), (2699,1,c2699)]

private def c114171797 : Pratt := .node 114171797 2 [(2,2,.two), (17,1,c17), (599,1,c599), (2803,1,c2803)]

private def c2657 : Pratt := .node 2657 3 [(2,5,.two), (83,1,c83)]

private def c114612353 : Pratt := .node 114612353 3 [(2,7,.two), (337,1,c337), (2657,1,c2657)]

private def c11927 : Pratt := .node 11927 5 [(2,1,.two), (67,1,c67), (89,1,c89)]

private def c1359679 : Pratt := .node 1359679 6 [(2,1,.two), (3,1,c3), (19,1,c19), (11927,1,c11927)]

private def c114213037 : Pratt := .node 114213037 5 [(2,2,.two), (3,1,c3), (7,1,c7), (1359679,1,c1359679)]

private def c509521 : Pratt := .node 509521 28 [(2,4,.two), (3,1,c3), (5,1,c5), (11,1,c11), (193,1,c193)]

private def c115151747 : Pratt := .node 115151747 2 [(2,1,.two), (113,1,c113), (509521,1,c509521)]

private def c308027 : Pratt := .node 308027 2 [(2,1,.two), (233,1,c233), (661,1,c661)]

private def c118282369 : Pratt := .node 118282369 11 [(2,7,.two), (3,1,c3), (308027,1,c308027)]

private def c2251 : Pratt := .node 2251 7 [(2,1,.two), (3,2,c3), (5,3,c5)]

private def c36017 : Pratt := .node 36017 3 [(2,4,.two), (2251,1,c2251)]

private def c5475738241 : Pratt := .node 5475738241 19 [(2,7,.two), (3,3,c3), (5,1,c5), (7,2,c7), (29,1,c29), (223,1,c223)]

private def c1303225701359 : Pratt := .node 1303225701359 7 [(2,1,.two), (7,1,c7), (17,1,c17), (5475738241,1,c5475738241)]

private def c73786976294951645917 : Pratt := .node 73786976294951645917 2 [(2,2,.two), (3,1,c3), (131,1,c131), (36017,1,c36017), (1303225701359,1,c1303225701359)]

private def c15131 : Pratt := .node 15131 2 [(2,1,.two), (5,1,c5), (17,1,c17), (89,1,c89)]

private def c3813013 : Pratt := .node 3813013 2 [(2,2,.two), (3,2,c3), (7,1,c7), (15131,1,c15131)]

private def c114390391 : Pratt := .node 114390391 3 [(2,1,.two), (3,1,c3), (5,1,c5), (3813013,1,c3813013)]

private def c21767 : Pratt := .node 21767 5 [(2,1,.two), (10883,1,c10883)]

private def c114450887 : Pratt := .node 114450887 5 [(2,1,.two), (11,1,c11), (239,1,c239), (21767,1,c21767)]

private def c1747 : Pratt := .node 1747 2 [(2,1,.two), (3,2,c3), (97,1,c97)]

private def c114355127 : Pratt := .node 114355127 5 [(2,1,.two), (23,1,c23), (1423,1,c1423), (1747,1,c1747)]

private def c114302171 : Pratt := .node 114302171 6 [(2,1,.two), (5,1,c5), (43,1,c43), (265819,1,c265819)]

private def c141223 : Pratt := .node 141223 3 [(2,1,.two), (3,1,c3), (23537,1,c23537)]

private def c114390631 : Pratt := .node 114390631 6 [(2,1,.two), (3,4,c3), (5,1,c5), (141223,1,c141223)]

private def c26107 : Pratt := .node 26107 2 [(2,1,.two), (3,1,c3), (19,1,c19), (229,1,c229)]

private def c261071 : Pratt := .node 261071 13 [(2,1,.two), (5,1,c5), (26107,1,c26107)]

private def c114349099 : Pratt := .node 114349099 2 [(2,1,.two), (3,1,c3), (73,1,c73), (261071,1,c261071)]

private def c19273 : Pratt := .node 19273 5 [(2,3,.two), (3,1,c3), (11,1,c11), (73,1,c73)]

private def c77093 : Pratt := .node 77093 2 [(2,2,.two), (19273,1,c19273)]

private def c114406013 : Pratt := .node 114406013 2 [(2,2,.two), (7,1,c7), (53,1,c53), (77093,1,c77093)]

private def c2543 : Pratt := .node 2543 5 [(2,1,.two), (31,1,c31), (41,1,c41)]

private def c114526549 : Pratt := .node 114526549 6 [(2,2,.two), (3,4,c3), (139,1,c139), (2543,1,c2543)]

private def c3813149 : Pratt := .node 3813149 2 [(2,2,.two), (19,1,c19), (131,1,c131), (383,1,c383)]

private def c114394471 : Pratt := .node 114394471 3 [(2,1,.two), (3,1,c3), (5,1,c5), (3813149,1,c3813149)]

private def c86929 : Pratt := .node 86929 14 [(2,4,.two), (3,1,c3), (1811,1,c1811)]

private def c57199283 : Pratt := .node 57199283 2 [(2,1,.two), (7,1,c7), (47,1,c47), (86929,1,c86929)]

private def c114398567 : Pratt := .node 114398567 5 [(2,1,.two), (57199283,1,c57199283)]

private def c76801 : Pratt := .node 76801 17 [(2,10,.two), (3,1,c3), (5,2,c5)]

private def c114587093 : Pratt := .node 114587093 2 [(2,2,.two), (373,1,c373), (76801,1,c76801)]

private def c114526609 : Pratt := .node 114526609 13 [(2,4,.two), (3,1,c3), (7,1,c7), (281,1,c281), (1213,1,c1213)]

private def c4211 : Pratt := .node 4211 6 [(2,1,.two), (5,1,c5), (421,1,c421)]

private def c114454981 : Pratt := .node 114454981 2 [(2,2,.two), (3,2,c3), (5,1,c5), (151,1,c151), (4211,1,c4211)]

private def c114526801 : Pratt := .node 114526801 17 [(2,4,.two), (3,2,c3), (5,2,c5), (29,1,c29), (1097,1,c1097)]

private def c114527057 : Pratt := .node 114527057 3 [(2,4,.two), (7,1,c7), (241,1,c241), (4243,1,c4243)]

private def c114914663 : Pratt := .node 114914663 5 [(2,1,.two), (17,1,c17), (43,1,c43), (83,1,c83), (947,1,c947)]

private def c18307 : Pratt := .node 18307 11 [(2,1,.two), (3,4,c3), (113,1,c113)]

private def c114528593 : Pratt := .node 114528593 3 [(2,4,.two), (17,1,c17), (23,1,c23), (18307,1,c18307)]

private def c9739 : Pratt := .node 9739 3 [(2,1,.two), (3,2,c3), (541,1,c541)]

private def c114530641 : Pratt := .node 114530641 53 [(2,4,.two), (3,1,c3), (5,1,c5), (7,2,c7), (9739,1,c9739)]

private def c22369 : Pratt := .node 22369 11 [(2,5,.two), (3,1,c3), (233,1,c233)]

private def c114708233 : Pratt := .node 114708233 3 [(2,3,.two), (641,1,c641), (22369,1,c22369)]

private def c3613 : Pratt := .node 3613 2 [(2,2,.two), (3,1,c3), (7,1,c7), (43,1,c43)]

private def c7933 : Pratt := .node 7933 2 [(2,2,.two), (3,1,c3), (661,1,c661)]

private def c114647717 : Pratt := .node 114647717 2 [(2,2,.two), (3613,1,c3613), (7933,1,c7933)]

private def c114632767 : Pratt := .node 114632767 3 [(2,1,.two), (3,3,c3), (29,1,c29), (71,1,c71), (1031,1,c1031)]

private def c23629 : Pratt := .node 23629 2 [(2,2,.two), (3,1,c3), (11,1,c11), (179,1,c179)]

private def c114647909 : Pratt := .node 114647909 2 [(2,2,.two), (1213,1,c1213), (23629,1,c23629)]

private def c10093 : Pratt := .node 10093 2 [(2,2,.two), (3,1,c3), (29,2,c29)]

private def c100931 : Pratt := .node 100931 2 [(2,1,.two), (5,1,c5), (10093,1,c10093)]

private def c114657617 : Pratt := .node 114657617 3 [(2,4,.two), (71,1,c71), (100931,1,c100931)]

private def c95233 : Pratt := .node 95233 5 [(2,10,.two), (3,1,c3), (31,1,c31)]

private def c118660319 : Pratt := .node 118660319 7 [(2,1,.two), (7,1,c7), (89,1,c89), (95233,1,c95233)]

private def c17581 : Pratt := .node 17581 10 [(2,2,.two), (3,1,c3), (5,1,c5), (293,1,c293)]

private def c1793263 : Pratt := .node 1793263 6 [(2,1,.two), (3,1,c3), (17,1,c17), (17581,1,c17581)]

private def c114768833 : Pratt := .node 114768833 3 [(2,6,.two), (1793263,1,c1793263)]

private def c1737161 : Pratt := .node 1737161 3 [(2,3,.two), (5,1,c5), (137,1,c137), (317,1,c317)]

private def c114652627 : Pratt := .node 114652627 3 [(2,1,.two), (3,1,c3), (11,1,c11), (1737161,1,c1737161)]

private def c6619 : Pratt := .node 6619 2 [(2,1,.two), (3,1,c3), (1103,1,c1103)]

private def c1509133 : Pratt := .node 1509133 2 [(2,2,.two), (3,1,c3), (19,1,c19), (6619,1,c6619)]

private def c114694109 : Pratt := .node 114694109 2 [(2,2,.two), (19,1,c19), (1509133,1,c1509133)]

private def c114829439 : Pratt := .node 114829439 7 [(2,1,.two), (41,1,c41), (73,1,c73), (19183,1,c19183)]

private def c8101 : Pratt := .node 8101 6 [(2,2,.two), (3,4,c3), (5,2,c5)]

private def c972121 : Pratt := .node 972121 11 [(2,3,.two), (3,1,c3), (5,1,c5), (8101,1,c8101)]

private def c114710279 : Pratt := .node 114710279 13 [(2,1,.two), (59,1,c59), (972121,1,c972121)]

private def c1409 : Pratt := .node 1409 3 [(2,7,.two), (11,1,c11)]

private def c114712327 : Pratt := .node 114712327 3 [(2,1,.two), (3,2,c3), (1409,1,c1409), (4523,1,c4523)]

private def c114716423 : Pratt := .node 114716423 5 [(2,1,.two), (139,1,c139), (433,1,c433), (953,1,c953)]

private def c13693 : Pratt := .node 13693 6 [(2,2,.two), (3,1,c3), (7,1,c7), (163,1,c163)]

private def c114829499 : Pratt := .node 114829499 2 [(2,1,.two), (7,1,c7), (599,1,c599), (13693,1,c13693)]

private def c4513 : Pratt := .node 4513 7 [(2,5,.two), (3,1,c3), (47,1,c47)]

private def c45131 : Pratt := .node 45131 2 [(2,1,.two), (5,1,c5), (4513,1,c4513)]

private def c90263 : Pratt := .node 90263 5 [(2,1,.two), (45131,1,c45131)]

private def c114814537 : Pratt := .node 114814537 5 [(2,3,.two), (3,1,c3), (53,1,c53), (90263,1,c90263)]

private def c68351 : Pratt := .node 68351 17 [(2,1,.two), (5,2,c5), (1367,1,c1367)]

private def c11482969 : Pratt := .node 11482969 19 [(2,3,.two), (3,1,c3), (7,1,c7), (68351,1,c68351)]

private def c114829691 : Pratt := .node 114829691 2 [(2,1,.two), (5,1,c5), (11482969,1,c11482969)]

private def c3413 : Pratt := .node 3413 2 [(2,2,.two), (853,1,c853)]

private def c181680817 : Pratt := .node 181680817 5 [(2,4,.two), (3,1,c3), (1109,1,c1109), (3413,1,c3413)]

private def c114950707 : Pratt := .node 114950707 3 [(2,1,.two), (3,1,c3), (13,1,c13), (883,1,c883), (1669,1,c1669)]

private def c21611 : Pratt := .node 21611 2 [(2,1,.two), (5,1,c5), (2161,1,c2161)]

private def c43223 : Pratt := .node 43223 5 [(2,1,.two), (21611,1,c21611)]

private def c115232519 : Pratt := .node 115232519 23 [(2,1,.two), (31,1,c31), (43,1,c43), (43223,1,c43223)]

private def c2749 : Pratt := .node 2749 6 [(2,2,.two), (3,1,c3), (229,1,c229)]

private def c4107007 : Pratt := .node 4107007 3 [(2,1,.two), (3,2,c3), (83,1,c83), (2749,1,c2749)]

private def c114996197 : Pratt := .node 114996197 3 [(2,2,.two), (7,1,c7), (4107007,1,c4107007)]

private def c18451 : Pratt := .node 18451 3 [(2,1,.two), (3,2,c3), (5,2,c5), (41,1,c41)]

private def c114875927 : Pratt := .node 114875927 5 [(2,1,.two), (11,1,c11), (283,1,c283), (18451,1,c18451)]

private def c22751 : Pratt := .node 22751 21 [(2,1,.two), (5,3,c5), (7,1,c7), (13,1,c13)]

private def c114847049 : Pratt := .node 114847049 3 [(2,3,.two), (631,1,c631), (22751,1,c22751)]

private def c19751 : Pratt := .node 19751 7 [(2,1,.two), (5,3,c5), (79,1,c79)]

private def c11495083 : Pratt := .node 11495083 3 [(2,1,.two), (3,1,c3), (97,1,c97), (19751,1,c19751)]

private def c114950831 : Pratt := .node 114950831 7 [(2,1,.two), (5,1,c5), (11495083,1,c11495083)]

private def c1291 : Pratt := .node 1291 2 [(2,1,.two), (3,1,c3), (5,1,c5), (43,1,c43)]

private def c361481 : Pratt := .node 361481 3 [(2,3,.two), (5,1,c5), (7,1,c7), (1291,1,c1291)]

private def c114950959 : Pratt := .node 114950959 19 [(2,1,.two), (3,1,c3), (53,1,c53), (361481,1,c361481)]

private def c6608221 : Pratt := .node 6608221 2 [(2,2,.two), (3,1,c3), (5,1,c5), (241,1,c241), (457,1,c457)]

private def c118947979 : Pratt := .node 118947979 2 [(2,1,.two), (3,2,c3), (6608221,1,c6608221)]

private def c16103 : Pratt := .node 16103 5 [(2,1,.two), (83,1,c83), (97,1,c97)]

private def c115072039 : Pratt := .node 115072039 3 [(2,1,.two), (3,2,c3), (397,1,c397), (16103,1,c16103)]

private def c41801 : Pratt := .node 41801 3 [(2,3,.two), (5,2,c5), (11,1,c11), (19,1,c19)]

private def c114952751 : Pratt := .node 114952751 7 [(2,1,.two), (5,3,c5), (11,1,c11), (41801,1,c41801)]

private def c12329 : Pratt := .node 12329 3 [(2,3,.two), (23,1,c23), (67,1,c67)]

private def c114955597 : Pratt := .node 114955597 5 [(2,2,.two), (3,2,c3), (7,1,c7), (37,1,c37), (12329,1,c12329)]

private def c7213 : Pratt := .node 7213 5 [(2,2,.two), (3,1,c3), (601,1,c601)]

private def c651579143 : Pratt := .node 651579143 5 [(2,1,.two), (31,2,c31), (47,1,c47), (7213,1,c7213)]

private def c114968309 : Pratt := .node 114968309 3 [(2,2,.two), (7,2,c7), (13,1,c13), (45121,1,c45121)]

private def c2441 : Pratt := .node 2441 6 [(2,3,.two), (5,1,c5), (61,1,c61)]

private def c19186261 : Pratt := .node 19186261 6 [(2,2,.two), (3,1,c3), (5,1,c5), (131,1,c131), (2441,1,c2441)]

private def c115117567 : Pratt := .node 115117567 6 [(2,1,.two), (3,1,c3), (19186261,1,c19186261)]

private def c115015457 : Pratt := .node 115015457 3 [(2,5,.two), (23,1,c23), (31,1,c31), (71,2,c71)]

private def c27581 : Pratt := .node 27581 2 [(2,2,.two), (5,1,c5), (7,1,c7), (197,1,c197)]

private def c115178257 : Pratt := .node 115178257 5 [(2,4,.two), (3,2,c3), (29,1,c29), (27581,1,c27581)]

private def c115212847 : Pratt := .node 115212847 5 [(2,1,.two), (3,1,c3), (7,1,c7), (19,1,c19), (353,1,c353), (409,1,c409)]

private def c115178269 : Pratt := .node 115178269 2 [(2,2,.two), (3,1,c3), (31,1,c31), (269,1,c269), (1151,1,c1151)]

private def c57563633 : Pratt := .node 57563633 3 [(2,4,.two), (7,3,c7), (17,1,c17), (617,1,c617)]

private def c115127267 : Pratt := .node 115127267 2 [(2,1,.two), (57563633,1,c57563633)]

private def c50497 : Pratt := .node 50497 5 [(2,6,.two), (3,1,c3), (263,1,c263)]

private def c1514911 : Pratt := .node 1514911 6 [(2,1,.two), (3,1,c3), (5,1,c5), (50497,1,c50497)]

private def c115133237 : Pratt := .node 115133237 2 [(2,2,.two), (19,1,c19), (1514911,1,c1514911)]

private def c3833 : Pratt := .node 3833 3 [(2,3,.two), (479,1,c479)]

private def c2262297929 : Pratt := .node 2262297929 3 [(2,3,.two), (11,1,c11), (19,1,c19), (353,1,c353), (3833,1,c3833)]

private def c1269041 : Pratt := .node 1269041 3 [(2,4,.two), (5,1,c5), (29,1,c29), (547,1,c547)]

private def c919 : Pratt := .node 919 7 [(2,1,.two), (3,3,c3), (17,1,c17)]

private def c102929 : Pratt := .node 102929 6 [(2,4,.two), (7,1,c7), (919,1,c919)]

private def c1441007 : Pratt := .node 1441007 5 [(2,1,.two), (7,1,c7), (102929,1,c102929)]

private def c6151 : Pratt := .node 6151 3 [(2,1,.two), (3,1,c3), (5,2,c5), (41,1,c41)]

private def c51040999 : Pratt := .node 51040999 3 [(2,1,.two), (3,2,c3), (461,1,c461), (6151,1,c6151)]

private def c32821914406951 : Pratt := .node 32821914406951 15 [(2,1,.two), (3,2,c3), (5,2,c5), (1429,1,c1429), (51040999,1,c51040999)]

private def c79228162514264337593657796841 : Pratt := .node 79228162514264337593657796841 13 [(2,3,.two), (3,1,c3), (5,1,c5), (11,1,c11), (1269041,1,c1269041), (1441007,1,c1441007), (32821914406951,1,c32821914406951)]

private def c3733 : Pratt := .node 3733 2 [(2,2,.two), (3,1,c3), (311,1,c311)]

private def c5756287 : Pratt := .node 5756287 5 [(2,1,.two), (3,1,c3), (257,1,c257), (3733,1,c3733)]

private def c57562871 : Pratt := .node 57562871 7 [(2,1,.two), (5,1,c5), (5756287,1,c5756287)]

private def c115125743 : Pratt := .node 115125743 5 [(2,1,.two), (57562871,1,c57562871)]

private def c1339571 : Pratt := .node 1339571 2 [(2,1,.two), (5,1,c5), (97,1,c97), (1381,1,c1381)]

private def c115203107 : Pratt := .node 115203107 2 [(2,1,.two), (43,1,c43), (1339571,1,c1339571)]

private def c10567 : Pratt := .node 10567 6 [(2,1,.two), (3,2,c3), (587,1,c587)]

private def c115180301 : Pratt := .node 115180301 2 [(2,2,.two), (5,2,c5), (109,1,c109), (10567,1,c10567)]

private def c106759 : Pratt := .node 106759 6 [(2,1,.two), (3,4,c3), (659,1,c659)]

private def c115299721 : Pratt := .node 115299721 7 [(2,3,.two), (3,3,c3), (5,1,c5), (106759,1,c106759)]

private def c115314907 : Pratt := .node 115314907 2 [(2,1,.two), (3,1,c3), (7,1,c7), (43,1,c43), (67,1,c67), (953,1,c953)]

private def c325877 : Pratt := .node 325877 2 [(2,2,.two), (257,1,c257), (317,1,c317)]

private def c115360459 : Pratt := .node 115360459 2 [(2,1,.two), (3,1,c3), (59,1,c59), (325877,1,c325877)]

private def c225343 : Pratt := .node 225343 3 [(2,1,.two), (3,4,c3), (13,1,c13), (107,1,c107)]

private def c3605489 : Pratt := .node 3605489 3 [(2,4,.two), (225343,1,c225343)]

private def c115375649 : Pratt := .node 115375649 3 [(2,5,.two), (3605489,1,c3605489)]

private def c115360471 : Pratt := .node 115360471 3 [(2,1,.two), (3,3,c3), (5,1,c5), (17,1,c17), (41,1,c41), (613,1,c613)]

private def c7901 : Pratt := .node 7901 2 [(2,2,.two), (5,2,c5), (79,1,c79)]

private def c15803 : Pratt := .node 15803 2 [(2,1,.two), (7901,1,c7901)]

private def c94819 : Pratt := .node 94819 2 [(2,1,.two), (3,1,c3), (15803,1,c15803)]

private def c379277 : Pratt := .node 379277 2 [(2,2,.two), (94819,1,c94819)]

private def c14412527 : Pratt := .node 14412527 5 [(2,1,.two), (19,1,c19), (379277,1,c379277)]

private def c115300217 : Pratt := .node 115300217 3 [(2,3,.two), (14412527,1,c14412527)]

private def c115436417 : Pratt := .node 115436417 3 [(2,7,.two), (541,1,c541), (1667,1,c1667)]

private def c115375709 : Pratt := .node 115375709 2 [(2,2,.two), (7,1,c7), (43,1,c43), (79,1,c79), (1213,1,c1213)]

private def c3391 : Pratt := .node 3391 3 [(2,1,.two), (3,1,c3), (5,1,c5), (113,1,c113)]

private def c17021 : Pratt := .node 17021 2 [(2,2,.two), (5,1,c5), (23,1,c23), (37,1,c37)]

private def c115436423 : Pratt := .node 115436423 5 [(2,1,.two), (3391,1,c3391), (17021,1,c17021)]

private def c6203 : Pratt := .node 6203 2 [(2,1,.two), (7,1,c7), (443,1,c443)]

private def c1153759 : Pratt := .node 1153759 3 [(2,1,.two), (3,1,c3), (31,1,c31), (6203,1,c6203)]

private def c115375901 : Pratt := .node 115375901 2 [(2,2,.two), (5,2,c5), (1153759,1,c1153759)]

private def c349 : Pratt := .node 349 2 [(2,2,.two), (3,1,c3), (29,1,c29)]

private def c115482007 : Pratt := .node 115482007 3 [(2,1,.two), (3,2,c3), (31,1,c31), (349,1,c349), (593,1,c593)]

private def c165857 : Pratt := .node 165857 3 [(2,5,.two), (71,1,c71), (73,1,c73)]

private def c19239413 : Pratt := .node 19239413 2 [(2,2,.two), (29,1,c29), (165857,1,c165857)]

private def c115436479 : Pratt := .node 115436479 6 [(2,1,.two), (3,1,c3), (19239413,1,c19239413)]

private def c4439867 : Pratt := .node 4439867 2 [(2,1,.two), (421,1,c421), (5273,1,c5273)]

private def c115436543 : Pratt := .node 115436543 5 [(2,1,.two), (13,1,c13), (4439867,1,c4439867)]

private def c20101 : Pratt := .node 20101 6 [(2,2,.two), (3,1,c3), (5,2,c5), (67,1,c67)]

private def c115379741 : Pratt := .node 115379741 3 [(2,2,.two), (5,1,c5), (7,1,c7), (41,1,c41), (20101,1,c20101)]

private def c50129 : Pratt := .node 50129 3 [(2,4,.two), (13,1,c13), (241,1,c241)]

private def c7218577 : Pratt := .node 7218577 5 [(2,4,.two), (3,2,c3), (50129,1,c50129)]

private def c115497233 : Pratt := .node 115497233 3 [(2,4,.two), (7218577,1,c7218577)]

private def c5503 : Pratt := .node 5503 3 [(2,1,.two), (3,1,c3), (7,1,c7), (131,1,c131)]

private def c12469799 : Pratt := .node 12469799 11 [(2,1,.two), (11,1,c11), (103,1,c103), (5503,1,c5503)]

private def c249395981 : Pratt := .node 249395981 2 [(2,2,.two), (5,1,c5), (12469799,1,c12469799)]

private def c5236317257 : Pratt := .node 5236317257 3 [(2,3,.two), (29,1,c29), (37,1,c37), (307,1,c307), (1987,1,c1987)]

private def c1099626623971 : Pratt := .node 1099626623971 7 [(2,1,.two), (3,1,c3), (5,1,c5), (7,1,c7), (5236317257,1,c5236317257)]

private def c115497457 : Pratt := .node 115497457 5 [(2,4,.two), (3,1,c3), (17,1,c17), (59,1,c59), (2399,1,c2399)]

private def c17609 : Pratt := .node 17609 3 [(2,3,.two), (31,1,c31), (71,1,c71)]

private def c57722303 : Pratt := .node 57722303 7 [(2,1,.two), (11,1,c11), (149,1,c149), (17609,1,c17609)]

private def c115444607 : Pratt := .node 115444607 5 [(2,1,.two), (57722303,1,c57722303)]

private def c115542929 : Pratt := .node 115542929 3 [(2,4,.two), (103,1,c103), (70111,1,c70111)]

private def c45979 : Pratt := .node 45979 2 [(2,1,.two), (3,1,c3), (79,1,c79), (97,1,c97)]

private def c115499249 : Pratt := .node 115499249 3 [(2,4,.two), (157,1,c157), (45979,1,c45979)]

private def c6373 : Pratt := .node 6373 2 [(2,2,.two), (3,3,c3), (59,1,c59)]

private def c38239 : Pratt := .node 38239 13 [(2,1,.two), (3,1,c3), (6373,1,c6373)]

private def c115558259 : Pratt := .node 115558259 2 [(2,1,.two), (1511,1,c1511), (38239,1,c38239)]

private def c27449 : Pratt := .node 27449 3 [(2,3,.two), (47,1,c47), (73,1,c73)]

private def c115505393 : Pratt := .node 115505393 3 [(2,4,.two), (263,1,c263), (27449,1,c27449)]

private def c10789 : Pratt := .node 10789 2 [(2,2,.two), (3,1,c3), (29,1,c29), (31,1,c31)]

private def c115679659 : Pratt := .node 115679659 3 [(2,1,.two), (3,1,c3), (1787,1,c1787), (10789,1,c10789)]

private def c108041 : Pratt := .node 108041 6 [(2,3,.two), (5,1,c5), (37,1,c37), (73,1,c73)]

private def c115603871 : Pratt := .node 115603871 11 [(2,1,.two), (5,1,c5), (107,1,c107), (108041,1,c108041)]

private def c3041 : Pratt := .node 3041 3 [(2,5,.two), (5,1,c5), (19,1,c19)]

private def c3855989 : Pratt := .node 3855989 2 [(2,2,.two), (317,1,c317), (3041,1,c3041)]

private def c115679671 : Pratt := .node 115679671 3 [(2,1,.two), (3,1,c3), (5,1,c5), (3855989,1,c3855989)]

private def c16921 : Pratt := .node 16921 17 [(2,3,.two), (3,2,c3), (5,1,c5), (47,1,c47)]

private def c473789 : Pratt := .node 473789 2 [(2,2,.two), (7,1,c7), (16921,1,c16921)]

private def c947579 : Pratt := .node 947579 2 [(2,1,.two), (473789,1,c473789)]

private def c115604639 : Pratt := .node 115604639 13 [(2,1,.two), (61,1,c61), (947579,1,c947579)]

private def c4819357 : Pratt := .node 4819357 2 [(2,2,.two), (3,2,c3), (59,1,c59), (2269,1,c2269)]

private def c28916143 : Pratt := .node 28916143 3 [(2,1,.two), (3,1,c3), (4819357,1,c4819357)]

private def c115664573 : Pratt := .node 115664573 2 [(2,2,.two), (28916143,1,c28916143)]

private def c10723 : Pratt := .node 10723 2 [(2,1,.two), (3,1,c3), (1787,1,c1787)]

private def c1994479 : Pratt := .node 1994479 3 [(2,1,.two), (3,1,c3), (31,1,c31), (10723,1,c10723)]

private def c115679783 : Pratt := .node 115679783 5 [(2,1,.two), (29,1,c29), (1994479,1,c1994479)]

private def c5297 : Pratt := .node 5297 3 [(2,4,.two), (331,1,c331)]

private def c115622917 : Pratt := .node 115622917 5 [(2,2,.two), (3,1,c3), (17,1,c17), (107,1,c107), (5297,1,c5297)]

private def c26387 : Pratt := .node 26387 2 [(2,1,.two), (79,1,c79), (167,1,c167)]

private def c115786157 : Pratt := .node 115786157 2 [(2,2,.two), (1097,1,c1097), (26387,1,c26387)]

private def c115680679 : Pratt := .node 115680679 11 [(2,1,.two), (3,1,c3), (191,1,c191), (100943,1,c100943)]

private def c2224069 : Pratt := .node 2224069 2 [(2,2,.two), (3,1,c3), (7,1,c7), (11,1,c11), (29,1,c29), (83,1,c83)]

private def c115651589 : Pratt := .node 115651589 2 [(2,2,.two), (13,1,c13), (2224069,1,c2224069)]

private def c115683751 : Pratt := .node 115683751 14 [(2,1,.two), (3,2,c3), (5,4,c5), (7,1,c7), (13,1,c13), (113,1,c113)]

private def c22721 : Pratt := .node 22721 3 [(2,6,.two), (5,1,c5), (71,1,c71)]

private def c115786217 : Pratt := .node 115786217 3 [(2,3,.two), (7,2,c7), (13,1,c13), (22721,1,c22721)]

private def c523 : Pratt := .node 523 2 [(2,1,.two), (3,2,c3), (29,1,c29)]

private def c27197 : Pratt := .node 27197 2 [(2,2,.two), (13,1,c13), (523,1,c523)]

private def c115696039 : Pratt := .node 115696039 6 [(2,1,.two), (3,1,c3), (709,1,c709), (27197,1,c27197)]

private def c42169 : Pratt := .node 42169 11 [(2,3,.two), (3,1,c3), (7,1,c7), (251,1,c251)]

private def c168677 : Pratt := .node 168677 2 [(2,2,.two), (42169,1,c42169)]

private def c115712423 : Pratt := .node 115712423 5 [(2,1,.two), (7,3,c7), (168677,1,c168677)]

private def c15401 : Pratt := .node 15401 6 [(2,3,.two), (5,2,c5), (7,1,c7), (11,1,c11)]

private def c115907927 : Pratt := .node 115907927 5 [(2,1,.two), (53,1,c53), (71,1,c71), (15401,1,c15401)]

private def c4829497 : Pratt := .node 4829497 11 [(2,3,.two), (3,1,c3), (7,1,c7), (17,1,c17), (19,1,c19), (89,1,c89)]

private def c115907929 : Pratt := .node 115907929 13 [(2,3,.two), (3,1,c3), (4829497,1,c4829497)]

private def c419791 : Pratt := .node 419791 3 [(2,1,.two), (3,1,c3), (5,1,c5), (7,1,c7), (1999,1,c1999)]

private def c115862317 : Pratt := .node 115862317 2 [(2,2,.two), (3,1,c3), (23,1,c23), (419791,1,c419791)]

private def c304901 : Pratt := .node 304901 2 [(2,2,.two), (5,2,c5), (3049,1,c3049)]

private def c115862381 : Pratt := .node 115862381 3 [(2,2,.two), (5,1,c5), (19,1,c19), (304901,1,c304901)]

private def c115805467 : Pratt := .node 115805467 5 [(2,1,.two), (3,2,c3), (7,1,c7), (743,1,c743), (1237,1,c1237)]

private def c5264071 : Pratt := .node 5264071 7 [(2,1,.two), (3,1,c3), (5,1,c5), (7,2,c7), (3581,1,c3581)]

private def c115809563 : Pratt := .node 115809563 2 [(2,1,.two), (11,1,c11), (5264071,1,c5264071)]

private def c9665339 : Pratt := .node 9665339 2 [(2,1,.two), (19,1,c19), (347,1,c347), (733,1,c733)]

private def c115984069 : Pratt := .node 115984069 2 [(2,2,.two), (3,1,c3), (9665339,1,c9665339)]

private def c7841 : Pratt := .node 7841 12 [(2,5,.two), (5,1,c5), (7,2,c7)]

private def c115984073 : Pratt := .node 115984073 3 [(2,3,.two), (43,2,c43), (7841,1,c7841)]

private def c115908437 : Pratt := .node 115908437 2 [(2,2,.two), (7,1,c7), (19,2,c19), (11467,1,c11467)]

private def c3624503 : Pratt := .node 3624503 5 [(2,1,.two), (7,1,c7), (17,1,c17), (97,1,c97), (157,1,c157)]

private def c115984097 : Pratt := .node 115984097 3 [(2,5,.two), (3624503,1,c3624503)]

private def c11617 : Pratt := .node 11617 10 [(2,5,.two), (3,1,c3), (11,2,c11)]

private def c115984129 : Pratt := .node 115984129 22 [(2,8,.two), (3,1,c3), (13,1,c13), (11617,1,c11617)]

private def c115912567 : Pratt := .node 115912567 3 [(2,1,.two), (3,3,c3), (7,1,c7), (11,1,c11), (61,1,c61), (457,1,c457)]

private def c10729 : Pratt := .node 10729 7 [(2,3,.two), (3,2,c3), (149,1,c149)]

private def c115916117 : Pratt := .node 115916117 2 [(2,2,.two), (37,1,c37), (73,1,c73), (10729,1,c10729)]

private def c841237 : Pratt := .node 841237 2 [(2,2,.two), (3,1,c3), (11,1,c11), (6373,1,c6373)]

private def c116090707 : Pratt := .node 116090707 14 [(2,1,.two), (3,1,c3), (23,1,c23), (841237,1,c841237)]

private def c7369 : Pratt := .node 7369 7 [(2,3,.two), (3,1,c3), (307,1,c307)]

private def c2078059 : Pratt := .node 2078059 2 [(2,1,.two), (3,1,c3), (47,1,c47), (7369,1,c7369)]

private def c8312237 : Pratt := .node 8312237 2 [(2,2,.two), (2078059,1,c2078059)]

private def c116371319 : Pratt := .node 116371319 11 [(2,1,.two), (7,1,c7), (8312237,1,c8312237)]

private def c46021 : Pratt := .node 46021 2 [(2,2,.two), (3,1,c3), (5,1,c5), (13,1,c13), (59,1,c59)]

private def c11597293 : Pratt := .node 11597293 14 [(2,2,.two), (3,2,c3), (7,1,c7), (46021,1,c46021)]

private def c115972931 : Pratt := .node 115972931 2 [(2,1,.two), (5,1,c5), (11597293,1,c11597293)]

private def c116030273 : Pratt := .node 116030273 3 [(2,6,.two), (31,1,c31), (233,1,c233), (251,1,c251)]

private def c8387 : Pratt := .node 8387 2 [(2,1,.two), (7,1,c7), (599,1,c599)]

private def c1409017 : Pratt := .node 1409017 10 [(2,3,.two), (3,1,c3), (7,1,c7), (8387,1,c8387)]

private def c149355803 : Pratt := .node 149355803 2 [(2,1,.two), (53,1,c53), (1409017,1,c1409017)]

private def c116090831 : Pratt := .node 116090831 29 [(2,1,.two), (5,1,c5), (37,1,c37), (263,1,c263), (1193,1,c1193)]

private def c2909 : Pratt := .node 2909 2 [(2,2,.two), (727,1,c727)]

private def c158047 : Pratt := .node 158047 5 [(2,1,.two), (3,1,c3), (7,1,c7), (53,1,c53), (71,1,c71)]

private def c549871432709 : Pratt := .node 549871432709 2 [(2,2,.two), (13,1,c13), (23,1,c23), (2909,1,c2909), (158047,1,c158047)]

private def c5081 : Pratt := .node 5081 3 [(2,3,.two), (5,1,c5), (127,1,c127)]

private def c29053159 : Pratt := .node 29053159 6 [(2,1,.two), (3,1,c3), (953,1,c953), (5081,1,c5081)]

private def c116212637 : Pratt := .node 116212637 2 [(2,2,.two), (29053159,1,c29053159)]

private def c117701 : Pratt := .node 117701 2 [(2,2,.two), (5,2,c5), (11,1,c11), (107,1,c107)]

private def c116053187 : Pratt := .node 116053187 2 [(2,1,.two), (17,1,c17), (29,1,c29), (117701,1,c117701)]

private def c215753 : Pratt := .node 215753 3 [(2,3,.two), (149,1,c149), (181,1,c181)]

private def c4967 : Pratt := .node 4967 5 [(2,1,.two), (13,1,c13), (191,1,c191)]

private def c238417 : Pratt := .node 238417 5 [(2,4,.two), (3,1,c3), (4967,1,c4967)]

private def c1430503 : Pratt := .node 1430503 7 [(2,1,.two), (3,1,c3), (238417,1,c238417)]

private def c8583019 : Pratt := .node 8583019 3 [(2,1,.two), (3,1,c3), (1430503,1,c1430503)]

private def c70368859735667 : Pratt := .node 70368859735667 2 [(2,1,.two), (19,1,c19), (215753,1,c215753), (8583019,1,c8583019)]

private def c12503 : Pratt := .node 12503 5 [(2,1,.two), (7,1,c7), (19,1,c19), (47,1,c47)]

private def c116227889 : Pratt := .node 116227889 3 [(2,4,.two), (7,1,c7), (83,1,c83), (12503,1,c12503)]

private def c156703 : Pratt := .node 156703 3 [(2,1,.two), (3,1,c3), (7,2,c7), (13,1,c13), (41,1,c41)]

private def c116273627 : Pratt := .node 116273627 5 [(2,1,.two), (7,1,c7), (53,1,c53), (156703,1,c156703)]

private def c9059 : Pratt := .node 9059 2 [(2,1,.two), (7,1,c7), (647,1,c647)]

private def c18119 : Pratt := .node 18119 17 [(2,1,.two), (9059,1,c9059)]

private def c217429 : Pratt := .node 217429 2 [(2,2,.two), (3,1,c3), (18119,1,c18119)]

private def c116107087 : Pratt := .node 116107087 3 [(2,1,.two), (3,1,c3), (89,1,c89), (217429,1,c217429)]

private def c49201 : Pratt := .node 49201 7 [(2,4,.two), (3,1,c3), (5,2,c5), (41,1,c41)]

private def c116212763 : Pratt := .node 116212763 2 [(2,1,.two), (1181,1,c1181), (49201,1,c49201)]

private def c116228009 : Pratt := .node 116228009 3 [(2,3,.two), (13,1,c13), (109,1,c109), (10253,1,c10253)]

private def c37363 : Pratt := .node 37363 3 [(2,1,.two), (3,1,c3), (13,1,c13), (479,1,c479)]

private def c116273657 : Pratt := .node 116273657 3 [(2,3,.two), (389,1,c389), (37363,1,c37363)]

private def c21893 : Pratt := .node 21893 2 [(2,2,.two), (13,1,c13), (421,1,c421)]

private def c525433 : Pratt := .node 525433 7 [(2,3,.two), (3,1,c3), (21893,1,c21893)]

private def c499183 : Pratt := .node 499183 3 [(2,1,.two), (3,1,c3), (271,1,c271), (307,1,c307)]

private def c3510431 : Pratt := .node 3510431 7 [(2,1,.two), (5,1,c5), (7,1,c7), (11,1,c11), (47,1,c47), (97,1,c97)]

private def c10514084867239 : Pratt := .node 10514084867239 15 [(2,1,.two), (3,1,c3), (499183,1,c499183), (3510431,1,c3510431)]

private def c302231454903657408854797 : Pratt := .node 302231454903657408854797 2 [(2,2,.two), (3,1,c3), (47,1,c47), (97,1,c97), (525433,1,c525433), (10514084867239,1,c10514084867239)]

private def c124418369 : Pratt := .node 124418369 3 [(2,6,.two), (461,1,c461), (4217,1,c4217)]

private def c14528741 : Pratt := .node 14528741 2 [(2,2,.two), (5,1,c5), (739,1,c739), (983,1,c983)]

private def c116229929 : Pratt := .node 116229929 3 [(2,3,.two), (14528741,1,c14528741)]

private def c116220827 : Pratt := .node 116220827 2 [(2,1,.two), (191,1,c191), (367,1,c367), (829,1,c829)]

private def c116410913 : Pratt := .node 116410913 3 [(2,5,.two), (23,1,c23), (277,1,c277), (571,1,c571)]

private def c34849 : Pratt := .node 34849 7 [(2,5,.two), (3,2,c3), (11,2,c11)]

private def c116395661 : Pratt := .node 116395661 3 [(2,2,.two), (5,1,c5), (167,1,c167), (34849,1,c34849)]

private def c116410919 : Pratt := .node 116410919 11 [(2,1,.two), (13,2,c13), (283,1,c283), (1217,1,c1217)]

private def c8297 : Pratt := .node 8297 3 [(2,3,.two), (17,1,c17), (61,1,c61)]

private def c116456693 : Pratt := .node 116456693 2 [(2,2,.two), (11,2,c11), (29,1,c29), (8297,1,c8297)]

private def c38557 : Pratt := .node 38557 2 [(2,2,.two), (3,4,c3), (7,1,c7), (17,1,c17)]

private def c154229 : Pratt := .node 154229 2 [(2,2,.two), (38557,1,c38557)]

private def c136029979 : Pratt := .node 136029979 3 [(2,1,.two), (3,2,c3), (7,2,c7), (154229,1,c154229)]

private def c8705918657 : Pratt := .node 8705918657 3 [(2,6,.two), (136029979,1,c136029979)]

private def c1699 : Pratt := .node 1699 3 [(2,1,.two), (3,1,c3), (283,1,c283)]

private def c285433 : Pratt := .node 285433 5 [(2,3,.two), (3,1,c3), (7,1,c7), (1699,1,c1699)]

private def c3425197 : Pratt := .node 3425197 2 [(2,2,.two), (3,1,c3), (285433,1,c285433)]

private def c116456699 : Pratt := .node 116456699 2 [(2,1,.two), (17,1,c17), (3425197,1,c3425197)]

private def c15259 : Pratt := .node 15259 2 [(2,1,.two), (3,1,c3), (2543,1,c2543)]

private def c6469817 : Pratt := .node 6469817 3 [(2,3,.two), (53,1,c53), (15259,1,c15259)]

private def c116456707 : Pratt := .node 116456707 2 [(2,1,.two), (3,2,c3), (6469817,1,c6469817)]

private def c57881 : Pratt := .node 57881 3 [(2,3,.two), (5,1,c5), (1447,1,c1447)]

private def c115763 : Pratt := .node 115763 2 [(2,1,.two), (57881,1,c57881)]

private def c118309787 : Pratt := .node 118309787 5 [(2,1,.two), (7,1,c7), (73,1,c73), (115763,1,c115763)]

private def c323251 : Pratt := .node 323251 10 [(2,1,.two), (3,1,c3), (5,3,c5), (431,1,c431)]

private def c137554937537 : Pratt := .node 137554937537 3 [(2,6,.two), (61,1,c61), (109,1,c109), (323251,1,c323251)]

private def c154883 : Pratt := .node 154883 2 [(2,1,.two), (7,1,c7), (13,1,c13), (23,1,c23), (37,1,c37)]

private def c116472017 : Pratt := .node 116472017 3 [(2,4,.two), (47,1,c47), (154883,1,c154883)]

private def c9203 : Pratt := .node 9203 2 [(2,1,.two), (43,1,c43), (107,1,c107)]

private def c570587 : Pratt := .node 570587 2 [(2,1,.two), (31,1,c31), (9203,1,c9203)]

private def c116399749 : Pratt := .node 116399749 6 [(2,2,.two), (3,1,c3), (17,1,c17), (570587,1,c570587)]

private def c2467 : Pratt := .node 2467 2 [(2,1,.two), (3,2,c3), (137,1,c137)]

private def c11801 : Pratt := .node 11801 3 [(2,3,.two), (5,2,c5), (59,1,c59)]

private def c23603 : Pratt := .node 23603 2 [(2,1,.two), (11801,1,c11801)]

private def c116457203 : Pratt := .node 116457203 2 [(2,1,.two), (2467,1,c2467), (23603,1,c23603)]

private def c31177 : Pratt := .node 31177 7 [(2,3,.two), (3,2,c3), (433,1,c433)]

private def c120467929 : Pratt := .node 120467929 11 [(2,3,.two), (3,1,c3), (7,1,c7), (23,1,c23), (31177,1,c31177)]

private def c60241589 : Pratt := .node 60241589 2 [(2,2,.two), (11,1,c11), (349,1,c349), (3923,1,c3923)]

private def c120483179 : Pratt := .node 120483179 2 [(2,1,.two), (60241589,1,c60241589)]

private def c7541 : Pratt := .node 7541 2 [(2,2,.two), (5,1,c5), (13,1,c13), (29,1,c29)]

private def c117383207 : Pratt := .node 117383207 5 [(2,1,.two), (43,1,c43), (181,1,c181), (7541,1,c7541)]

private def c4721 : Pratt := .node 4721 6 [(2,4,.two), (5,1,c5), (59,1,c59)]

private def c1142483 : Pratt := .node 1142483 2 [(2,1,.two), (11,2,c11), (4721,1,c4721)]

private def c116533267 : Pratt := .node 116533267 5 [(2,1,.two), (3,1,c3), (17,1,c17), (1142483,1,c1142483)]

private def c6053 : Pratt := .node 6053 2 [(2,2,.two), (17,1,c17), (89,1,c89)]

private def c12107 : Pratt := .node 12107 2 [(2,1,.two), (6053,1,c6053)]

private def c116541983 : Pratt := .node 116541983 5 [(2,1,.two), (4813,1,c4813), (12107,1,c12107)]

private def c116489459 : Pratt := .node 116489459 2 [(2,1,.two), (73,1,c73), (449,1,c449), (1777,1,c1777)]

private def c9811 : Pratt := .node 9811 3 [(2,1,.two), (3,2,c3), (5,1,c5), (109,1,c109)]

private def c116535059 : Pratt := .node 116535059 2 [(2,1,.two), (5939,1,c5939), (9811,1,c9811)]

private def c494237 : Pratt := .node 494237 2 [(2,2,.two), (157,1,c157), (787,1,c787)]

private def c116639933 : Pratt := .node 116639933 2 [(2,2,.two), (59,1,c59), (494237,1,c494237)]

private def c1423183 : Pratt := .node 1423183 6 [(2,1,.two), (3,1,c3), (193,1,c193), (1229,1,c1229)]

private def c116701007 : Pratt := .node 116701007 5 [(2,1,.two), (41,1,c41), (1423183,1,c1423183)]

private def c116734097 : Pratt := .node 116734097 3 [(2,4,.two), (31,1,c31), (59,1,c59), (3989,1,c3989)]

private def c17737 : Pratt := .node 17737 7 [(2,3,.two), (3,1,c3), (739,1,c739)]

private def c70949 : Pratt := .node 70949 2 [(2,2,.two), (17737,1,c17737)]

private def c116640157 : Pratt := .node 116640157 2 [(2,2,.two), (3,1,c3), (137,1,c137), (70949,1,c70949)]

private def c2538307 : Pratt := .node 2538307 2 [(2,1,.two), (3,2,c3), (83,1,c83), (1699,1,c1699)]

private def c116762123 : Pratt := .node 116762123 2 [(2,1,.two), (23,1,c23), (2538307,1,c2538307)]

private def c263821 : Pratt := .node 263821 11 [(2,2,.two), (3,1,c3), (5,1,c5), (4397,1,c4397)]

private def c653220797 : Pratt := .node 653220797 2 [(2,2,.two), (619,1,c619), (263821,1,c263821)]

private def c22817 : Pratt := .node 22817 3 [(2,5,.two), (23,1,c23), (31,1,c31)]

private def c116777407 : Pratt := .node 116777407 3 [(2,1,.two), (3,1,c3), (853,1,c853), (22817,1,c22817)]

private def c116701259 : Pratt := .node 116701259 2 [(2,1,.two), (101,1,c101), (137,1,c137), (4217,1,c4217)]

private def c116659271 : Pratt := .node 116659271 7 [(2,1,.two), (5,1,c5), (7,1,c7), (13,1,c13), (17,1,c17), (7541,1,c7541)]

private def c1497961 : Pratt := .node 1497961 23 [(2,3,.two), (3,3,c3), (5,1,c5), (19,1,c19), (73,1,c73)]

private def c116840959 : Pratt := .node 116840959 3 [(2,1,.two), (3,1,c3), (13,1,c13), (1497961,1,c1497961)]

private def c1303 : Pratt := .node 1303 6 [(2,1,.two), (3,1,c3), (7,1,c7), (31,1,c31)]

private def c116777467 : Pratt := .node 116777467 5 [(2,1,.two), (3,2,c3), (13,1,c13), (383,1,c383), (1303,1,c1303)]

private def c4027 : Pratt := .node 4027 3 [(2,1,.two), (3,1,c3), (11,1,c11), (61,1,c61)]

private def c116823271 : Pratt := .node 116823271 6 [(2,1,.two), (3,1,c3), (5,1,c5), (967,1,c967), (4027,1,c4027)]

private def c27259 : Pratt := .node 27259 2 [(2,1,.two), (3,1,c3), (7,1,c7), (11,1,c11), (59,1,c59)]

private def c1144879 : Pratt := .node 1144879 3 [(2,1,.two), (3,1,c3), (7,1,c7), (27259,1,c27259)]

private def c116777659 : Pratt := .node 116777659 3 [(2,1,.two), (3,1,c3), (17,1,c17), (1144879,1,c1144879)]

private def c120773119 : Pratt := .node 120773119 3 [(2,1,.two), (3,1,c3), (59,1,c59), (311,1,c311), (1097,1,c1097)]

private def c159773 : Pratt := .node 159773 2 [(2,2,.two), (59,1,c59), (677,1,c677)]

private def c120788389 : Pratt := .node 120788389 2 [(2,2,.two), (3,3,c3), (7,1,c7), (159773,1,c159773)]

private def c5844221 : Pratt := .node 5844221 2 [(2,2,.two), (5,1,c5), (103,1,c103), (2837,1,c2837)]

private def c116884421 : Pratt := .node 116884421 2 [(2,2,.two), (5,1,c5), (5844221,1,c5844221)]

private def c29236393 : Pratt := .node 29236393 11 [(2,3,.two), (3,2,c3), (239,1,c239), (1699,1,c1699)]

private def c116945573 : Pratt := .node 116945573 2 [(2,2,.two), (29236393,1,c29236393)]

private def c334393 : Pratt := .node 334393 7 [(2,3,.two), (3,1,c3), (13933,1,c13933)]

private def c653403923 : Pratt := .node 653403923 2 [(2,1,.two), (977,1,c977), (334393,1,c334393)]

private def c1082971 : Pratt := .node 1082971 2 [(2,1,.two), (3,4,c3), (5,1,c5), (7,1,c7), (191,1,c191)]

private def c116960869 : Pratt := .node 116960869 2 [(2,2,.two), (3,3,c3), (1082971,1,c1082971)]

private def c1693 : Pratt := .node 1693 2 [(2,2,.two), (3,2,c3), (47,1,c47)]

private def c16931 : Pratt := .node 16931 2 [(2,1,.two), (5,1,c5), (1693,1,c1693)]

private def c33863 : Pratt := .node 33863 5 [(2,1,.two), (16931,1,c16931)]

private def c116827351 : Pratt := .node 116827351 3 [(2,1,.two), (3,1,c3), (5,2,c5), (23,1,c23), (33863,1,c33863)]

private def c116842939 : Pratt := .node 116842939 2 [(2,1,.two), (3,1,c3), (17,1,c17), (61,1,c61), (89,1,c89), (211,1,c211)]

private def c70289 : Pratt := .node 70289 3 [(2,4,.two), (23,1,c23), (191,1,c191)]

private def c116960897 : Pratt := .node 116960897 3 [(2,7,.two), (13,1,c13), (70289,1,c70289)]

private def c129763 : Pratt := .node 129763 5 [(2,1,.two), (3,6,c3), (89,1,c89)]

private def c596390749 : Pratt := .node 596390749 2 [(2,2,.two), (3,1,c3), (383,1,c383), (129763,1,c129763)]

private def c549872270579 : Pratt := .node 549872270579 2 [(2,1,.two), (461,1,c461), (596390749,1,c596390749)]

private def c27901 : Pratt := .node 27901 2 [(2,2,.two), (3,2,c3), (5,2,c5), (31,1,c31)]

private def c116960993 : Pratt := .node 116960993 3 [(2,5,.two), (131,1,c131), (27901,1,c27901)]

private def c13537 : Pratt := .node 13537 7 [(2,5,.two), (3,2,c3), (47,1,c47)]

private def c81223 : Pratt := .node 81223 5 [(2,1,.two), (3,1,c3), (13537,1,c13537)]

private def c116961121 : Pratt := .node 116961121 22 [(2,5,.two), (3,2,c3), (5,1,c5), (81223,1,c81223)]

private def c58453943 : Pratt := .node 58453943 5 [(2,1,.two), (43,1,c43), (103,1,c103), (6599,1,c6599)]

private def c116907887 : Pratt := .node 116907887 5 [(2,1,.two), (58453943,1,c58453943)]

private def c1801 : Pratt := .node 1801 11 [(2,3,.two), (3,2,c3), (5,2,c5)]

private def c7309 : Pratt := .node 7309 6 [(2,2,.two), (3,2,c3), (7,1,c7), (29,1,c29)]

private def c2264123549 : Pratt := .node 2264123549 2 [(2,2,.two), (43,1,c43), (1801,1,c1801), (7309,1,c7309)]

private def c11779 : Pratt := .node 11779 2 [(2,1,.two), (3,1,c3), (13,1,c13), (151,1,c151)]

private def c117083261 : Pratt := .node 117083261 3 [(2,2,.two), (5,1,c5), (7,1,c7), (71,1,c71), (11779,1,c11779)]

private def c4973 : Pratt := .node 4973 2 [(2,2,.two), (11,1,c11), (113,1,c113)]

private def c116964961 : Pratt := .node 116964961 17 [(2,5,.two), (3,1,c3), (5,1,c5), (7,2,c7), (4973,1,c4973)]

private def c1069 : Pratt := .node 1069 6 [(2,2,.two), (3,1,c3), (89,1,c89)]

private def c10691 : Pratt := .node 10691 2 [(2,1,.two), (5,1,c5), (1069,1,c1069)]

private def c21383 : Pratt := .node 21383 5 [(2,1,.two), (10691,1,c10691)]

private def c117007777 : Pratt := .node 117007777 5 [(2,5,.two), (3,2,c3), (19,1,c19), (21383,1,c21383)]

private def c1399 : Pratt := .node 1399 13 [(2,1,.two), (3,1,c3), (233,1,c233)]

private def c25183 : Pratt := .node 25183 5 [(2,1,.two), (3,2,c3), (1399,1,c1399)]

private def c183886267 : Pratt := .node 183886267 2 [(2,1,.two), (3,1,c3), (1217,1,c1217), (25183,1,c25183)]

private def c13807 : Pratt := .node 13807 5 [(2,1,.two), (3,2,c3), (13,1,c13), (59,1,c59)]

private def c5854169 : Pratt := .node 5854169 3 [(2,3,.two), (53,1,c53), (13807,1,c13807)]

private def c117083381 : Pratt := .node 117083381 2 [(2,2,.two), (5,1,c5), (5854169,1,c5854169)]

private def c791827 : Pratt := .node 791827 2 [(2,1,.two), (3,1,c3), (7,1,c7), (17,1,c17), (1109,1,c1109)]

private def c117190397 : Pratt := .node 117190397 2 [(2,2,.two), (37,1,c37), (791827,1,c791827)]

private def c270583 : Pratt := .node 270583 5 [(2,1,.two), (3,1,c3), (13,1,c13), (3469,1,c3469)]

private def c2705831 : Pratt := .node 2705831 13 [(2,1,.two), (5,1,c5), (270583,1,c270583)]

private def c20504787319 : Pratt := .node 20504787319 6 [(2,1,.two), (3,2,c3), (421,1,c421), (2705831,1,c2705831)]

private def c73786976294954419099 : Pratt := .node 73786976294954419099 10 [(2,1,.two), (3,2,c3), (7,1,c7), (19,1,c19), (59,1,c59), (73,1,c73), (349,1,c349), (20504787319,1,c20504787319)]

private def c12552049 : Pratt := .node 12552049 7 [(2,4,.two), (3,2,c3), (67,1,c67), (1301,1,c1301)]

private def c125520491 : Pratt := .node 125520491 2 [(2,1,.two), (5,1,c5), (12552049,1,c12552049)]

private def c251040983 : Pratt := .node 251040983 5 [(2,1,.two), (125520491,1,c125520491)]

private def c97571 : Pratt := .node 97571 2 [(2,1,.two), (5,1,c5), (11,1,c11), (887,1,c887)]

private def c1170853 : Pratt := .node 1170853 2 [(2,2,.two), (3,1,c3), (97571,1,c97571)]

private def c117085301 : Pratt := .node 117085301 2 [(2,2,.two), (5,2,c5), (1170853,1,c1170853)]

private def c119042723 : Pratt := .node 119042723 2 [(2,1,.two), (269,1,c269), (409,1,c409), (541,1,c541)]

private def c29316739 : Pratt := .node 29316739 3 [(2,1,.two), (3,1,c3), (11,1,c11), (17,2,c17), (29,1,c29), (53,1,c53)]

private def c117266957 : Pratt := .node 117266957 2 [(2,2,.two), (29316739,1,c29316739)]

private def c4153 : Pratt := .node 4153 5 [(2,3,.two), (3,1,c3), (173,1,c173)]

private def c117131213 : Pratt := .node 117131213 2 [(2,2,.two), (11,1,c11), (641,1,c641), (4153,1,c4153)]

private def c2579 : Pratt := .node 2579 2 [(2,1,.two), (1289,1,c1289)]

private def c5683 : Pratt := .node 5683 2 [(2,1,.two), (3,1,c3), (947,1,c947)]

private def c117251657 : Pratt := .node 117251657 3 [(2,3,.two), (2579,1,c2579), (5683,1,c5683)]

private def c117190907 : Pratt := .node 117190907 5 [(2,1,.two), (7,1,c7), (67,1,c67), (101,1,c101), (1237,1,c1237)]

private def c5333101 : Pratt := .node 5333101 6 [(2,2,.two), (3,1,c3), (5,2,c5), (29,1,c29), (613,1,c613)]

private def c117328223 : Pratt := .node 117328223 5 [(2,1,.two), (11,1,c11), (5333101,1,c5333101)]

private def c117267019 : Pratt := .node 117267019 3 [(2,1,.two), (3,1,c3), (11,1,c11), (23,1,c23), (67,1,c67), (1153,1,c1153)]

private def c186023 : Pratt := .node 186023 5 [(2,1,.two), (281,1,c281), (331,1,c331)]

private def c117194491 : Pratt := .node 117194491 2 [(2,1,.two), (3,2,c3), (5,1,c5), (7,1,c7), (186023,1,c186023)]

private def c58687091 : Pratt := .node 58687091 6 [(2,1,.two), (5,1,c5), (7,1,c7), (11,1,c11), (199,1,c199), (383,1,c383)]

private def c117374183 : Pratt := .node 117374183 5 [(2,1,.two), (58687091,1,c58687091)]

private def c5303 : Pratt := .node 5303 5 [(2,1,.two), (11,1,c11), (241,1,c241)]

private def c117312967 : Pratt := .node 117312967 3 [(2,1,.two), (3,2,c3), (1229,1,c1229), (5303,1,c5303)]

private def c32707 : Pratt := .node 32707 3 [(2,1,.two), (3,2,c3), (23,1,c23), (79,1,c79)]

private def c121277557 : Pratt := .node 121277557 5 [(2,2,.two), (3,2,c3), (103,1,c103), (32707,1,c32707)]

private def c5843 : Pratt := .node 5843 2 [(2,1,.two), (23,1,c23), (127,1,c127)]

private def c9781183 : Pratt := .node 9781183 3 [(2,1,.two), (3,3,c3), (31,1,c31), (5843,1,c5843)]

private def c117374197 : Pratt := .node 117374197 5 [(2,2,.two), (3,1,c3), (9781183,1,c9781183)]

private def c60139 : Pratt := .node 60139 3 [(2,1,.two), (3,2,c3), (13,1,c13), (257,1,c257)]

private def c117271051 : Pratt := .node 117271051 2 [(2,1,.two), (3,1,c3), (5,2,c5), (13,1,c13), (60139,1,c60139)]

private def c125899 : Pratt := .node 125899 2 [(2,1,.two), (3,1,c3), (20983,1,c20983)]

private def c41957 : Pratt := .node 41957 2 [(2,2,.two), (17,1,c17), (617,1,c617)]

private def c53872789 : Pratt := .node 53872789 2 [(2,2,.two), (3,1,c3), (107,1,c107), (41957,1,c41957)]

private def c1125900023543627 : Pratt := .node 1125900023543627 2 [(2,1,.two), (83,1,c83), (125899,1,c125899), (53872789,1,c53872789)]

private def c145381 : Pratt := .node 145381 2 [(2,2,.two), (3,1,c3), (5,1,c5), (2423,1,c2423)]

private def c117467849 : Pratt := .node 117467849 3 [(2,3,.two), (101,1,c101), (145381,1,c145381)]

private def c65239 : Pratt := .node 65239 3 [(2,1,.two), (3,1,c3), (83,1,c83), (131,1,c131)]

private def c117299723 : Pratt := .node 117299723 2 [(2,1,.two), (29,1,c29), (31,1,c31), (65239,1,c65239)]

private def c42937 : Pratt := .node 42937 5 [(2,3,.two), (3,1,c3), (1789,1,c1789)]

private def c117389759 : Pratt := .node 117389759 7 [(2,1,.two), (1367,1,c1367), (42937,1,c42937)]

private def c19554881 : Pratt := .node 19554881 3 [(2,6,.two), (5,1,c5), (53,1,c53), (1153,1,c1153)]

private def c117329287 : Pratt := .node 117329287 3 [(2,1,.two), (3,1,c3), (19554881,1,c19554881)]

private def c112559 : Pratt := .node 112559 13 [(2,1,.two), (167,1,c167), (337,1,c337)]

private def c225119 : Pratt := .node 225119 11 [(2,1,.two), (112559,1,c112559)]

private def c117512119 : Pratt := .node 117512119 3 [(2,1,.two), (3,2,c3), (29,1,c29), (225119,1,c225119)]

private def c16319 : Pratt := .node 16319 7 [(2,1,.two), (41,1,c41), (199,1,c199)]

private def c117496801 : Pratt := .node 117496801 19 [(2,5,.two), (3,2,c3), (5,2,c5), (16319,1,c16319)]

private def c23687 : Pratt := .node 23687 5 [(2,1,.two), (13,1,c13), (911,1,c911)]

private def c142123 : Pratt := .node 142123 2 [(2,1,.two), (3,1,c3), (23687,1,c23687)]

private def c117393599 : Pratt := .node 117393599 7 [(2,1,.two), (7,1,c7), (59,1,c59), (142123,1,c142123)]

private def c117496849 : Pratt := .node 117496849 11 [(2,4,.two), (3,1,c3), (7,1,c7), (59,1,c59), (5927,1,c5927)]

private def c6043 : Pratt := .node 6043 5 [(2,1,.two), (3,1,c3), (19,1,c19), (53,1,c53)]

private def c117512179 : Pratt := .node 117512179 2 [(2,1,.two), (3,1,c3), (7,1,c7), (463,1,c463), (6043,1,c6043)]

private def c933001 : Pratt := .node 933001 7 [(2,3,.two), (3,1,c3), (5,3,c5), (311,1,c311)]

private def c117558127 : Pratt := .node 117558127 10 [(2,1,.two), (3,2,c3), (7,1,c7), (933001,1,c933001)]

private def c134044171 : Pratt := .node 134044171 3 [(2,1,.two), (3,1,c3), (5,1,c5), (13,1,c13), (41,1,c41), (83,1,c83), (101,1,c101)]

private def c14821 : Pratt := .node 14821 2 [(2,2,.two), (3,1,c3), (5,1,c5), (13,1,c13), (19,1,c19)]

private def c117619457 : Pratt := .node 117619457 3 [(2,8,.two), (31,1,c31), (14821,1,c14821)]

private def c117573509 : Pratt := .node 117573509 3 [(2,2,.two), (13,1,c13), (47,1,c47), (73,1,c73), (659,1,c659)]

private def c438203 : Pratt := .node 438203 2 [(2,1,.two), (151,1,c151), (1451,1,c1451)]

private def c134090119 : Pratt := .node 134090119 3 [(2,1,.two), (3,2,c3), (17,1,c17), (438203,1,c438203)]

private def c2143 : Pratt := .node 2143 3 [(2,1,.two), (3,2,c3), (7,1,c7), (17,1,c17)]

private def c117504977 : Pratt := .node 117504977 3 [(2,4,.two), (23,1,c23), (149,1,c149), (2143,1,c2143)]

private def c23909 : Pratt := .node 23909 2 [(2,2,.two), (43,1,c43), (139,1,c139)]

private def c47819 : Pratt := .node 47819 2 [(2,1,.two), (23909,1,c23909)]

private def c1434571 : Pratt := .node 1434571 2 [(2,1,.two), (3,1,c3), (5,1,c5), (47819,1,c47819)]

private def c117634823 : Pratt := .node 117634823 5 [(2,1,.two), (41,1,c41), (1434571,1,c1434571)]

private def c117529553 : Pratt := .node 117529553 3 [(2,4,.two), (7,1,c7), (653,1,c653), (1607,1,c1607)]

private def c3089 : Pratt := .node 3089 3 [(2,4,.two), (193,1,c193)]

private def c117975089 : Pratt := .node 117975089 3 [(2,4,.two), (7,1,c7), (11,1,c11), (31,1,c31), (3089,1,c3089)]

private def c2671 : Pratt := .node 2671 7 [(2,1,.two), (3,1,c3), (5,1,c5), (89,1,c89)]

private def c96157 : Pratt := .node 96157 5 [(2,2,.two), (3,2,c3), (2671,1,c2671)]

private def c117696169 : Pratt := .node 117696169 7 [(2,3,.two), (3,2,c3), (17,1,c17), (96157,1,c96157)]

private def c20939 : Pratt := .node 20939 2 [(2,1,.two), (19,2,c19), (29,1,c29)]

private def c117635303 : Pratt := .node 117635303 5 [(2,1,.two), (53,2,c53), (20939,1,c20939)]

private def c40529 : Pratt := .node 40529 3 [(2,4,.two), (17,1,c17), (149,1,c149)]

private def c117696217 : Pratt := .node 117696217 10 [(2,3,.two), (3,1,c3), (11,2,c11), (40529,1,c40529)]

private def c1129 : Pratt := .node 1129 11 [(2,3,.two), (3,1,c3), (47,1,c47)]

private def c4517 : Pratt := .node 4517 2 [(2,2,.two), (1129,1,c1129)]

private def c135511 : Pratt := .node 135511 3 [(2,1,.two), (3,1,c3), (5,1,c5), (4517,1,c4517)]

private def c117623549 : Pratt := .node 117623549 2 [(2,2,.two), (7,1,c7), (31,1,c31), (135511,1,c135511)]

private def c132541 : Pratt := .node 132541 23 [(2,2,.two), (3,1,c3), (5,1,c5), (47,2,c47)]

private def c117696409 : Pratt := .node 117696409 7 [(2,3,.two), (3,1,c3), (37,1,c37), (132541,1,c132541)]

private def c117818927 : Pratt := .node 117818927 5 [(2,1,.two), (23,1,c23), (1117,1,c1117), (2293,1,c2293)]

private def c1171 : Pratt := .node 1171 2 [(2,1,.two), (3,2,c3), (5,1,c5), (13,1,c13)]

private def c42157 : Pratt := .node 42157 2 [(2,2,.two), (3,2,c3), (1171,1,c1171)]

private def c1924850897 : Pratt := .node 1924850897 3 [(2,4,.two), (71,1,c71), (787,1,c787), (2153,1,c2153)]

private def c288230376268672609 : Pratt := .node 288230376268672609 11 [(2,5,.two), (3,1,c3), (37,1,c37), (42157,1,c42157), (1924850897,1,c1924850897)]

private def c117684907 : Pratt := .node 117684907 2 [(2,1,.two), (3,1,c3), (73,1,c73), (139,1,c139), (1933,1,c1933)]

private def c43019 : Pratt := .node 43019 2 [(2,1,.two), (137,1,c137), (157,1,c157)]

private def c344153 : Pratt := .node 344153 3 [(2,3,.two), (43019,1,c43019)]

private def c117700327 : Pratt := .node 117700327 6 [(2,1,.two), (3,2,c3), (19,1,c19), (344153,1,c344153)]

private def c132679 : Pratt := .node 132679 6 [(2,1,.two), (3,6,c3), (7,1,c7), (13,1,c13)]

private def c29454739 : Pratt := .node 29454739 10 [(2,1,.two), (3,1,c3), (37,1,c37), (132679,1,c132679)]

private def c117818957 : Pratt := .node 117818957 2 [(2,2,.two), (29454739,1,c29454739)]

private def c62973359 : Pratt := .node 62973359 7 [(2,1,.two), (7,1,c7), (1459,1,c1459), (3083,1,c3083)]

private def c125946719 : Pratt := .node 125946719 13 [(2,1,.two), (62973359,1,c62973359)]

private def c24841 : Pratt := .node 24841 14 [(2,3,.two), (3,3,c3), (5,1,c5), (23,1,c23)]

private def c19624391 : Pratt := .node 19624391 23 [(2,1,.two), (5,1,c5), (79,1,c79), (24841,1,c24841)]

private def c117746347 : Pratt := .node 117746347 2 [(2,1,.two), (3,1,c3), (19624391,1,c19624391)]

private def c117819181 : Pratt := .node 117819181 6 [(2,2,.two), (3,2,c3), (5,1,c5), (17,1,c17), (139,1,c139), (277,1,c277)]

private def c132611 : Pratt := .node 132611 2 [(2,1,.two), (5,1,c5), (89,1,c89), (149,1,c149)]

private def c117758569 : Pratt := .node 117758569 7 [(2,3,.two), (3,1,c3), (37,1,c37), (132611,1,c132611)]

private def c4999 : Pratt := .node 4999 3 [(2,1,.two), (3,1,c3), (7,2,c7), (17,1,c17)]

private def c117926411 : Pratt := .node 117926411 2 [(2,1,.two), (5,1,c5), (7,1,c7), (337,1,c337), (4999,1,c4999)]

private def c981731 : Pratt := .node 981731 6 [(2,1,.two), (5,1,c5), (19,1,c19), (5167,1,c5167)]

private def c117807721 : Pratt := .node 117807721 13 [(2,3,.two), (3,1,c3), (5,1,c5), (981731,1,c981731)]

private def c28571 : Pratt := .node 28571 2 [(2,1,.two), (5,1,c5), (2857,1,c2857)]

private def c171427 : Pratt := .node 171427 2 [(2,1,.two), (3,1,c3), (28571,1,c28571)]

private def c117941777 : Pratt := .node 117941777 3 [(2,4,.two), (43,1,c43), (171427,1,c171427)]

private def c117827117 : Pratt := .node 117827117 2 [(2,2,.two), (11,1,c11), (29,1,c29), (107,1,c107), (863,1,c863)]

private def c117881359 : Pratt := .node 117881359 6 [(2,1,.two), (3,1,c3), (7,2,c7), (19,1,c19), (47,1,c47), (449,1,c449)]

private def c907717 : Pratt := .node 907717 2 [(2,2,.two), (3,1,c3), (67,1,c67), (1129,1,c1129)]

private def c118003211 : Pratt := .node 118003211 2 [(2,1,.two), (5,1,c5), (13,1,c13), (907717,1,c907717)]

private def c7378081 : Pratt := .node 7378081 11 [(2,5,.two), (3,1,c3), (5,1,c5), (19,1,c19), (809,1,c809)]

private def c118049297 : Pratt := .node 118049297 3 [(2,4,.two), (7378081,1,c7378081)]

private def c6133 : Pratt := .node 6133 5 [(2,2,.two), (3,1,c3), (7,1,c7), (73,1,c73)]

private def c117888527 : Pratt := .node 117888527 5 [(2,1,.two), (7,1,c7), (1373,1,c1373), (6133,1,c6133)]

private def c272003 : Pratt := .node 272003 2 [(2,1,.two), (307,1,c307), (443,1,c443)]

private def c118049303 : Pratt := .node 118049303 5 [(2,1,.two), (7,1,c7), (31,1,c31), (272003,1,c272003)]

private def c287813 : Pratt := .node 287813 2 [(2,2,.two), (7,1,c7), (19,1,c19), (541,1,c541)]

private def c118003331 : Pratt := .node 118003331 2 [(2,1,.two), (5,1,c5), (41,1,c41), (287813,1,c287813)]

private def c13001 : Pratt := .node 13001 3 [(2,3,.two), (5,3,c5), (13,1,c13)]

private def c338027 : Pratt := .node 338027 2 [(2,1,.two), (13,1,c13), (13001,1,c13001)]

private def c134534747 : Pratt := .node 134534747 2 [(2,1,.two), (199,1,c199), (338027,1,c338027)]

private def c2810699 : Pratt := .node 2810699 2 [(2,1,.two), (11,1,c11), (251,1,c251), (509,1,c509)]

private def c118049359 : Pratt := .node 118049359 3 [(2,1,.two), (3,1,c3), (7,1,c7), (2810699,1,c2810699)]

private def c441751 : Pratt := .node 441751 6 [(2,1,.two), (3,1,c3), (5,3,c5), (19,1,c19), (31,1,c31)]

private def c118389269 : Pratt := .node 118389269 2 [(2,2,.two), (67,1,c67), (441751,1,c441751)]

private def c118049551 : Pratt := .node 118049551 6 [(2,1,.two), (3,1,c3), (5,2,c5), (31,1,c31), (53,1,c53), (479,1,c479)]

private def c18211 : Pratt := .node 18211 7 [(2,1,.two), (3,1,c3), (5,1,c5), (607,1,c607)]

private def c6555961 : Pratt := .node 6555961 28 [(2,3,.two), (3,2,c3), (5,1,c5), (18211,1,c18211)]

private def c118007299 : Pratt := .node 118007299 2 [(2,1,.two), (3,2,c3), (6555961,1,c6555961)]

private def c26317 : Pratt := .node 26317 6 [(2,2,.two), (3,2,c3), (17,1,c17), (43,1,c43)]

private def c894779 : Pratt := .node 894779 2 [(2,1,.two), (17,1,c17), (26317,1,c26317)]

private def c118110829 : Pratt := .node 118110829 6 [(2,2,.two), (3,1,c3), (11,1,c11), (894779,1,c894779)]

private def c24061 : Pratt := .node 24061 10 [(2,2,.two), (3,1,c3), (5,1,c5), (401,1,c401)]

private def c118187633 : Pratt := .node 118187633 3 [(2,4,.two), (307,1,c307), (24061,1,c24061)]

private def c118990337 : Pratt := .node 118990337 3 [(2,9,.two), (277,1,c277), (839,1,c839)]

private def c83621 : Pratt := .node 83621 2 [(2,2,.two), (5,1,c5), (37,1,c37), (113,1,c113)]

private def c118072853 : Pratt := .node 118072853 2 [(2,2,.two), (353,1,c353), (83621,1,c83621)]

private def c154213 : Pratt := .node 154213 2 [(2,2,.two), (3,1,c3), (71,1,c71), (181,1,c181)]

private def c118127159 : Pratt := .node 118127159 13 [(2,1,.two), (383,1,c383), (154213,1,c154213)]

private def c15817 : Pratt := .node 15817 5 [(2,3,.two), (3,1,c3), (659,1,c659)]

private def c94903 : Pratt := .node 94903 3 [(2,1,.two), (3,1,c3), (15817,1,c15817)]

private def c118249139 : Pratt := .node 118249139 2 [(2,1,.two), (7,1,c7), (89,1,c89), (94903,1,c94903)]

private def c93497 : Pratt := .node 93497 3 [(2,3,.two), (13,1,c13), (29,1,c29), (31,1,c31)]

private def c747977 : Pratt := .node 747977 3 [(2,3,.two), (93497,1,c93497)]

private def c118180367 : Pratt := .node 118180367 5 [(2,1,.two), (79,1,c79), (747977,1,c747977)]

private def c81853 : Pratt := .node 81853 11 [(2,2,.two), (3,1,c3), (19,1,c19), (359,1,c359)]

private def c118195733 : Pratt := .node 118195733 2 [(2,2,.two), (19,2,c19), (81853,1,c81853)]

private def c118310657 : Pratt := .node 118310657 3 [(2,8,.two), (47,1,c47), (9833,1,c9833)]

private def c4931 : Pratt := .node 4931 6 [(2,1,.two), (5,1,c5), (17,1,c17), (29,1,c29)]

private def c118176347 : Pratt := .node 118176347 2 [(2,1,.two), (23,1,c23), (521,1,c521), (4931,1,c4931)]

private def c70423 : Pratt := .node 70423 5 [(2,1,.two), (3,1,c3), (11,2,c11), (97,1,c97)]

private def c4225381 : Pratt := .node 4225381 2 [(2,2,.two), (3,1,c3), (5,1,c5), (70423,1,c70423)]

private def c118310669 : Pratt := .node 118310669 2 [(2,2,.two), (7,1,c7), (4225381,1,c4225381)]

private def c118249643 : Pratt := .node 118249643 2 [(2,1,.two), (7,2,c7), (659,1,c659), (1831,1,c1831)]

private def c19309 : Pratt := .node 19309 6 [(2,2,.two), (3,1,c3), (1609,1,c1609)]

private def c1583339 : Pratt := .node 1583339 2 [(2,1,.two), (41,1,c41), (19309,1,c19309)]

private def c28500103 : Pratt := .node 28500103 5 [(2,1,.two), (3,2,c3), (1583339,1,c1583339)]

private def c9228048350371 : Pratt := .node 9228048350371 3 [(2,1,.two), (3,1,c3), (5,1,c5), (43,1,c43), (251,1,c251), (28500103,1,c28500103)]

private def c73786976294955595967 : Pratt := .node 73786976294955595967 5 [(2,1,.two), (7,1,c7), (439,1,c439), (1301,1,c1301), (9228048350371,1,c9228048350371)]

private def c45053 : Pratt := .node 45053 2 [(2,2,.two), (7,1,c7), (1609,1,c1609)]

private def c90107 : Pratt := .node 90107 2 [(2,1,.two), (45053,1,c45053)]

private def c14777549 : Pratt := .node 14777549 2 [(2,2,.two), (41,1,c41), (90107,1,c90107)]

private def c118220393 : Pratt := .node 118220393 3 [(2,3,.two), (14777549,1,c14777549)]

private def c11399 : Pratt := .node 11399 11 [(2,1,.two), (41,1,c41), (139,1,c139)]

private def c118253227 : Pratt := .node 118253227 3 [(2,1,.two), (3,1,c3), (7,1,c7), (13,1,c13), (19,1,c19), (11399,1,c11399)]

private def c23279 : Pratt := .node 23279 7 [(2,1,.two), (103,1,c103), (113,1,c113)]

private def c59128661 : Pratt := .node 59128661 2 [(2,2,.two), (5,1,c5), (127,1,c127), (23279,1,c23279)]

private def c118257323 : Pratt := .node 118257323 2 [(2,1,.two), (59128661,1,c59128661)]

private def c81901 : Pratt := .node 81901 2 [(2,2,.two), (3,2,c3), (5,2,c5), (7,1,c7), (13,1,c13)]

private def c19597 : Pratt := .node 19597 2 [(2,2,.two), (3,1,c3), (23,1,c23), (71,1,c71)]

private def c3519253442699 : Pratt := .node 3519253442699 6 [(2,1,.two), (7,1,c7), (17,1,c17), (337,1,c337), (2239,1,c2239), (19597,1,c19597)]

private def c576460752420981599 : Pratt := .node 576460752420981599 13 [(2,1,.two), (81901,1,c81901), (3519253442699,1,c3519253442699)]

private def c77509 : Pratt := .node 77509 2 [(2,2,.two), (3,2,c3), (2153,1,c2153)]

private def c118433753 : Pratt := .node 118433753 3 [(2,3,.two), (191,1,c191), (77509,1,c77509)]

private def c1057307 : Pratt := .node 1057307 2 [(2,1,.two), (503,1,c503), (1051,1,c1051)]

private def c59209193 : Pratt := .node 59209193 5 [(2,3,.two), (7,1,c7), (1057307,1,c1057307)]

private def c118418387 : Pratt := .node 118418387 2 [(2,1,.two), (59209193,1,c59209193)]

private def c2311 : Pratt := .node 2311 3 [(2,1,.two), (3,1,c3), (5,1,c5), (7,1,c7), (11,1,c11)]

private def c1001629 : Pratt := .node 1001629 6 [(2,2,.two), (3,2,c3), (27823,1,c27823)]

private def c4006517 : Pratt := .node 4006517 2 [(2,2,.two), (1001629,1,c1001629)]

private def c1851812157401 : Pratt := .node 1851812157401 3 [(2,3,.two), (5,2,c5), (2311,1,c2311), (4006517,1,c4006517)]

private def c70368861981239 : Pratt := .node 70368861981239 17 [(2,1,.two), (19,1,c19), (1851812157401,1,c1851812157401)]

private def c3307 : Pratt := .node 3307 2 [(2,1,.two), (3,1,c3), (19,1,c19), (29,1,c29)]

private def c33071 : Pratt := .node 33071 11 [(2,1,.two), (5,1,c5), (3307,1,c3307)]

private def c118328039 : Pratt := .node 118328039 7 [(2,1,.two), (1789,1,c1789), (33071,1,c33071)]

private def c2573353 : Pratt := .node 2573353 5 [(2,3,.two), (3,2,c3), (103,1,c103), (347,1,c347)]

private def c118374239 : Pratt := .node 118374239 7 [(2,1,.two), (23,1,c23), (2573353,1,c2573353)]

private def c172411 : Pratt := .node 172411 3 [(2,1,.two), (3,1,c3), (5,1,c5), (7,1,c7), (821,1,c821)]

private def c4413031957 : Pratt := .node 4413031957 6 [(2,2,.two), (3,4,c3), (79,1,c79), (172411,1,c172411)]

private def c120346283 : Pratt := .node 120346283 2 [(2,1,.two), (7,1,c7), (1621,1,c1621), (5303,1,c5303)]

private def c591233 : Pratt := .node 591233 3 [(2,7,.two), (31,1,c31), (149,1,c149)]

private def c5527 : Pratt := .node 5527 5 [(2,1,.two), (3,2,c3), (307,1,c307)]

private def c910603 : Pratt := .node 910603 7 [(2,1,.two), (3,4,c3), (7,1,c7), (11,1,c11), (73,1,c73)]

private def c12473 : Pratt := .node 12473 3 [(2,3,.two), (1559,1,c1559)]

private def c2203 : Pratt := .node 2203 5 [(2,1,.two), (3,1,c3), (367,1,c367)]

private def c13219 : Pratt := .node 13219 3 [(2,1,.two), (3,1,c3), (2203,1,c2203)]

private def c27040416269 : Pratt := .node 27040416269 2 [(2,2,.two), (41,1,c41), (12473,1,c12473), (13219,1,c13219)]

private def c19944698182398167671 : Pratt := .node 19944698182398167671 3 [(2,1,.two), (3,4,c3), (5,1,c5), (910603,1,c910603), (27040416269,1,c27040416269)]

private def c140514399122777723937073778497 : Pratt := .node 140514399122777723937073778497 15 [(2,6,.two), (3,2,c3), (2213,1,c2213), (5527,1,c5527), (19944698182398167671,1,c19944698182398167671)]

private def c664613997892457936451903530256934409 : Pratt := .node 664613997892457936451903530256934409 3 [(2,3,.two), (591233,1,c591233), (140514399122777723937073778497,1,c140514399122777723937073778497)]

private def c228581 : Pratt := .node 228581 2 [(2,2,.two), (5,1,c5), (11,1,c11), (1039,1,c1039)]

private def c118404959 : Pratt := .node 118404959 7 [(2,1,.two), (7,1,c7), (37,1,c37), (228581,1,c228581)]

private def c21589 : Pratt := .node 21589 2 [(2,2,.two), (3,1,c3), (7,1,c7), (257,1,c257)]

private def c118480433 : Pratt := .node 118480433 5 [(2,4,.two), (7,3,c7), (21589,1,c21589)]

private def c498961 : Pratt := .node 498961 17 [(2,4,.two), (3,4,c3), (5,1,c5), (7,1,c7), (11,1,c11)]

private def c17297979949 : Pratt := .node 17297979949 2 [(2,2,.two), (3,4,c3), (107,1,c107), (498961,1,c498961)]

private def c4375177 : Pratt := .node 4375177 5 [(2,3,.two), (3,1,c3), (13,1,c13), (37,1,c37), (379,1,c379)]

private def c122504957 : Pratt := .node 122504957 3 [(2,2,.two), (7,1,c7), (4375177,1,c4375177)]

private def c801061 : Pratt := .node 801061 2 [(2,2,.two), (3,1,c3), (5,1,c5), (13,2,c13), (79,1,c79)]

private def c118557029 : Pratt := .node 118557029 2 [(2,2,.two), (37,1,c37), (801061,1,c801061)]

private def c2083 : Pratt := .node 2083 2 [(2,1,.two), (3,1,c3), (347,1,c347)]

private def c9491 : Pratt := .node 9491 2 [(2,1,.two), (5,1,c5), (13,1,c13), (73,1,c73)]

private def c118618519 : Pratt := .node 118618519 3 [(2,1,.two), (3,1,c3), (2083,1,c2083), (9491,1,c9491)]

private def c23857 : Pratt := .node 23857 5 [(2,4,.two), (3,1,c3), (7,1,c7), (71,1,c71)]

private def c118664719 : Pratt := .node 118664719 6 [(2,1,.two), (3,1,c3), (829,1,c829), (23857,1,c23857)]

private def c11113 : Pratt := .node 11113 13 [(2,3,.two), (3,1,c3), (463,1,c463)]

private def c44453 : Pratt := .node 44453 2 [(2,2,.two), (11113,1,c11113)]

private def c118511699 : Pratt := .node 118511699 2 [(2,1,.two), (31,1,c31), (43,1,c43), (44453,1,c44453)]

private def c118664731 : Pratt := .node 118664731 3 [(2,1,.two), (3,3,c3), (5,1,c5), (283,1,c283), (1553,1,c1553)]

private def c1867 : Pratt := .node 1867 2 [(2,1,.two), (3,1,c3), (311,1,c311)]

private def c18671 : Pratt := .node 18671 7 [(2,1,.two), (5,1,c5), (1867,1,c1867)]

private def c118560851 : Pratt := .node 118560851 2 [(2,1,.two), (5,2,c5), (127,1,c127), (18671,1,c18671)]

private def c4691 : Pratt := .node 4691 2 [(2,1,.two), (5,1,c5), (7,1,c7), (67,1,c67)]

private def c37529 : Pratt := .node 37529 3 [(2,3,.two), (4691,1,c4691)]

private def c118741757 : Pratt := .node 118741757 2 [(2,2,.two), (7,1,c7), (113,1,c113), (37529,1,c37529)]

private def c5227 : Pratt := .node 5227 2 [(2,1,.two), (3,1,c3), (13,1,c13), (67,1,c67)]

private def c7422341 : Pratt := .node 7422341 2 [(2,2,.two), (5,1,c5), (71,1,c71), (5227,1,c5227)]

private def c59378729 : Pratt := .node 59378729 3 [(2,3,.two), (7422341,1,c7422341)]

private def c118757459 : Pratt := .node 118757459 2 [(2,1,.two), (59378729,1,c59378729)]

private def c1977749 : Pratt := .node 1977749 2 [(2,2,.two), (19,1,c19), (53,1,c53), (491,1,c491)]

private def c3955499 : Pratt := .node 3955499 2 [(2,1,.two), (1977749,1,c1977749)]

private def c118664971 : Pratt := .node 118664971 2 [(2,1,.two), (3,1,c3), (5,1,c5), (3955499,1,c3955499)]

private def c157799 : Pratt := .node 157799 11 [(2,1,.two), (257,1,c257), (307,1,c307)]

private def c315599 : Pratt := .node 315599 7 [(2,1,.two), (157799,1,c157799)]

private def c59332613 : Pratt := .node 59332613 2 [(2,2,.two), (47,1,c47), (315599,1,c315599)]

private def c118665227 : Pratt := .node 118665227 2 [(2,1,.two), (59332613,1,c59332613)]

private def c3853 : Pratt := .node 3853 2 [(2,2,.two), (3,2,c3), (107,1,c107)]

private def c15413 : Pratt := .node 15413 2 [(2,2,.two), (3853,1,c3853)]

private def c59401703 : Pratt := .node 59401703 5 [(2,1,.two), (41,1,c41), (47,1,c47), (15413,1,c15413)]

private def c118803407 : Pratt := .node 118803407 5 [(2,1,.two), (59401703,1,c59401703)]

private def c59333381 : Pratt := .node 59333381 2 [(2,2,.two), (5,1,c5), (31,1,c31), (83,1,c83), (1153,1,c1153)]

private def c118666763 : Pratt := .node 118666763 2 [(2,1,.two), (59333381,1,c59333381)]

private def c118803413 : Pratt := .node 118803413 5 [(2,2,.two), (7,1,c7), (13,1,c13), (17,1,c17), (73,1,c73), (263,1,c263)]

private def c356297588401 : Pratt := .node 356297588401 11 [(2,4,.two), (3,1,c3), (5,2,c5), (13,1,c13), (191,1,c191), (197,1,c197), (607,1,c607)]

private def c281475094836791 : Pratt := .node 281475094836791 11 [(2,1,.two), (5,1,c5), (79,1,c79), (356297588401,1,c356297588401)]

private def c29700859 : Pratt := .node 29700859 2 [(2,1,.two), (3,1,c3), (11,1,c11), (619,1,c619), (727,1,c727)]

private def c118803437 : Pratt := .node 118803437 2 [(2,2,.two), (29700859,1,c29700859)]

private def c118803469 : Pratt := .node 118803469 2 [(2,2,.two), (3,1,c3), (7,1,c7), (401,1,c401), (3527,1,c3527)]

private def c118743803 : Pratt := .node 118743803 2 [(2,1,.two), (23,1,c23), (1117,1,c1117), (2311,1,c2311)]

private def c11981 : Pratt := .node 11981 2 [(2,2,.two), (5,1,c5), (599,1,c599)]

private def c9157 : Pratt := .node 9157 6 [(2,2,.two), (3,1,c3), (7,1,c7), (109,1,c109)]

private def c91571 : Pratt := .node 91571 2 [(2,1,.two), (5,1,c5), (9157,1,c9157)]

private def c195778799 : Pratt := .node 195778799 13 [(2,1,.two), (1069,1,c1069), (91571,1,c91571)]

private def c281475094898281 : Pratt := .node 281475094898281 13 [(2,3,.two), (3,1,c3), (5,1,c5), (11981,1,c11981), (195778799,1,c195778799)]

private def c118803917 : Pratt := .node 118803917 3 [(2,2,.two), (7,1,c7), (11,1,c11), (499,1,c499), (773,1,c773)]

private def c11777 : Pratt := .node 11777 3 [(2,9,.two), (23,1,c23)]

private def c70663 : Pratt := .node 70663 3 [(2,1,.two), (3,1,c3), (11777,1,c11777)]

private def c36038131 : Pratt := .node 36038131 2 [(2,1,.two), (3,1,c3), (5,1,c5), (17,1,c17), (70663,1,c70663)]

private def c360381311 : Pratt := .node 360381311 11 [(2,1,.two), (5,1,c5), (36038131,1,c36038131)]

private def c17298302929 : Pratt := .node 17298302929 7 [(2,4,.two), (3,1,c3), (360381311,1,c360381311)]

private def c319489 : Pratt := .node 319489 23 [(2,13,.two), (3,1,c3), (13,1,c13)]

private def c118849909 : Pratt := .node 118849909 6 [(2,2,.two), (3,1,c3), (31,1,c31), (319489,1,c319489)]

private def c28603 : Pratt := .node 28603 2 [(2,1,.two), (3,2,c3), (7,1,c7), (227,1,c227)]

private def c120761867 : Pratt := .node 120761867 2 [(2,1,.two), (2111,1,c2111), (28603,1,c28603)]

private def c5323 : Pratt := .node 5323 5 [(2,1,.two), (3,1,c3), (887,1,c887)]

private def c53231 : Pratt := .node 53231 23 [(2,1,.two), (5,1,c5), (5323,1,c5323)]

private def c29702899 : Pratt := .node 29702899 10 [(2,1,.two), (3,2,c3), (31,1,c31), (53231,1,c53231)]

private def c118811597 : Pratt := .node 118811597 2 [(2,2,.two), (29702899,1,c29702899)]

private def c15427 : Pratt := .node 15427 2 [(2,1,.two), (3,2,c3), (857,1,c857)]

private def c14871629 : Pratt := .node 14871629 2 [(2,2,.two), (241,1,c241), (15427,1,c15427)]

private def c118973033 : Pratt := .node 118973033 3 [(2,3,.two), (14871629,1,c14871629)]

private def c347287 : Pratt := .node 347287 6 [(2,1,.two), (3,1,c3), (57881,1,c57881)]

private def c135441931 : Pratt := .node 135441931 3 [(2,1,.two), (3,1,c3), (5,1,c5), (13,1,c13), (347287,1,c347287)]

private def c118927009 : Pratt := .node 118927009 7 [(2,5,.two), (3,3,c3), (59,1,c59), (2333,1,c2333)]

private def c959149 : Pratt := .node 959149 14 [(2,2,.two), (3,3,c3), (83,1,c83), (107,1,c107)]

private def c118934477 : Pratt := .node 118934477 2 [(2,2,.two), (31,1,c31), (959149,1,c959149)]

private def c7366159 : Pratt := .node 7366159 3 [(2,1,.two), (3,2,c3), (31,1,c31), (43,1,c43), (307,1,c307)]

private def c3517 : Pratt := .node 3517 2 [(2,2,.two), (3,1,c3), (293,1,c293)]

private def c6113 : Pratt := .node 6113 3 [(2,5,.two), (191,1,c191)]

private def c855821 : Pratt := .node 855821 2 [(2,2,.two), (5,1,c5), (7,1,c7), (6113,1,c6113)]

private def c24079379657 : Pratt := .node 24079379657 3 [(2,3,.two), (3517,1,c3517), (855821,1,c855821)]

private def c4611686018545514039 : Pratt := .node 4611686018545514039 31 [(2,1,.two), (13,1,c13), (7366159,1,c7366159), (24079379657,1,c24079379657)]

private def c37967 : Pratt := .node 37967 5 [(2,1,.two), (41,1,c41), (463,1,c463)]

private def c118988579 : Pratt := .node 118988579 2 [(2,1,.two), (1567,1,c1567), (37967,1,c37967)]

private def c2141 : Pratt := .node 2141 2 [(2,2,.two), (5,1,c5), (107,1,c107)]

private def c120885143 : Pratt := .node 120885143 5 [(2,1,.two), (7,1,c7), (37,1,c37), (109,1,c109), (2141,1,c2141)]

private def c25939 : Pratt := .node 25939 3 [(2,1,.two), (3,2,c3), (11,1,c11), (131,1,c131)]

private def c14888987 : Pratt := .node 14888987 2 [(2,1,.two), (7,1,c7), (41,1,c41), (25939,1,c25939)]

private def c119111897 : Pratt := .node 119111897 3 [(2,3,.two), (14888987,1,c14888987)]

private def c122997709 : Pratt := .node 122997709 2 [(2,2,.two), (3,2,c3), (31,1,c31), (307,1,c307), (359,1,c359)]

private def c761 : Pratt := .node 761 6 [(2,3,.two), (5,1,c5), (19,1,c19)]

private def c118959521 : Pratt := .node 118959521 3 [(2,5,.two), (5,1,c5), (761,1,c761), (977,1,c977)]

private def c3697 : Pratt := .node 3697 5 [(2,4,.two), (3,1,c3), (7,1,c7), (11,1,c11)]

private def c1656257 : Pratt := .node 1656257 3 [(2,6,.two), (7,1,c7), (3697,1,c3697)]

private def c8708599307 : Pratt := .node 8708599307 2 [(2,1,.two), (11,1,c11), (239,1,c239), (1656257,1,c1656257)]

private def c38977 : Pratt := .node 38977 5 [(2,6,.two), (3,1,c3), (7,1,c7), (29,1,c29)]

private def c119035759 : Pratt := .node 119035759 15 [(2,1,.two), (3,1,c3), (509,1,c509), (38977,1,c38977)]

private def c128239 : Pratt := .node 128239 3 [(2,1,.two), (3,1,c3), (11,1,c11), (29,1,c29), (67,1,c67)]

private def c119005793 : Pratt := .node 119005793 3 [(2,5,.two), (29,1,c29), (128239,1,c128239)]

private def c16097 : Pratt := .node 16097 3 [(2,5,.two), (503,1,c503)]

private def c119021219 : Pratt := .node 119021219 2 [(2,1,.two), (3697,1,c3697), (16097,1,c16097)]

private def c119173657 : Pratt := .node 119173657 10 [(2,3,.two), (3,1,c3), (7,1,c7), (419,1,c419), (1693,1,c1693)]

private def c89057 : Pratt := .node 89057 3 [(2,5,.two), (11,2,c11), (23,1,c23)]

private def c119158267 : Pratt := .node 119158267 2 [(2,1,.two), (3,1,c3), (223,1,c223), (89057,1,c89057)]

private def c3119 : Pratt := .node 3119 7 [(2,1,.two), (1559,1,c1559)]

private def c8861 : Pratt := .node 8861 2 [(2,2,.two), (5,1,c5), (443,1,c443)]

private def c2266271639 : Pratt := .node 2266271639 7 [(2,1,.two), (41,1,c41), (3119,1,c3119), (8861,1,c8861)]

private def c13250761 : Pratt := .node 13250761 7 [(2,3,.two), (3,1,c3), (5,1,c5), (23,1,c23), (4801,1,c4801)]

private def c34478480123 : Pratt := .node 34478480123 2 [(2,1,.two), (1301,1,c1301), (13250761,1,c13250761)]

private def c3037 : Pratt := .node 3037 2 [(2,2,.two), (3,1,c3), (11,1,c11), (23,1,c23)]

private def c119165807 : Pratt := .node 119165807 5 [(2,1,.two), (23,1,c23), (853,1,c853), (3037,1,c3037)]

private def c119297183 : Pratt := .node 119297183 5 [(2,1,.two), (23,1,c23), (71,1,c71), (36527,1,c36527)]

private def c1146347 : Pratt := .node 1146347 2 [(2,1,.two), (19,1,c19), (97,1,c97), (311,1,c311)]

private def c119220089 : Pratt := .node 119220089 6 [(2,3,.two), (13,1,c13), (1146347,1,c1146347)]

private def c7879 : Pratt := .node 7879 3 [(2,1,.two), (3,1,c3), (13,1,c13), (101,1,c101)]

private def c119161997 : Pratt := .node 119161997 2 [(2,2,.two), (19,1,c19), (199,1,c199), (7879,1,c7879)]

private def c119297197 : Pratt := .node 119297197 5 [(2,2,.two), (3,2,c3), (97,1,c97), (127,1,c127), (269,1,c269)]

private def c35267 : Pratt := .node 35267 2 [(2,1,.two), (7,1,c7), (11,1,c11), (229,1,c229)]

private def c119343529 : Pratt := .node 119343529 11 [(2,3,.two), (3,2,c3), (47,1,c47), (35267,1,c35267)]

private def c947413 : Pratt := .node 947413 5 [(2,2,.two), (3,2,c3), (26317,1,c26317)]

private def c119374039 : Pratt := .node 119374039 3 [(2,1,.two), (3,2,c3), (7,1,c7), (947413,1,c947413)]

private def c16141 : Pratt := .node 16141 6 [(2,2,.two), (3,1,c3), (5,1,c5), (269,1,c269)]

private def c119281991 : Pratt := .node 119281991 11 [(2,1,.two), (5,1,c5), (739,1,c739), (16141,1,c16141)]

private def c5021 : Pratt := .node 5021 3 [(2,2,.two), (5,1,c5), (251,1,c251)]

private def c68838341807 : Pratt := .node 68838341807 5 [(2,1,.two), (13,1,c13), (149,1,c149), (3539,1,c3539), (5021,1,c5021)]

private def c186143599 : Pratt := .node 186143599 6 [(2,1,.two), (3,2,c3), (1327,1,c1327), (7793,1,c7793)]

private def c15991 : Pratt := .node 15991 12 [(2,1,.two), (3,1,c3), (5,1,c5), (13,1,c13), (41,1,c41)]

private def c119420789 : Pratt := .node 119420789 2 [(2,2,.two), (1867,1,c1867), (15991,1,c15991)]

private def c19900891 : Pratt := .node 19900891 14 [(2,1,.two), (3,4,c3), (5,1,c5), (79,1,c79), (311,1,c311)]

private def c119405347 : Pratt := .node 119405347 5 [(2,1,.two), (3,1,c3), (19900891,1,c19900891)]

private def c3978641 : Pratt := .node 3978641 3 [(2,4,.two), (5,1,c5), (41,1,c41), (1213,1,c1213)]

private def c119359231 : Pratt := .node 119359231 3 [(2,1,.two), (3,1,c3), (5,1,c5), (3978641,1,c3978641)]

private def c1011001 : Pratt := .node 1011001 11 [(2,3,.two), (3,1,c3), (5,3,c5), (337,1,c337)]

private def c119298119 : Pratt := .node 119298119 13 [(2,1,.two), (59,1,c59), (1011001,1,c1011001)]

private def c621983 : Pratt := .node 621983 5 [(2,1,.two), (307,1,c307), (1013,1,c1013)]

private def c1243967 : Pratt := .node 1243967 5 [(2,1,.two), (621983,1,c621983)]

private def c7463803 : Pratt := .node 7463803 3 [(2,1,.two), (3,1,c3), (1243967,1,c1243967)]

private def c119420849 : Pratt := .node 119420849 3 [(2,4,.two), (7463803,1,c7463803)]

private def c2819 : Pratt := .node 2819 2 [(2,1,.two), (1409,1,c1409)]

private def c5639 : Pratt := .node 5639 7 [(2,1,.two), (2819,1,c2819)]

private def c11279 : Pratt := .node 11279 7 [(2,1,.two), (5639,1,c5639)]

private def c119467169 : Pratt := .node 119467169 3 [(2,5,.two), (331,1,c331), (11279,1,c11279)]

private def c28019 : Pratt := .node 28019 2 [(2,1,.two), (14009,1,c14009)]

private def c56039 : Pratt := .node 56039 7 [(2,1,.two), (28019,1,c28019)]

private def c119363071 : Pratt := .node 119363071 12 [(2,1,.two), (3,1,c3), (5,1,c5), (71,1,c71), (56039,1,c56039)]

private def c6007 : Pratt := .node 6007 3 [(2,1,.two), (3,1,c3), (7,1,c7), (11,1,c11), (13,1,c13)]

private def c119467217 : Pratt := .node 119467217 3 [(2,4,.two), (11,1,c11), (113,1,c113), (6007,1,c6007)]

private def c4981019 : Pratt := .node 4981019 2 [(2,1,.two), (7,1,c7), (23,1,c23), (31,1,c31), (499,1,c499)]

private def c119544457 : Pratt := .node 119544457 5 [(2,3,.two), (3,1,c3), (4981019,1,c4981019)]

private def c853889 : Pratt := .node 853889 3 [(2,7,.two), (7,1,c7), (953,1,c953)]

private def c119544461 : Pratt := .node 119544461 2 [(2,2,.two), (5,1,c5), (7,1,c7), (853889,1,c853889)]

private def c38803 : Pratt := .node 38803 5 [(2,1,.two), (3,1,c3), (29,1,c29), (223,1,c223)]

private def c119590847 : Pratt := .node 119590847 5 [(2,1,.two), (23,1,c23), (67,1,c67), (38803,1,c38803)]

private def c119468177 : Pratt := .node 119468177 3 [(2,4,.two), (2053,1,c2053), (3637,1,c3637)]

private def c119544517 : Pratt := .node 119544517 2 [(2,2,.two), (3,2,c3), (7,2,c7), (13,2,c13), (401,1,c401)]

private def c387655417 : Pratt := .node 387655417 5 [(2,3,.two), (3,3,c3), (991,1,c991), (1811,1,c1811)]

private def c119544709 : Pratt := .node 119544709 2 [(2,2,.two), (3,1,c3), (23,1,c23), (181,1,c181), (2393,1,c2393)]

private def c5439463 : Pratt := .node 5439463 5 [(2,1,.two), (3,1,c3), (7,1,c7), (67,1,c67), (1933,1,c1933)]

private def c119668187 : Pratt := .node 119668187 2 [(2,1,.two), (11,1,c11), (5439463,1,c5439463)]

private def c2099 : Pratt := .node 2099 2 [(2,1,.two), (1049,1,c1049)]

private def c4751 : Pratt := .node 4751 19 [(2,1,.two), (5,3,c5), (19,1,c19)]

private def c119668189 : Pratt := .node 119668189 2 [(2,2,.two), (3,1,c3), (2099,1,c2099), (4751,1,c4751)]

private def c276763 : Pratt := .node 276763 5 [(2,1,.two), (3,1,c3), (193,1,c193), (239,1,c239)]

private def c253514909 : Pratt := .node 253514909 2 [(2,2,.two), (229,1,c229), (276763,1,c276763)]

private def c104281 : Pratt := .node 104281 26 [(2,3,.two), (3,1,c3), (5,1,c5), (11,1,c11), (79,1,c79)]

private def c8551043 : Pratt := .node 8551043 2 [(2,1,.two), (41,1,c41), (104281,1,c104281)]

private def c119714603 : Pratt := .node 119714603 2 [(2,1,.two), (7,1,c7), (8551043,1,c8551043)]

private def c64747 : Pratt := .node 64747 5 [(2,1,.two), (3,3,c3), (11,1,c11), (109,1,c109)]

private def c388483 : Pratt := .node 388483 2 [(2,1,.two), (3,1,c3), (64747,1,c64747)]

private def c8546627 : Pratt := .node 8546627 2 [(2,1,.two), (11,1,c11), (388483,1,c388483)]

private def c119652779 : Pratt := .node 119652779 2 [(2,1,.two), (7,1,c7), (8546627,1,c8546627)]

private def c228713 : Pratt := .node 228713 6 [(2,3,.two), (11,1,c11), (23,1,c23), (113,1,c113)]

private def c3201983 : Pratt := .node 3201983 5 [(2,1,.two), (7,1,c7), (228713,1,c228713)]

private def c6403967 : Pratt := .node 6403967 5 [(2,1,.two), (3201983,1,c3201983)]

private def c34478958329 : Pratt := .node 34478958329 3 [(2,3,.two), (673,1,c673), (6403967,1,c6403967)]

private def c347873 : Pratt := .node 347873 3 [(2,5,.two), (7,1,c7), (1553,1,c1553)]

private def c119668313 : Pratt := .node 119668313 3 [(2,3,.two), (43,1,c43), (347873,1,c347873)]

private def c650623 : Pratt := .node 650623 5 [(2,1,.two), (3,1,c3), (7,2,c7), (2213,1,c2213)]

private def c119714633 : Pratt := .node 119714633 3 [(2,3,.two), (23,1,c23), (650623,1,c650623)]

private def c63901 : Pratt := .node 63901 7 [(2,2,.two), (3,2,c3), (5,2,c5), (71,1,c71)]

private def c17299150919 : Pratt := .node 17299150919 7 [(2,1,.two), (7,1,c7), (61,1,c61), (317,1,c317), (63901,1,c63901)]

private def c31477 : Pratt := .node 31477 6 [(2,2,.two), (3,1,c3), (43,1,c43), (61,1,c61)]

private def c120053279 : Pratt := .node 120053279 11 [(2,1,.two), (1907,1,c1907), (31477,1,c31477)]

private def c27611 : Pratt := .node 27611 2 [(2,1,.two), (5,1,c5), (11,1,c11), (251,1,c251)]

private def c119776519 : Pratt := .node 119776519 3 [(2,1,.two), (3,2,c3), (241,1,c241), (27611,1,c27611)]

private def c10049419 : Pratt := .node 10049419 2 [(2,1,.two), (3,2,c3), (179,1,c179), (3119,1,c3119)]

private def c120593029 : Pratt := .node 120593029 2 [(2,2,.two), (3,1,c3), (10049419,1,c10049419)]

private def c1060091 : Pratt := .node 1060091 2 [(2,1,.two), (5,1,c5), (227,1,c227), (467,1,c467)]

private def c186576017 : Pratt := .node 186576017 5 [(2,4,.two), (11,1,c11), (1060091,1,c1060091)]

private def c19955183 : Pratt := .node 19955183 5 [(2,1,.two), (13,2,c13), (43,1,c43), (1373,1,c1373)]

private def c119731099 : Pratt := .node 119731099 2 [(2,1,.two), (3,1,c3), (19955183,1,c19955183)]

private def c119853911 : Pratt := .node 119853911 11 [(2,1,.two), (5,1,c5), (11,1,c11), (17,1,c17), (107,1,c107), (599,1,c599)]

private def c387918067 : Pratt := .node 387918067 2 [(2,1,.two), (3,1,c3), (31,1,c31), (593,1,c593), (3517,1,c3517)]

private def c98519 : Pratt := .node 98519 7 [(2,1,.two), (7,1,c7), (31,1,c31), (227,1,c227)]

private def c788153 : Pratt := .node 788153 3 [(2,3,.two), (98519,1,c98519)]

private def c119799257 : Pratt := .node 119799257 3 [(2,3,.two), (19,1,c19), (788153,1,c788153)]

private def c2437 : Pratt := .node 2437 2 [(2,2,.two), (3,1,c3), (7,1,c7), (29,1,c29)]

private def c119778551 : Pratt := .node 119778551 7 [(2,1,.two), (5,2,c5), (983,1,c983), (2437,1,c2437)]

private def c3257 : Pratt := .node 3257 3 [(2,3,.two), (11,1,c11), (37,1,c37)]

private def c19543 : Pratt := .node 19543 3 [(2,1,.two), (3,1,c3), (3257,1,c3257)]

private def c119915849 : Pratt := .node 119915849 6 [(2,3,.two), (13,1,c13), (59,1,c59), (19543,1,c19543)]

private def c4013 : Pratt := .node 4013 2 [(2,2,.two), (17,1,c17), (59,1,c59)]

private def c119796077 : Pratt := .node 119796077 2 [(2,2,.two), (17,1,c17), (439,1,c439), (4013,1,c4013)]

private def c10501 : Pratt := .node 10501 2 [(2,2,.two), (3,1,c3), (5,3,c5), (7,1,c7)]

private def c119900419 : Pratt := .node 119900419 2 [(2,1,.two), (3,1,c3), (11,1,c11), (173,1,c173), (10501,1,c10501)]

private def c87613 : Pratt := .node 87613 2 [(2,2,.two), (3,1,c3), (7,2,c7), (149,1,c149)]

private def c350453 : Pratt := .node 350453 2 [(2,2,.two), (87613,1,c87613)]

private def c119854927 : Pratt := .node 119854927 3 [(2,1,.two), (3,2,c3), (19,1,c19), (350453,1,c350453)]

private def c312281 : Pratt := .node 312281 3 [(2,3,.two), (5,1,c5), (37,1,c37), (211,1,c211)]

private def c1873687 : Pratt := .node 1873687 3 [(2,1,.two), (3,1,c3), (312281,1,c312281)]

private def c119915969 : Pratt := .node 119915969 3 [(2,6,.two), (1873687,1,c1873687)]

private def c59950433 : Pratt := .node 59950433 3 [(2,5,.two), (17,1,c17), (193,1,c193), (571,1,c571)]

private def c119900867 : Pratt := .node 119900867 2 [(2,1,.two), (59950433,1,c59950433)]

private def c5153 : Pratt := .node 5153 5 [(2,5,.two), (7,1,c7), (23,1,c23)]

private def c11821 : Pratt := .node 11821 2 [(2,2,.two), (3,1,c3), (5,1,c5), (197,1,c197)]

private def c121827227 : Pratt := .node 121827227 2 [(2,1,.two), (5153,1,c5153), (11821,1,c11821)]

private def c20654063 : Pratt := .node 20654063 10 [(2,1,.two), (11,1,c11), (13,1,c13), (257,1,c257), (281,1,c281)]

private def c123924379 : Pratt := .node 123924379 3 [(2,1,.two), (3,1,c3), (20654063,1,c20654063)]

private def c346891 : Pratt := .node 346891 14 [(2,1,.two), (3,1,c3), (5,1,c5), (31,1,c31), (373,1,c373)]

private def c120024287 : Pratt := .node 120024287 5 [(2,1,.two), (173,1,c173), (346891,1,c346891)]

private def c3234197 : Pratt := .node 3234197 2 [(2,2,.two), (7,2,c7), (29,1,c29), (569,1,c569)]

private def c388103641 : Pratt := .node 388103641 11 [(2,3,.two), (3,1,c3), (5,1,c5), (3234197,1,c3234197)]

private def c70121 : Pratt := .node 70121 6 [(2,3,.two), (5,1,c5), (1753,1,c1753)]

private def c153284507 : Pratt := .node 153284507 2 [(2,1,.two), (1093,1,c1093), (70121,1,c70121)]

private def c120086261 : Pratt := .node 120086261 2 [(2,2,.two), (5,1,c5), (7,2,c7), (181,1,c181), (677,1,c677)]

private def c120378191 : Pratt := .node 120378191 13 [(2,1,.two), (5,1,c5), (17,1,c17), (439,1,c439), (1613,1,c1613)]

private def c20016961 : Pratt := .node 20016961 7 [(2,6,.two), (3,1,c3), (5,1,c5), (29,1,c29), (719,1,c719)]

private def c120101767 : Pratt := .node 120101767 5 [(2,1,.two), (3,1,c3), (20016961,1,c20016961)]

private def c3491 : Pratt := .node 3491 2 [(2,1,.two), (5,1,c5), (349,1,c349)]

private def c119978689 : Pratt := .node 119978689 7 [(2,6,.two), (3,1,c3), (179,1,c179), (3491,1,c3491)]

private def c120424643 : Pratt := .node 120424643 2 [(2,1,.two), (13,1,c13), (23,1,c23), (277,1,c277), (727,1,c727)]

private def c35533 : Pratt := .node 35533 2 [(2,2,.two), (3,3,c3), (7,1,c7), (47,1,c47)]

private def c355331 : Pratt := .node 355331 11 [(2,1,.two), (5,1,c5), (35533,1,c35533)]

private def c120101879 : Pratt := .node 120101879 7 [(2,1,.two), (13,2,c13), (355331,1,c355331)]

private def c3023 : Pratt := .node 3023 5 [(2,1,.two), (1511,1,c1511)]

private def c120043331 : Pratt := .node 120043331 2 [(2,1,.two), (5,1,c5), (11,1,c11), (19,2,c19), (3023,1,c3023)]

private def c30056443 : Pratt := .node 30056443 2 [(2,1,.two), (3,1,c3), (13,1,c13), (17,1,c17), (19,1,c19), (1193,1,c1193)]

private def c120225773 : Pratt := .node 120225773 2 [(2,2,.two), (30056443,1,c30056443)]

private def c120781693 : Pratt := .node 120781693 2 [(2,2,.two), (3,5,c3), (313,1,c313), (397,1,c397)]

private def c70368863722117 : Pratt := .node 70368863722117 2 [(2,2,.two), (3,1,c3), (47,1,c47), (1033,1,c1033), (120781693,1,c120781693)]

private def c16661 : Pratt := .node 16661 10 [(2,2,.two), (5,1,c5), (7,2,c7), (17,1,c17)]

private def c60112889 : Pratt := .node 60112889 3 [(2,3,.two), (11,1,c11), (41,1,c41), (16661,1,c16661)]

private def c120225779 : Pratt := .node 120225779 2 [(2,1,.two), (60112889,1,c60112889)]

private def c20149 : Pratt := .node 20149 2 [(2,2,.two), (3,1,c3), (23,1,c23), (73,1,c73)]

private def c76727393 : Pratt := .node 76727393 3 [(2,5,.two), (7,1,c7), (17,1,c17), (20149,1,c20149)]

private def c153454787 : Pratt := .node 153454787 2 [(2,1,.two), (76727393,1,c76727393)]

private def c1873 : Pratt := .node 1873 10 [(2,4,.two), (3,2,c3), (13,1,c13)]

private def c120287807 : Pratt := .node 120287807 5 [(2,1,.two), (163,1,c163), (197,1,c197), (1873,1,c1873)]

private def c11903 : Pratt := .node 11903 5 [(2,1,.two), (11,1,c11), (541,1,c541)]

private def c62086049 : Pratt := .node 62086049 3 [(2,5,.two), (163,1,c163), (11903,1,c11903)]

private def c124172099 : Pratt := .node 124172099 2 [(2,1,.two), (62086049,1,c62086049)]

private def c3359 : Pratt := .node 3359 11 [(2,1,.two), (23,1,c23), (73,1,c73)]

private def c649541 : Pratt := .node 649541 2 [(2,2,.two), (5,1,c5), (47,1,c47), (691,1,c691)]

private def c1099631342377 : Pratt := .node 1099631342377 10 [(2,3,.two), (3,2,c3), (7,1,c7), (3359,1,c3359), (649541,1,c649541)]

private def c2003767 : Pratt := .node 2003767 5 [(2,1,.two), (3,1,c3), (521,1,c521), (641,1,c641)]

private def c20037671 : Pratt := .node 20037671 11 [(2,1,.two), (5,1,c5), (2003767,1,c2003767)]

private def c120226027 : Pratt := .node 120226027 2 [(2,1,.two), (3,1,c3), (20037671,1,c20037671)]

private def c2539 : Pratt := .node 2539 2 [(2,1,.two), (3,3,c3), (47,1,c47)]

private def c715999 : Pratt := .node 715999 6 [(2,1,.two), (3,1,c3), (47,1,c47), (2539,1,c2539)]

private def c30071959 : Pratt := .node 30071959 3 [(2,1,.two), (3,1,c3), (7,1,c7), (715999,1,c715999)]

private def c120287837 : Pratt := .node 120287837 2 [(2,2,.two), (30071959,1,c30071959)]

private def c120610541 : Pratt := .node 120610541 2 [(2,2,.two), (5,1,c5), (71,1,c71), (157,1,c157), (541,1,c541)]

private def c2347 : Pratt := .node 2347 3 [(2,1,.two), (3,1,c3), (17,1,c17), (23,1,c23)]

private def c281641 : Pratt := .node 281641 11 [(2,3,.two), (3,1,c3), (5,1,c5), (2347,1,c2347)]

private def c1689847 : Pratt := .node 1689847 3 [(2,1,.two), (3,1,c3), (281641,1,c281641)]

private def c128428373 : Pratt := .node 128428373 2 [(2,2,.two), (19,1,c19), (1689847,1,c1689847)]

private def c120349871 : Pratt := .node 120349871 11 [(2,1,.two), (5,1,c5), (2999,1,c2999), (4013,1,c4013)]

private def c1193704129 : Pratt := .node 1193704129 11 [(2,6,.two), (3,4,c3), (409,1,c409), (563,1,c563)]

private def c108877 : Pratt := .node 108877 2 [(2,2,.two), (3,1,c3), (43,1,c43), (211,1,c211)]

private def c128474861 : Pratt := .node 128474861 10 [(2,2,.two), (5,1,c5), (59,1,c59), (108877,1,c108877)]

private def c2971 : Pratt := .node 2971 10 [(2,1,.two), (3,3,c3), (5,1,c5), (11,1,c11)]

private def c30072463 : Pratt := .node 30072463 6 [(2,1,.two), (3,1,c3), (7,1,c7), (241,1,c241), (2971,1,c2971)]

private def c120289853 : Pratt := .node 120289853 2 [(2,2,.two), (30072463,1,c30072463)]

private def c13487 : Pratt := .node 13487 5 [(2,1,.two), (11,1,c11), (613,1,c613)]

private def c120411937 : Pratt := .node 120411937 5 [(2,5,.two), (3,2,c3), (31,1,c31), (13487,1,c13487)]

private def c35323 : Pratt := .node 35323 3 [(2,1,.two), (3,1,c3), (7,1,c7), (29,2,c29)]

private def c9007199374409177 : Pratt := .node 9007199374409177 5 [(2,3,.two), (19,1,c19), (41,1,c41), (83,1,c83), (599,1,c599), (823,1,c823), (35323,1,c35323)]

private def c3313 : Pratt := .node 3313 10 [(2,4,.two), (3,2,c3), (23,1,c23)]

private def c112643 : Pratt := .node 112643 2 [(2,1,.two), (17,1,c17), (3313,1,c3313)]

private def c675859 : Pratt := .node 675859 10 [(2,1,.two), (3,1,c3), (112643,1,c112643)]

private def c124358057 : Pratt := .node 124358057 3 [(2,3,.two), (23,1,c23), (675859,1,c675859)]

private def c2341 : Pratt := .node 2341 7 [(2,2,.two), (3,2,c3), (5,1,c5), (13,1,c13)]

private def c120458497 : Pratt := .node 120458497 5 [(2,8,.two), (3,1,c3), (67,1,c67), (2341,1,c2341)]

private def c14551 : Pratt := .node 14551 3 [(2,1,.two), (3,1,c3), (5,2,c5), (97,1,c97)]

private def c174613 : Pratt := .node 174613 2 [(2,2,.two), (3,1,c3), (14551,1,c14551)]

private def c2793809 : Pratt := .node 2793809 3 [(2,4,.two), (174613,1,c174613)]

private def c89401889 : Pratt := .node 89401889 3 [(2,5,.two), (2793809,1,c2793809)]

private def c68839454531 : Pratt := .node 68839454531 2 [(2,1,.two), (5,1,c5), (7,1,c7), (11,1,c11), (89401889,1,c89401889)]

private def c120412433 : Pratt := .node 120412433 3 [(2,4,.two), (7,1,c7), (31,1,c31), (79,1,c79), (439,1,c439)]

private def c6883 : Pratt := .node 6883 2 [(2,1,.two), (3,1,c3), (31,1,c31), (37,1,c37)]

private def c853493 : Pratt := .node 853493 2 [(2,2,.two), (31,1,c31), (6883,1,c6883)]

private def c11383 : Pratt := .node 11383 5 [(2,1,.two), (3,1,c3), (7,1,c7), (271,1,c271)]

private def c2390431 : Pratt := .node 2390431 12 [(2,1,.two), (3,1,c3), (5,1,c5), (7,1,c7), (11383,1,c11383)]

private def c6724552349591969 : Pratt := .node 6724552349591969 3 [(2,5,.two), (103,1,c103), (853493,1,c853493), (2390431,1,c2390431)]

private def c49414933 : Pratt := .node 49414933 2 [(2,2,.two), (3,2,c3), (7,2,c7), (109,1,c109), (257,1,c257)]

private def c1950942173914927 : Pratt := .node 1950942173914927 3 [(2,1,.two), (3,2,c3), (19,1,c19), (67,1,c67), (1723,1,c1723), (49414933,1,c49414933)]

private def c5737 : Pratt := .node 5737 5 [(2,3,.two), (3,1,c3), (239,1,c239)]

private def c31847 : Pratt := .node 31847 5 [(2,1,.two), (15923,1,c15923)]

private def c1701177425916523 : Pratt := .node 1701177425916523 2 [(2,1,.two), (3,1,c3), (23,1,c23), (109,1,c109), (619,1,c619), (5737,1,c5737), (31847,1,c31847)]

private def c8681 : Pratt := .node 8681 15 [(2,3,.two), (5,1,c5), (7,1,c7), (31,1,c31)]

private def c231709 : Pratt := .node 231709 6 [(2,2,.two), (3,1,c3), (19309,1,c19309)]

private def c598736057 : Pratt := .node 598736057 3 [(2,3,.two), (17,1,c17), (19,1,c19), (231709,1,c231709)]

private def c56030426722607261 : Pratt := .node 56030426722607261 2 [(2,2,.two), (5,1,c5), (7,2,c7), (11,1,c11), (8681,1,c8681), (598736057,1,c598736057)]

private def c4663 : Pratt := .node 4663 3 [(2,1,.two), (3,2,c3), (7,1,c7), (37,1,c37)]

private def c714037 : Pratt := .node 714037 2 [(2,2,.two), (3,1,c3), (157,1,c157), (379,1,c379)]

private def c2856149 : Pratt := .node 2856149 2 [(2,2,.two), (714037,1,c714037)]

private def c399546683611 : Pratt := .node 399546683611 10 [(2,1,.two), (3,1,c3), (5,1,c5), (4663,1,c4663), (2856149,1,c2856149)]

private def c4157 : Pratt := .node 4157 2 [(2,2,.two), (1039,1,c1039)]

private def c2027 : Pratt := .node 2027 2 [(2,1,.two), (1013,1,c1013)]

private def c38285977 : Pratt := .node 38285977 5 [(2,3,.two), (3,1,c3), (787,1,c787), (2027,1,c2027)]

private def c13340355871525981 : Pratt := .node 13340355871525981 6 [(2,2,.two), (3,1,c3), (5,1,c5), (11,1,c11), (127,1,c127), (4157,1,c4157), (38285977,1,c38285977)]

private def c78017 : Pratt := .node 78017 3 [(2,6,.two), (23,1,c23), (53,1,c53)]

private def c164973841 : Pratt := .node 164973841 17 [(2,4,.two), (3,1,c3), (5,1,c5), (367,1,c367), (1873,1,c1873)]

private def c2033797511849 : Pratt := .node 2033797511849 3 [(2,3,.two), (23,1,c23), (67,1,c67), (164973841,1,c164973841)]

private def c8250880585060018517 : Pratt := .node 8250880585060018517 2 [(2,2,.two), (13,1,c13), (78017,1,c78017), (2033797511849,1,c2033797511849)]

private def c96179 : Pratt := .node 96179 2 [(2,1,.two), (19,1,c19), (2531,1,c2531)]

private def c7694321 : Pratt := .node 7694321 6 [(2,4,.two), (5,1,c5), (96179,1,c96179)]

private def c15388643 : Pratt := .node 15388643 2 [(2,1,.two), (7694321,1,c7694321)]

private def c320391547261 : Pratt := .node 320391547261 2 [(2,2,.two), (3,1,c3), (5,1,c5), (347,1,c347), (15388643,1,c15388643)]

private def c72878183689270627 : Pratt := .node 72878183689270627 2 [(2,1,.two), (3,2,c3), (12637,1,c12637), (320391547261,1,c320391547261)]

end OMA.A231577Compact

open OMA.A231577Compact

namespace OMA.A231577Witness14245

private def records : List (Option (ℕ × Pratt)) := [
  some (7, c101367569),
  some (4, c101424419),
  some (2, c101467139),
  some (18, c101515709),
  some (3, c101481389),
  some (4, c101481397),
  some (13, c101375633),
  some (2, c101538379),
  some (3, c101538383),
  some (4, c101538391),
  some (9, c101481893),
  some (6, c101538439),
  some (12, c101471231),
  some (9, c101524637),
  some (2, c101638157),
  some (6, c101595449),
  some (8, c101581387),
  some (36, c68820673387),
  some (5, c101652443),
  some (10, c101596409),
  some (15, c101571143),
  some (8, c101652667),
  some (9, c101652923),
  some (18, c101800519),
  some (12, c101642249),
  some (8, c101709709),
  some (21, c103635527),
  some (38, c274979217439),
  some (8, c101752501),
  some (13, c101703383),
  some (17, c101783483),
  some (3, c101866409),
  some (4, c101866417),
  some (28, c369973831),
  some (22, c105832457),
  some (6, c101880739),
  some (4, c101923519),
  some (9, c101866913),
  some (13, c101831777),
  some (22, c105903757),
  some (3, c101994911),
  some (25, c135249623),
  some (2, c102037759),
  some (3, c102037763),
  some (8, c101980877),
  some (5, c102037787),
  some (26, c168861109),
  some (2, c102109199),
  some (4, c102094921),
  some (12, c101998999),
  some (6, c102094969),
  some (7, c102095033),
  none,
  some (4, c102166381),
  some (62, c4611686018528741107),
  some (6, c102166429),
  some (3, c102223559),
  some (13, c102103097),
  some (33, c8691758177),
  some (2, c102280757),
  some (7, c102223679),
  some (4, c102280769),
  some (13, c102174557),
  some (19, c102619193),
  some (4, c102323681),
  some (4, c102337987),
  some (6, c102323729),
  some (11, c102268499),
  some (3, c102395213),
  some (1, c102438143),
  some (6, c102380959),
  some (2, c102452459),
  some (11, c102340019),
  some (9, c102381407),
  some (45, c35184473969507),
  some (26, c169275229),
  some (8, c102438397),
  some (8, c102452711),
  some (6, c102495467),
  some (2, c102567007)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem checked : checkBlock 14245 records = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem prattChunk14245 (n : ℕ) (lo : 14245 ≤ n) (hi : n ≤ 14324) (skip14297 : n ≠ 14297) : 0 < OeisA231577.a n := by
  apply blockApply records 14245 n checked lo
  · change n - 14245 < 80
    omega
  · interval_cases n <;> first | contradiction | decide +kernel

end OMA.A231577Witness14245

namespace OMA.A231577Witness14297

private def records : List (Option (ℕ × Pratt)) := [
  some (159, c730750818665451459101842416358141509828066220079)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem checked : checkBlock 14297 records = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem prattChunk14297 (n : ℕ) (lo : 14297 ≤ n) (hi : n ≤ 14297) : 0 < OeisA231577.a n := by
  apply blockApply records 14297 n checked lo
  · change n - 14297 < 1
    omega
  · interval_cases n <;> first | contradiction | decide +kernel

end OMA.A231577Witness14297

namespace OMA.A231577Witness14325

private def records : List (Option (ℕ × Pratt)) := [
  some (3, c102567011),
  some (17, c102511967),
  some (2, c102609979),
  some (19, c102905183),
  some (7, c102567131),
  some (5, c102610007),
  some (21, c104492357),
  some (2, c102681619),
  some (8, c102610231),
  some (13, c102560873),
  some (10, c102610999),
  some (2, c102738949),
  some (4, c102724627),
  some (40, c1099613851327),
  some (10, c102668309),
  some (3, c102781961),
  some (16, c102675511),
  some (9, c102725123),
  some (9, c102739457),
  some (10, c102739969),
  some (3, c102853661),
  some (13, c102732803),
  some (13, c102747137),
  some (3, c102896693),
  some (16, c102790147),
  some (1, c102954077),
  some (5, c102911063),
  some (30, c1176308827),
  some (12, c102843407),
  some (4, c102968441),
  some (6, c102954139),
  some (19, c103306241),
  some (36, c68822029417),
  some (13, c102904877),
  some (29, c639552527),
  some (23, c111170561),
  some (3, c103083269),
  some (1, c103126343),
  some (5, c103083293),
  some (15, c102986843),
  some (60, c1152921504709170641),
  some (24, c119630869),
  some (2, c103183799),
  some (7, c103126469),
  some (3, c103198169),
  some (21, c105051227),
  some (6, c103183859),
  some (2, c103255639),
  some (12, c103130437),
  some (16, c103148797),
  some (21, c105122987),
  some (15, c103159109),
  some (12, c103187891),
  some (4, c103313141),
  some (1, c103370633),
  some (11, c103243313),
  some (3, c103370639),
  some (9, c103299263),
  some (6, c103356317),
  some (10, c103314149),
  some (3, c103428161),
  some (1, c103471307),
  none,
  some (27, c237344069),
  some (80, c1208925819614629277087071),
  some (5, c103471337),
  some (34, c17282938087),
  some (2, c103543249),
  some (23, c111644243),
  some (4, c103543261),
  some (17, c103501703),
  some (11, c103473353),
  some (7, c103543373),
  some (12, c103489787),
  some (34, c17283052979),
  some (10, c103544269),
  some (12, c103532951),
  some (4, c103658417),
  none,
  some (22, c107622457)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem checked : checkBlock 14325 records = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem prattChunk14325 (n : ℕ) (lo : 14325 ≤ n) (hi : n ≤ 14404) (skip14387 : n ≠ 14387) (skip14403 : n ≠ 14403) : 0 < OeisA231577.a n := by
  apply blockApply records 14325 n checked lo
  · change n - 14325 < 80
    omega
  · interval_cases n <;> first | contradiction | decide +kernel

end OMA.A231577Witness14325

namespace OMA.A231577Witness14405

private def records : List (Option (ℕ × Pratt)) := [
  some (39, c549859012049),
  some (1, c103759217),
  some (10, c103645027),
  some (15, c103619189),
  some (15, c103633583),
  some (1, c103816847),
  some (2, c103816849),
  some (39, c549859112639),
  some (11, c103718051),
  some (9, c103759727),
  some (18, c103906147),
  some (26, c170652109),
  some (3, c103888913),
  some (12, c103777717),
  some (1, c103946573),
  some (15, c103791983),
  some (7, c103889033),
  some (20, c104764579),
  some (9, c103889417),
  some (7, c103932281),
  some (19, c104297909),
  some (8, c103946827),
  some (2, c104047529),
  some (7, c103989959),
  some (8, c103990087),
  some (12, c103950667),
  some (5, c104061983),
  some (22, c108025559),
  some (12, c103993927),
  some (1, c104162963),
  some (6, c104105299),
  some (31, c2251242863),
  some (4, c104162977),
  some (20, c104995147),
  some (13, c104070143),
  some (7, c104163089),
  some (8, c104163217),
  some (8, c104177651),
  none,
  some (2, c104292907),
  some (7, c104235269),
  some (13, c104171153),
  some (22, c108241829),
  some (27, c238207559),
  some (4, c104336251),
  some (8, c104293159),
  some (73, c9444732965739393798023),
  some (7, c104336363),
  some (15, c104267909),
  some (1, c104451833),
  some (6, c104394089),
  some (6, c104408539),
  some (4, c104451847),
  some (4, c104466301),
  some (5, c104466317),
  some (7, c104451959),
  some (20, c105327037),
  some (29, c641033873),
  some (9, c104466797),
  some (2, c104581957),
  some (15, c104441243),
  some (1, c104625347),
  some (49, c562950057367883),
  some (14, c104482669),
  some (12, c104513749),
  some (92, c4951760157141521099699867527),
  some (21, c106505627),
  some (3, c104683223),
  some (8, c104625601),
  some (4, c104697701),
  some (1, c104755577),
  some (2, c104755579),
  some (23, c112854893),
  some (9, c104683727),
  some (2, c104799007),
  some (30, c1178150299),
  some (12, c104687311),
  some (4, c104813497),
  some (29, c641337197),
  some (7, c104799131)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem checked : checkBlock 14405 records = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem prattChunk14405 (n : ℕ) (lo : 14405 ≤ n) (hi : n ≤ 14484) (skip14443 : n ≠ 14443) : 0 < OeisA231577.a n := by
  apply blockApply records 14405 n checked lo
  · change n - 14405 < 80
    omega
  · interval_cases n <;> first | contradiction | decide +kernel

end OMA.A231577Witness14405

namespace OMA.A231577Witness14485

private def records : List (Option (ℕ × Pratt)) := [
  some (11, c104757623),
  some (12, c104759671),
  some (13, c104763767),
  some (35, c34464190199),
  some (12, c104803099),
  some (9, c104857433),
  some (2, c104972809),
  some (11, c104858969),
  some (3, c104987303),
  some (16, c104879017),
  some (21, c106852727),
  some (19, c105323291),
  some (4, c105030787),
  some (8, c104987551),
  some (1, c105103253),
  some (7, c105030899),
  some (8, c105031027),
  some (24, c121590697),
  some (13, c104995487),
  some (10, c105046289),
  some (7, c105103379),
  some (8, c105103507),
  some (18, c105234949),
  some (6, c105161317),
  some (36, c68824217837),
  some (4, c105219287),
  some (2, c105262799),
  some (90, c1237940039285380275003128477),
  some (8, c105205021),
  some (9, c105205277),
  some (1, c105335357),
  some (2, c105335359),
  some (15, c105194021),
  some (4, c105335371),
  some (21, c107200403),
  some (39, c549860670809),
  some (11, c105279353),
  some (12, c105281401),
  some (25, c138657683),
  some (14, c105293689),
  some (12, c105324937),
  some (4, c105451519),
  some (2, c105495079),
  some (3, c105495083),
  some (8, c105437237),
  some (4, c105509617),
  some (22, c109457099),
  some (15, c105411671),
  some (23, c113665913),
  some (8, c105509857),
  some (1, c105625847),
  some (19, c105903191),
  some (12, c105499171),
  some (12, c105513697),
  some (1, c105683993),
  some (6, c105625909),
  some (7, c105625973),
  some (12, c105571811),
  some (6, c105669517),
  some (42, c4398151672357),
  some (40, c1099616832541),
  some (28, c373828877),
  some (2, c105785789),
  some (19, c106077473),
  some (23, c113898209),
  some (4, c105800347),
  some (2, c105843979),
  some (10, c105743177),
  some (12, c105731707),
  some (1, c105902183),
  some (18, c105931597),
  some (6, c105858589),
  some (7, c105858653),
  some (4, c105916751),
  some (13, c105808523),
  some (30, c1179309539),
  some (15, c105833099),
  some (4, c105974977),
  none,
  some (10, c105917759)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem checked : checkBlock 14485 records = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem prattChunk14485 (n : ℕ) (lo : 14485 ≤ n) (hi : n ≤ 14564) (skip14563 : n ≠ 14563) : 0 < OeisA231577.a n := by
  apply blockApply records 14485 n checked lo
  · change n - 14485 < 80
    omega
  · interval_cases n <;> first | contradiction | decide +kernel

end OMA.A231577Witness14485

namespace OMA.A231577Witness14565

private def records : List (Option (ℕ × Pratt)) := [
  some (32, c4400578607),
  some (4, c106033219),
  some (2, c106076899),
  some (15, c105934949),
  some (7, c106033331),
  some (17, c106033253),
  some (13, c105983153),
  some (11, c106020689),
  some (15, c106007729),
  some (1, c106193453),
  some (5, c106149767),
  none,
  some (19, c106499249),
  some (29, c642714887),
  some (2, c106251757),
  some (7, c106193579),
  some (8, c106193707),
  some (9, c106193963),
  some (18, c106339039),
  some (14, c106166119),
  some (3, c106324661),
  some (1, c106368407),
  some (1, c106382993),
  some (11, c106253801),
  some (8, c106310327),
  some (1, c106426757),
  some (5, c106383023),
  some (19, c106717739),
  some (24, c122912381),
  some (5, c106426787),
  some (9, c106383503),
  some (2, c106499719),
  some (20, c107300329),
  some (52, c4503599733170827),
  some (10, c106427779),
  some (3, c106543511),
  some (12, c106430851),
  some (1, c106601903),
  some (17, c106514063),
  some (15, c106459523),
  some (7, c106558229),
  some (8, c106558357),
  some (42, c4398152587999),
  some (26, c173433517),
  some (15, c106532483),
  some (8, c106616759),
  some (2, c106718749),
  some (18, c106761859),
  some (16, c106609039),
  some (4, c106733371),
  some (5, c106733387),
  some (3, c106777199),
  some (31, c2253866639),
  some (12, c106679017),
  some (22, c110737807),
  some (10, c106734379),
  some (4, c106835669),
  some (12, c106737451),
  some (138, c348449143727040986586495598010130753445799),
  some (27, c240761231),
  some (12, c106781287),
  some (24, c123393719),
  some (21, c108772073),
  some (3, c106952633),
  some (7, c106908881),
  some (9, c106894643),
  some (2, c107011139),
  some (2, c107025769),
  some (3, c107025773),
  some (21, c108874343),
  some (5, c107025797),
  some (15, c106926899),
  some (3, c107084303),
  some (4, c107084311),
  some (2, c107128207),
  some (7, c107069789),
  some (12, c107015231),
  some (24, c123627487),
  some (13, c107033957),
  some (7, c107128331)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem checked : checkBlock 14565 records = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem prattChunk14565 (n : ℕ) (lo : 14565 ≤ n) (hi : n ≤ 14644) (skip14576 : n ≠ 14576) : 0 < OeisA231577.a n := by
  apply blockApply records 14565 n checked lo
  · change n - 14565 < 80
    omega
  · interval_cases n <;> first | contradiction | decide +kernel

end OMA.A231577Witness14565

namespace OMA.A231577Witness14645

private def records : List (Option (ℕ × Pratt)) := [
  some (3, c107201411),
  some (33, c8696711783),
  some (1, c107259983),
  some (6, c107201467),
  some (3, c107259989),
  some (20, c108074341),
  some (77, c151115727451828753046297),
  some (2, c107318579),
  some (8, c107245591),
  some (9, c107245847),
  some (38, c274984742597),
  some (6, c107318639),
  some (12, c107249431),
  some (4, c107377201),
  some (2, c107421157),
  some (3, c107421161),
  some (111, c2596148429267413814265248270468573),
  some (1, c107479793),
  some (26, c174237067),
  some (10, c107378209),
  some (23, c115590011),
  some (4, c107494469),
  some (1, c107553113),
  some (19, c107828213),
  some (3, c107553119),
  some (12, c107439907),
  some (1, c107611787),
  some (22, c111512879),
  some (19, c107901473),
  some (8, c107553367),
  some (10, c107539469),
  some (26, c174427439),
  some (4, c107655817),
  some (4, c107670491),
  some (21, c109532963),
  some (6, c107670539),
  some (11, c107613833),
  some (1, c107773223),
  some (5, c107729213),
  some (34, c17287187759),
  some (8, c107714759),
  some (12, c107674571),
  some (29, c644306723),
  some (3, c107831963),
  some (11, c107731229),
  some (5, c107831987),
  some (22, c111791419),
  some (7, c107832083),
  some (12, c107777317),
  some (13, c107781413),
  some (10, c107832979),
  some (2, c107964169),
  some (12, c107836051),
  some (13, c107840147),
  some (9, c107905907),
  some (15, c107864723),
  some (4, c108008269),
  some (8, c107964421),
  some (6, c108008317),
  some (31, c2255139449),
  some (11, c107966213),
  some (33, c8697590393),
  some (1, c108140573),
  some (15, c107982239),
  some (3, c108140579),
  some (52, c4503599734806307),
  some (21, c110002547),
  some (42, c4398154122889),
  some (7, c108140699),
  some (9, c108126377),
  some (9, c108141083),
  some (2, c108258259),
  some (4, c108243557),
  some (13, c108134057),
  some (1, c108317123),
  some (18, c108343897),
  some (15, c108173339),
  some (8, c108258511),
  some (18, c108388009),
  some (2, c108376007)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem checked : checkBlock 14645 records = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem prattChunk14645 (n : ℕ) (lo : 14645 ≤ n) (hi : n ≤ 14724) : 0 < OeisA231577.a n := by
  apply blockApply records 14645 n checked lo
  · change n - 14645 < 80
    omega
  · interval_cases n <;> first | contradiction | decide +kernel

end OMA.A231577Witness14645

namespace OMA.A231577Witness14725

private def records : List (Option (ℕ × Pratt)) := [
  some (16, c108250231),
  some (12, c108262351),
  some (9, c108317633),
  some (19, c108708983),
  some (8, c108361537),
  some (8, c108376259),
  some (1, c108493817),
  some (3, c108479093),
  some (4, c108479101),
  some (5, c108479117),
  some (30, c1181867689),
  some (15, c108394049),
  some (7, c108493943),
  some (5, c108538043),
  some (10, c108480109),
  some (7, c108538139),
  some (8, c108538267),
  some (8, c108553001),
  some (18, c108682319),
  some (10, c108553769),
  some (16, c108544621),
  some (1, c108714887),
  some (33, c8698192847),
  some (26, c175484867),
  some (7, c108670781),
  some (24, c125212117),
  some (25, c141989333),
  some (18, c108814889),
  some (8, c108715141),
  some (21, c110635163),
  some (17, c108742763),
  some (2, c108847639),
  some (8, c108774131),
  some (8, c108788881),
  some (5, c108847667),
  some (3, c108891911),
  some (24, c125374169),
  some (36, c68827911637),
  some (6, c108891967),
  some (19, c109239173),
  some (11, c108849683),
  some (32, c4403520041),
  some (13, c108855827),
  some (11, c108893951),
  some (16, c108898417),
  some (4, c109024777),
  some (26, c175823749),
  some (7, c109010123),
  some (7, c109024889),
  some (40, c1099620180521),
  some (1, c109142927),
  some (19, c109416191),
  some (4, c109128167),
  some (8, c109084091),
  some (2, c109187257),
  some (6, c109142989),
  some (7, c109143053),
  some (1, c109246373),
  some (6, c109187317),
  some (10, c109143949),
  some (72, c4722366482869753457237),
  some (21, c111107147),
  some (13, c109151117),
  some (7, c109246499),
  some (11, c109204079),
  some (1, c109364657),
  some (13, c109210223),
  some (3, c109364663),
  some (3, c109379453),
  some (4, c109379461),
  some (18, c109449397),
  some (3, c109423829),
  some (12, c109309601),
  some (9, c109365167),
  some (10, c109365679),
  some (30, c1182825659),
  some (3, c109497809),
  some (13, c109372847),
  some (6, c109483067),
  some (30, c1182884749)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem checked : checkBlock 14725 records = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem prattChunk14725 (n : ℕ) (lo : 14725 ≤ n) (hi : n ≤ 14804) : 0 < OeisA231577.a n := by
  apply blockApply records 14725 n checked lo
  · change n - 14725 < 80
    omega
  · interval_cases n <;> first | contradiction | decide +kernel

end OMA.A231577Witness14725

namespace OMA.A231577Witness14805

private def records : List (Option (ℕ × Pratt)) := [
  some (28, c377622709),
  some (8, c109498057),
  some (38, c274986976009),
  some (3, c109601423),
  some (48, c281475085661597),
  some (12, c109501897),
  some (14, c109499387),
  some (2, c109675459),
  some (15, c109530569),
  some (9, c109601927),
  some (17, c109628873),
  some (6, c109675519),
  some (15, c109589771),
  some (4, c109734721),
  some (2, c109779157),
  some (66, c73786976294947054099),
  some (8, c109720147),
  some (4, c109793987),
  some (25, c143052233),
  some (23, c117930809),
  some (4, c109838447),
  some (16, c109740991),
  some (42, c4398155816609),
  some (46, c70368853438817),
  some (3, c109912559),
  some (4, c109912567),
  some (6, c109897789),
  some (19, c110244179),
  some (4, c109957051),
  some (8, c109912807),
  some (10, c109898749),
  some (14, c109869637),
  some (11, c109914599),
  some (20, c110842547),
  some (5, c110031227),
  some (3, c110075711),
  some (16, c109963261),
  some (4, c110090557),
  some (5, c110090573),
  some (31, c2257203539),
  some (11, c110033243),
  some (5, c110135093),
  some (2, c110194439),
  some (7, c110135189),
  some (3, c110209289),
  some (9, c110135573),
  some (6, c110194499),
  some (2, c110268679),
  some (7, c110209409),
  some (1, c110313233),
  some (6, c110253889),
  some (3, c110313239),
  some (11, c110211329),
  some (12, c110213377),
  some (14, c110210819),
  some (47, c140737598075219),
  some (15, c110242049),
  some (4, c110387527),
  some (13, c110276867),
  some (2, c110446957),
  some (4, c110432107),
  some (4, c110446969),
  some (9, c110388023),
  some (139, c696898287454081973172991196020261405540973),
  some (4, c110491561),
  some (9, c110432603),
  some (33, c8700025133),
  some (10, c110447977),
  some (16, c110438189),
  some (1, c110610503),
  some (37, c137549044013),
  some (2, c110625379),
  some (39, c549865904429),
  some (12, c110510507),
  some (5, c110625407),
  some (3, c110670011),
  some (4, c110670019),
  some (4, c110684897),
  some (14, c110567399),
  some (11, c110612549)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem checked : checkBlock 14805 records = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem prattChunk14805 (n : ℕ) (lo : 14805 ≤ n) (hi : n ≤ 14884) : 0 < OeisA231577.a n := by
  apply blockApply records 14805 n checked lo
  · change n - 14805 < 80
    omega
  · interval_cases n <;> first | contradiction | decide +kernel

end OMA.A231577Witness14805

namespace OMA.A231577Witness14885

private def records : List (Option (ℕ × Pratt)) := [
  some (4, c110729537),
  some (4, c110744419),
  some (2, c110789059),
  some (27, c244649819),
  some (12, c110674099),
  some (25, c144045977),
  some (17, c110756447),
  some (18, c110887519),
  some (7, c110804069),
  some (12, c110748499),
  some (10, c110790079),
  some (35, c34470170459),
  some (3, c110923073),
  some (8, c110863751),
  some (5, c110923097),
  some (3, c110967761),
  some (19, c111268691),
  some (1, c111027353),
  some (14, c110864989),
  some (15, c110881373),
  some (7, c110982779),
  some (12, c110927161),
  some (9, c110983163),
  some (43, c8796203513753),
  some (48, c281475087142747),
  some (1, c111146597),
  some (22, c115042909),
  some (15, c111000521),
  some (4, c111146611),
  some (8, c111102127),
  some (21, c113020217),
  some (6, c111161569),
  some (4, c111206257),
  some (5, c111206273),
  some (42, c4398157181107),
  some (6, c111221219),
  some (11, c111163553),
  some (1, c111325583),
  some (13, c111169697),
  some (2, c111340507),
  some (4, c111325597),
  some (16, c111227041),
  some (10, c111266927),
  some (51, c2251799924355251),
  some (19, c111685793),
  some (4, c111400217),
  some (94, c19807040628566084398496063287),
  some (2, c111459919),
  some (4, c111445001),
  some (9, c111385787),
  some (1, c111519647),
  some (11, c111387323),
  some (20, c112314479),
  some (16, c111406039),
  some (21, c113377973),
  some (7, c111504839),
  some (12, c111449081),
  some (4, c111579407),
  some (13, c111468107),
  some (22, c115534807),
  some (15, c111492683),
  some (13, c111512903),
  some (1, c111698933),
  none,
  some (8, c111624467),
  some (1, c111743777),
  some (5, c111698963),
  some (2, c111758729),
  some (4, c111743791),
  some (9, c111684497),
  some (10, c111685009),
  some (6, c111758789),
  some (3, c111818543),
  some (72, c4722366482869756017637),
  some (10, c111744799),
  some (15, c111716753),
  some (12, c111747871),
  some (12, c111762821),
  some (38, c274989292219),
  some (3, c111923249)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem checked : checkBlock 14885 records = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem prattChunk14885 (n : ℕ) (lo : 14885 ≤ n) (hi : n ≤ 14964) (skip14948 : n ≠ 14948) : 0 < OeisA231577.a n := by
  apply blockApply records 14885 n checked lo
  · change n - 14885 < 80
    omega
  · interval_cases n <;> first | contradiction | decide +kernel

end OMA.A231577Witness14885

namespace OMA.A231577Witness14965

private def records : List (Option (ℕ × Pratt)) := [
  some (12, c111807677),
  some (8, c111878617),
  some (2, c111983099),
  some (18, c112020869),
  some (4, c111983111),
  some (1, c112042967),
  some (1, c112057937),
  some (58, c288230376262932899),
  some (24, c128520991),
  some (13, c111931433),
  some (21, c113915687),
  some (2, c112117829),
  some (19, c112402649),
  some (16, c112003739),
  some (42, c4398158075557),
  some (130, c1361129467683753853853498429727183114499),
  some (28, c380239037),
  some (8, c112118081),
  some (37, c137550652403),
  some (11, c112104899),
  some (4, c112222687),
  some (5, c112222703),
  some (21, c114095213),
  some (3, c112282613),
  some (11, c112179779),
  some (4, c112297607),
  some (33, c8701812953),
  some (2, c112357549),
  some (8, c112282861),
  some (13, c112230863),
  some (5, c112357577),
  some (42, c4398158329639),
  some (72, c4722366482869756598971),
  some (8, c112357801),
  some (70, c1180591620717522748409),
  some (7, c112402649),
  some (16, c112348141),
  some (8, c112417771),
  some (18, c112544749),
  some (23, c120611279),
  some (3, c112537511),
  some (4, c112537519),
  some (1, c112597523),
  some (6, c112537567),
  some (7, c112537631),
  some (1, c112642547),
  some (53, c9007199366619353),
  some (3, c112642553),
  some (7, c112597649),
  some (8, c112597777),
  some (6, c112642609),
  some (31, c2259766253),
  some (8, c112642801),
  some (16, c112603039),
  some (30, c1186084379),
  some (27, c246620249),
  some (8, c112702847),
  some (12, c112661651),
  some (9, c112718117),
  some (2, c112837757),
  some (12, c112706687),
  some (8, c112777927),
  some (1, c112897853),
  some (6, c112837817),
  some (4, c112882841),
  some (8, c112838009),
  some (2, c112942939),
  some (2, c112957969),
  some (7, c112897979),
  some (4, c112957981),
  some (5, c112957997),
  some (15, c112855499),
  some (7, c112958093),
  some (32, c4407564817),
  some (1, c113078243),
  some (55, c36028797131246573),
  some (15, c112930619),
  some (4, c113078257),
  some (13, c112966157),
  some (3, c113123369)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem checked : checkBlock 14965 records = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem prattChunk14965 (n : ℕ) (lo : 14965 ≤ n) (hi : n ≤ 15044) : 0 < OeisA231577.a n := by
  apply blockApply records 14965 n checked lo
  · change n - 14965 < 80
    omega
  · interval_cases n <;> first | contradiction | decide +kernel

end OMA.A231577Witness14965

namespace OMA.A231577Witness15045

private def records : List (Option (ℕ × Pratt)) := [
  some (8, c113063459),
  some (12, c113022191),
  some (9, c113078753),
  some (15, c113035829),
  some (8, c113123617),
  some (24, c129675067),
  some (2, c113243729),
  some (7, c113183663),
  some (11, c113140451),
  some (21, c115100213),
  some (5, c113258807),
  some (15, c113156129),
  some (4, c113303947),
  some (17, c113254433),
  some (2, c113364157),
  some (15, c113216303),
  some (7, c113319113),
  some (21, c115220513),
  some (69, c590295810358818069227),
  some (11, c113305979),
  some (8, c113364409),
  some (8, c113379467),
  some (10, c113365177),
  some (3, c113484653),
  some (3, c113499719),
  some (37, c137551956533),
  some (2, c113544919),
  some (3, c113544923),
  some (8, c113484901),
  some (24, c130035991),
  some (21, c115416137),
  some (6, c113560049),
  some (36, c68832600097),
  some (13, c113492837),
  some (2, c113665507),
  some (10, c113561009),
  some (16, c113550181),
  some (12, c113564081),
  some (46, c70368857240867),
  some (15, c113577683),
  some (4, c113725837),
  some (8, c113680837),
  some (1, c113801243),
  some (34, c17293188169),
  some (4, c113786171),
  some (16, c113685811),
  some (25, c147054143),
  some (23, c121933523),
  some (3, c113861603),
  some (8, c113801497),
  some (18, c113927647),
  some (27, c247762643),
  some (4, c113906887),
  some (9, c113847017),
  some (2, c113967257),
  some (7, c113906999),
  some (11, c113863643),
  some (12, c113865691),
  some (6, c113967317),
  some (3, c114027659),
  some (27, c247898309),
  some (1, c114088067),
  some (9, c113982863),
  some (19, c114370793),
  some (4, c114088081),
  some (12, c113986447),
  some (13, c113990543),
  some (30, c1187482727),
  some (4, c114148511),
  some (9, c114088577),
  some (17, c114113423),
  some (3, c114208949),
  some (12, c114092161),
  some (12, c114107267),
  some (5, c114224087),
  some (3, c114269411),
  some (24, c130744469),
  some (12, c114167701),
  some (13, c114171797),
  some (19, c114612353)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem checked : checkBlock 15045 records = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem prattChunk15045 (n : ℕ) (lo : 15045 ≤ n) (hi : n ≤ 15124) : 0 < OeisA231577.a n := by
  apply blockApply records 15045 n checked lo
  · change n - 15045 < 80
    omega
  · interval_cases n <;> first | contradiction | decide +kernel

end OMA.A231577Witness15045

namespace OMA.A231577Witness15125

private def records : List (Option (ℕ × Pratt)) := [
  some (12, c114213037),
  some (20, c115151747),
  some (22, c118282369),
  some (66, c73786976294951645917),
  some (4, c114390391),
  some (1, c114450887),
  some (17, c114355127),
  some (15, c114302171),
  some (8, c114390631),
  some (12, c114349099),
  some (9, c114406013),
  some (2, c114526549),
  some (12, c114394471),
  some (13, c114398567),
  some (1, c114587093),
  some (6, c114526609),
  some (12, c114454981),
  some (8, c114526801),
  some (9, c114527057),
  some (19, c114914663),
  some (11, c114528593),
  some (12, c114530641),
  some (1, c114708233),
  some (6, c114647717),
  some (8, c114632767),
  some (8, c114647909),
  some (17, c114657617),
  some (22, c118660319),
  some (3, c114768833),
  some (16, c114652627),
  some (10, c114694109),
  some (2, c114829439),
  some (11, c114710279),
  some (12, c114712327),
  some (13, c114716423),
  some (6, c114829499),
  some (8, c114814537),
  some (8, c114829691),
  some (26, c181680817),
  some (2, c114950707),
  some (19, c115232519),
  some (1, c114996197),
  some (10, c114875927),
  some (15, c114847049),
  some (7, c114950831),
  some (8, c114950959),
  some (22, c118947979),
  some (2, c115072039),
  some (11, c114952751),
  some (16, c114955597),
  some (29, c651579143),
  some (15, c114968309),
  some (4, c115117567),
  some (12, c115015457),
  some (2, c115178257),
  some (18, c115212847),
  some (4, c115178269),
  some (17, c115127267),
  some (9, c115133237),
  some (31, c2262297929),
  some (96, c79228162514264337593657796841),
  some (13, c115125743),
  some (17, c115203107),
  some (11, c115180301),
  some (4, c115299721),
  some (4, c115314907),
  some (2, c115360459),
  some (2, c115375649),
  some (4, c115360471),
  some (9, c115300217),
  some (1, c115436417),
  some (6, c115375709),
  some (3, c115436423),
  some (8, c115375901),
  some (2, c115482007),
  some (6, c115436479),
  some (7, c115436543),
  some (12, c115379741),
  some (5, c115497233),
  some (27, c249395981)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem checked : checkBlock 15125 records = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem prattChunk15125 (n : ℕ) (lo : 15125 ≤ n) (hi : n ≤ 15204) : 0 < OeisA231577.a n := by
  apply blockApply records 15125 n checked lo
  · change n - 15125 < 80
    omega
  · interval_cases n <;> first | contradiction | decide +kernel

end OMA.A231577Witness15125

namespace OMA.A231577Witness15205

private def records : List (Option (ℕ × Pratt)) := [
  some (40, c1099626623971),
  some (8, c115497457),
  some (13, c115444607),
  some (7, c115542929),
  some (11, c115499249),
  some (8, c115558259),
  some (13, c115505393),
  some (2, c115679659),
  some (8, c115603871),
  some (4, c115679671),
  some (10, c115604639),
  some (7, c115664573),
  some (7, c115679783),
  some (12, c115622917),
  some (2, c115786157),
  some (10, c115680679),
  some (15, c115651589),
  some (12, c115683751),
  some (6, c115786217),
  some (14, c115696039),
  some (15, c115712423),
  some (1, c115907927),
  some (2, c115907929),
  some (6, c115862317),
  some (7, c115862381),
  some (12, c115805467),
  some (13, c115809563),
  some (2, c115984069),
  some (3, c115984073),
  some (9, c115908437),
  some (5, c115984097),
  some (6, c115984129),
  some (16, c115912567),
  some (13, c115916117),
  some (2, c116090707),
  some (19, c116371319),
  some (12, c115972931),
  some (9, c116030273),
  some (25, c149355803),
  some (7, c116090831),
  some (39, c549871432709),
  some (1, c116212637),
  some (13, c116053187),
  some (46, c70368859735667),
  some (3, c116227889),
  some (1, c116273627),
  some (14, c116107087),
  some (7, c116212763),
  some (7, c116228009),
  some (5, c116273657),
  some (78, c302231454903657408854797),
  some (23, c124418369),
  some (11, c116229929),
  some (13, c116220827),
  some (1, c116410913),
  some (3, c116395661),
  some (3, c116410919),
  some (1, c116456693),
  some (33, c8705918657),
  some (3, c116456699),
  some (4, c116456707),
  some (21, c118309787),
  some (37, c137554937537),
  some (6, c116472017),
  some (12, c116399749),
  some (9, c116457203),
  some (22, c120467929),
  some (22, c120483179),
  some (20, c117383207),
  some (8, c116533267),
  some (17, c116541983),
  some (15, c116489459),
  some (11, c116535059),
  some (5, c116639933),
  some (2, c116701007),
  some (18, c116734097),
  some (8, c116640157),
  some (1, c116762123),
  some (29, c653220797),
  some (2, c116777407)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem checked : checkBlock 15205 records = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem prattChunk15205 (n : ℕ) (lo : 15205 ≤ n) (hi : n ≤ 15284) : 0 < OeisA231577.a n := by
  apply blockApply records 15205 n checked lo
  · change n - 15205 < 80
    omega
  · interval_cases n <;> first | contradiction | decide +kernel

end OMA.A231577Witness15205

namespace OMA.A231577Witness15285

private def records : List (Option (ℕ × Pratt)) := [
  some (8, c116701259),
  some (12, c116659271),
  some (18, c116840959),
  some (6, c116777467),
  some (4, c116823271),
  some (8, c116777659),
  some (22, c120773119),
  some (22, c120788389),
  some (4, c116884421),
  some (1, c116945573),
  some (29, c653403923),
  some (2, c116960869),
  some (12, c116827351),
  some (16, c116842939),
  some (5, c116960897),
  some (39, c549872270579),
  some (7, c116960993),
  some (8, c116961121),
  some (13, c116907887),
  some (31, c2264123549),
  some (3, c117083261),
  some (12, c116964961),
  some (10, c117007777),
  some (26, c183886267),
  some (7, c117083381),
  some (1, c117190397),
  some (66, c73786976294954419099),
  some (27, c251040983),
  some (11, c117085301),
  some (21, c119042723),
  some (1, c117266957),
  some (11, c117131213),
  some (4, c117251657),
  some (9, c117190907),
  some (1, c117328223),
  some (6, c117267019),
  some (12, c117194491),
  some (1, c117374183),
  some (6, c117312967),
  some (22, c121277557),
  some (4, c117374197),
  some (12, c117271051),
  some (50, c1125900023543627),
  some (18, c117467849),
  some (15, c117299723),
  some (8, c117389759),
  some (14, c117329287),
  some (2, c117512119),
  some (4, c117496801),
  some (12, c117393599),
  some (6, c117496849),
  some (6, c117512179),
  some (4, c117558127),
  some (24, c134044171),
  some (2, c117619457),
  some (6, c117573509),
  some (24, c134090119),
  some (13, c117504977),
  some (5, c117634823),
  some (15, c117529553),
  some (19, c117975089),
  some (4, c117696169),
  some (9, c117635303),
  some (6, c117696217),
  some (12, c117623549),
  some (8, c117696409),
  some (1, c117818927),
  some (58, c288230376268672609),
  some (12, c117684907),
  some (16, c117700327),
  some (5, c117818957),
  some (23, c125946719),
  some (16, c117746347),
  some (8, c117819181),
  some (14, c117758569),
  some (3, c117926411),
  some (16, c117807721),
  some (4, c117941777),
  some (13, c117827117),
  some (10, c117881359)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem checked : checkBlock 15285 records = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem prattChunk15285 (n : ℕ) (lo : 15285 ≤ n) (hi : n ≤ 15364) : 0 < OeisA231577.a n := by
  apply blockApply records 15285 n checked lo
  · change n - 15285 < 80
    omega
  · interval_cases n <;> first | contradiction | decide +kernel

end OMA.A231577Witness15285

namespace OMA.A231577Witness15365

private def records : List (Option (ℕ × Pratt)) := [
  some (3, c118003211),
  some (1, c118049297),
  some (13, c117888527),
  some (3, c118049303),
  some (7, c118003331),
  some (24, c134534747),
  some (6, c118049359),
  some (19, c118389269),
  some (8, c118049551),
  some (12, c118007299),
  some (6, c118110829),
  none,
  some (3, c118187633),
  some (20, c118990337),
  some (13, c118072853),
  some (10, c118127159),
  some (3, c118249139),
  some (17, c118180367),
  some (17, c118195733),
  some (2, c118310657),
  some (12, c118176347),
  some (4, c118310669),
  some (9, c118249643),
  some (66, c73786976294955595967),
  some (15, c118220393),
  some (12, c118253227),
  some (13, c118257323),
  some (59, c576460752420981599),
  some (3, c118433753),
  some (5, c118418387),
  some (46, c70368861981239),
  some (15, c118328039),
  some (11, c118374239),
  some (32, c4413031957),
  some (21, c120346283),
  some (119, c664613997892457936451903530256934409),
  some (15, c118404959),
  some (9, c118480433),
  some (34, c17297979949),
  some (22, c122504957),
  some (7, c118557029),
  some (4, c118618519),
  some (2, c118664719),
  some (14, c118511699),
  some (4, c118664731),
  some (16, c118560851),
  some (1, c118741757),
  some (18, c118757459),
  some (8, c118664971),
  some (9, c118665227),
  some (1, c118803407),
  some (11, c118666763),
  some (3, c118803413),
  some (48, c281475094836791),
  some (5, c118803437),
  some (6, c118803469),
  some (11, c118743803),
  some (48, c281475094898281),
  some (9, c118803917),
  some (34, c17298302929),
  some (8, c118849909),
  some (21, c120761867),
  some (13, c118811597),
  some (3, c118973033),
  some (24, c135441931),
  some (8, c118927009),
  some (17, c118934477),
  some (62, c4611686018545514039),
  some (7, c118988579),
  some (21, c120885143),
  some (1, c119111897),
  some (22, c122997709),
  some (15, c118959521),
  some (33, c8708599307),
  some (10, c119035759),
  some (15, c119005793),
  some (15, c119021219),
  some (4, c119173657),
  some (6, c119158267),
  some (31, c2266271639)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem checked : checkBlock 15365 records = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem prattChunk15365 (n : ℕ) (lo : 15365 ≤ n) (hi : n ≤ 15444) (skip15376 : n ≠ 15376) : 0 < OeisA231577.a n := by
  apply blockApply records 15365 n checked lo
  · change n - 15365 < 80
    omega
  · interval_cases n <;> first | contradiction | decide +kernel

end OMA.A231577Witness15365

namespace OMA.A231577Witness15445

private def records : List (Option (ℕ × Pratt)) := [
  some (35, c34478480123),
  some (17, c119165807),
  some (1, c119297183),
  some (7, c119220089),
  some (16, c119161997),
  some (4, c119297197),
  some (2, c119343529),
  some (18, c119374039),
  some (8, c119281991),
  some (36, c68838341807),
  some (26, c186143599),
  some (2, c119420789),
  some (4, c119405347),
  some (8, c119359231),
  some (14, c119298119),
  some (6, c119420849),
  some (4, c119467169),
  some (12, c119363071),
  some (6, c119467217),
  some (2, c119544457),
  some (3, c119544461),
  some (1, c119590847),
  some (10, c119468177),
  some (6, c119544517),
  some (28, c387655417),
  some (8, c119544709),
  some (1, c119668187),
  some (2, c119668189),
  some (27, c253514909),
  some (1, c119714603),
  some (6, c119652779),
  some (35, c34478958329),
  some (7, c119668313),
  some (5, c119714633),
  some (34, c17299150919),
  some (19, c120053279),
  some (4, c119776519),
  some (20, c120593029),
  some (26, c186576017),
  some (10, c119731099),
  some (3, c119853911),
  some (28, c387918067),
  some (17, c119799257),
  some (11, c119778551),
  some (3, c119915849),
  some (12, c119796077),
  some (6, c119900419),
  some (10, c119854927),
  some (7, c119915969),
  some (9, c119900867),
  some (21, c121827227),
  some (22, c123924379),
  some (4, c120024287),
  some (28, c388103641),
  some (25, c153284507),
  some (3, c120086261),
  some (19, c120378191),
  some (4, c120101767),
  some (14, c119978689),
  some (19, c120424643),
  some (7, c120101879),
  some (16, c120043331),
  some (1, c120225773),
  some (46, c70368863722117),
  some (3, c120225779),
  some (25, c153454787),
  some (1, c120287807),
  some (22, c124172099),
  some (40, c1099631342377),
  some (8, c120226027),
  some (5, c120287837),
  some (19, c120610541),
  some (23, c128428373),
  some (4, c120349871),
  some (30, c1193704129),
  some (23, c128474861),
  some (11, c120289853),
  some (4, c120411937),
  some (53, c9007199374409177),
  some (22, c124358057)
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem checked : checkBlock 15445 records = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem prattChunk15445 (n : ℕ) (lo : 15445 ≤ n) (hi : n ≤ 15524) : 0 < OeisA231577.a n := by
  apply blockApply records 15445 n checked lo
  · change n - 15445 < 80
    omega
  · interval_cases n <;> first | contradiction | decide +kernel

end OMA.A231577Witness15445

namespace OMA.A231577Witness15525

private def records : List (Option (ℕ × Pratt)) := [
  some (4, c120458497),
  some (36, c68839454531),
  some (9, c120412433),
  none
]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem checked : checkBlock 15525 records = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem prattChunk15525 (n : ℕ) (lo : 15525 ≤ n) (hi : n ≤ 15528) (skip15528 : n ≠ 15528) : 0 < OeisA231577.a n := by
  apply blockApply records 15525 n checked lo
  · change n - 15525 < 4
    omega
  · interval_cases n <;> first | contradiction | decide +kernel

end OMA.A231577Witness15525


/-- One link of the projective primality certificate. -/
structure CurveRow where
  n : ℕ
  a : ℕ
  b : ℕ
  x : ℕ
  y : ℕ
  inverse : ℕ
  q : ℕ

noncomputable def CurveRow.valid (r : CurveRow) : Bool :=
  FastJacobian.check r.n r.a r.b r.x r.y r.inverse r.q

theorem CurveRow.prime (r : CurveRow) (hq : r.q.Prime) (h : r.valid = true) : r.n.Prime :=
  FastJacobian.checkPrime hq h


namespace OMA.A231577Witness14387

private def row1 : CurveRow := ⟨1975389031743076955421641, 607879658701429762376795, 0, 122620578937735862977408, 1324883418585161833131456, 645817172611126679449609, 6724552349591969⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid1 : row1.valid = true := by
  decide +kernel

private def row0 : CurveRow := ⟨2535301200456458802993508462793, 2535301200456458802993456794918, 2535301200456458802817734352043, 2243135041488744252345783835266, 1903115573991636509587083077539, 539915756088794474780284268798, row1.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid0 : row0.valid = true := by
  decide +kernel

private theorem prime1 : row1.n.Prime := row1.prime (Pratt.sound 64 c6724552349591969 (by decide +kernel)) valid1

private theorem prime0 : row0.n.Prime := row0.prime prime1 valid0

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem ellipticCase14387 : 0 < OeisA231577.a 14387 :=
  OMA.R_OeisA231577_conjecture_R1.pos_of 14387 101 (by decide) (by decide) prime0

end OMA.A231577Witness14387

namespace OMA.A231577Witness14403

private def row1 : CurveRow := ⟨8628829435579081260779059, 0, 5823016413158851633111780, 4239581007706619028554753, 5408342967329257422977141, 2810185200748266166450562, 1950942173914927⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid1 : row1.valid = true := by
  decide +kernel

private def row0 : CurveRow := ⟨332306998946228968225951765172123899, 0, 186411212135852024687326882878065383, 238541220755402451501351418029612131, 127515846323330228763844950980532010, 149726390187877418603113470228825485, row1.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid0 : row0.valid = true := by
  decide +kernel

private theorem prime1 : row1.n.Prime := row1.prime (Pratt.sound 64 c1950942173914927 (by decide +kernel)) valid1

private theorem prime0 : row0.n.Prime := row0.prime prime1 valid0

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem ellipticCase14403 : 0 < OeisA231577.a 14403 :=
  OMA.R_OeisA231577_conjecture_R1.pos_of 14403 118 (by decide) (by decide) prime0

end OMA.A231577Witness14403

namespace OMA.A231577Witness14443

private def row4 : CurveRow := ⟨1421237282590934032804711, 0, 1, 4826570620698908701331, 1284347739329205370923872, 263192089368691487556428, 1701177425916523⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid4 : row4.valid = true := by
  decide +kernel

private def row3 : CurveRow := ⟨1626078790893482460287066922277, 0, 1524057965676208364261792425220, 85626734292969486081902333875, 459234740259061404969949367473, 201949895169747321453660987380, row4.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid3 : row3.valid = true := by
  decide +kernel

private def row2 : CurveRow := ⟨2458676662037090496752657463315197431, 0, 2458676662037090496752657463315197430, 2368166586172774440959037853020088627, 1426789174731345453238008630192587359, 1274869380315528405723600166163435705, row3.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid2 : row2.valid = true := by
  decide +kernel

private def row1 : CurveRow := ⟨18021726573050106523805764951867553287106601656497, 0, 17354434798005509861898079729029109179517026431195, 9303478401585044117525092973561620956611987463941, 9092154105458176379159106814124048603096816031689, 17691759733576525333092889850566874302495636383523, row2.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid1 : row1.valid = true := by
  decide +kernel

private def row0 : CurveRow := ⟨383123885216472214589586756787577295904684780647652789, 0, 96459502636382948138154799435254514942260831330857709, 305036945710098332114332773003202611732971873540626759, 65901842945389956463293338062219094069137040095250724, 254633504335886685555451314107585339020089922373067576, row1.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid0 : row0.valid = true := by
  decide +kernel

private theorem prime4 : row4.n.Prime := row4.prime (Pratt.sound 64 c1701177425916523 (by decide +kernel)) valid4

private theorem prime3 : row3.n.Prime := row3.prime prime4 valid3

private theorem prime2 : row2.n.Prime := row2.prime prime3 valid2

private theorem prime1 : row1.n.Prime := row1.prime prime2 valid1

private theorem prime0 : row0.n.Prime := row0.prime prime1 valid0

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem ellipticCase14443 : 0 < OeisA231577.a 14443 :=
  OMA.R_OeisA231577_conjecture_R1.pos_of 14443 178 (by decide) (by decide) prime0

end OMA.A231577Witness14443

namespace OMA.A231577Witness14563

private def row55 : CurveRow := ⟨3386254869402057202469, 1, 0, 791545481227108332749, 1781170993472145933373, 2539691152051542901852, 56030426722607261⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid55 : row55.valid = true := by
  decide +kernel

private def row54 : CurveRow := ⟨4326320668907668490615800669937, 1, 0, 653775630779354566475416820362, 2798352195803142814822191673814, 3244740501680751367961850502453, row55.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid54 : row54.valid = true := by
  decide +kernel

private def row53 : CurveRow := ⟨217681748540172737439076196500120719599471789, 1, 0, 179554252376430158986752879326818229890187890, 164831339718058635414720233264610831565849942, 163261311405129553079307147375090539699603842, row54.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid53 : row53.valid = true := by
  decide +kernel

private def row52 : CurveRow := ⟨1902103118744029379742645144154843400730715291961, 1514395233770145384951122715958026195980805521860, 0, 70791520442125467437547888357409296176197202156, 1811632869592715055008435574781082567087790108593, 1523504310301493033504864465165336851735513911496, row53.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid52 : row52.valid = true := by
  decide +kernel

private def row51 : CurveRow := ⟨50506250533806452691835869514370428581933777730359943833233, 9898456169425651492603209892397848752842067640466560247835, 42705616587208531286702754731305788062253615959091294006435, 16893335225471014449171826220857030922693024116917432103038, 1719061450641251522850004564718149023274896835967003013856, 41325539231830841277419288687020845043917695313346013093735, row52.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid51 : row51.valid = true := by
  decide +kernel

private def row50 : CurveRow := ⟨7881500395800496942560987437717507611668468213721021071701107217801, 1, 0, 4967399738590471355025378774683529678951851668143493476844308944872, 2798284003166280740637928553612369894548237937624769386192003693462, 5911125296850372706920740578288130708751351160290765803775830413351, row51.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid50 : row50.valid = true := by
  decide +kernel

private def row49 : CurveRow := ⟨630520031664039755404878995017400659078020992226066630943739740274489, 1, 0, 332588667378894570856098099148820498941435091599750209743632151132439, 307095682056496946346863091399563599811975395567885946854752628570300, 472890023748029816553659246263050494308515744169549973207804805205867, row50.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid49 : row49.valid = true := by
  decide +kernel

private def row48 : CurveRow := ⟨1261040063328079510809757990034801323111408534120258571632046001403867, 1261040063328079510809757990034801323111408534120258571632045850875867, 629407744000, 494808246482159390017782393846775183836270247040017990186530122728076, 491538692997516818702047789066579237119615753405510377879424805856442, 898938753108259679130105632077667748549655488188054990511337909902662, row49.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid48 : row48.valid = true := by
  decide +kernel

private def row47 : CurveRow := ⟨2346278992005421890707827673162227302789354477746824302610841517563952215984037391671224513, 1652668533156856744041559981267789564551908859170726090195140556339124549090189894480885593, 205040322849384832294857950297663366608640956907755901816942785188957457729329216727624854, 158089740440913774399523519640852200905823264136664969803936893051802542509532645544575182, 2135718610867891293789266517663165476032338646512240486510309213176166913698730448633437978, 368887690672782854123172981558735608699368748894064116919006678387487970729573291561518067, row48.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid47 : row47.valid = true := by
  decide +kernel

private def row46 : CurveRow := ⟨5048957762896467366614174369877796932872411900663190713096385949823184289234683770127867353165221, 5048957762896467366614174369877796932872411900663190713096385949823184289234683770127863962070437, 5048957762896467366614174369877796932872411900663190713096385949823184289234683770049881216052645, 1975624455295088704498593627838532771222186438550986067958331914783995782997906574786648550797248, 613546078432881674843244551421010641733513662765458549068385642654466514911133104813647342653219, 869441747966987401204601331497703521732278727167538699058131424310885610917778065032646683772527, row47.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid46 : row46.valid = true := by
  decide +kernel

private def row45 : CurveRow := ⟨2550188174376902495137886560830316208418392271729772455000739453579041034802285644979891479328487263593, 0, 1, 1216775272498397865745151400325998319669351331502343600137107353803512126924702802047180290984822692605, 1340472491751624233348608137647617960384726089024615692923548006386163076022222256622332184927511923462, 1889028277316224070472508563578012006235846127207238855556103298947437803557248625911030725428509084143, row46.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid45 : row45.valid = true := by
  decide +kernel

private def row44 : CurveRow := ⟨3630041652909527797672900808183294605273894613740640994614941806528441556598891109615058260425802017875723625029399, 0, 1, 2235169813082685895414637664456422785835239498255194842337096161506718940514534779223144211441530128955082525845279, 1280979292405488253042076612777915538512207143685320652024595539352263267218969461470660408368340347995460409482648, 1478905858592770584237107736667268172518994101894335220028309624881957671206955637250579291284586007282702217604570, row45.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid44 : row44.valid = true := by
  decide +kernel

private def row43 : CurveRow := ⟨2973004113732903266294105761902118281719319688653584974589690407048171358681675952307866493390939481590182174717129151, 0, 1558428126419407167418848442834610775229469079409454881958314417551803427404051820581732485018434862155629635397574045, 1408937239912617339290092124911402693434012649320169661797941345664419161592786119210000809900253880972665116703222461, 427512570483180291159885317756847054893474931146490075075518681051513497335315163164767590768980190883682960360296585, 1169742778363137956840300005113058481896543128326601606964926628403741345331745636234263450789646247545796147491016246, row44.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid43 : row43.valid = true := by
  decide +kernel

private def row42 : CurveRow := ⟨4438695141803224576577099902519862594606944295159802367062404383625658554099504221178017719527980934113947687524500321217, 4438695141803224576577099902519862594606944295159802367062404383625658554099504221177810941848872606085247493505287009217, 4438695141803224576577099902519862594606944295159802367062404383625622362848260911987683902664522840298169631055020897217, 1480779387078284697626410887761618355794370254384113484251360817493229506462496828782214571693205849337556733814587370411, 2917744309615019340616820603170374803580534149955643518774435235887581276322523554695253907759190820364235249943832683782, 2100834824636122247006067603154928621949936849652580289684152159985742238309797293390929231222074217840942305715409053010, row43.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid42 : row42.valid = true := by
  decide +kernel

private def row41 : CurveRow := ⟨1393750274526212517045209369391236854706580508680177943257594974356307394070595003510796472128917022742463197779299605886473, 1160254424668926171985377827407138915814637497865926728626168371506135731394878197770324658776876608513548430392282919385265, 0, 1316704741879795886214655992883303374834456017093520338238181072013240774845786416114309240151684318116602473376765139455431, 1286454741167971725141193233403927481545502024898056500706010497183214833478814555439462292951199251346278979485794039405486, 58373962464321586264957885496024484722985752703562803657856650712542915668929201435117953338010103557228691846754171625302, row42.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid41 : row41.valid = true := by
  decide +kernel

private def row40 : CurveRow := ⟨3386362985760024449776853164994392187432920410588528704640283584625490515926350502665676419075758467400975835950632366338634677383, 0, 2426409004693403587128102546831725467406020291616897939677510636958020243818205769093999172620599414751561070243313715965380431908, 2568835247231124282071756262418463489613946682532867882491645009896232044585231459362853097069544638031392736560021397580151020764, 1521514808950123149055993983542580214057969301948982044874417240086449446409722676606184507926002711842571128098292617630217733778, 2883839720329339867144662491350767401854873780388397649677417876389227822410174201984574764094596592207667277490022650812481471324, row41.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid40 : row40.valid = true := by
  decide +kernel

private def row39 : CurveRow := ⟨392818106348162836174114967139349493742218767628269329738272895817076760083990533607723676204305009769882087991523605211221617925931, 21300025063083775572926582352408049680191045536736730615812066761306027431716698420080893211953375698951864923467884305032609040147, 357844546596402578855026347179709206388879903342378218461164272375866375841190072261107074164058837892044514179630942805760033282283, 275039475521800797097423827186844661426520573005689999884359712007060925036894459574391009043295019646782008827144882144617508910975, 200504394371365233827464850920121422148475403583165018132972608067134436079702338678961703239870938403873781679349788512459337631807, 156631396171296810892776352377750691226470401788948568609247840733101490360029862786415372521996653373160177136394699052401724084024, row40.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid39 : row39.valid = true := by
  decide +kernel

private def row38 : CurveRow := ⟨7521681100354621987061953390784264106176004962546101125828449409105212830544882286729201925884149186367289343718637619868771920646712423, 6193407445132851247310946684993932963529823923959384506658649925862827894391196385617004104579144405322908807082300303626885887218921928, 2339655669921477844530316824878903851802250410312946627956264163618632943207670901523555926032903266367864009651725142183278152291610678, 907299176743196687630438879621223075857181790155539868580567049742576712756362333959529177826020080513096016281313071948211390727573674, 1140435436333671516541247910286078256663871964113728286969586365049374419272308585838241483097494289145617220319641548723973665747192586, 5518217523771746120565102194995117496364078170948475645051752852551911178883469512949557994703216882445216794982039326732264131453160403, row39.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid38 : row38.valid = true := by
  decide +kernel

private def row37 : CurveRow := ⟨69011424095753656731293422360445623174164845531360477829476023328540326876292265654670450173442266570843664707941504319225032363252622398951, 69011424095753656731293422360445623174164845531360477829476023328540326876292265654670450173442266570843664707941504319225032360899762558439, 1390483697106419712, 20606520643943277297685316808535630357869728442399896967335337761217947105287899855687577669370440661760663981724592085667835305431763212269, 58147553373431756308551151008047674536445738116622176833907045274599582510231942260770027497805883272810566834790196122122856947958836495741, 11189689466443895034333633551924955401805874712197825146816477305918030135368836348046255990318189438496738651852233865116777273183515347659, row38.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid37 : row37.valid = true := by
  decide +kernel

private def row36 : CurveRow := ⟨4416731142128234030802779031068519883146550114007070581086465493026580796792629989789648504752756205119423159153233543393396481595049494330313, 4416731142128234030802779031068519883146550114007070581086465493026580796792629989789648504752756205119423159153233543328394769612992399162313, 4416731142128234030802779031068519883146550114007070581086465493026580796792629989789648504752756205119423152774487548342980841066145236794313, 838780983404792256037707348874601147406639104928778173080960939168853214526005742642389965115553801339201486323999481276333434937735816806976, 1268898555780827885251389066950994635588191014209669636575513043836194909746297510731305743699067567800015334239902923381395956865850788663637, 1204224464464098670973912884009794345251307042587792989146893482586486103057242896819389016257517813343584104450472879225466095572789652826900, row37.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid36 : row36.valid = true := by
  decide +kernel

private def row35 : CurveRow := ⟨122042056882508803636423843319162890885030425227870463674809374078328695073505552869212208395730591839039200989233976400024291977122194413983813288387961, 0, 1, 80997984944145611176510121794053849600522831483259012287778971263408465774906994300138838566904582489585812444573598690861934116090276062898565117593133, 49238680327921943906549247634507977797383182666671780996330293646432887218887801559753974055552467726844797896657087938049238469557589543719099285026707, 49720837989170253333357862092992288879086469537280559274922337587467246141057817835604973790853204082571526328947175570380267101790523650141553561935836, row36.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid35 : row35.valid = true := by
  decide +kernel

private def row34 : CurveRow := ⟨166410934830372409233660277253217836517846776441163682225641021262001405482258777867069790154512619639982957926217694620302708701644558215890922784976757024547, 166410934830372409233660277253217836517846776441163682225641021262001405482258777867069790154512619639982957926217694620302708701644558215890922784976606496547, 166410934830372409233660277253217836517846776441163682225641021262001405482258777867069790154512619639982957926217694620302708701644558215890922784347349280547, 138950008518217967998095730243301858656588581651865021267693929007104981949454563425061245794256493867206993828384028562751450066932956779580553355542099963874, 130342278508564136035023828288029853437479549592014173056877071122222349776654576375286331619067313005608842813796139814845445403495934586939190090405988724472, 1101964196814890086713898523278979603030139224205253902470585332929159589969708624841473525931816979769671040741712884731771438141556364378160503982877660418, row35.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid34 : row34.valid = true := by
  decide +kernel

private def row33 : CurveRow := ⟨80043659653409128841390593358797779365084299468199731150533331227022676036966471711931095615005387543900518165588383275769378239593181606676441498929125482921977, 0, 29881817531431690632461673878497734286594677261134219862014668796061117747317484751653902553734113197152430021695602887330985904416197332435075952281473382707416, 54142305764252582864270305872372224457218828280531296308934841335666560758084437710413611917334048566242144392378605807232648701052664961881388438179702176812603, 73354366149848752313761317231195767968086613655455385686046562762891395958141963217998806478352854531577551752980188852337013438400176786062182047217646259974728, 34540552482826248561626811685118240332145638483673853206400039432675150557496400032050316976722609659599842266355771091873249989918091833737730573078572193990705, row34.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid33 : row33.valid = true := by
  decide +kernel

private def row32 : CurveRow := ⟨40021829826704564420695296679398889682542149734099865575266665613511338018483235866315640677745789251108600794777565813603776453634349091518813399312938496018051171, 40021829826704564420695296679398889682542149734099865575266665613511338018483235866315640677745789251108600794777565813603776453634349091518813399312936143158210659, 40021829826704564420695296679398889682542149734099865575266665613511338018483235866315640677745789251108600794777565813603776453634349091518813397922454798911631459, 33227554091962614168721929383887269730254635609228336785695466158816402326177598105335495384130791411488863210733169705332840263802789963457580545919368976004413038, 14406970192680431718991799532837069067628528553425720743675070424963962830267819617302113782362193914658639771911002118633218541635634936509213889030047528837006616, 22490554900198070664573912042700171947532516555944017537666151481321463327107632858493098363377270145811212993539934895701181432004952972911709311539766763143814683, row33.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid32 : row32.valid = true := by
  decide +kernel

private def row31 : CurveRow := ⟨34393880072813715162728282669748459017603707554191274278341516561608146643648086272330276223932228842923971697258040356021743672874513961508789999781273858853441696384751, 23204858559249373075772714086832699393503527138039279092262374710729282812124492657501947526647283667763939372072155964117836397183323757386648814361948997760790537231528, 11544249438203144236053444496342859485855575507459475584207227608946952542631662603366802954200182643968174349280081252065581472459865027787742558266007116752382247292438, 9052181391496769797523423353077063120296258016406481387929168388148285126127309999866672583526123009502319268672136784827024456693776070321477974159564184277944887941002, 27856843515106684310135610602680411826217441968418603487715198922216643134684401273429611527461521354160491986891733797252274063289874151002687796125585743726098862835248, 24462510170919781478285653366456398573995946423013862637323840775740774856796572387737372290289852784884400379970725514911801050643396368636878132071778981655096664010412, row32.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid31 : row31.valid = true := by
  decide +kernel

private def row30 : CurveRow := ⟨301610802824606477395955732868347877638416474314290408589448714647975306092489461317326214682872843968346035599286728204063474653492306608584676007827066512412217313033450718821, 0, 278794511177532771479297613883705609766155304441870958464748191302695478616994293210131125582845953557399045782697688287464575589353873246875425662223161339799510543517488177803, 44834598426041202202489096470144932731419729774018539775832874424748191397899798389981426249565155575809844510361569459731805682855281779599526278504601879091221287481106318019, 68178944648103651305283876265192817095480375919207016172218806090714533096980617407966833100159232371227970828499681397790217260623231647857561529804031853145399997861791346867, 44683081899941700354956404869384870761246885083598579050288698466366712013702142417381661434499680587903116385079515289490885133850712090160692741900306149986995157486437143529, row31.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid30 : row30.valid = true := by
  decide +kernel

private def row29 : CurveRow := ⟨1508054014123032386979778664341739388192082371571452042947243573239876530462447306586631023694830881942221841237077256286392735162935458929042535883890352172488064113933452656739, 1508054014123032386979778664341739388192082371571452042947243573239876530462447306586631023694830881942221841237077256286392735162935458929042535883890352172488064111580592816227, 1508054014123032386979778664341739388192082371571452042947243573239876530462447306586631023694830881942221841237077256286392735162935458929042535883890352172486673630236346237027, 1495617105018460381518596638062454714073741891006492015213259911173812990260696026326458441124991098923379611061792820295499306314171711452113997417400703534470950154103173180761, 11366673343122879784044089950764022538680127227403559858905050593992917020625542307198359986347393304941665083884645480918965991796821937491033278864196307463965027809749806173, 915383691941997401931011750359513514839302549005398706061585043607127109473892181709458530168930336563754517686504902916478286488886518835295042226390300416319817849130442051616, row30.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid29 : row29.valid = true := by
  decide +kernel

private def row28 : CurveRow := ⟨7623204465268792443081702861830583331238842980259331088345348966804717414788231534199907463198201934792357702964900141280107530954899569066604448350685341488397266080120574619024613335341099021, 0, 4027024389061580745973205818755959204313804608433390212942537600316315658329434095240104732255662996170393630317092242987429332933897467171550829136825324270549575574346447579557625654771826661, 2010702472701122708909781960221312118795636143239055277954535966818292251226865982603752850119700348799106972302195738388132102412900732319028917679155552937066724739451662008249727221465916869, 2575208290948624389501944944174069676511060139077395399439102973767574671320558707725397952383199559787196925617538509291734282750185072684129221729412278296543082538288392305619570627361833314, 4164231416781122523384281681825655397364905056661204445022694522832383849432623837287224678178767311821569500883454549031941978799004359419122716801359846870211072672354303282606581356787452499, row29.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid28 : row28.valid = true := by
  decide +kernel

private def row27 : CurveRow := ⟨811680695439494675377124312213411360193655806323112277631571031240532286739576952603935147144028549554195445903119411657870190874531053480855772329141116560028240590481110217842195918217785062008181, 158800584000001362733695668764931702685609369491425232059910223599248290763137584663790779454841183194686249192790574068104748375904129038152620611554923464167901864377946766941843500575235329286577, 795163420750566559905867976866432175409034335174333863097296307792011243578456890722230489118689394189875006795587597205916656465347979101421100657551080693952943007354051749896081671571582339944055, 611026321260051178213369839213488690106205571359171280469699274601630635045244729388663648198583634044467786524443424108254840498440947223211173773550660750379937901501021538991258860950319905650603, 205211128028605450708671260897567485286425321529413881628614358465868572155463052695977718079108154284489087935502314774025297643432960158591132456616347281812913103764852108568133963789619534501055, 184262222128089699876233509218414888529954534943095995366406087736960504659179026728703001850041838010332905862905910889349393397190855717541375328640030616657366641211798143121833389470929971106080, row28.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid27 : row27.valid = true := by
  decide +kernel

private def row26 : CurveRow := ⟨42207396162853723119610464235097390730070101928801838436841693624507678910458001535404627651489484567184495181067574132849024383017580199875677323730099677289934906759486010980847520706532116961509593, 24450342787881533590727684656140411170697284205925137885964588717039625722534387313282850292257066289418320438324167464456906156993302844523769683944460712809093675540334257090659796805835662596584623, 22220248904896373408009147746546729841087385166438890567378488333975625256819998295440151849416481103051652501360108437139740822270526948684543153873664855337712682784985555453617527010032245664331157, 30776161044710672201331343661835675327343800776608943739099268275472594490591994685967756604043243931966304591574088557414617375537820140256585427163309170374865614721242896203162598951089178311993670, 39568738370898238029974428233532531576425519052446084109025010851135392271890362601859069624043274426327034450356999269275865360146478616956115830383010059770677150490112870286184903348565108795951299, 8340244253961898470925329537699388579486175922134118989744564034579715898599689167216630684387978988435024897587799939277069457454309984501770630033125761161644743145235116609020058572892256383096877, row27.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid26 : row26.valid = true := by
  decide +kernel

private def row25 : CurveRow := ⟨1061898843358106621600472451302288271095442071188441670551973143680614683143333806064616824771922097999529265014939476574509241170283643787024303779247116490079836424727561341097811923649631132581810331382042369, 917095037198881339083010500480810440405892556042136657360555052950006250899129815723356702242886581112073764447772912802162617682133395574377751107679871830212133781253198080559721785166707955145176569352778042, 690102973704111379130608002576245387709220859749041155860342701899740542270302547466438995299289760381424342315443661315110998217837447382585608994442110119870349950980707892342584806365877817289931224159831212, 221358962347160857536778885364377464593846270271498918804308854219438095933735544834574610442601165902427489560039625679734604913160221215249232608368941136239712599539596600245126992951913103945058777791696733, 979308134287158489413285819239296525996837114758497621359193178968076539003856037150434681875417185443057536945407081235683827206549884184377051026761539565116713616547640968620048449305183069432554361397023819, 1046876200417284614300410516908914267913108690553933145743874998005377037947719189807895030806565892915998274083484400659676417678499990166837776825791092740338465232814850266307993373074768067899892868884603933, row26.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid25 : row25.valid = true := by
  decide +kernel

private def row24 : CurveRow := ⟨7022583411658818169380135630070734467633052559329680485827766456929238802233355712948318053320067919997622922306738233681028820440645578556270883526272655376956244527779001627227352411673703212005131368644260577043233, 4725482620792503056006534681786654627105653549343999085564720331719525941021151389926158080061392878132119450643166900004337587378932893195829420791635590156636261244293641679585998166081612805504826323966924555195551, 2379198987248255048019479622775465486592915744208023332879811434516302565590361478747594831207596356427373273981234411529717877371395758573557811970316468928503473400195976446675193911369786734533712724905115014663013, 2038192836692458106482893129722045516752024105699090657306233733889283870230269305463794412204142773098509244370293782329173471648846927840017426830740705727668512397502346466159190938716702293500222182052805750945293, 5458336241605388684658358164907388469324533323271631680751432803725611126213611041128459184340914289893352339024036932178672092408020591259343091422145048832226788732169721661429922217677026791721472219378344168628585, 462462707713827979004085364047458788774644936478818673092839675370630008843120538217599982974648232190695328734297494419001686303475827427269590955178433851630370226724220372333484911867575932057915607653573138429875, row25.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid24 : row24.valid = true := by
  decide +kernel

private def row23 : CurveRow := ⟨32051070690810846125050939015642832110277251880780661737317926109425045893393035473896123595352789986869151017232040996026454530529176045100103359582189460332143062794355392111077147167239969988179049792574026705805811931, 32051070690810846125050939015642832110277251880780661737317926109425045893393035473896123595352789986869151017232040996026454530529176045100103359582189460332143062794355392111077147167239969988179049792574024352945971419, 1390483697106419712, 9340290793934529894712782044744781525105337490570197809311806012835123868218321104845402764104045699955362215207320115035982732838920192464447397475979501630590102450040799575732016580978993249639224630371458653365308607, 31182095741077136411474150715066748003134403637842249219686612647217659902452481977490403849701405368801680386409480592253122436191893013918849510817563156133563504816215608995962188136936775599574872602200228535516632129, 17025597784831131312270405251949852295191274030983614231932962422877522903212041139662064393559577989290685006001306004026778601109480086211457178988564217796465085444860547487850084970547241184883836026633801474848201461, row24.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid23 : row23.valid = true := by
  decide +kernel

private def row22 : CurveRow := ⟨39600347830253742010499312140448329142699845511527858022264053107312911778076937656382142650878590787586323978680234358378945473486300442314919158680258020628937236574445109353412976001128124183844990297065946259801385032792563, 17296353913424134668714718650589373856121666738890198055123749041454998647360364213177009010376166134001703246223950056240675036848668669138155796970169734670317339764690128018183988763680864583752588647659376271863335637614695, 34952136524449156843227252896233396910335783965714859023986853799581321809025185465278213364918888589126075240426374489325653118098657692878687571165958816968640536512557796176564667150340904034284029414009237974703844532778931, 23365145878109491096451174300784449503146620315292531504786512408746351596060090152799702576421288718564512924999342483304741931059251804422647088169759002039277094011178835080935203049915888488390845894748840014733456914093792, 33838865964357388642364053868491655932426111847933104411930433841753920523382260338425512254574694237310773435260898269930524517338846184923886202805581797155274285260688960934614208844549873101345979483898138905582804493322712, 30235810450350743056488855980861451440958228182857872916617037588630088382462326658551516063359313846840329531870655293735405868034543328910596111546289271831751955948841723310496015338979272373585130330024087568265828783024185, row23.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid22 : row22.valid = true := by
  decide +kernel

private def row21 : CurveRow := ⟨2138418782833702068566962855584209773705791657622504333202258867794897236016154633444635703147443902529661494848730973731114408390009814288637086096424719078275532176517870264115342935848551248050949390790265765101398990347492717, 1330529137683508935240268807253753798634421591316725536806604567819672099344977928955703392114701863792473693117131134613666979493899051133387225084605066138225546397296804533481367795528439492466560048504318094468406803343676426, 1881709028679368798557114849673484741548060466402893567989572407223852527660263004328328352490574397077330222398688499297637683093955616323326976153088635423295989455439563531662049614994383764874306741602972873384755190602532469, 1848957245128331191761042039706508006785468566933402079973454575125157827403868320687340613505843332780698292347615490302091488645409784382610300700922083785396179556688258968882123231465760246545257153998646499340630040275362848, 585469888956035761921835981013583337917756159959682062750810779874691667494430937796940098092255306256209637175840270196294358029288557457416921237585034504147004215092455785031400254313525532698248351395618345464929110342245584, 1782463163912013309664836671591062773541519040161381289011086479512885411103233786374382008848947449649293236628063254342393185908177454080469370757459563708456196476719406243308084446800921865850097601075271053095266963102480092, row22.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid21 : row21.valid = true := by
  decide +kernel

private def row20 : CurveRow := ⟨42768375656674041371339257111684195474115833152450086664045177355897944720323092668892714062948878050593229896974630038940599346744713924977980217805183760530378416066526286057941595021587628691986089953230581437946008580886509733, 1, 0, 18450560435607797463662582958431286451713709458183412337555704306423845569078977113765843689339002296606215667996539945441198709971697446373185661091308678727407321971900661772437745234517519130644324936244963615250371074567865565, 33387371813819181597832165084969283451266495190513218160471524278239007052611872374718756613769433918300810886538031315501321112246560446392741864760407829510139189937059821227383488648763865305205598284048810515539162772911426560, 32076281742505531028504442833763146605586874864337564998033883016923458540242319501669535547211658537944922422730972529205449510058535443733485163353887820397783812049894714543456196266190721518989567464922936078459506435664882300, row21.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid20 : row20.valid = true := by
  decide +kernel

private def row19 : CurveRow := ⟨1274369289441916410741795844156853972542229480443555232328554149673691058831467192254996200933687719273526471240153053175965372855190075720971975887703767413969902834849098623139145135538608557352060489423097672802260274993445015095249, 1066636604277914076916999497710355606373648670400204713369061839874173558791769614306807470470131534038853755662119610572442148527304844452060079901507988060120711423797698635948176842933910176164711106518329222500488539871514271025997, 751669817538530027786948744392763099592128004608859608006560414935161250257605765147803006460938698997924521679509624953826632220517839774650322721926361083728371550388569444615156523443427671066371136488621273169817667596088189690674, 512696299292206199972808165327108372664936509364479114001677135560103938323932451609949381688138534528370795583934793032746617093710606257767294532016518479382769273390506728342698408141734249378527958044469126139979284622355296823424, 98729430912157098157968058797990365827754613650678749141293216868145740141163906689212276218621772300527424775789338359660516653964406291695411267099332377363979301936821424487527221559648477187920869900382237624949264954789942773640, 337323370881117168788637687397187800572181861787374200485187635743595836181730810016837788631720878207198244163007646342195101542186675094436717719236774442944106989830421493673001644788822293908919622922939390789383600898961851319824, row20.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid19 : row19.valid = true := by
  decide +kernel

private def row18 : CurveRow := ⟨113824970021797016058630918211617468211688456028009363423127459671835019365718403760850561522449745280844750620963721306137707652791476946734347359105648601456147241416815735012714302565011182931758378111624998377580282454681188376751532974781, 4103695817350562649506197568186098652535274540665457755653326020386655342530888892409221565266301372676552734633741086402393992453446754824261828818253968974514204570385037272085437989899799476424453796182375491718949865314538525490590701195, 38994058909107195237122210086327707721503589343017901779413710310267895825180129582295682183534152369672394091270743184615990314277379706687756013242679630660095698291789990003734824608430630045892169042537953933838908248282854537727644700733, 75124461832123941940650584905211318122600183744319188246311074731713978573976358398608023547106752039229331708888226565329146408355315258702896726201015949804887613792043833888482267735747141454989194341318899888899776191921363430015495590603, 350221318724728290965469026083489813427643314343778241361961967122262541819921426148749361497522411285943079069339113002356837384336752513338665162951172998354319594932050938077021825888375651226780966779389625502669802636160978710793964721, 104727284873875567325450737803692163460014416447843781251193207437632855224206863897302071352690216995725166224909977774497849003224931387176076817457602376340650930550819068625219579972586300136189710197098342127864339274294413770388636633475, row19.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid18 : row18.valid = true := by
  decide +kernel

private def row17 : CurveRow := ⟨7426182694633393602730173577565286890015568285859478333603382768587399969165582081529074919466733542931542763917241483992756824959479692911614341125760674354545039633818053020357415979278437346448230293047063796175429107803150664728541047269713492547, 5519014289788979602721318396853558602322967467813312251878312009232944833940272782569932762841925120026973671580887245977057063855308118257547495382103014381609925036647129763418071959302766432965231175814939408180876984856500334577915492627114064048, 6776222824667909445993967263986347342918335321740050615155852751326048457381929021558448439955523992274496992963794563385187348029920147992331843243769181161846544557572531713505163834983984922549404773542509642092305388713327805966521184618367401937, 2701136697876208409842541561605186119790212032596834330428579903502272227332582811277478976872292300828010106115774392823971765878255710755983350955363708888769670439919829836146905158027353808323846797200015337070442495732038094016485270377584189944, 2551722782054061986382104778572938623147341315729107022700950595761652085526797115729443385844620833209286355864706301220866953693929429995955598178059152603913427058347618796833733869151399392359774227336518478807489524151369233003330375871496255030, 6937396016597187165458275585677867097487878668091501808892059748711364493648097790764398679150819070213678722313690337446961074160794034728580388723552509689918431890014151825036604662901497760076342677814530528205335233079628328751909471761466594372, row18.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid17 : row17.valid = true := by
  decide +kernel

private def row16 : CurveRow := ⟨19294455386984865723231044163328491177884188990998377384104966594329650628287063734438070467211205222304274736755803637499525028968457246017232947145552590011829034772504374945534197259712139118980768739635951702943819942012402790209958781830644760637447011, 2636539265841352388653495390381794599935110530615721006164622841540239333706484681065626458235328015523940654833589814906296974634321513898548283487420474907323620983678713448384325211152976734524448302783018607775009027400109077496473277710249344971498232, 3574284439812503575518923757459209840084887161710367736674676534978421047818289314201015880073336135900009288198649013285971521815519914591663298862934515701148603478940874638631355217000610520765448866801691552941759804600775686769932670448876773925097488, 15671145373045717453783199289203001451685624904859413374982601963543855715654057572895309887958617584633541502161609885853084543158357082828299153633872867625937092963386034865133494873268543060572355615496019606335019239581354286240897668562744456976284914, 5349978329215445922936939086809809132471152196927855254929003412342919763487012925035657412882003295362515773293686494605542054408155483948994336013891982132171855338385218244079500642082576568733434781212185082077553002405622024331252142400772302822766611, 6509431975080760661336579968135897211725541899251010224929341942945985577292753445755156935889937771741935234123843437503838597351230927944040998395630239353906041951191919840535005664408611206169374290728310056128591062021887072286848703304786470281542670, row17.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid16 : row16.valid = true := by
  decide +kernel

private def row15 : CurveRow := ⟨135061187708894060062617309143299438245189322936988641688734766160307554398009446141066493270478436556129923157290625462496675202952836494326743578261630425038933984741950807818190298854193927370373024068419720020129656856214376014808675337587845292004158021, 135061187708894060062617309143299438245189322936988641688734766160307554398009446141066493270478436556129923157290625462496675202952836494326743578261630425038933984741950807818190298854193927370373024068419720020129656856214376014808675337587842939144317509, 135061187708894060062617309143299438245189322936988641688734766160307554398009446141066493270478436556129923157290625462496675202952836494326743578261630425038933984741950807818190298854193927370373024068419720020129656856214376014808675336197361594897738309, 44091034948784452489927154971219593692871199201596755757684013949929249499122220811581214811617669813620956620241935413805001186149528780187686999963174553095540986126920358526703942446387237663445542692084575225231991890256346786269553989700084375981108784, 54565790959505698366636450064476580080447829679810724266995815460841327159921901939187871677428697307905395120470376289579675165443792792262624678354558670763940753763033388511296782258017246883600901678539348135372177737902223660605729298951687486395296272, 4707097036935466582240708867675560108607020621405798631701400942819122301367511714391701814514630762533250635691819446227850569280493203199569456697696740336047216591365150890718371466469716785967930470221628841440105710855280073612702409825078352391957385, row16.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid15 : row15.valid = true := by
  decide +kernel

private def row14 : CurveRow := ⟨3017100132849872817634693353884517475591296665598499074353849088585062785421849485125441242543299231794795662878773318909729540640087782238664923501127688585159032772689567109583076910023232559500234162433890057953513593254057636632235642693856046559790016322761839, 3017100132849872817634693353884517475591296665598499074353849088585062785421849485125441242543299231794795662878773318909729540640087782238664923501127688585159032772689567109583076910023232559500234162433890057953513593254057636632235642693856046559787663462921327, 1390483697106419712, 931641114566111536460417050331944334984920817342971484543310233678280429809543676014308366103372012937906914881832968766834493694796116966469069366256713675769072167284756183127373223461348474159072591366705281179588325330874790902111939566214260771121913384430039, 1052376017506724506645421763779581988554531824727698067983480399697351954006851552024787570141757048518963615986671425814129717823494702124754688417661363738775775594843989026895675843416566785980057902864168819481933783790756503778844153610080301957047921350574729, 676416224694903363331088225743148230289720826529835272659221787234373018631415519312196217689809833039886810057809259135477803096817997028480550145827244998452134654780206272666336957575778665977323298575154975067188396537034353088788934613462213107124882602699020, row15.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid14 : row14.valid = true := by
  decide +kernel

private def row13 : CurveRow := ⟨13981464439265204462393157849129595702402886814364929297505997116611840527058454598237187650599490174699750245911298645875530035497632310636578848691082945980454884653202783140517427528845747314242702723818067040108403428724529466703857283185908953781118434479075823898546999, 6724684773993356127141606579747510342722937675205746036159525708556751235498942885306068246961256782457331425661925951963494394298164869569715304606613842135450004802982173746729382979955946106321045281821445847381521395049357569118767531016955524993297395680540923448394583, 5734843942641464167485630201639347867592354086689310166247131008156811211449507187413536515564103542571265662137725300744958206633482499300066537406682914110353657379061908970934902126022381482701277215708650398245791523339004292844167280595869504462900065044042863777615634, 1237348122721324982645646811808422035135065670621679300911931086739224091043141319308611163882185374763634289794317233495252505210546371949916406376651539435943295214994867939540541880587034965286040953764554812267194842260606266208463325157817196623169445627331942074698910, 5049159739708186432313040817423741953643645959194024066619359982556834136707935490594475702709417161686666798721086685104948258832801515522272613610761082279469524766039579529653874039405806562172241014080397698127281579982566109512840041061195810857989932456785023338087986, 270936092196242332214303531764055378458783112964508198789257198615079612915649972787781919384041542620147541069219333583356238273026593172330606388736074181501264204328923786060440651005377084432191649984452324914059908794079427391359804572094005585056258463456888093307837, row14.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid13 : row13.valid = true := by
  decide +kernel

private def row12 : CurveRow := ⟨1014760707537429274676033003531976926484699122099792203483687764726570773613375576285456842492860397389533173097996144419000094446382655473755045817589515071802268398062789871958571769991449890221178559689910794078462157209078754200649747729715335419432784799810033364242682574103, 0, 75320597387475452453230526868174321425105552916551062141271070314053212753848333619093035434326606175190775844998960392507878920077088432720325023210526165843613092507764729038900860339900422278955491380066580938192691033795802659917233120361883942557942437363482578975507250223, 583478151615122157627533658882286603789458448896979666241541456751792235886999044183708767830006782373783845603762294155171544632825067857757397049718476976752814808466951560985880054731875802530706100719147856655146084833081467695917856589459831987469731883682388218351687272267, 709439364768831482946022905167664664800005821996209353218185253237782292728355645417735244729961812994174156461338580195166368390378769590956719171013602299119139657053176377920025478216909443562454355533553225165522705047962081042376281973643603950306207510329078778113328632011, 644468564106652793147513788974280665870226841129764233727986977252086805955790300313449680244536945445212307583014800792490597258225759548269989497859533088620865406638512414920072601316661903227710688182501265165390360371734628914855966091746131118115534894084774919542846192004, row13.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid12 : row12.valid = true := by
  decide +kernel

private def row11 : CurveRow := ⟨35727210950120314549029749520611158874679353489408242299372617101429329223120713709708476347574759776881129151110680508543267462223189609393306506219566867996022881392493227713365078234159980878486831033728352107540064149852480129860416948181931390000897018932155063457444859275398791073, 22708588644087906039510723703340762340667757346591050841807815982340026139185634504551658480845226794213030799983856791052327993177360950192772541169943897562107979608452150043488573389176096501597312817373634779394296379530055196918836128924247154069815043776948928097565286854585223826, 20903495706505984147127489280995471256136067763129085551927360722891762385585447100883881929627990735600193077976627380817747822006509782099719582218624695536753943440757627719557897168222950113963322552509163624713640128847975915793698009168034120847356675444020746590243984982214313864, 13666080070447122677723027017517901925562389908795643463731231044457211357351402048213035536666952450634518819194808099166527021242484129913245288724432126932372041464521190317939659276743961103910272741025719461007723435824620109569372744038518421914528997941426033862894633925584115068, 32815631028988167037516201101804491459897513548476898305254759926762033089970315177661318907805231835486028271082235398980744251140746310191656188047757532813217763160822096890661485595493224657479982077199128382189244934592712209950060310929419871816283553818600500697956698949253898438, 31096963949475568670698030754635418420939341904095415810567055881606869240420561050885898629104308587047220474504137877659539037183629085036805712861218662212165502982705541899611948437106507073035751694676038505599899414475950948494182695033672068926422684291988941236627160556983381007, row12.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid11 : row11.valid = true := by
  decide +kernel

private def row10 : CurveRow := ⟨91054941462851835584690004104221929286549795172761676856057841906576411327313020891982378155050593963515675852587098114961508146501416609533531254144141203433042031106042392543521053192856236074166279787724470277528194442022955781323224842318359388092668704535601618245862936741851887658848439, 91054941462851835584690004104221929286549795172761676856057841906576411327313020891982378155050593963515675852587098114961508146501416609533531254144141203433042031106042392543521053192856236074166279787724470277528194442022955781323224842318359388092668704535601618245862936741851887607180564, 91054941462851835584690004104221929286549795172761676856057841906576411327313020891982378155050593963515675852587098114961508146501416609533531254144141203433042031106042392543521053192856236074166279787724470277528194442022955781323224842318359388092668704535601618245862936741851711884737689, 60048482167224387620653519918351871727850364093654005563572041423778348656689428772732032895423129869057143677219195185054248985831219600286121497875400376310673536325853478255802429155625680142888777164360439318309863607377238982703842504441345449419267193338211123025223757491347054082620029, 72687760278010261266712391529403936386447052297872627639759194327622996268976030683960909835664320103862134270359947467043311121184713280467519391321726658389251288445238755054754298746372520116937095885016070372640029385723503228888032859719386618274560137276556396042791110720204352791838804, 56166095402978650168287622250051813543987498607995614957986938879056408930656099956065243177096414363726434957381522108809266572127255164376431474123176489583394737388617319350934450416576763611218394871013306566185060942132258854502414963961007682868989503011787863410716148699064596092746758, row11.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid10 : row10.valid = true := by
  decide +kernel

private def row9 : CurveRow := ⟨1111513133733520128092445961500483344116670542661612155082509439624092647657189684809682409081391903548273666073081861915222027634831582637572388031214627645872150158402509431181538369366982063261865624733996526754473493847998812990212411650629755765004143006972776736860633218161060535487692340636973, 2352859840512, 318182842445949182020769622344450167646451779909319244518461253949808502359089705698909334812292055801992798398775434110023601942441232672383754506744390206386047405496908275851463604213653319228008247548020622775052680191615303159176282986425061935673449732319951600836772345125118844636530246719141, 143959200956750104458998602431354252151937160621121149059427263490081067421091566348504468775729044610208564743298073687245847449179277217680119753248980598288770882729001870405248827348059299681632859799059251536539012926864843143988769365097648146217036293271347012403402550175972121988354928514994, 201713055686421378514746674674946910392383523858786841106229113505491326782131715162633658522080295296778002217917062623798147726711060512178821550584472973094948850894977579715330159278506055575065656487063555604788594412505916091785685666485560627139494127577640849581581471055096664923940736917091, 540881973233847409494580838969290555124296283199049974569647941352908366861322719269931443401607021739458073444410434906695506744242378101329594973593123258443194316036287465332625260544626056324717018208993265686568792582570405684785348817951127582839502875325774587088944821311056531656321534891780, row10.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid9 : row9.valid = true := by
  decide +kernel

private def row8 : CurveRow := ⟨86335964464441888288156983895291674167779913289166123886499916149211389534017031753002124323955866214102020202712091469911247561674036210413869973234912779396007515357968263208597552849371676112870111037158355956167946040595149485739970901977589508621273999315040563368185594678559736562881806927015029152196846311, 38027417335995158723331003093038496809441529567377174791463036189313823883335340380226084202159575421420016306186908326401098460469128578045779521651560730774514792160289993573168480493889745639058016126130316433778779268864526706769761199599900290928393872735341772114881558629365674371729907764138366607769361760, 12826037668014495446202183650407466502765148852773527892510507047110903037948208815917332556160817111772639384850658345583021758723925459092392485765406338691987836168996951743566854952757896384388425003955128381545474811939576078254669577131828925459882788729021161145033404316181801491582356957096854286785636059, 52239696816621055426778799172820077377569748430595923166761058104073092787316712342954374290297766410396863611184017457927720965535494016064405651049495574258490825248543054865911086371103483666781995008493500281754149353400576445937923525307565303115498130997299315893294068418053618564363077900513826523646248890, 48454831897571901219464381326604098611578329718197904321238290058071662048176549199410641072058077682351701315488933964722332325557621590988376874020810034438615411911271506576414357265483383638719659100010289844614090055768005078255742310140470668783237779697716366307650000293756368951752882204138719192328596753, 72438463114382286410599330564807119337391012626342916398904835147656971465493966862994490945970167832166139351759066583621736087459027553053195396005025215349874867519011089643478218747745025714940252985564918228939987806063106265029597136765098838244155851455444019509028909832537701922550998810122142815942652702, row9.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid8 : row8.valid = true := by
  decide +kernel

private def row7 : CurveRow := ⟨6993213121619792951340715695518625607590172976422456034806493208086122552255379571993172070240425163342263636419679409062811052495596933043523467832027935131184227155422229560430362364596063572356040368972931163276498336974007062708999164230551519089115539912091315456948837780377428491326407030271384725503610958099, 4182633146505867713472681421052916889436645273583700367591572135791762887530923543709231024243810530460926291817033308529553077358906798165582726153571971624015917818836581621115906938065001861169568452105775964552253040296673981518687017368762730345304577605164334330400352114511589495913892777117036419141401874029, 1554920382626877554302301686804791564489353956709385102677951477449438789667415189255886549550783515415967002157393515328650306829292859810204258174583073248704776178034977039454832600550031542824024459643669301258651768708035359977055055405397838503262374071826623308151317494393888127964640643430533244452500807929, 131098203453378030836122732141203824771910539715998142434821681708514447232001228720224208127100630315543364235427307563308394619845516518176590293231336516937883078538604129701862601566993363343911113086997951175829075093394944822180460045611072599002476704179323968232798430300842224008980566129977954556797093784, 6573675858903149411409835208022225792429062835777988231637964170392360541066592595992626349942287950557503470649971808910709609382792233224373465298037262795682692052779613933641108296395175528259809335037325828618818203111185436392255576028205144197522053779109303800399866768160435707036233101868564294763237732748, 3507385220140938480913713493179402667954156572990870229433466145805625672365274366252250511334791554549804669960463396960017198865248725294055485144170373531625027216219530134828710846767894386864282363169246488970048035550737884708989377065160188993222857293213740846327308253208236758059986978165404150304664098761, row8.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid7 : row7.valid = true := by
  decide +kernel

private def row6 : CurveRow := ⟨3150092850633635734931425385046364904938993417229495320878584865582393903663435728204324359039799514827522655025244589812343238596641638489455146084936983379841993025053370550993328814998483223287491919810589129423012512822059361339977673677385519274153869149498668558986392499405875418425546988009914034130597681851559219, 1891069601465815946463639471325393778742250585588754096215689248881806888705276695702617002183077558852317057674367605520252642832378955380470675252844272817845457128397842920835584300461823364757220994026490615786565673751697795712050098594129257946127741830218970957230553073924456072462988172592367838321230792632636522, 2601968604625122814917740653892137454907771369376082141109100168141427208177445426299661641649115899661632437704360986440708546185155572842805683659531432609044557635919730466558986681409677959087026908110006205284566165474270318209502692363589344519848154866071341617137769308400419257919418900073137001732863894845897505, 1507710501705945788431009554406570107428350104446439416458349609437849129879458941742026612603381672049287341899286492730202468212870836460583463426835698535864353184346323434614450572448623330495581546641624826133919471528879416668422273808151122495591601013098420357406652995649592789850929465213678173656052247291846881, 73428762761283764413686538487235555877570221795814689678709428958235492877144470092484325824321492252330107185327519431315085417644367987678029591307160464379176467552976096353138028720988483765150410349573418780764680120039460274534458436019267039002500700456495361821763537467488554486208373394838746886354398556227582, 981438231351172755930225070801460333777700762294545321055076538179134678502855878413706764090781534172848469758333560724957396537233744283576046304048149857346366238321433111581101331808745269813044913989858927552145753210525456796916877018178055392228805660905074108341237813629588832199813515354827472155452857755647276, row7.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid6 : row6.valid = true := by
  decide +kernel

private def row5 : CurveRow := ⟨68884887110010472089422156018632730874031291529048806410381791130675616870178976943196179533972396344864565767538381139536730237294289528450596221906719469428633319982853882625642805832026345787316089642536197635487665751380400318824706784536701326599140498392191485354213763914363904640472468616948896062044858865792718591655804139, 0, 24202751825887171790369145244604413403158386826417908000598834391149100645435476227040575124105726622634259127333160135421972912988588686291186686079292401017053217648223146373938199801518654570109463506799790847305522923269834624498586250178910793875186229209008176475908226510734060068219527278451656619033979634308372539103938388, 3983545591441970950151269924679891678374200948125515885927078564965639938706447632078942348125206355717090384352013862342582716592326697569092672666455128348515508790956934593311800036180717253810583781892020799491219067162078851656400750435463047439789973882803822471291952194923603048525344601776823297387521902407480450672586641, 33715880305104938646559465233770055817452950193771342326382109447221459009987286383676929556643491041808982835369478925183418794338415555918635091180885670121039448891324083966689172213120097549464393746374707293510573988948667484352159035265146959293225017093629471540063935054076093208922239561937190078135901361045043740381523281, 42907643849373238452283840615336424998674773757458431179067055877880474832634522418328978514058520242544750107442921190129079983753352835464351471563560859309500048960912136827249489337492923274917497020973629003068455303170803879342599330739275074456125405302976849770555748198751782283766481901637609059756251692567116985398187094, row6.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid5 : row5.valid = true := by
  decide +kernel

private def row4 : CurveRow := ⟨14302637995538584330398811676304732544105991091467932723793981674253309006372131161692765952818222625480574654879761614383150835899650629081725744150714070156936564861356661939164950505824188098893182599810914051428857993457736349019513623258384208194685405912160663879732644481245645367749669037154191997675058896970150175612020423859997, 65001711982057095168000, 13503617652103734846824103353986030587647544722196282485760189682567213468876899054853780602293745650839840912642237278589584064567598605136867547269081743836123312642805838805258938211152776101950091067603848745720409349822183408761844499855628360224934581937132780799847333185786716179777269079062594163348145656338108520253720888202252, 13561141796417352750931433890177127049396387905223572425115716407950324324349009056348061958251909727537543263598889518461555778654654243889481985139634876486977887089710170834442060329514719560641456671859047447158253614410801878745823389474339932203610288121972616360091397943458927781690028515813368430989667479138433563310016857759765, 2510858396272941715192961506506535912041217175912108939369064647142649563503937516013071049053306053480496873369215858209475256981160648250568349786950191106844891043316144919704087398308551609675738032642696509017422593641688067174533841626440975394857777508267512456015255386027252645699646456051919215867968933736316936860414448054662, 11845423526503814160156190655689527324225895118203972937467549831328314478069097954372872249203432578910431879716486148888560642431113205726467115836470470785876619223797665395317791524260369449414338885387052217397817477417781335124760011922486090102377605526253518002899323372890136138391075574849963972024362198898235152547084737285834, row5.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid4 : row4.valid = true := by
  decide +kernel

private def row3 : CurveRow := ⟨8181108933448070236988120278846307015228626904319657518010157517672892751644859024488262125012023341774888702591223643427162278134600159834747125654208448129767715100696127598623535970402977211724593504094818643099808380010047269668629952858394779409074780824403906696872407630235940227670404702698506586613460701779170743506330559571804341, 2888746756341918781018883988581951632881262372269223747175746874475046455285725450925199115811087561923925787597697511862992831850359924097391516315673805462435557568987194361150447948132808741579599278429001505505616057835725240306101973463113451531467234193276645718461908970671414730070021781883419299268009005979922407519970809996581323, 372985679478765079724807085502842679852833362080980119277657321077963611050247113426566407438608387142771203829327646653025514308061875127611104270874565948267070879889672484498707981139511583777875179509101346454577579077928385351258023663803218360688532196044639645353538775883497007273216646033338788506861787430762381997253518602930099, 849695032879596800881749581084841460773946390113079610585328834135669138871732021742419104272435778725405036733476562027268565700862970405122481827959456627098068832143068986184374423846670093152461208966376152209622697623623296323612601042633359417245647860637192432302840363986950660303993536048480507397171436910159244334865070307105358, 4007629374928951188194632647182901775592013023120180845105701843698121917403062219044049011919617602062311778299014241287499226608374119966871704319776599427038588227714049064252227004532780599121672062281762998432126348061710050799895313473026019198278021374712602195475061037807739595088957006506627885903645645815990980426021665934350516, 6093359639958047768699976397727118569937880447939690818673332332046502137664953130796491804089484064617344185327636144413876625573344727120418828419568177551608682798834897300594644158740276586661302556451174232149572973572992374279437605470922657487250352528216978811372155817664046663891971862121019842019085480211637534111973616834847368, row4.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid3 : row3.valid = true := by
  decide +kernel

private def row2 : CurveRow := ⟨32405372485387806208709944424510222087320591168010163428838233927502328189265286595998006277172624456770334150963836851614989783691151233105433364716319663042009919513857350659325925709886565287343652680960313953058700878500022256844245199031830774241459875547185463314545635575445639904207112596200206605036396990802370980664435376543193488983, 24304704804246987426431259198737606767996080640524239935635306641504316408012338006712779681829775532469004574349357135466545615277932191269190904124185619437013492891715946924893746152529719457917979795345104150666979075478189102528421353118937197252435226027538890179214158233469825629154089309693367944999837448905582575490543702443776688414, 25912271056556024114229810127968413217328426997210825774147292126470002508552768570121232544015437874396242964958510539797586912320863874174170381214193898351248517276495389889542622520701718084422826296870608354993896491322439012145713115710061147242792169810092682205289272888483351646165060907026061005315147289108543185830467959444043217723, 1191142778934409181706395401597762575323519603137358718899708177686953504939615257677491531529375110330608644500944758953630651902305861536479616730586330505365346905251995796724270594812908132846435026608419746003650740726493413226923978530525185138952054875715457975603253192689745003831490115196069998699430381688708008150111894715011453218, 24637562457190145395627860750441211907951603534489281039625610141764797017242203918307696271377546068231320315557398049960515605638882514581141707579067422073409162914102959473099735904356043641443365130903155353712101110220598362339351960473694322658582606957280752408101813813779254661051482309415799882959538060109909032296204396059734718108, 16975733330012563364704199166997871629716851425768123153164070604255241653320555663618886684881184244247418281420555799896752600878824033225563377567801111862439501082426266258893098942990962937625169627732737670410772554158634683901518922489655850062251849962270500740308646620073640020858411944703319840303225935972517561969314578263011055630, row3.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid2 : row2.valid = true := by
  decide +kernel

private def row1 : CurveRow := ⟨272005339775030430828442524075845877265176231471992510397572041196680455265824504620810653452165342837926485072792619002513957473572361033858965470450132726203773115823543604703829428810621077833291888715928102942856109846741022029886480138720309587091812126703932586321767161899792295318435556880143256214959815628912783972417205776549215697700414985333, 31865440770913413830296589496099039059008942347538462311106397103500599708519884162459685464708416270787478887322336248080650883040389511057817117583569303246496348635907118025872138186458790518417308973257962342276409350509769972653687665309907264801136478302322909230644190439431832654695780434024293444143891507138395955945203739781222834188107291273, 228773948458551585556254460675022954488719032671216030765416011589587046446734612688473035173339466068757721320783072620160271767438357609220538502641189002492200099963128953165005644250996861647214352881456490766151140346119184292344064049268583916803078299697383884033633872488819469864175887360950283250650813618823491659302586105444839363631002329635, 233495878755932764990632259276569496788303456102979920159813819342220742045137944338554656899927417591088340464997558705784369369806019326420717625419514146134056424686003692878620158981998998066385168811529932831439091216747041820590765702523640247883592791306131884728735497186539533540846474564425686486968254375653647747985210196771833626438456348194, 41448103173490939270972676810043918894291161616215259434665003533621490050686749509287032529936053177509904565386718605304287406705672507099097692346290097442305607383349547364993046670793143557188719360796342884011351877074550998976981874509693024356455550454156771195248937921855405627313505510607782250471057339733650568604130402264515235901944402016, 36665213092042878417064668921290295580127718881340594255946135526347252191766890763406910143892807300221520546542283735121219301634360458037160611181396634055061665653559401039121120555984000556082046370471394558768439369610377497698452320005180463873238770063791656938247857553683634435643328621180930275077162112034666371548989318171312455995243829601, row2.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid1 : row1.valid = true := by
  decide +kernel

private def row0 : CurveRow := ⟨282107567413424138126415916172126379762973487029431335677677351999909735485304760228208386658075380503123901137419658654328175448732740174233462536318627304974901304879611754592414595424584583150083556383441822125774367707434853485934879928582766044524301250981714886307259655582231779422981992816273782776725286301634910009626255625507945094118006966534738195488959, 31496359736843293651844238301153274195694749690246855367350981573951549002919629626343088244444079581288398983965569845534859697194251088221630342345515640232173692706992756642080808774639535907443722700058763595939804333530494198477038238816571875305038607215573498519455198862836779561437670592291077422937514667111359288144165579199257419274212618502632912420032, 275058888309472653047655324302747584114114927823014608601159846753900661442135515423887726022118808752565934297743975276181637872527633396888562233083998964017029843775795846509410160891374928634334496338696303475521073905214770389614633811780447325464356687190391776816017997261183809548464958232945426413946441817767150640852280873723165917117736777270572711598351, 102576152063295290423588588476482637348838938929745478640004312874316681598672511217713555167151437329547692853533554940582822699471939932649498030424736039721231408989064303427740525856809973954562206256162625532208514406962505259733313463397037231531396817571024280378567671366226258615112420376849118367616420886850115883198664669132188021234315239747845691809187, 110323397743770275194176540651463690499359717896037853560343182090592151101500805824067366908980878309081759549137486627397504473935531277048462982463050691928040491154088306251662813607525492772674313548018699588964876099343766463819763633300085395992815813530041312663839364143184395166229071121664223310779019267457125481025294586499645699341379085247244739266109, 32142917377114573002686693935512979687797785286417891452120838718986657198381235218892675076860240786237336971212057819668774403545188276109737136922032920679010160515876418397604845395183307975812565560146621895906872321252150838865093912442356985331518998831376009489356439470113200618738670258508728920571905644243097643805003540060319592459294587520038291409348, row1.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid0 : row0.valid = true := by
  decide +kernel

private theorem prime55 : row55.n.Prime := row55.prime (Pratt.sound 64 c56030426722607261 (by decide +kernel)) valid55

private theorem prime54 : row54.n.Prime := row54.prime prime55 valid54

private theorem prime53 : row53.n.Prime := row53.prime prime54 valid53

private theorem prime52 : row52.n.Prime := row52.prime prime53 valid52

private theorem prime51 : row51.n.Prime := row51.prime prime52 valid51

private theorem prime50 : row50.n.Prime := row50.prime prime51 valid50

private theorem prime49 : row49.n.Prime := row49.prime prime50 valid49

private theorem prime48 : row48.n.Prime := row48.prime prime49 valid48

private theorem prime47 : row47.n.Prime := row47.prime prime48 valid47

private theorem prime46 : row46.n.Prime := row46.prime prime47 valid46

private theorem prime45 : row45.n.Prime := row45.prime prime46 valid45

private theorem prime44 : row44.n.Prime := row44.prime prime45 valid44

private theorem prime43 : row43.n.Prime := row43.prime prime44 valid43

private theorem prime42 : row42.n.Prime := row42.prime prime43 valid42

private theorem prime41 : row41.n.Prime := row41.prime prime42 valid41

private theorem prime40 : row40.n.Prime := row40.prime prime41 valid40

private theorem prime39 : row39.n.Prime := row39.prime prime40 valid39

private theorem prime38 : row38.n.Prime := row38.prime prime39 valid38

private theorem prime37 : row37.n.Prime := row37.prime prime38 valid37

private theorem prime36 : row36.n.Prime := row36.prime prime37 valid36

private theorem prime35 : row35.n.Prime := row35.prime prime36 valid35

private theorem prime34 : row34.n.Prime := row34.prime prime35 valid34

private theorem prime33 : row33.n.Prime := row33.prime prime34 valid33

private theorem prime32 : row32.n.Prime := row32.prime prime33 valid32

private theorem prime31 : row31.n.Prime := row31.prime prime32 valid31

private theorem prime30 : row30.n.Prime := row30.prime prime31 valid30

private theorem prime29 : row29.n.Prime := row29.prime prime30 valid29

private theorem prime28 : row28.n.Prime := row28.prime prime29 valid28

private theorem prime27 : row27.n.Prime := row27.prime prime28 valid27

private theorem prime26 : row26.n.Prime := row26.prime prime27 valid26

private theorem prime25 : row25.n.Prime := row25.prime prime26 valid25

private theorem prime24 : row24.n.Prime := row24.prime prime25 valid24

private theorem prime23 : row23.n.Prime := row23.prime prime24 valid23

private theorem prime22 : row22.n.Prime := row22.prime prime23 valid22

private theorem prime21 : row21.n.Prime := row21.prime prime22 valid21

private theorem prime20 : row20.n.Prime := row20.prime prime21 valid20

private theorem prime19 : row19.n.Prime := row19.prime prime20 valid19

private theorem prime18 : row18.n.Prime := row18.prime prime19 valid18

private theorem prime17 : row17.n.Prime := row17.prime prime18 valid17

private theorem prime16 : row16.n.Prime := row16.prime prime17 valid16

private theorem prime15 : row15.n.Prime := row15.prime prime16 valid15

private theorem prime14 : row14.n.Prime := row14.prime prime15 valid14

private theorem prime13 : row13.n.Prime := row13.prime prime14 valid13

private theorem prime12 : row12.n.Prime := row12.prime prime13 valid12

private theorem prime11 : row11.n.Prime := row11.prime prime12 valid11

private theorem prime10 : row10.n.Prime := row10.prime prime11 valid10

private theorem prime9 : row9.n.Prime := row9.prime prime10 valid9

private theorem prime8 : row8.n.Prime := row8.prime prime9 valid8

private theorem prime7 : row7.n.Prime := row7.prime prime8 valid7

private theorem prime6 : row6.n.Prime := row6.prime prime7 valid6

private theorem prime5 : row5.n.Prime := row5.prime prime6 valid5

private theorem prime4 : row4.n.Prime := row4.prime prime5 valid4

private theorem prime3 : row3.n.Prime := row3.prime prime4 valid3

private theorem prime2 : row2.n.Prime := row2.prime prime3 valid2

private theorem prime1 : row1.n.Prime := row1.prime prime2 valid1

private theorem prime0 : row0.n.Prime := row0.prime prime1 valid0

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem ellipticCase14563 : 0 < OeisA231577.a 14563 :=
  OMA.R_OeisA231577_conjecture_R1.pos_of 14563 1214 (by decide) (by decide) prime0

end OMA.A231577Witness14563

namespace OMA.A231577Witness14576

private def row5 : CurveRow := ⟨22306638038796357888721, 0, 7841257693520912215027, 17900661785594327003726, 14832154717085631469131, 7668211760513671981090, 399546683611⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid5 : row5.valid = true := by
  decide +kernel

private def row4 : CurveRow := ⟨1450581283592801475201533062733802255480557, 393794420559170398970337987538999579195533, 0, 63386751093966230805069402551806522571986, 817099727590485253764437468291773680672248, 1186384567834393706143734293935101586409301, row5.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid4 : row4.valid = true := by
  decide +kernel

private def row3 : CurveRow := ⟨81604328321159042946812332945349842300064915558497249, 1, 0, 2051420758940633103979075807613494512286461616306192, 45336249031691136724793766406136519484987595057330670, 61203246240869282210109249709012381725048686668872937, row4.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid3 : row3.valid = true := by
  decide +kernel

private def row2 : CurveRow := ⟨10562744622028499940462794288119055545789269727230251138150188177, 0, 1, 6775594238341861109452743990564101816699346943018430450914880879, 2897863955924436396152235840740434017295042449472829743466190984, 10171531858249666609334542647818349784834111589184686281181662689, row3.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid2 : row2.valid = true := by
  decide +kernel

private def row1 : CurveRow := ⟨274663048406607083951854039873959825527124466029950458363789871441531, 274663048406607083951854039873959825527124466029948110085834312017531, 274663048406607083951854039873959825527123080956548382277284038993531, 183785910140413322448126104760181272343543287642217923363344960961659, 120998943210785425007958876796065816813662304645105209742184404959218, 15000872512509752724317991461939194319191314110952480631426502611671, row2.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid1 : row1.valid = true := by
  decide +kernel

private def row0 : CurveRow := ⟨57896044618658097711785492504343953926634992332820282019728792003956667372649, 57896044618658097711785492504343953926634992332820282019726443726001107948649, 57896044618658097711785492504343953926634992332818896946326715917450834924649, 34515735423328774641923511996288059409419136504500829740821035333167248769452, 37043468182492426871454249178291675294595668806329919141840126761125920885967, 56755587339911486472394787040174119397507073257955980519001921266818390542493, row1.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid0 : row0.valid = true := by
  decide +kernel

private theorem prime5 : row5.n.Prime := row5.prime (Pratt.sound 64 c399546683611 (by decide +kernel)) valid5

private theorem prime4 : row4.n.Prime := row4.prime prime5 valid4

private theorem prime3 : row3.n.Prime := row3.prime prime4 valid3

private theorem prime2 : row2.n.Prime := row2.prime prime3 valid2

private theorem prime1 : row1.n.Prime := row1.prime prime2 valid1

private theorem prime0 : row0.n.Prime := row0.prime prime1 valid0

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem ellipticCase14576 : 0 < OeisA231577.a 14576 :=
  OMA.R_OeisA231577_conjecture_R1.pos_of 14576 255 (by decide) (by decide) prime0

end OMA.A231577Witness14576

namespace OMA.A231577Witness14948

private def row13 : CurveRow := ⟨36490704714832172172679889707, 0, 7439364942641492031480929973, 14131006020907864841185689075, 12115181107424504228709407392, 3776528991965298989207721355, 13340355871525981⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid13 : row13.valid = true := by
  decide +kernel

private def row12 : CurveRow := ⟨2736211404351911989893361132567290304171, 0, 951709772420025949343559910729012814773, 2293291229847199380825045608219169331043, 306564237496369563805679165910957962134, 1833137970912924560971222970068796327601, row13.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid12 : row12.valid = true := by
  decide +kernel

private def row11 : CurveRow := ⟨455296296455074593432784268145342412472653776241, 0, 1, 92634717298163374787072916022656585580152519950, 127488890716193619079755428715301006887803838095, 236079561124853492891073324223510880541376032125, row12.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid11 : row11.valid = true := by
  decide +kernel

private def row10 : CurveRow := ⟨20759935234224759936555798194495429372242997887227257907722758757, 20759935234224759936555798194495429372242997887227257907671090882, 20759935234224759936555798194495429372242997887227257731948648007, 228012035529396418716997708240776881496566484187769246549125680, 13002841483827283585317590012564491581473583790375074313673777307, 17288801104294403270354696388890848940844544953384721426510250032, row11.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid10 : row10.valid = true := by
  decide +kernel

private def row9 : CurveRow := ⟨3000177510920937030789911653170282664183549337277863448524551195001078101, 3000177510920937030789911653170282664183549337277863448524551195001078100, 0, 244389210422762516208781407379581479721636443201040202581238549490449213, 918352164255417655154959244121060341667159375554229358141193262259884557, 750044377730234257697477913292570666045887334319465862131137798750269525, row10.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid9 : row9.valid = true := by
  decide +kernel

private def row8 : CurveRow := ⟨324193181475094613673096273418274404127484699011643731039871323839030795516193, 201913000828047615008959566372558106569170411149521013844829838627329064545335, 0, 56094234895524824833504434268881517825805982456844203145500667641525599305538, 42283193870744794458006755835290543074604627560966741276315503826459108394347, 113017917474233402137899866357515870264586905541876016805641249911748412293357, row9.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid8 : row8.valid = true := by
  decide +kernel

private def row7 : CurveRow := ⟨14548169018694870788580195269645063885220813984775749475946362901897360532504142273, 3569904253041193538255575131108666958948034940782020038054372949653323954888409273, 368874707808568569517206651439208678177873796858936813289690678643260578979710728, 13700500902574696268625808714968659406160457170656573575878672846909111650506768683, 9338325822466476262557971354409756337334364255091714586728937350564772548095518100, 14014426221390931701383359604523354237955084155316899032024680701209874696732979124, row8.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid7 : row7.valid = true := by
  decide +kernel

private def row6 : CurveRow := ⟨95543790695066881365629460215819689010438025385833341155050260617133324365888121909373917, 4472861807638781557730950416847262506240107037025375018623139180305653137461138016619757, 0, 8936284005812377403162517220024076449579495782020010909876728941694469244742300024620811, 45346181276554257804718994583600572033666958962313333959657642532508916561335730920179815, 72776058473209856413654832766076582384388545798631349620943480257926406558781375936185377, row7.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid6 : row6.valid = true := by
  decide +kernel

private def row5 : CurveRow := ⟨865722287488001012053968539015542202123578947969004949241193378564525666078032929078820456269, 2348277955559424000, 342408533558204338398987164841851358201502805296262768008468329376629161741043951424815945384, 658537925478317708155454091504630865233721410112824864827312830937734423645502476185082082321, 826229367852647444514734045517907937526478821484761633160427771720956844333613300736507980866, 341289849317026454922390087426989275398003127634215877392743445889082179910932465814576161100, row6.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid5 : row5.valid = true := by
  decide +kernel

private def row4 : CurveRow := ⟨396015327925126942313177966391809192816492297567363460922365727689077755445133986367589291327770306641, 181115583771797466499505959680141296430155722511708171254643335655785936724820655407968676909868357592, 2151286424041868326291490463768123422857469563748286025098737907238617378915849903899659001335765502, 8563033573292763647907556736883253850074633636872955350407209783022666251456908056137068543379773347, 229640347196776768917045271966182580450258847035049231251424955144804526472825445391550904603494729837, 344223580776829739817201252570136585644519911522620525505435715798664728723292765561013002827265186647, row5.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid4 : row4.valid = true := by
  decide +kernel

private def row3 : CurveRow := ⟨514819926302665025007131356309351950661439986837572539111368127394988962533340079667889545920959826495517, 1, 0, 341727248822206928017762160055982778325581165332245988297409778491279159092332867725949605121231117214633, 93839500335684213911891915559888355485361186990319999401798527287346494301863993967613798403536208140716, 386114944726998768755348517232013962996079990128179404333526095546241721900005059750917159440719869871638, row4.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid3 : row3.valid = true := by
  decide +kernel

private def row2 : CurveRow := ⟨15706126311641704582917563418285709310779211118440663031086546673639356939196697775810811611569518956499498733, 15706126311641704582917563418285709310779211118440663031086546673639356939196697775810811611569518956447830858, 15706126311641704582917563418285709310779211118440663031086546673639356939196697775810811611569518780725387983, 10192876419288926051831520750074513113509497748655104150422882735016233061769068584666053521470599761760497362, 10319451160251255973189987308601033934247494835059506591497511857418058107663625918123412931893723232251190033, 13637683327728197905061368892924084854338721548301515440696470230045524868890589241250130233594263558654081353, row3.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid2 : row2.valid = true := by
  decide +kernel

private def row1 : CurveRow := ⟨250968192333722797530439745860787349076941014461563354572891060518659039907978607593010866445839086208314662601403, 0, 153219472642022163433792749531314295717756843344796981068871668846674405357198219269993546306380313788607157696588, 221679212452173517408400261548819076749446963930185922454802420235716395008688707505403122743073489112678835092698, 74090234624822530558097065143833440739250050061791090082623957659972029448800251788400864448522295756331197540895, 91796092572650535311858538312506983881284845110136963906070512613342230608699797208317763761349676063083015395937, row2.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid1 : row1.valid = true := by
  decide +kernel

private def row0 : CurveRow := ⟨315216049571155833698232320801148910440637914163723573343586347233965774171977684891314130039079325126453024028473169, 143889660080891886752711645859344697718335134939845176726997014613574424465275666735663733383468316316099923119288147, 155910575527566107189088054979974397909263516172658655901777086713888442719932198345822504954943264812399761794516227, 161400245524724605631869163649037010570609488780415715166372066802135561958680273083181084262168288412148032062792256, 171709295199312156716345315429240682666590456699699010350511956212647140451077979738523502671266719502541108428046245, 243506427619604473950888855857641406334290075797274624481370934132005691512764560310127371907430645485843793118353871, row1.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid0 : row0.valid = true := by
  decide +kernel

private theorem prime13 : row13.n.Prime := row13.prime (Pratt.sound 64 c13340355871525981 (by decide +kernel)) valid13

private theorem prime12 : row12.n.Prime := row12.prime prime13 valid12

private theorem prime11 : row11.n.Prime := row11.prime prime12 valid11

private theorem prime10 : row10.n.Prime := row10.prime prime11 valid10

private theorem prime9 : row9.n.Prime := row9.prime prime10 valid9

private theorem prime8 : row8.n.Prime := row8.prime prime9 valid8

private theorem prime7 : row7.n.Prime := row7.prime prime8 valid7

private theorem prime6 : row6.n.Prime := row6.prime prime7 valid6

private theorem prime5 : row5.n.Prime := row5.prime prime6 valid5

private theorem prime4 : row4.n.Prime := row4.prime prime5 valid4

private theorem prime3 : row3.n.Prime := row3.prime prime4 valid3

private theorem prime2 : row2.n.Prime := row2.prime prime3 valid2

private theorem prime1 : row1.n.Prime := row1.prime prime2 valid1

private theorem prime0 : row0.n.Prime := row0.prime prime1 valid0

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem ellipticCase14948 : 0 < OeisA231577.a 14948 :=
  OMA.R_OeisA231577_conjecture_R1.pos_of 14948 387 (by decide) (by decide) prime0

end OMA.A231577Witness14948

namespace OMA.A231577Witness15376

private def row1 : CurveRow := ⟨254568874166343923694756257, 150179980983506744319708810, 0, 228225647901354170492215556, 49292595115836853790945036, 233938889916211804977416456, 8250880585060018517⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid1 : row1.valid = true := by
  decide +kernel

private def row0 : CurveRow := ⟨20769187434139310514121985433352337, 4864285656483678005095994212157009, 0, 3870761207189291722588491326506166, 1381657891955440665026104878798196, 4333759732118119734236949016259550, row1.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid0 : row0.valid = true := by
  decide +kernel

private theorem prime1 : row1.n.Prime := row1.prime (Pratt.sound 64 c8250880585060018517 (by decide +kernel)) valid1

private theorem prime0 : row0.n.Prime := row0.prime prime1 valid0

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem ellipticCase15376 : 0 < OeisA231577.a 15376 :=
  OMA.R_OeisA231577_conjecture_R1.pos_of 15376 114 (by decide) (by decide) prime0

end OMA.A231577Witness15376

namespace OMA.A231577Witness15528

private def row23 : CurveRow := ⟨86083945518870139155208239370033, 0, 1, 52984840148884262487141883977991, 70996125103991670172885849315838, 82895651240393467334644971245217, 72878183689270627⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid23 : row23.valid = true := by
  decide +kernel

private def row22 : CurveRow := ⟨1961760388835021489954964742197485541038329, 0, 626747206535673862212176994850859704777743, 131208517426196218835136723823245142111101, 1595333000293708974052646317440708472929882, 936457198576339909453397399997048255582844, row23.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid22 : row22.valid = true := by
  decide +kernel

private def row21 : CurveRow := ⟨798218401471001481509953957796529236424431760179945397956563, 0, 333405286984324485333270348724118429325222417175287181141069, 259897946323761808227299241547220738615245762027486161973848, 220103385803508052210792850357488506140110671617915118038636, 548023268931728233445829202087694777240811018545923285931840, row22.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid21 : row21.valid = true := by
  decide +kernel

private def row20 : CurveRow := ⟨34427469364184064646099140061899937387098913835677912534848152092357, 0, 1, 23934885278677797543109278976702778835140644744425937877514115869988, 19314627287772086749972775055312173524607734597633497488810564891577, 25501829158654862700814177823629583249702899137539194470257890438783, row21.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid20 : row20.valid = true := by
  decide +kernel

private def row19 : CurveRow := ⟨21898754379913968245512608350357212951585474314251121656915531198931449918174181856333021, 1, 0, 12919754212049071968298962498522648952213156611230930371866936043134277954426273487320596, 6439004393300768261104883024986178894509252878234604734100269269561228253639620145857837, 16424065784935476184134456262767909713689105735688341242686648399198587438630636392249766, row20.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid19 : row19.valid = true := by
  decide +kernel

private def row18 : CurveRow := ⟨17774145891211552240438554080175782249367301812392352557020197090541073003747604216727916609569, 0, 17626327405688048185277007315213535533092931369442102027775704249826360414471095267309081684614, 16178521310720925526008595266460885209393050286329760996929027573196795659347344758515386976517, 3622693575431775715688369736317466730665392574208464201148339785099977002672794119793211156650, 15262065167068256189245257142826849631225439314995994033513486180374438530807887204416322865019, row19.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid18 : row18.valid = true := by
  decide +kernel

private def row17 : CurveRow := ⟨58502663277018290857003325052838330477938957052340075016500566772001282261410802992120950399149592564081, 11452480119968848613609832644025593791245365960528146882969471186227125694697609726946360087008109234218, 8558065118301589730996405088207133880247757408666618174968360582381875074538822847765874156026478795905, 28719032620579663452088093685091998777133981946344415272945406770335764616521492236418108369079028514492, 46772764208875997560018687737369172145502603310254239065132456229334223600040154064718301755609912995107, 10600904002368735034447311039229444218910277678148480607105712385348588750287708220628981874053995394199, row18.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid17 : row17.valid = true := by
  decide +kernel

private def row16 : CurveRow := ⟨7498386333266974763401190790704804118064222923076029864032694021141393439878743060907002066429286859230284937427, 7498386333266974763401190790704804118064222923076029864032694021141393439878743060907002001427574877173189769427, 6378745995050415640528904257536000, 6942690662318089985219958314094306149856158063419281577282569384098180218478373639517181541731227484348992665178, 7482985492380708583199197158009166692866727145522297676137233113790494316071436180356237401791884643105143557219, 2312757937780997050216165284372705260003933076426283243356175011979997552301427659257318850476226293318057503590, row17.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid16 : row16.valid = true := by
  decide +kernel

private def row15 : CurveRow := ⟨683735444173926896289371731509494886538880378926622147785306796483639633525797778557806467759865692251440544082469947878642769137, 0, 586510484822487144717993848450730914887251793092319982333119021072906070340661572818961718444986078362107059508792563083922897132, 320486542497768601494018400032730629571171071724255847449689783920389789442354649585118684321559267976297741103414494285610323346, 673146227030115680902694055212973998565889936894939756203899183980225909058043646330321578556492506303013511934887725571746700771, 124175502252525686907349079572691444761831081582920030480907186585839677581709131918975561920627941646198436742273270933255747558, row16.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid15 : row15.valid = true := by
  decide +kernel

private def row14 : CurveRow := ⟨509382905909575537735581939974573690471465882300333500100053563378937507824345652844080400756341574372301077318720378562716362760507, 509382905909575537735581939974573690471465882300333500100053563378937507824345652844080400756341574372301077318720378560363502919995, 509382905909575537735581939974573690471465882300333500100053563378937507824345652844080400756341574372301077318718988079019256340795, 2514613127329516966244094381290306634951948591158994990814123578121898111582820151250694846623914307762743969814796153304531439675, 320639773640555621470633614030010727977954608589657002903105478313525199073076189048507902671921748037969947154880536596272356673736, 257694396537548223579162145111127049935404631029028299873901405394176959705667051022456346135538303369897778555174515257047226527902, row15.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid14 : row14.valid = true := by
  decide +kernel

private def row13 : CurveRow := ⟨9859770974148374721757623722217306513469667414105625056110195305908543629802839540301599319274249156669641218933887784801221575372657211625993, 9859770974148374721757623722217306513469667414105625056110195305908543629802839540301599319274249156669641218933887784801221575372657061097993, 629407744000, 3079923060587849203149941799527393482706197859545930641315594904023045984840589708483954492287022477745907183542134992681460540230672743896810, 9725733947551704410044647004895114388797448406340757061728008292992680930236301794376852960673805895307740844938633143819156248385678501617479, 9627633501399309613071669090167452363041516850926404883590433842054692480531759658327696899669651541980637401881641439265426741409304483722395, row14.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid13 : row13.valid = true := by
  decide +kernel

private def row12 : CurveRow := ⟨3866082496063607902072793359743314073100453163114508030723684864399976886289279176675621274471015132010151915867916901579308176117912273056719918882259, 0, 3866082496063607902072793359743314073100453163114508030723684864399976886289279176675621274471015132010151915867916901579308176117912273056719918882258, 1252407147641973843017297567665612249766483187483346483226524999048651799333497283112468570763481431213106463406602290354188838466033683923444434682734, 3778762807610522280232169851800738271424056412819587854877451275525934294925173818437796032971767649148298813811519137814398300517519663421719872841308, 2004635368329278171445152112459496186052086825318633793708577337096284311409255869387359179355341179560819511931512467485567202431510067510891809790801, row13.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid12 : row12.valid = true := by
  decide +kernel

private def row11 : CurveRow := ⟨1441212699763292023755465465037864779651648472041562678182226211779785968384425930844233098114028662154501648083222279622827281701859058067417762616542307467451, 508516047975175732192514534551831346549997161744002725379396311517680028278011086502283333572855882073408176995644278664802257501647906427745819010414440467946, 1014700840974095208785406521601632793723616161782463736551759901994159411657981274817213385033018380068887423431912270989554907235730727447597843291354992277309, 784774341445785459720707662418926308255936307683369202828542988608906488755599645513853334139141011201688681776124121373317734323572922368579696715422871267075, 855252944709067330273755296396660884859452364446994654662450757630206130744658364985374845333738528124543422552198732317112824890902097077882246376119369879673, 18166707402685533632683347751483113412429174733644681802012835441824763778279935871208180785641107219413823018084063782112223491929571157570110511324411532263, row12.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid11 : row11.valid = true := by
  decide +kernel

private def row10 : CurveRow := ⟨210417054165440635468297957895528257829140676918068151014605026919848751384126186130668576258179145854168949826344387310258649763228422839071417808311038907790123, 210417054165440635468297957895528257829140676918068151014605026919848751384126186130668576258179145854168949826344387310258649763228422839071417808311038757262123, 210417054165440635468297957895528257829140676918068151014605026919848751384126186130668576258179145854168949826344387310258649763228422839071417808310409500046123, 145318517932739843882982745579716845200687462350307705887877038544112313636225928182922670780574850261177165403035735213374207886225509408817477160589659337015090, 13308090606844855693119865218924442967682836167221202144038335629224415776609004167575377192771598891131321888368849417805981109749115629198487460772312516372894, 129641628024958074655724270114887249255453096060152256999025383802236329133928900401504091640284999193331615290794554088152182190792255240616133621647026935902559, row11.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid10 : row10.valid = true := by
  decide +kernel

private def row9 : CurveRow := ⟨177591993715631896335243476463825849607794731318849519456326642720352346168202501107911685147161039583008077249144403563121140519105914541838264938431678137179935427, 0, 177591993715631896335243476463825849607794731318849519456326642720352346168202501107911685147161039583008077249144403563121140519105914541838264938431678137179935426, 44112042073798614397487445600111222703207082410630745289837414514955038849333092260122924737164171171504367885454633903304256798069194453492028982736955649890768112, 39260571779299095232107176673098296153833403190933349336539489586374032841973557281800265846858468754091689141488285690283535633951087717034331847075535448280103356, 72352293735998179988432527448225346136508964611383137556281224811995400290749167118038093948843386496781068508910682933123427618895002220748922752694387389221455174, row10.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid9 : row9.valid = true := by
  decide +kernel

private def row8 : CurveRow := ⟨23430488398942008480518607867554980929331572460612546303404398872179839943056319063874555861795294771425932610406007914859746654655052592178306554808563835953463050090989032993, 9997573336576322269313431170559099457683622702427546680888909341702978300318591076429821295712556550995028034829825262093299949427946575065015066267099919263634378083400161212, 9765475379915000394909757143672374645155183273908084061149268032672443344688049696759848705087329669695119264014869064100874428648826900725119253026624884033584504389852238136, 2911060527479373033607150862068191384803750669144028238789207433215136363465638984379354450518483987942057849803757715563497924874719189773399997736058621349488683405032002566, 9105418660935238899604765170686236414389917267391911161144112227479706205160177967684017182957037134322591458440909905866842198840336830412134686364519311248071708277893496320, 17018492656549329913623452647377637603192152112772405950474544237820980944767307463783919646677464786573342425500992269402008144482785149943688687666110301820511807153006202182, row9.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid8 : row8.valid = true := by
  decide +kernel

private def row7 : CurveRow := ⟨46860976797884016961037215735109961858663144921225092606808797744359679886112638127749110464125236636280932421192143553683035564043780025107224138504785971494558262547414310849, 17244223039542584601275598821616247677394952688364289764141129683165108049147086120955469972164812493206411720259422394432489317159651578949071404908763699381194057892346834108, 0, 30101194561901857062245583443812567399418875715657405555407582671663718595874521783281534947915678794614564552383318510896770576017823193317242824447547046574707390800998720155, 6904704304416070479686438704909237377920981497422869614041370656208268956749786551071464825666928264651400292837253988930304209376456683079295460298574477233175096771113314428, 45756776144559450767083346357826134041932158441320582127953591682569420097188803343258827809170937708243954080156066971966636242206357192287495011226117525719496298703513353742, row8.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid7 : row7.valid = true := by
  decide +kernel

private def row6 : CurveRow := ⟨8724080496207710281834325363522569354569744796055261810255141072494367920905816806011832778812406727328339260328119220148302222152348459584374164955782985673975175963385868098654010559, 8724080496207710281834325363522569354569744796055261810255141072494367920905816806011832778812406727328339260328119220148302222152348459584374164955782985673975175961037590143094586559, 1385073402076086505832448000, 2478612935750914578139006684036792026523320422542339890126911547589270074609717644790763843409842714567788223752035321735476326529032949202619420975568311182813112067160232449996280552, 4689544421602191360707182286857374014579905531554650636498159486875505876540469161498242142112522771451204437192470867538077244264777154283581330995146691674273013944335503302057967144, 2420525723358585643434771630438119046347916368096229766619579247551592325461102542497458925257305337623306957909007893529219499514149595989807295527343469572849513625430469831472056316, row7.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid6 : row6.valid = true := by
  decide +kernel

private def row5 : CurveRow := ⟨1849025598456043500199497644379130866279628098159469102640260095070602781265468100088666944790541396523032921547304492154378053041715891498953508273321584059309534833392731931073822330382736199, 668031169922921609146045710955504240100797529572245323920218892356365270413930888860288366420942948938994972400649251966185967570954957658573343690892097867420479858587687172225990171262613022, 1122601413388258528925079529038568152707962921779444180070315108231612721707610655893884322969753132819452458736566609972649666323915555861916765856756219438905587649680197500810374938575601131, 1142496374843466813224321610474244589874740466844758607248024968868619204429401302916494559386804195225380708828451171686723557987588277409027588046330622551705853941842666271497162067459536730, 800115691110855863095274497946790832810231945015379447429332593815035670197323408858275025226037324350538231945087697387733517067042463151684744352064589949694799834582389369422490557354089379, 1022045690679677012020239308537849154746267638550495732433352403027445113073291174004023243705953538425685350553361123117719040856997353393203399888025455838195044071941843290108201810351225343, row6.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid5 : row5.valid = true := by
  decide +kernel

private def row4 : CurveRow := ⟨2004343748726351154216255446506977859047116858404864507262041943056533414891767420496114968152946800803461202481933711613952072229597985086513931976844898832370795336132452295226705405822570989459, 0, 2004343748726351154216255446506977859047116858404864507262041943056533414891767420496114968152946800803461202481933711613952072229597985086513931976844898832370795336132452295226705405822570989458, 1952418690755394109910519981006333458539630185174226935389734272131784921590103653516565399473331727417682423554370868572042384550133728870362380078025058196155217570135207016563995969625435691950, 1749553726658682518182496850925794047528801809854489160578180926023170857474494514555431467093126121846081964149737143311365653932232519661767332224623442651906975343619231555431040367710192361686, 1484699073130630484604633664079242858553419895114714449823734772634469196216124015182307383816997630224786075912543490084408942392294803767788097760625850986941329878616631329797559559868571103303, row5.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid4 : row4.valid = true := by
  decide +kernel

private def row3 : CurveRow := ⟨244782059736079631073369718813956518534682075460778500982608594784830271841988030940815391424273532571179484125786371630531310991504138588052485524147330611799850230497187391260150798368259467269517953719, 11445788833943608245695282603337448275749432427436344512774958895561449284096789717751798689658949591670002282054895765167714848727414326157106451039667515733564899937196289748845693800873828802285271934, 204363658492584663616589200668201183956430782730648564302193461085405606696140343799717378126447474513962886233773363220156585629627067708742689705447471650645783083655589434809913106843799225197648368215, 161453970333785972735309390360998286692130764326035862095239361259599775482166345415062870024487242499096057011663961723290890196993308278387627975578225499044711341852721207607862648760904154306826388783, 14364806707227355919266739384847251655053544757308569938743479963082595234758452326968725408305645539340602523378241092741264201467825530249505956049469515398365927544741583114451876723774571036691286527, 66916069609990609670870659373662444278550200346885742499186960712675275171543711089627347198006411633073859126841488610753678004311821044085962106208926922172889358052562285113317663164255229298787628388, row4.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid3 : row3.valid = true := by
  decide +kernel

private def row2 : CurveRow := ⟨1408575952528639303592359216585067768371519043520931784080519907242363256615192847658004446901753883910994894921187755904324216180127706389169974892666769303568447449025731608056193926440964557190117451672482106489390181973, 28750272836620972298014147264102067589644113219009743631684531495337254310543889273091897027644497610220136659306281633077569373147375981277512428775576918514149406799027387188227936762115765554343191814658695045330410059, 720040723655079187479497756786142921975288291718290983987965203039380175553638432638666559738534870682284210734004351345803353969695453026809462217230184717380210315759674337417636618581876533590936975234260450194007519847, 588234478750416419901036196184966448453743577462650606974951434281258407263634720471154897794998867943645908146394896245444809319932105283118664966741738510255858778908867446481072399123325399178005617955360689378058242856, 683356835329575583043801110917414761008462978493765631688270247170275281357546333466813369931119745466206703949455129546290757568910802053645847919560379471002929037774766727045042880500887885930234992766325807118671768045, 341463908652482097785887493667791254089092247517435523269332198464950995066754158778480137425126827708562756347860261206768837837434040720196261097421786707273307535600977545193032883464770122272486897425530227099846647155, row3.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid2 : row2.valid = true := by
  decide +kernel

private def row1 : CurveRow := ⟨4221502129728331992866300572105448101809442573432232556889318162005362680075732964431039327364556390081251700078701469717194187680560207090157266210026591681392024115125646464790728955658206233074803481812174790666192075630339, 4221502129728331992866300572105448101809442573432232556889318162005362680075732964431039327364556390081251700078701469717194187680560207090157266210026591681392024115125646464790728955658206233074803481812174790666188684535555, 77986137112576, 4181166090852965621359435088658886971511573608591867477315151142133047436472424548043640026063914422622661321439382734093314193425718752911841082352537261523707718778358283276922881679179383770220553737919275300096521187060306, 1361328511655452360077231703178367189015696585532100217339936947871515786711973146435502491730306960473156343301481430836602379364765493464101243054964394162310373641719700293203217323060399098463111437646467959429354018290607, 1724009471056398370279987657878820013933024654183280288634790633393016483970751910129055998636887392702059210257326723565330920285630972944093155414699841033040118952766489583211253314325141273043486008663444567794510343466445, row2.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid1 : row1.valid = true := by
  decide +kernel

private def row0 : CurveRow := ⟨12420144738405671481191835907700020442055088136933572889112416304208407621491015090647027270629171823603901845577048585649372640352918515131554298200329449113635639808166799244402122285052787558602103993549731750007142774830637354751, 8887189030752140803681408914318796047911323395593167089060471107523690112207828424514282117030929051916689333033718564503154245112931619900235832840121205038179582739370557192421430677072975313768670742914304733060469069038968139738, 4388878918544458379807484716598056994366795354996974331491477121816998238659218848684125097776746353214161720585483699311960198492637266183620129627345396165288355502760780883519909567796310207105669353941752502638498676131988839225, 12400123067585303825592003056157326252619224520069366855540556217774480651880973170454822251870810638216819390802708569468972174365064158061962860391575164091815203277864805292475395055658585999783644538089682332994615528579268232941, 10087729141694103025781843654483474819244574817241586514795964899362623977071310560545328322324598484618956766446914779094400545949382908275943739183273993800013510569727078572249928738004177462789218748986817171595212514577378746334, 7396163038792192529861106036652841486435757536466417318631833298609600582399672047582468611323768489903264060389114495876270619971339849125401570009020784739479124042485728960486964902345636522556704013728072398863602498941518271345, row1.n⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem valid0 : row0.valid = true := by
  decide +kernel

private theorem prime23 : row23.n.Prime := row23.prime (Pratt.sound 64 c72878183689270627 (by decide +kernel)) valid23

private theorem prime22 : row22.n.Prime := row22.prime prime23 valid22

private theorem prime21 : row21.n.Prime := row21.prime prime22 valid21

private theorem prime20 : row20.n.Prime := row20.prime prime21 valid20

private theorem prime19 : row19.n.Prime := row19.prime prime20 valid19

private theorem prime18 : row18.n.Prime := row18.prime prime19 valid18

private theorem prime17 : row17.n.Prime := row17.prime prime18 valid17

private theorem prime16 : row16.n.Prime := row16.prime prime17 valid16

private theorem prime15 : row15.n.Prime := row15.prime prime16 valid15

private theorem prime14 : row14.n.Prime := row14.prime prime15 valid14

private theorem prime13 : row13.n.Prime := row13.prime prime14 valid13

private theorem prime12 : row12.n.Prime := row12.prime prime13 valid12

private theorem prime11 : row11.n.Prime := row11.prime prime12 valid11

private theorem prime10 : row10.n.Prime := row10.prime prime11 valid10

private theorem prime9 : row9.n.Prime := row9.prime prime10 valid9

private theorem prime8 : row8.n.Prime := row8.prime prime9 valid8

private theorem prime7 : row7.n.Prime := row7.prime prime8 valid7

private theorem prime6 : row6.n.Prime := row6.prime prime7 valid6

private theorem prime5 : row5.n.Prime := row5.prime prime6 valid5

private theorem prime4 : row4.n.Prime := row4.prime prime5 valid4

private theorem prime3 : row3.n.Prime := row3.prime prime4 valid3

private theorem prime2 : row2.n.Prime := row2.prime prime3 valid2

private theorem prime1 : row1.n.Prime := row1.prime prime2 valid1

private theorem prime0 : row0.n.Prime := row0.prime prime1 valid0

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem ellipticCase15528 : 0 < OeisA231577.a 15528 :=
  OMA.R_OeisA231577_conjecture_R1.pos_of 15528 771 (by decide) (by decide) prime0

end OMA.A231577Witness15528

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem OMA.solution : OMA.R_OeisA231577_conjecture_R1_H1_R1_H2_R1.H3 := by
  intro n lo hi
  by_cases h14297 : n = 14297
  · subst n
    exact OMA.A231577Witness14297.prattChunk14297 14297 (by decide) (by decide)
  by_cases h14387 : n = 14387
  · subst n
    exact OMA.A231577Witness14387.ellipticCase14387
  by_cases h14403 : n = 14403
  · subst n
    exact OMA.A231577Witness14403.ellipticCase14403
  by_cases h14443 : n = 14443
  · subst n
    exact OMA.A231577Witness14443.ellipticCase14443
  by_cases h14563 : n = 14563
  · subst n
    exact OMA.A231577Witness14563.ellipticCase14563
  by_cases h14576 : n = 14576
  · subst n
    exact OMA.A231577Witness14576.ellipticCase14576
  by_cases h14948 : n = 14948
  · subst n
    exact OMA.A231577Witness14948.ellipticCase14948
  by_cases h15376 : n = 15376
  · subst n
    exact OMA.A231577Witness15376.ellipticCase15376
  by_cases h15528 : n = 15528
  · subst n
    exact OMA.A231577Witness15528.ellipticCase15528
  by_cases h14324 : n ≤ 14324
  · exact OMA.A231577Witness14245.prattChunk14245 n (by omega) h14324 h14297
  by_cases h14404 : n ≤ 14404
  · exact OMA.A231577Witness14325.prattChunk14325 n (by omega) h14404 h14387 h14403
  by_cases h14484 : n ≤ 14484
  · exact OMA.A231577Witness14405.prattChunk14405 n (by omega) h14484 h14443
  by_cases h14564 : n ≤ 14564
  · exact OMA.A231577Witness14485.prattChunk14485 n (by omega) h14564 h14563
  by_cases h14644 : n ≤ 14644
  · exact OMA.A231577Witness14565.prattChunk14565 n (by omega) h14644 h14576
  by_cases h14724 : n ≤ 14724
  · exact OMA.A231577Witness14645.prattChunk14645 n (by omega) h14724
  by_cases h14804 : n ≤ 14804
  · exact OMA.A231577Witness14725.prattChunk14725 n (by omega) h14804
  by_cases h14884 : n ≤ 14884
  · exact OMA.A231577Witness14805.prattChunk14805 n (by omega) h14884
  by_cases h14964 : n ≤ 14964
  · exact OMA.A231577Witness14885.prattChunk14885 n (by omega) h14964 h14948
  by_cases h15044 : n ≤ 15044
  · exact OMA.A231577Witness14965.prattChunk14965 n (by omega) h15044
  by_cases h15124 : n ≤ 15124
  · exact OMA.A231577Witness15045.prattChunk15045 n (by omega) h15124
  by_cases h15204 : n ≤ 15204
  · exact OMA.A231577Witness15125.prattChunk15125 n (by omega) h15204
  by_cases h15284 : n ≤ 15284
  · exact OMA.A231577Witness15205.prattChunk15205 n (by omega) h15284
  by_cases h15364 : n ≤ 15364
  · exact OMA.A231577Witness15285.prattChunk15285 n (by omega) h15364
  by_cases h15444 : n ≤ 15444
  · exact OMA.A231577Witness15365.prattChunk15365 n (by omega) h15444 h15376
  by_cases h15524 : n ≤ 15524
  · exact OMA.A231577Witness15445.prattChunk15445 n (by omega) h15524
  exact OMA.A231577Witness15525.prattChunk15525 n (by omega) hi h15528
