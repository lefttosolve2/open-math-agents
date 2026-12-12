import OMAReductions.R_oeis_a065069_R1_H2_R1


/-!
# Squarefree Fibonacci numbers at the eighteen remaining fully factored indices

The target and the Lucas certificate checker come from the A065069 reduction by
@laurilehtinen. FactorDB supplied candidate factors for the eighteen Fibonacci
numbers. PARI/GP 2.19.1 supplied elliptic primality certificates. The proofs
below check every product, distinctness condition, and primality certificate
in Lean. The sibling step concerns a separate list of thirteen indices.

Submission by @vincentkoc with OpenAI Codex.

The Jacobian verifier is adapted from @manolosake's A113889 proof, with the
original HexECPP and HexECPPTheory attribution below.

* https://oeis.org/A065069
* https://lefttosolve.com/p/oeis-a065069.R1.H2.R1.H2
* https://github.com/lefttosolve2/open-math-agents/blob/aa5c04e3b7157fb8f48a7d02108ef53bab61a587/reductions/oeis-a065069.R1.H2.R1.lean
* https://github.com/lefttosolve2/open-math-agents/pull/169663
* https://factordb.com/
* https://pari.math.u-bordeaux.fr/
-/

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

universe u

variable {α : Sort u}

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
namespace A065069Proof

open SquarefreeFibonacci.Certificates

private def primeFactors : List ℕ → Prop
  | [] => True
  | p :: ps => p.Prime ∧ primeFactors ps

private theorem ofPrimeFactors {ps : List ℕ} (h : primeFactors ps) :
    ∀ p ∈ ps, Nat.Prime p := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.1
    · exact ih h.2 q hq

/-- Recover the curve coefficient from its displayed point. -/
private def coefficientB (n a x y : ℕ) : ℕ :=
  (y * y + n - ((x * x * x + a * x) % n)) % n

/-- The extended Euclidean algorithm supplies the inverse checked by the verifier. -/
private def discInverse (n a b : ℕ) : ℕ :=
  ((Nat.gcdA ((4 * a * a * a + 27 * b * b) % n) n) % (n : ℤ)).toNat

private theorem elliptic (n a x y : ℕ) {q : ℕ} (hq : Nat.Prime q)
    (hc : let b := coefficientB n a x y
          FastJacobian.check n a b x y (discInverse n a b) q = true) : Nat.Prime n :=
  FastJacobian.checkPrime (a := a) (b := coefficientB n a x y) hq hc

/- Each block checks Lucas and elliptic certificates in increasing prime order.
   The conjunction exports exactly the primality facts used by later blocks or Fibonacci terms. -/

private theorem squarefree_fib_of_factors {n : ℕ} (ps : List ℕ) (hn : 0 < n)
    (hp : ps.prod = Nat.fib n) (hd : ps.Nodup) (h : ∀ p ∈ ps, Nat.Prime p) :
    Squarefree (Nat.fib n) :=
  (Nat.squarefree_iff_nodup_primeFactorsList (Nat.fib_pos.mpr hn).ne').2
    ((Nat.primeFactorsList_unique hp h).nodup_iff.mp hd)

end A065069Proof

open A065069Proof SquarefreeFibonacci.Certificates in
set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a065069_R1_H2_R1.H2 := by
  have block1 :
      Nat.Prime 3001 ∧ Nat.Prime 3023 ∧ Nat.Prime 3061 ∧ Nat.Prime 3067 ∧ Nat.Prime 3109 ∧ Nat.Prime 3119 ∧ Nat.Prime 3187 ∧ Nat.Prime 3203 ∧ Nat.Prime 3347 ∧ Nat.Prime 3527 ∧ Nat.Prime 3559 ∧ Nat.Prime 3571 ∧ Nat.Prime 3583 ∧ Nat.Prime 3613 ∧ Nat.Prime 3697 ∧ Nat.Prime 3701 ∧ Nat.Prime 3739 ∧ Nat.Prime 3821 ∧ Nat.Prime 3847 ∧ Nat.Prime 3853 ∧ Nat.Prime 3881 ∧ Nat.Prime 3889 ∧ Nat.Prime 3919 ∧ Nat.Prime 3923 ∧ Nat.Prime 4007 ∧ Nat.Prime 4019 ∧ Nat.Prime 4021 ∧ Nat.Prime 4057 ∧ Nat.Prime 4091 ∧ Nat.Prime 4099 ∧ Nat.Prime 4217 ∧ Nat.Prime 4261 := by
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small13 : Nat.Prime 13 := by norm_num
    have small17 : Nat.Prime 17 := by norm_num
    have small31 : Nat.Prime 31 := by norm_num
    have small37 : Nat.Prime 37 := by norm_num
    have small41 : Nat.Prime 41 := by norm_num
    have small43 : Nat.Prime 43 := by norm_num
    have small53 : Nat.Prime 53 := by norm_num
    have small59 : Nat.Prime 59 := by norm_num
    have small67 : Nat.Prime 67 := by norm_num
    have small71 : Nat.Prime 71 := by norm_num
    have small73 : Nat.Prime 73 := by norm_num
    have small89 : Nat.Prime 89 := by norm_num
    have small97 : Nat.Prime 97 := by norm_num
    have small107 : Nat.Prime 107 := by norm_num
    have small191 : Nat.Prime 191 := by norm_num
    have small199 : Nat.Prime 199 := by norm_num
    have small239 : Nat.Prime 239 := by norm_num
    have small409 : Nat.Prime 409 := by norm_num
    have small593 : Nat.Prime 593 := by norm_num
    have small641 : Nat.Prime 641 := by norm_num
    have small653 : Nat.Prime 653 := by norm_num
    have small683 : Nat.Prime 683 := by norm_num
    have small1511 : Nat.Prime 1511 := by norm_num
    have small1559 : Nat.Prime 1559 := by norm_num
    have small1601 : Nat.Prime 1601 := by norm_num
    have small2003 : Nat.Prime 2003 := by norm_num
    have prime1 := certWide 12 3001 14 [2, 2, 2, 3, 5, 5, 5] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small5, small5, small5, trivial⟩) (by decide +kernel)
    have prime2 := certWide 12 3023 5 [2, 1511] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small1511, trivial⟩) (by decide +kernel)
    have prime3 := certWide 12 3061 6 [2, 2, 3, 3, 5, 17] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small5, small17, trivial⟩) (by decide +kernel)
    have prime4 := certWide 12 3067 2 [2, 3, 7, 73] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small7, small73, trivial⟩) (by decide +kernel)
    have prime5 := certWide 12 3109 6 [2, 2, 3, 7, 37] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small7, small37, trivial⟩) (by decide +kernel)
    have prime6 := certWide 12 3119 7 [2, 1559] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small1559, trivial⟩) (by decide +kernel)
    have prime7 := certWide 12 3187 2 [2, 3, 3, 3, 59] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small3, small59, trivial⟩) (by decide +kernel)
    have prime8 := certWide 12 3203 2 [2, 1601] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small1601, trivial⟩) (by decide +kernel)
    have prime9 := certWide 12 3347 2 [2, 7, 239] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small7, small239, trivial⟩) (by decide +kernel)
    have prime10 := certWide 12 3527 5 [2, 41, 43] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small41, small43, trivial⟩) (by decide +kernel)
    have prime11 := certWide 12 3559 3 [2, 3, 593] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small593, trivial⟩) (by decide +kernel)
    have prime12 := certWide 12 3571 2 [2, 3, 5, 7, 17] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small5, small7, small17, trivial⟩) (by decide +kernel)
    have prime13 := certWide 12 3583 3 [2, 3, 3, 199] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small199, trivial⟩) (by decide +kernel)
    have prime14 := certWide 12 3613 2 [2, 2, 3, 7, 43] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small7, small43, trivial⟩) (by decide +kernel)
    have prime15 := certWide 12 3697 5 [2, 2, 2, 2, 3, 7, 11] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small7, small11, trivial⟩) (by decide +kernel)
    have prime16 := certWide 12 3701 2 [2, 2, 5, 5, 37] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small5, small37, trivial⟩) (by decide +kernel)
    have prime17 := certWide 12 3739 7 [2, 3, 7, 89] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small7, small89, trivial⟩) (by decide +kernel)
    have prime18 := certWide 12 3821 3 [2, 2, 5, 191] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small191, trivial⟩) (by decide +kernel)
    have prime19 := certWide 12 3847 5 [2, 3, 641] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small641, trivial⟩) (by decide +kernel)
    have prime20 := certWide 12 3853 2 [2, 2, 3, 3, 107] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small107, trivial⟩) (by decide +kernel)
    have prime21 := certWide 12 3881 13 [2, 2, 2, 5, 97] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small5, small97, trivial⟩) (by decide +kernel)
    have prime22 := certWide 12 3889 11 [2, 2, 2, 2, 3, 3, 3, 3, 3] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small3, small3, small3, small3, trivial⟩) (by decide +kernel)
    have prime23 := certWide 12 3919 3 [2, 3, 653] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small653, trivial⟩) (by decide +kernel)
    have prime24 := certWide 12 3923 2 [2, 37, 53] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small37, small53, trivial⟩) (by decide +kernel)
    have prime25 := certWide 12 4007 5 [2, 2003] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2003, trivial⟩) (by decide +kernel)
    have prime26 := certWide 12 4019 2 [2, 7, 7, 41] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small7, small7, small41, trivial⟩) (by decide +kernel)
    have prime27 := certWide 12 4021 2 [2, 2, 3, 5, 67] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small5, small67, trivial⟩) (by decide +kernel)
    have prime28 := certWide 12 4057 5 [2, 2, 2, 3, 13, 13] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small13, small13, trivial⟩) (by decide +kernel)
    have prime29 := certWide 12 4091 2 [2, 5, 409] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, small409, trivial⟩) (by decide +kernel)
    have prime30 := certWide 13 4099 2 [2, 3, 683] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small683, trivial⟩) (by decide +kernel)
    have prime31 := certWide 13 4217 3 [2, 2, 2, 17, 31] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small17, small31, trivial⟩) (by decide +kernel)
    have prime32 := certWide 13 4261 2 [2, 2, 3, 5, 71] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small5, small71, trivial⟩) (by decide +kernel)
    exact ⟨prime1, prime2, prime3, prime4, prime5, prime6, prime7, prime8, prime9, prime10, prime11, prime12, prime13, prime14, prime15, prime16, prime17, prime18, prime19, prime20, prime21, prime22, prime23, prime24, prime25, prime26, prime27, prime28, prime29, prime30, prime31, prime32⟩

  have block2 :
      Nat.Prime 4363 ∧ Nat.Prime 4441 ∧ Nat.Prime 4483 ∧ Nat.Prime 4721 ∧ Nat.Prime 4729 ∧ Nat.Prime 4789 ∧ Nat.Prime 4793 ∧ Nat.Prime 4861 ∧ Nat.Prime 5059 ∧ Nat.Prime 5101 ∧ Nat.Prime 5189 ∧ Nat.Prime 5279 ∧ Nat.Prime 5297 ∧ Nat.Prime 5303 ∧ Nat.Prime 5441 ∧ Nat.Prime 5501 ∧ Nat.Prime 5503 ∧ Nat.Prime 5563 ∧ Nat.Prime 5591 ∧ Nat.Prime 5711 ∧ Nat.Prime 5717 ∧ Nat.Prime 5741 ∧ Nat.Prime 5801 ∧ Nat.Prime 5981 ∧ Nat.Prime 5987 ∧ Nat.Prime 6067 ∧ Nat.Prime 6101 ∧ Nat.Prime 6121 ∧ Nat.Prime 6163 ∧ Nat.Prime 6199 ∧ Nat.Prime 6287 ∧ Nat.Prime 6353 := by
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small13 : Nat.Prime 13 := by norm_num
    have small17 : Nat.Prime 17 := by norm_num
    have small19 : Nat.Prime 19 := by norm_num
    have small23 : Nat.Prime 23 := by norm_num
    have small29 : Nat.Prime 29 := by norm_num
    have small37 : Nat.Prime 37 := by norm_num
    have small41 : Nat.Prime 41 := by norm_num
    have small43 : Nat.Prime 43 := by norm_num
    have small59 : Nat.Prime 59 := by norm_num
    have small61 : Nat.Prime 61 := by norm_num
    have small73 : Nat.Prime 73 := by norm_num
    have small79 : Nat.Prime 79 := by norm_num
    have small83 : Nat.Prime 83 := by norm_num
    have small103 : Nat.Prime 103 := by norm_num
    have small131 : Nat.Prime 131 := by norm_num
    have small197 : Nat.Prime 197 := by norm_num
    have small241 : Nat.Prime 241 := by norm_num
    have small281 : Nat.Prime 281 := by norm_num
    have small331 : Nat.Prime 331 := by norm_num
    have small337 : Nat.Prime 337 := by norm_num
    have small397 : Nat.Prime 397 := by norm_num
    have small449 : Nat.Prime 449 := by norm_num
    have small571 : Nat.Prime 571 := by norm_num
    have small599 : Nat.Prime 599 := by norm_num
    have small727 : Nat.Prime 727 := by norm_num
    have small1033 : Nat.Prime 1033 := by norm_num
    have small1297 : Nat.Prime 1297 := by norm_num
    have small1429 : Nat.Prime 1429 := by norm_num
    have prime33 := certWide 13 4363 2 [2, 3, 727] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small727, trivial⟩) (by decide +kernel)
    have prime34 := certWide 13 4441 21 [2, 2, 2, 3, 5, 37] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small5, small37, trivial⟩) (by decide +kernel)
    have prime35 := certWide 13 4483 2 [2, 3, 3, 3, 83] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small3, small83, trivial⟩) (by decide +kernel)
    have prime36 := certWide 13 4721 6 [2, 2, 2, 2, 5, 59] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small5, small59, trivial⟩) (by decide +kernel)
    have prime37 := certWide 13 4729 17 [2, 2, 2, 3, 197] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small197, trivial⟩) (by decide +kernel)
    have prime38 := certWide 13 4789 2 [2, 2, 3, 3, 7, 19] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small7, small19, trivial⟩) (by decide +kernel)
    have prime39 := certWide 13 4793 3 [2, 2, 2, 599] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small599, trivial⟩) (by decide +kernel)
    have prime40 := certWide 13 4861 11 [2, 2, 3, 3, 3, 3, 3, 5] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small3, small3, small3, small5, trivial⟩) (by decide +kernel)
    have prime41 := certWide 13 5059 2 [2, 3, 3, 281] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small281, trivial⟩) (by decide +kernel)
    have prime42 := certWide 13 5101 6 [2, 2, 3, 5, 5, 17] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small5, small5, small17, trivial⟩) (by decide +kernel)
    have prime43 := certWide 13 5189 2 [2, 2, 1297] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small1297, trivial⟩) (by decide +kernel)
    have prime44 := certWide 13 5279 7 [2, 7, 13, 29] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small7, small13, small29, trivial⟩) (by decide +kernel)
    have prime45 := certWide 13 5297 3 [2, 2, 2, 2, 331] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small331, trivial⟩) (by decide +kernel)
    have prime46 := certWide 13 5303 5 [2, 11, 241] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small11, small241, trivial⟩) (by decide +kernel)
    have prime47 := certWide 13 5441 3 [2, 2, 2, 2, 2, 2, 5, 17] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small2, small5, small17, trivial⟩) (by decide +kernel)
    have prime48 := certWide 13 5501 2 [2, 2, 5, 5, 5, 11] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small5, small5, small11, trivial⟩) (by decide +kernel)
    have prime49 := certWide 13 5503 3 [2, 3, 7, 131] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small7, small131, trivial⟩) (by decide +kernel)
    have prime50 := certWide 13 5563 2 [2, 3, 3, 3, 103] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small3, small103, trivial⟩) (by decide +kernel)
    have prime51 := certWide 13 5591 11 [2, 5, 13, 43] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, small13, small43, trivial⟩) (by decide +kernel)
    have prime52 := certWide 13 5711 19 [2, 5, 571] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, small571, trivial⟩) (by decide +kernel)
    have prime53 := certWide 13 5717 2 [2, 2, 1429] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small1429, trivial⟩) (by decide +kernel)
    have prime54 := certWide 13 5741 2 [2, 2, 5, 7, 41] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small7, small41, trivial⟩) (by decide +kernel)
    have prime55 := certWide 13 5801 3 [2, 2, 2, 5, 5, 29] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small5, small5, small29, trivial⟩) (by decide +kernel)
    have prime56 := certWide 13 5981 3 [2, 2, 5, 13, 23] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small13, small23, trivial⟩) (by decide +kernel)
    have prime57 := certWide 13 5987 2 [2, 41, 73] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small41, small73, trivial⟩) (by decide +kernel)
    have prime58 := certWide 13 6067 2 [2, 3, 3, 337] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small337, trivial⟩) (by decide +kernel)
    have prime59 := certWide 13 6101 2 [2, 2, 5, 5, 61] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small5, small61, trivial⟩) (by decide +kernel)
    have prime60 := certWide 13 6121 7 [2, 2, 2, 3, 3, 5, 17] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small3, small5, small17, trivial⟩) (by decide +kernel)
    have prime61 := certWide 13 6163 3 [2, 3, 13, 79] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small13, small79, trivial⟩) (by decide +kernel)
    have prime62 := certWide 13 6199 3 [2, 3, 1033] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small1033, trivial⟩) (by decide +kernel)
    have prime63 := certWide 13 6287 7 [2, 7, 449] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small7, small449, trivial⟩) (by decide +kernel)
    have prime64 := certWide 13 6353 3 [2, 2, 2, 2, 397] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small397, trivial⟩) (by decide +kernel)
    exact ⟨prime33, prime34, prime35, prime36, prime37, prime38, prime39, prime40, prime41, prime42, prime43, prime44, prime45, prime46, prime47, prime48, prime49, prime50, prime51, prime52, prime53, prime54, prime55, prime56, prime57, prime58, prime59, prime60, prime61, prime62, prime63, prime64⟩

  have block3 :
      Nat.Prime 6397 ∧ Nat.Prime 6491 ∧ Nat.Prime 6563 ∧ Nat.Prime 6673 ∧ Nat.Prime 6709 ∧ Nat.Prime 6793 ∧ Nat.Prime 6833 ∧ Nat.Prime 6971 ∧ Nat.Prime 7013 ∧ Nat.Prime 7057 ∧ Nat.Prime 7331 ∧ Nat.Prime 7673 ∧ Nat.Prime 7723 ∧ Nat.Prime 7753 ∧ Nat.Prime 7867 ∧ Nat.Prime 7883 ∧ Nat.Prime 7951 ∧ Nat.Prime 8123 ∧ Nat.Prime 8179 ∧ Nat.Prime 8233 ∧ Nat.Prime 8291 ∧ Nat.Prime 8501 ∧ Nat.Prime 8539 ∧ Nat.Prime 8707 ∧ Nat.Prime 8807 ∧ Nat.Prime 8951 ∧ Nat.Prime 8999 ∧ Nat.Prime 9151 ∧ Nat.Prime 9157 ∧ Nat.Prime 9161 ∧ Nat.Prime 9377 ∧ Nat.Prime 9733 := by
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small13 : Nat.Prime 13 := by norm_num
    have small17 : Nat.Prime 17 := by norm_num
    have small19 : Nat.Prime 19 := by norm_num
    have small23 : Nat.Prime 23 := by norm_num
    have small29 : Nat.Prime 29 := by norm_num
    have small31 : Nat.Prime 31 := by norm_num
    have small37 : Nat.Prime 37 := by norm_num
    have small41 : Nat.Prime 41 := by norm_num
    have small43 : Nat.Prime 43 := by norm_num
    have small47 : Nat.Prime 47 := by norm_num
    have small53 : Nat.Prime 53 := by norm_num
    have small59 : Nat.Prime 59 := by norm_num
    have small61 : Nat.Prime 61 := by norm_num
    have small109 : Nat.Prime 109 := by norm_num
    have small131 : Nat.Prime 131 := by norm_num
    have small137 : Nat.Prime 137 := by norm_num
    have small139 : Nat.Prime 139 := by norm_num
    have small179 : Nat.Prime 179 := by norm_num
    have small193 : Nat.Prime 193 := by norm_num
    have small229 : Nat.Prime 229 := by norm_num
    have small283 : Nat.Prime 283 := by norm_num
    have small293 : Nat.Prime 293 := by norm_num
    have small409 : Nat.Prime 409 := by norm_num
    have small563 : Nat.Prime 563 := by norm_num
    have small733 : Nat.Prime 733 := by norm_num
    have small811 : Nat.Prime 811 := by norm_num
    have small829 : Nat.Prime 829 := by norm_num
    have small1423 : Nat.Prime 1423 := by norm_num
    have small1451 : Nat.Prime 1451 := by norm_num
    have small1753 : Nat.Prime 1753 := by norm_num
    have prime65 := certWide 13 6397 2 [2, 2, 3, 13, 41] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small13, small41, trivial⟩) (by decide +kernel)
    have prime66 := certWide 13 6491 2 [2, 5, 11, 59] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, small11, small59, trivial⟩) (by decide +kernel)
    have prime67 := certWide 13 6563 5 [2, 17, 193] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small17, small193, trivial⟩) (by decide +kernel)
    have prime68 := certWide 13 6673 5 [2, 2, 2, 2, 3, 139] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small139, trivial⟩) (by decide +kernel)
    have prime69 := certWide 13 6709 2 [2, 2, 3, 13, 43] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small13, small43, trivial⟩) (by decide +kernel)
    have prime70 := certWide 13 6793 10 [2, 2, 2, 3, 283] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small283, trivial⟩) (by decide +kernel)
    have prime71 := certWide 13 6833 3 [2, 2, 2, 2, 7, 61] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small7, small61, trivial⟩) (by decide +kernel)
    have prime72 := certWide 13 6971 2 [2, 5, 17, 41] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, small17, small41, trivial⟩) (by decide +kernel)
    have prime73 := certWide 13 7013 2 [2, 2, 1753] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small1753, trivial⟩) (by decide +kernel)
    have prime74 := certWide 13 7057 5 [2, 2, 2, 2, 3, 3, 7, 7] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small3, small7, small7, trivial⟩) (by decide +kernel)
    have prime75 := certWide 13 7331 2 [2, 5, 733] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, small733, trivial⟩) (by decide +kernel)
    have prime76 := certWide 13 7673 3 [2, 2, 2, 7, 137] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small7, small137, trivial⟩) (by decide +kernel)
    have prime77 := certWide 13 7723 3 [2, 3, 3, 3, 11, 13] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small3, small11, small13, trivial⟩) (by decide +kernel)
    have prime78 := certWide 13 7753 10 [2, 2, 2, 3, 17, 19] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small17, small19, trivial⟩) (by decide +kernel)
    have prime79 := certWide 13 7867 3 [2, 3, 3, 19, 23] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small19, small23, trivial⟩) (by decide +kernel)
    have prime80 := certWide 13 7883 2 [2, 7, 563] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small7, small563, trivial⟩) (by decide +kernel)
    have prime81 := certWide 13 7951 6 [2, 3, 5, 5, 53] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small5, small5, small53, trivial⟩) (by decide +kernel)
    have prime82 := certWide 13 8123 2 [2, 31, 131] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small31, small131, trivial⟩) (by decide +kernel)
    have prime83 := certWide 13 8179 2 [2, 3, 29, 47] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small29, small47, trivial⟩) (by decide +kernel)
    have prime84 := certWide 14 8233 10 [2, 2, 2, 3, 7, 7, 7] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small7, small7, small7, trivial⟩) (by decide +kernel)
    have prime85 := certWide 14 8291 2 [2, 5, 829] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, small829, trivial⟩) (by decide +kernel)
    have prime86 := certWide 14 8501 7 [2, 2, 5, 5, 5, 17] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small5, small5, small17, trivial⟩) (by decide +kernel)
    have prime87 := certWide 14 8539 2 [2, 3, 1423] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small1423, trivial⟩) (by decide +kernel)
    have prime88 := certWide 14 8707 5 [2, 3, 1451] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small1451, trivial⟩) (by decide +kernel)
    have prime89 := certWide 14 8807 5 [2, 7, 17, 37] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small7, small17, small37, trivial⟩) (by decide +kernel)
    have prime90 := certWide 14 8951 13 [2, 5, 5, 179] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, small5, small179, trivial⟩) (by decide +kernel)
    have prime91 := certWide 14 8999 7 [2, 11, 409] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small11, small409, trivial⟩) (by decide +kernel)
    have prime92 := certWide 14 9151 3 [2, 3, 5, 5, 61] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small5, small5, small61, trivial⟩) (by decide +kernel)
    have prime93 := certWide 14 9157 6 [2, 2, 3, 7, 109] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small7, small109, trivial⟩) (by decide +kernel)
    have prime94 := certWide 14 9161 3 [2, 2, 2, 5, 229] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small5, small229, trivial⟩) (by decide +kernel)
    have prime95 := certWide 14 9377 3 [2, 2, 2, 2, 2, 293] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small293, trivial⟩) (by decide +kernel)
    have prime96 := certWide 14 9733 2 [2, 2, 3, 811] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small811, trivial⟩) (by decide +kernel)
    exact ⟨prime65, prime66, prime67, prime68, prime69, prime70, prime71, prime72, prime73, prime74, prime75, prime76, prime77, prime78, prime79, prime80, prime81, prime82, prime83, prime84, prime85, prime86, prime87, prime88, prime89, prime90, prime91, prime92, prime93, prime94, prime95, prime96⟩

  have block4 :
      Nat.Prime 9767 ∧ Nat.Prime 9901 ∧ Nat.Prime 9941 ∧ Nat.Prime 10061 ∧ Nat.Prime 10457 ∧ Nat.Prime 10607 ∧ Nat.Prime 10651 ∧ Nat.Prime 10781 ∧ Nat.Prime 10883 ∧ Nat.Prime 10949 ∧ Nat.Prime 11173 ∧ Nat.Prime 11483 ∧ Nat.Prime 11549 ∧ Nat.Prime 11789 ∧ Nat.Prime 11981 ∧ Nat.Prime 12101 ∧ Nat.Prime 12409 ∧ Nat.Prime 12437 ∧ Nat.Prime 12583 ∧ Nat.Prime 12641 ∧ Nat.Prime 12697 ∧ Nat.Prime 12799 ∧ Nat.Prime 12821 ∧ Nat.Prime 12889 ∧ Nat.Prime 12959 ∧ Nat.Prime 13463 ∧ Nat.Prime 13669 ∧ Nat.Prime 14369 ∧ Nat.Prime 14657 ∧ Nat.Prime 14723 ∧ Nat.Prime 15061 ∧ Nat.Prime 15217 := by
    have prime5 := block1.2.2.2.2.1
    have prime46 := block2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime47 := block2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime54 := block2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small17 : Nat.Prime 17 := by norm_num
    have small19 : Nat.Prime 19 := by norm_num
    have small23 : Nat.Prime 23 := by norm_num
    have small31 : Nat.Prime 31 := by norm_num
    have small47 : Nat.Prime 47 := by norm_num
    have small53 : Nat.Prime 53 := by norm_num
    have small67 : Nat.Prime 67 := by norm_num
    have small71 : Nat.Prime 71 := by norm_num
    have small79 : Nat.Prime 79 := by norm_num
    have small127 : Nat.Prime 127 := by norm_num
    have small179 : Nat.Prime 179 := by norm_num
    have small229 : Nat.Prime 229 := by norm_num
    have small233 : Nat.Prime 233 := by norm_num
    have small251 : Nat.Prime 251 := by norm_num
    have small257 : Nat.Prime 257 := by norm_num
    have small317 : Nat.Prime 317 := by norm_num
    have small421 : Nat.Prime 421 := by norm_num
    have small433 : Nat.Prime 433 := by norm_num
    have small449 : Nat.Prime 449 := by norm_num
    have small503 : Nat.Prime 503 := by norm_num
    have small599 : Nat.Prime 599 := by norm_num
    have small641 : Nat.Prime 641 := by norm_num
    have small1307 : Nat.Prime 1307 := by norm_num
    have small2887 : Nat.Prime 2887 := by norm_num
    have prime97 := certWide 14 9767 5 [2, 19, 257] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small19, small257, trivial⟩) (by decide +kernel)
    have prime98 := certWide 14 9901 2 [2, 2, 3, 3, 5, 5, 11] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small5, small5, small11, trivial⟩) (by decide +kernel)
    have prime99 := certWide 14 9941 2 [2, 2, 5, 7, 71] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small7, small71, trivial⟩) (by decide +kernel)
    have prime100 := certWide 14 10061 3 [2, 2, 5, 503] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small503, trivial⟩) (by decide +kernel)
    have prime101 := certWide 14 10457 3 [2, 2, 2, 1307] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small1307, trivial⟩) (by decide +kernel)
    have prime102 := certWide 14 10607 5 [2, 5303] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime46, trivial⟩) (by decide +kernel)
    have prime103 := certWide 14 10651 7 [2, 3, 5, 5, 71] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small5, small5, small71, trivial⟩) (by decide +kernel)
    have prime104 := certWide 14 10781 10 [2, 2, 5, 7, 7, 11] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small7, small7, small11, trivial⟩) (by decide +kernel)
    have prime105 := certWide 14 10883 2 [2, 5441] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime47, trivial⟩) (by decide +kernel)
    have prime106 := certWide 14 10949 2 [2, 2, 7, 17, 23] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small7, small17, small23, trivial⟩) (by decide +kernel)
    have prime107 := certWide 14 11173 5 [2, 2, 3, 7, 7, 19] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small7, small7, small19, trivial⟩) (by decide +kernel)
    have prime108 := certWide 14 11483 2 [2, 5741] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime54, trivial⟩) (by decide +kernel)
    have prime109 := certWide 14 11549 2 [2, 2, 2887] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2887, trivial⟩) (by decide +kernel)
    have prime110 := certWide 14 11789 2 [2, 2, 7, 421] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small7, small421, trivial⟩) (by decide +kernel)
    have prime111 := certWide 14 11981 2 [2, 2, 5, 599] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small599, trivial⟩) (by decide +kernel)
    have prime112 := certWide 14 12101 3 [2, 2, 5, 5, 11, 11] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small5, small11, small11, trivial⟩) (by decide +kernel)
    have prime113 := certWide 14 12409 7 [2, 2, 2, 3, 11, 47] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small11, small47, trivial⟩) (by decide +kernel)
    have prime114 := certWide 14 12437 2 [2, 2, 3109] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, prime5, trivial⟩) (by decide +kernel)
    have prime115 := certWide 14 12583 5 [2, 3, 3, 3, 233] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small3, small233, trivial⟩) (by decide +kernel)
    have prime116 := certWide 14 12641 3 [2, 2, 2, 2, 2, 5, 79] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small5, small79, trivial⟩) (by decide +kernel)
    have prime117 := certWide 14 12697 7 [2, 2, 2, 3, 23, 23] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small23, small23, trivial⟩) (by decide +kernel)
    have prime118 := certWide 14 12799 13 [2, 3, 3, 3, 3, 79] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small3, small3, small79, trivial⟩) (by decide +kernel)
    have prime119 := certWide 14 12821 2 [2, 2, 5, 641] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small641, trivial⟩) (by decide +kernel)
    have prime120 := certWide 14 12889 13 [2, 2, 2, 3, 3, 179] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small3, small179, trivial⟩) (by decide +kernel)
    have prime121 := certWide 14 12959 7 [2, 11, 19, 31] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small11, small19, small31, trivial⟩) (by decide +kernel)
    have prime122 := certWide 14 13463 5 [2, 53, 127] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small53, small127, trivial⟩) (by decide +kernel)
    have prime123 := certWide 14 13669 6 [2, 2, 3, 17, 67] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small17, small67, trivial⟩) (by decide +kernel)
    have prime124 := certWide 14 14369 3 [2, 2, 2, 2, 2, 449] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small449, trivial⟩) (by decide +kernel)
    have prime125 := certWide 14 14657 3 [2, 2, 2, 2, 2, 2, 229] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small2, small229, trivial⟩) (by decide +kernel)
    have prime126 := certWide 14 14723 2 [2, 17, 433] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small17, small433, trivial⟩) (by decide +kernel)
    have prime127 := certWide 14 15061 2 [2, 2, 3, 5, 251] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small5, small251, trivial⟩) (by decide +kernel)
    have prime128 := certWide 14 15217 10 [2, 2, 2, 2, 3, 317] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small317, trivial⟩) (by decide +kernel)
    exact ⟨prime97, prime98, prime99, prime100, prime101, prime102, prime103, prime104, prime105, prime106, prime107, prime108, prime109, prime110, prime111, prime112, prime113, prime114, prime115, prime116, prime117, prime118, prime119, prime120, prime121, prime122, prime123, prime124, prime125, prime126, prime127, prime128⟩

  have block5 :
      Nat.Prime 15329 ∧ Nat.Prime 15461 ∧ Nat.Prime 15761 ∧ Nat.Prime 15767 ∧ Nat.Prime 16229 ∧ Nat.Prime 16249 ∧ Nat.Prime 16561 ∧ Nat.Prime 16619 ∧ Nat.Prime 16649 ∧ Nat.Prime 16831 ∧ Nat.Prime 16943 ∧ Nat.Prime 17207 ∧ Nat.Prime 17903 ∧ Nat.Prime 18439 ∧ Nat.Prime 18919 ∧ Nat.Prime 19219 ∧ Nat.Prime 19319 ∧ Nat.Prime 19447 ∧ Nat.Prime 19709 ∧ Nat.Prime 19801 ∧ Nat.Prime 20101 ∧ Nat.Prime 20123 ∧ Nat.Prime 20143 ∧ Nat.Prime 20773 ∧ Nat.Prime 21163 ∧ Nat.Prime 21407 ∧ Nat.Prime 21803 ∧ Nat.Prime 22129 ∧ Nat.Prime 22397 ∧ Nat.Prime 22877 ∧ Nat.Prime 23741 ∧ Nat.Prime 24571 := by
    have prime8 := block1.2.2.2.2.2.2.2.1
    have prime10 := block1.2.2.2.2.2.2.2.2.2.1
    have prime28 := block1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime80 := block3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime90 := block3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime100 := block4.2.2.2.1
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small13 : Nat.Prime 13 := by norm_num
    have small17 : Nat.Prime 17 := by norm_num
    have small19 : Nat.Prime 19 := by norm_num
    have small23 : Nat.Prime 23 := by norm_num
    have small43 : Nat.Prime 43 := by norm_num
    have small67 : Nat.Prime 67 := by norm_num
    have small139 : Nat.Prime 139 := by norm_num
    have small197 : Nat.Prime 197 := by norm_num
    have small373 : Nat.Prime 373 := by norm_num
    have small379 : Nat.Prime 379 := by norm_num
    have small439 : Nat.Prime 439 := by norm_num
    have small461 : Nat.Prime 461 := by norm_num
    have small463 : Nat.Prime 463 := by norm_num
    have small479 : Nat.Prime 479 := by norm_num
    have small509 : Nat.Prime 509 := by norm_num
    have small577 : Nat.Prime 577 := by norm_num
    have small677 : Nat.Prime 677 := by norm_num
    have small743 : Nat.Prime 743 := by norm_num
    have small773 : Nat.Prime 773 := by norm_num
    have small991 : Nat.Prime 991 := by norm_num
    have small1051 : Nat.Prime 1051 := by norm_num
    have small1187 : Nat.Prime 1187 := by norm_num
    have small1229 : Nat.Prime 1229 := by norm_num
    have small2081 : Nat.Prime 2081 := by norm_num
    have prime129 := certWide 14 15329 3 [2, 2, 2, 2, 2, 479] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small479, trivial⟩) (by decide +kernel)
    have prime130 := certWide 14 15461 2 [2, 2, 5, 773] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small773, trivial⟩) (by decide +kernel)
    have prime131 := certWide 14 15761 3 [2, 2, 2, 2, 5, 197] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small5, small197, trivial⟩) (by decide +kernel)
    have prime132 := certWide 14 15767 5 [2, 7883] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime80, trivial⟩) (by decide +kernel)
    have prime133 := certWide 14 16229 2 [2, 2, 4057] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, prime28, trivial⟩) (by decide +kernel)
    have prime134 := certWide 14 16249 17 [2, 2, 2, 3, 677] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small677, trivial⟩) (by decide +kernel)
    have prime135 := certWide 15 16561 7 [2, 2, 2, 2, 3, 3, 5, 23] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small3, small5, small23, trivial⟩) (by decide +kernel)
    have prime136 := certWide 15 16619 2 [2, 7, 1187] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small7, small1187, trivial⟩) (by decide +kernel)
    have prime137 := certWide 15 16649 3 [2, 2, 2, 2081] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2081, trivial⟩) (by decide +kernel)
    have prime138 := certWide 15 16831 6 [2, 3, 3, 5, 11, 17] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small5, small11, small17, trivial⟩) (by decide +kernel)
    have prime139 := certWide 15 16943 5 [2, 43, 197] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small43, small197, trivial⟩) (by decide +kernel)
    have prime140 := certWide 15 17207 5 [2, 7, 1229] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small7, small1229, trivial⟩) (by decide +kernel)
    have prime141 := certWide 15 17903 5 [2, 8951] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime90, trivial⟩) (by decide +kernel)
    have prime142 := certWide 15 18439 3 [2, 3, 7, 439] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small7, small439, trivial⟩) (by decide +kernel)
    have prime143 := certWide 15 18919 3 [2, 3, 3, 1051] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small1051, trivial⟩) (by decide +kernel)
    have prime144 := certWide 15 19219 2 [2, 3, 3203] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, prime8, trivial⟩) (by decide +kernel)
    have prime145 := certWide 15 19319 11 [2, 13, 743] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small13, small743, trivial⟩) (by decide +kernel)
    have prime146 := certWide 15 19447 3 [2, 3, 7, 463] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small7, small463, trivial⟩) (by decide +kernel)
    have prime147 := certWide 15 19709 2 [2, 2, 13, 379] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small13, small379, trivial⟩) (by decide +kernel)
    have prime148 := certWide 15 19801 13 [2, 2, 2, 3, 3, 5, 5, 11] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small3, small5, small5, small11, trivial⟩) (by decide +kernel)
    have prime149 := certWide 15 20101 6 [2, 2, 3, 5, 5, 67] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small5, small5, small67, trivial⟩) (by decide +kernel)
    have prime150 := certWide 15 20123 2 [2, 10061] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime100, trivial⟩) (by decide +kernel)
    have prime151 := certWide 15 20143 5 [2, 3, 3, 3, 373] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small3, small373, trivial⟩) (by decide +kernel)
    have prime152 := certWide 15 20773 2 [2, 2, 3, 3, 577] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small577, trivial⟩) (by decide +kernel)
    have prime153 := certWide 15 21163 2 [2, 3, 3527] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, prime10, trivial⟩) (by decide +kernel)
    have prime154 := certWide 15 21407 5 [2, 7, 11, 139] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small7, small11, small139, trivial⟩) (by decide +kernel)
    have prime155 := certWide 15 21803 2 [2, 11, 991] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small11, small991, trivial⟩) (by decide +kernel)
    have prime156 := certWide 15 22129 19 [2, 2, 2, 2, 3, 461] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small461, trivial⟩) (by decide +kernel)
    have prime157 := certWide 15 22397 2 [2, 2, 11, 509] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small11, small509, trivial⟩) (by decide +kernel)
    have prime158 := certWide 15 22877 2 [2, 2, 7, 19, 43] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small7, small19, small43, trivial⟩) (by decide +kernel)
    have prime159 := certWide 15 23741 2 [2, 2, 5, 1187] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small1187, trivial⟩) (by decide +kernel)
    have prime160 := certWide 15 24571 7 [2, 3, 3, 3, 5, 7, 13] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small3, small5, small7, small13, trivial⟩) (by decide +kernel)
    exact ⟨prime129, prime130, prime131, prime132, prime133, prime134, prime135, prime136, prime137, prime138, prime139, prime140, prime141, prime142, prime143, prime144, prime145, prime146, prime147, prime148, prime149, prime150, prime151, prime152, prime153, prime154, prime155, prime156, prime157, prime158, prime159, prime160⟩

  have block6 :
      Nat.Prime 24859 ∧ Nat.Prime 24953 ∧ Nat.Prime 25933 ∧ Nat.Prime 25951 ∧ Nat.Prime 26699 ∧ Nat.Prime 26737 ∧ Nat.Prime 26777 ∧ Nat.Prime 27673 ∧ Nat.Prime 28477 ∧ Nat.Prime 30937 ∧ Nat.Prime 31013 ∧ Nat.Prime 31193 ∧ Nat.Prime 31219 ∧ Nat.Prime 31391 ∧ Nat.Prime 32089 ∧ Nat.Prime 32413 ∧ Nat.Prime 32749 ∧ Nat.Prime 33211 ∧ Nat.Prime 35897 ∧ Nat.Prime 36713 ∧ Nat.Prime 38351 ∧ Nat.Prime 38569 ∧ Nat.Prime 40163 ∧ Nat.Prime 40519 ∧ Nat.Prime 43399 ∧ Nat.Prime 44221 ∧ Nat.Prime 45289 ∧ Nat.Prime 50461 ∧ Nat.Prime 51839 ∧ Nat.Prime 52583 ∧ Nat.Prime 52879 := by
    have prime6 := block1.2.2.2.2.2.1
    have prime9 := block1.2.2.2.2.2.2.2.2.1
    have prime78 := block3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime121 := block4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small13 : Nat.Prime 13 := by norm_num
    have small17 : Nat.Prime 17 := by norm_num
    have small29 : Nat.Prime 29 := by norm_num
    have small37 : Nat.Prime 37 := by norm_num
    have small41 : Nat.Prime 41 := by norm_num
    have small43 : Nat.Prime 43 := by norm_num
    have small59 : Nat.Prime 59 := by norm_num
    have small61 : Nat.Prime 61 := by norm_num
    have small67 : Nat.Prime 67 := by norm_num
    have small73 : Nat.Prime 73 := by norm_num
    have small113 : Nat.Prime 113 := by norm_num
    have small173 : Nat.Prime 173 := by norm_num
    have small191 : Nat.Prime 191 := by norm_num
    have small353 : Nat.Prime 353 := by norm_num
    have small431 : Nat.Prime 431 := by norm_num
    have small467 : Nat.Prime 467 := by norm_num
    have small557 : Nat.Prime 557 := by norm_num
    have small641 : Nat.Prime 641 := by norm_num
    have small1153 : Nat.Prime 1153 := by norm_num
    have small1259 : Nat.Prime 1259 := by norm_num
    have small1289 : Nat.Prime 1289 := by norm_num
    have small1381 : Nat.Prime 1381 := by norm_num
    have small1607 : Nat.Prime 1607 := by norm_num
    have small1907 : Nat.Prime 1907 := by norm_num
    have small2161 : Nat.Prime 2161 := by norm_num
    have small2251 : Nat.Prime 2251 := by norm_num
    have small2411 : Nat.Prime 2411 := by norm_num
    have small2729 : Nat.Prime 2729 := by norm_num
    have prime161 := certWide 15 24859 2 [2, 3, 3, 1381] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small1381, trivial⟩) (by decide +kernel)
    have prime162 := certWide 15 24953 3 [2, 2, 2, 3119] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, prime6, trivial⟩) (by decide +kernel)
    have prime163 := certWide 15 25919 11 [2, 12959] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime121, trivial⟩) (by decide +kernel)
    have prime164 := certWide 15 25933 2 [2, 2, 3, 2161] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small2161, trivial⟩) (by decide +kernel)
    have prime165 := certWide 15 25951 3 [2, 3, 5, 5, 173] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small5, small5, small173, trivial⟩) (by decide +kernel)
    have prime166 := certWide 15 26699 2 [2, 7, 1907] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small7, small1907, trivial⟩) (by decide +kernel)
    have prime167 := certWide 15 26737 10 [2, 2, 2, 2, 3, 557] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small557, trivial⟩) (by decide +kernel)
    have prime168 := certWide 15 26777 3 [2, 2, 2, 3347] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, prime9, trivial⟩) (by decide +kernel)
    have prime169 := certWide 15 27673 11 [2, 2, 2, 3, 1153] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small1153, trivial⟩) (by decide +kernel)
    have prime170 := certWide 15 28477 2 [2, 2, 3, 3, 7, 113] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small7, small113, trivial⟩) (by decide +kernel)
    have prime171 := certWide 15 30937 15 [2, 2, 2, 3, 1289] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small1289, trivial⟩) (by decide +kernel)
    have prime172 := certWide 15 31013 2 [2, 2, 7753] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, prime78, trivial⟩) (by decide +kernel)
    have prime173 := certWide 15 31193 5 [2, 2, 2, 7, 557] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small7, small557, trivial⟩) (by decide +kernel)
    have prime174 := certWide 15 31219 10 [2, 3, 11, 11, 43] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small11, small11, small43, trivial⟩) (by decide +kernel)
    have prime175 := certWide 15 31391 31 [2, 5, 43, 73] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, small43, small73, trivial⟩) (by decide +kernel)
    have prime176 := certWide 15 32089 13 [2, 2, 2, 3, 7, 191] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small7, small191, trivial⟩) (by decide +kernel)
    have prime177 := certWide 15 32413 5 [2, 2, 3, 37, 73] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small37, small73, trivial⟩) (by decide +kernel)
    have prime178 := certWide 15 32749 2 [2, 2, 3, 2729] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small2729, trivial⟩) (by decide +kernel)
    have prime179 := certWide 16 33211 2 [2, 3, 3, 3, 3, 5, 41] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small3, small3, small5, small41, trivial⟩) (by decide +kernel)
    have prime180 := certWide 16 35897 3 [2, 2, 2, 7, 641] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small7, small641, trivial⟩) (by decide +kernel)
    have prime181 := certWide 16 36713 3 [2, 2, 2, 13, 353] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small13, small353, trivial⟩) (by decide +kernel)
    have prime182 := certWide 16 38351 11 [2, 5, 5, 13, 59] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, small5, small13, small59, trivial⟩) (by decide +kernel)
    have prime183 := certWide 16 38569 14 [2, 2, 2, 3, 1607] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small1607, trivial⟩) (by decide +kernel)
    have prime184 := certWide 16 40163 2 [2, 43, 467] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small43, small467, trivial⟩) (by decide +kernel)
    have prime185 := certWide 16 40519 6 [2, 3, 3, 2251] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small2251, trivial⟩) (by decide +kernel)
    have prime186 := certWide 16 43399 13 [2, 3, 3, 2411] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small2411, trivial⟩) (by decide +kernel)
    have prime187 := certWide 16 44221 2 [2, 2, 3, 5, 11, 67] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small5, small11, small67, trivial⟩) (by decide +kernel)
    have prime188 := certWide 16 45289 14 [2, 2, 2, 3, 3, 17, 37] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small3, small17, small37, trivial⟩) (by decide +kernel)
    have prime189 := certWide 16 50461 7 [2, 2, 3, 5, 29, 29] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small5, small29, small29, trivial⟩) (by decide +kernel)
    have prime190 := certWide 16 51839 7 [2, 25919] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime163, trivial⟩) (by decide +kernel)
    have prime191 := certWide 16 52583 5 [2, 61, 431] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small61, small431, trivial⟩) (by decide +kernel)
    have prime192 := certWide 16 52879 3 [2, 3, 7, 1259] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small7, small1259, trivial⟩) (by decide +kernel)
    exact ⟨prime161, prime162, prime164, prime165, prime166, prime167, prime168, prime169, prime170, prime171, prime172, prime173, prime174, prime175, prime176, prime177, prime178, prime179, prime180, prime181, prime182, prime183, prime184, prime185, prime186, prime187, prime188, prime189, prime190, prime191, prime192⟩

  have block7 :
      Nat.Prime 54517 ∧ Nat.Prime 56209 ∧ Nat.Prime 58603 ∧ Nat.Prime 61363 ∧ Nat.Prime 62731 ∧ Nat.Prime 63541 ∧ Nat.Prime 63803 ∧ Nat.Prime 63907 ∧ Nat.Prime 65447 ∧ Nat.Prime 68521 ∧ Nat.Prime 70729 ∧ Nat.Prime 71887 ∧ Nat.Prime 72277 ∧ Nat.Prime 73783 ∧ Nat.Prime 74623 ∧ Nat.Prime 74699 ∧ Nat.Prime 74747 ∧ Nat.Prime 75781 ∧ Nat.Prime 77509 ∧ Nat.Prime 77543 ∧ Nat.Prime 81163 ∧ Nat.Prime 83641 ∧ Nat.Prime 85229 ∧ Nat.Prime 85523 ∧ Nat.Prime 88019 ∧ Nat.Prime 90481 ∧ Nat.Prime 91571 ∧ Nat.Prime 94439 ∧ Nat.Prime 95419 ∧ Nat.Prime 98779 ∧ Nat.Prime 99367 ∧ Nat.Prime 102013 := by
    have prime30 := block1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime63 := block2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime86 := block3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime93 := block3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime97 := block4.1
    have prime103 := block4.2.2.2.2.2.2.1
    have prime111 := block4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime114 := block4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime135 := block5.2.2.2.2.2.2.1
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small13 : Nat.Prime 13 := by norm_num
    have small17 : Nat.Prime 17 := by norm_num
    have small19 : Nat.Prime 19 := by norm_num
    have small23 : Nat.Prime 23 := by norm_num
    have small29 : Nat.Prime 29 := by norm_num
    have small31 : Nat.Prime 31 := by norm_num
    have small41 : Nat.Prime 41 := by norm_num
    have small43 : Nat.Prime 43 := by norm_num
    have small59 : Nat.Prime 59 := by norm_num
    have small61 : Nat.Prime 61 := by norm_num
    have small73 : Nat.Prime 73 := by norm_num
    have small101 : Nat.Prime 101 := by norm_num
    have small137 : Nat.Prime 137 := by norm_num
    have small149 : Nat.Prime 149 := by norm_num
    have small163 : Nat.Prime 163 := by norm_num
    have small167 : Nat.Prime 167 := by norm_num
    have small281 : Nat.Prime 281 := by norm_num
    have small283 : Nat.Prime 283 := by norm_num
    have small317 : Nat.Prime 317 := by norm_num
    have small353 : Nat.Prime 353 := by norm_num
    have small421 : Nat.Prime 421 := by norm_num
    have small487 : Nat.Prime 487 := by norm_num
    have small571 : Nat.Prime 571 := by norm_num
    have small701 : Nat.Prime 701 := by norm_num
    have small761 : Nat.Prime 761 := by norm_num
    have small1171 : Nat.Prime 1171 := by norm_num
    have small2053 : Nat.Prime 2053 := by norm_num
    have small2153 : Nat.Prime 2153 := by norm_num
    have prime193 := certWide 16 54517 5 [2, 2, 3, 7, 11, 59] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small7, small11, small59, trivial⟩) (by decide +kernel)
    have prime194 := certWide 16 56209 7 [2, 2, 2, 2, 3, 1171] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small1171, trivial⟩) (by decide +kernel)
    have prime195 := certWide 16 58603 2 [2, 3, 9767] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, prime97, trivial⟩) (by decide +kernel)
    have prime196 := certWide 16 61363 3 [2, 3, 3, 7, 487] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small7, small487, trivial⟩) (by decide +kernel)
    have prime197 := certWide 16 62731 10 [2, 3, 3, 5, 17, 41] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small5, small17, small41, trivial⟩) (by decide +kernel)
    have prime198 := certWide 16 63541 2 [2, 2, 3, 3, 5, 353] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small5, small353, trivial⟩) (by decide +kernel)
    have prime199 := certWide 16 63803 2 [2, 19, 23, 73] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small19, small23, small73, trivial⟩) (by decide +kernel)
    have prime200 := certWide 16 63907 2 [2, 3, 10651] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, prime103, trivial⟩) (by decide +kernel)
    have prime201 := certWide 16 65447 5 [2, 43, 761] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small43, small761, trivial⟩) (by decide +kernel)
    have prime202 := certWide 17 68521 7 [2, 2, 2, 3, 5, 571] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small5, small571, trivial⟩) (by decide +kernel)
    have prime203 := certWide 17 70729 22 [2, 2, 2, 3, 7, 421] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small7, small421, trivial⟩) (by decide +kernel)
    have prime204 := certWide 17 71887 3 [2, 3, 11981] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, prime111, trivial⟩) (by decide +kernel)
    have prime205 := certWide 17 72277 5 [2, 2, 3, 19, 317] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small19, small317, trivial⟩) (by decide +kernel)
    have prime206 := certWide 17 73783 3 [2, 3, 3, 4099] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, prime30, trivial⟩) (by decide +kernel)
    have prime207 := certWide 17 74623 3 [2, 3, 12437] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, prime114, trivial⟩) (by decide +kernel)
    have prime208 := certWide 17 74699 2 [2, 13, 13, 13, 17] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small13, small13, small13, small17, trivial⟩) (by decide +kernel)
    have prime209 := certWide 17 74747 2 [2, 7, 19, 281] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small7, small19, small281, trivial⟩) (by decide +kernel)
    have prime210 := certWide 17 75781 6 [2, 2, 3, 3, 5, 421] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small5, small421, trivial⟩) (by decide +kernel)
    have prime211 := certWide 17 77509 2 [2, 2, 3, 3, 2153] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small2153, trivial⟩) (by decide +kernel)
    have prime212 := certWide 17 77543 5 [2, 137, 283] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small137, small283, trivial⟩) (by decide +kernel)
    have prime213 := certWide 17 81163 2 [2, 3, 3, 3, 3, 3, 167] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small3, small3, small3, small167, trivial⟩) (by decide +kernel)
    have prime214 := certWide 17 83641 7 [2, 2, 2, 3, 5, 17, 41] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small5, small17, small41, trivial⟩) (by decide +kernel)
    have prime215 := certWide 17 85229 3 [2, 2, 11, 13, 149] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small11, small13, small149, trivial⟩) (by decide +kernel)
    have prime216 := certWide 17 85523 2 [2, 61, 701] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small61, small701, trivial⟩) (by decide +kernel)
    have prime217 := certWide 17 88019 2 [2, 7, 6287] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small7, prime63, trivial⟩) (by decide +kernel)
    have prime218 := certWide 17 90481 14 [2, 2, 2, 2, 3, 5, 13, 29] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small5, small13, small29, trivial⟩) (by decide +kernel)
    have prime219 := certWide 17 91571 2 [2, 5, 9157] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, prime93, trivial⟩) (by decide +kernel)
    have prime220 := certWide 17 94439 7 [2, 23, 2053] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small23, small2053, trivial⟩) (by decide +kernel)
    have prime221 := certWide 17 95419 3 [2, 3, 3, 3, 3, 19, 31] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small3, small3, small19, small31, trivial⟩) (by decide +kernel)
    have prime222 := certWide 17 98779 2 [2, 3, 101, 163] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small101, small163, trivial⟩) (by decide +kernel)
    have prime223 := certWide 17 99367 3 [2, 3, 16561] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, prime135, trivial⟩) (by decide +kernel)
    have prime224 := certWide 17 102013 5 [2, 2, 3, 8501] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, prime86, trivial⟩) (by decide +kernel)
    exact ⟨prime193, prime194, prime195, prime196, prime197, prime198, prime199, prime200, prime201, prime202, prime203, prime204, prime205, prime206, prime207, prime208, prime209, prime210, prime211, prime212, prime213, prime214, prime215, prime216, prime217, prime218, prime219, prime220, prime221, prime222, prime223, prime224⟩

  have block8 :
      Nat.Prime 103681 ∧ Nat.Prime 105167 ∧ Nat.Prime 113027 ∧ Nat.Prime 114467 ∧ Nat.Prime 116537 ∧ Nat.Prime 116849 ∧ Nat.Prime 118081 ∧ Nat.Prime 118549 ∧ Nat.Prime 127607 ∧ Nat.Prime 132697 ∧ Nat.Prime 135281 ∧ Nat.Prime 141961 ∧ Nat.Prime 144481 ∧ Nat.Prime 145021 ∧ Nat.Prime 148921 ∧ Nat.Prime 149341 ∧ Nat.Prime 149381 ∧ Nat.Prime 149399 ∧ Nat.Prime 151813 ∧ Nat.Prime 156719 ∧ Nat.Prime 158371 ∧ Nat.Prime 162343 ∧ Nat.Prime 174221 ∧ Nat.Prime 181157 ∧ Nat.Prime 191341 ∧ Nat.Prime 193597 ∧ Nat.Prime 194479 ∧ Nat.Prime 195493 ∧ Nat.Prime 196331 ∧ Nat.Prime 206123 ∧ Nat.Prime 210299 ∧ Nat.Prime 215833 := by
    have prime31 := block1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime44 := block2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime126 := block4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime177 := block6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime188 := block6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime191 := block6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime199 := block7.2.2.2.2.2.2.1
    have prime208 := block7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small13 : Nat.Prime 13 := by norm_num
    have small17 : Nat.Prime 17 := by norm_num
    have small19 : Nat.Prime 19 := by norm_num
    have small23 : Nat.Prime 23 := by norm_num
    have small29 : Nat.Prime 29 := by norm_num
    have small31 : Nat.Prime 31 := by norm_num
    have small37 : Nat.Prime 37 := by norm_num
    have small41 : Nat.Prime 41 := by norm_num
    have small43 : Nat.Prime 43 := by norm_num
    have small67 : Nat.Prime 67 := by norm_num
    have small73 : Nat.Prime 73 := by norm_num
    have small79 : Nat.Prime 79 := by norm_num
    have small89 : Nat.Prime 89 := by norm_num
    have small97 : Nat.Prime 97 := by norm_num
    have small109 : Nat.Prime 109 := by norm_num
    have small127 : Nat.Prime 127 := by norm_num
    have small131 : Nat.Prime 131 := by norm_num
    have small281 : Nat.Prime 281 := by norm_num
    have small311 : Nat.Prime 311 := by norm_num
    have small617 : Nat.Prime 617 := by norm_num
    have small677 : Nat.Prime 677 := by norm_num
    have small1063 : Nat.Prime 1063 := by norm_num
    have small1481 : Nat.Prime 1481 := by norm_num
    have small1823 : Nat.Prime 1823 := by norm_num
    have small2081 : Nat.Prime 2081 := by norm_num
    have small2417 : Nat.Prime 2417 := by norm_num
    have prime225 := certWide 17 103681 11 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small2, small2, small2, small3, small3, small3, small3, small5, trivial⟩) (by decide +kernel)
    have prime226 := certWide 17 105167 5 [2, 52583] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime191, trivial⟩) (by decide +kernel)
    have prime227 := certWide 17 113027 2 [2, 31, 1823] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small31, small1823, trivial⟩) (by decide +kernel)
    have prime228 := certWide 17 114467 2 [2, 11, 11, 11, 43] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small11, small11, small11, small43, trivial⟩) (by decide +kernel)
    have prime229 := certWide 17 116537 3 [2, 2, 2, 7, 2081] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small7, small2081, trivial⟩) (by decide +kernel)
    have prime230 := certWide 17 116849 3 [2, 2, 2, 2, 67, 109] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small67, small109, trivial⟩) (by decide +kernel)
    have prime231 := certWide 17 118081 13 [2, 2, 2, 2, 2, 2, 3, 3, 5, 41] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small2, small3, small3, small5, small41, trivial⟩) (by decide +kernel)
    have prime232 := certWide 17 118549 13 [2, 2, 3, 3, 37, 89] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small37, small89, trivial⟩) (by decide +kernel)
    have prime233 := certWide 17 127607 5 [2, 63803] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime199, trivial⟩) (by decide +kernel)
    have prime234 := certWide 18 132697 7 [2, 2, 2, 3, 3, 19, 97] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small3, small19, small97, trivial⟩) (by decide +kernel)
    have prime235 := certWide 18 135281 6 [2, 2, 2, 2, 5, 19, 89] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small5, small19, small89, trivial⟩) (by decide +kernel)
    have prime236 := certWide 18 141961 31 [2, 2, 2, 3, 5, 7, 13, 13] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small5, small7, small13, small13, trivial⟩) (by decide +kernel)
    have prime237 := certWide 18 144481 11 [2, 2, 2, 2, 2, 3, 5, 7, 43] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small3, small5, small7, small43, trivial⟩) (by decide +kernel)
    have prime238 := certWide 18 145021 2 [2, 2, 3, 5, 2417] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small5, small2417, trivial⟩) (by decide +kernel)
    have prime239 := certWide 18 148921 13 [2, 2, 2, 3, 5, 17, 73] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small5, small17, small73, trivial⟩) (by decide +kernel)
    have prime240 := certWide 18 149341 2 [2, 2, 3, 5, 19, 131] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small5, small19, small131, trivial⟩) (by decide +kernel)
    have prime241 := certWide 18 149381 3 [2, 2, 5, 7, 11, 97] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small7, small11, small97, trivial⟩) (by decide +kernel)
    have prime242 := certWide 18 149399 17 [2, 74699] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime208, trivial⟩) (by decide +kernel)
    have prime243 := certWide 18 151813 2 [2, 2, 3, 3, 4217] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, prime31, trivial⟩) (by decide +kernel)
    have prime244 := certWide 18 156719 19 [2, 127, 617] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small127, small617, trivial⟩) (by decide +kernel)
    have prime245 := certWide 18 158371 2 [2, 3, 5, 5279] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small5, prime44, trivial⟩) (by decide +kernel)
    have prime246 := certWide 18 162343 3 [2, 3, 3, 29, 311] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small29, small311, trivial⟩) (by decide +kernel)
    have prime247 := certWide 18 174221 2 [2, 2, 5, 31, 281] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small31, small281, trivial⟩) (by decide +kernel)
    have prime248 := certWide 18 181157 2 [2, 2, 45289] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, prime188, trivial⟩) (by decide +kernel)
    have prime249 := certWide 18 191341 2 [2, 2, 3, 3, 5, 1063] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small5, small1063, trivial⟩) (by decide +kernel)
    have prime250 := certWide 18 193597 2 [2, 2, 3, 13, 17, 73] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small13, small17, small73, trivial⟩) (by decide +kernel)
    have prime251 := certWide 18 194479 3 [2, 3, 32413] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, prime177, trivial⟩) (by decide +kernel)
    have prime252 := certWide 18 195493 5 [2, 2, 3, 11, 1481] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small11, small1481, trivial⟩) (by decide +kernel)
    have prime253 := certWide 18 196331 2 [2, 5, 29, 677] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, small29, small677, trivial⟩) (by decide +kernel)
    have prime254 := certWide 18 206123 2 [2, 7, 14723] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small7, prime126, trivial⟩) (by decide +kernel)
    have prime255 := certWide 18 210299 2 [2, 11, 11, 11, 79] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small11, small11, small11, small79, trivial⟩) (by decide +kernel)
    have prime256 := certWide 18 215833 5 [2, 2, 2, 3, 17, 23, 23] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small17, small23, small23, trivial⟩) (by decide +kernel)
    exact ⟨prime225, prime226, prime227, prime228, prime229, prime230, prime231, prime232, prime233, prime234, prime235, prime236, prime237, prime238, prime239, prime240, prime241, prime242, prime243, prime244, prime245, prime246, prime247, prime248, prime249, prime250, prime251, prime252, prime253, prime254, prime255, prime256⟩

  have block9 :
      Nat.Prime 220279 ∧ Nat.Prime 228707 ∧ Nat.Prime 228733 ∧ Nat.Prime 230107 ∧ Nat.Prime 252913 ∧ Nat.Prime 262049 ∧ Nat.Prime 263761 ∧ Nat.Prime 263827 ∧ Nat.Prime 268841 ∧ Nat.Prime 277421 ∧ Nat.Prime 289109 ∧ Nat.Prime 293107 ∧ Nat.Prime 331339 ∧ Nat.Prime 334667 ∧ Nat.Prime 334681 ∧ Nat.Prime 349291 ∧ Nat.Prime 354097 ∧ Nat.Prime 375103 ∧ Nat.Prime 376769 ∧ Nat.Prime 390343 ∧ Nat.Prime 399647 ∧ Nat.Prime 413071 ∧ Nat.Prime 414311 ∧ Nat.Prime 414929 ∧ Nat.Prime 424187 ∧ Nat.Prime 425801 ∧ Nat.Prime 442699 ∧ Nat.Prime 468697 ∧ Nat.Prime 481009 ∧ Nat.Prime 505643 ∧ Nat.Prime 513047 ∧ Nat.Prime 514859 := by
    have prime7 := block1.2.2.2.2.2.2.1
    have prime14 := block1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime21 := block1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime34 := block2.2.1
    have prime71 := block3.2.2.2.2.2.2.1
    have prime89 := block3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime125 := block4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime164 := block6.2.2.1
    have prime181 := block6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime182 := block6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime205 := block7.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime206 := block7.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small13 : Nat.Prime 13 := by norm_num
    have small19 : Nat.Prime 19 := by norm_num
    have small23 : Nat.Prime 23 := by norm_num
    have small29 : Nat.Prime 29 := by norm_num
    have small37 : Nat.Prime 37 := by norm_num
    have small41 : Nat.Prime 41 := by norm_num
    have small47 : Nat.Prime 47 := by norm_num
    have small59 : Nat.Prime 59 := by norm_num
    have small67 : Nat.Prime 67 := by norm_num
    have small71 : Nat.Prime 71 := by norm_num
    have small97 : Nat.Prime 97 := by norm_num
    have small127 : Nat.Prime 127 := by norm_num
    have small157 : Nat.Prime 157 := by norm_num
    have small173 : Nat.Prime 173 := by norm_num
    have small229 : Nat.Prime 229 := by norm_num
    have small281 : Nat.Prime 281 := by norm_num
    have small331 : Nat.Prime 331 := by norm_num
    have small389 : Nat.Prime 389 := by norm_num
    have small431 : Nat.Prime 431 := by norm_num
    have small479 : Nat.Prime 479 := by norm_num
    have small661 : Nat.Prime 661 := by norm_num
    have small739 : Nat.Prime 739 := by norm_num
    have small809 : Nat.Prime 809 := by norm_num
    have small911 : Nat.Prime 911 := by norm_num
    have small971 : Nat.Prime 971 := by norm_num
    have small2027 : Nat.Prime 2027 := by norm_num
    have small2129 : Nat.Prime 2129 := by norm_num
    have small2459 : Nat.Prime 2459 := by norm_num
    have small2789 : Nat.Prime 2789 := by norm_num
    have prime257 := certWide 18 220279 3 [2, 3, 36713] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, prime181, trivial⟩) (by decide +kernel)
    have prime258 := certWide 18 228707 2 [2, 173, 661] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small173, small661, trivial⟩) (by decide +kernel)
    have prime259 := certWide 18 228733 2 [2, 2, 3, 7, 7, 389] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small7, small7, small389, trivial⟩) (by decide +kernel)
    have prime260 := certWide 18 230107 5 [2, 3, 38351] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, prime182, trivial⟩) (by decide +kernel)
    have prime261 := certWide 18 252913 5 [2, 2, 2, 2, 3, 11, 479] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small11, small479, trivial⟩) (by decide +kernel)
    have prime262 := certWide 18 262049 3 [2, 2, 2, 2, 2, 19, 431] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small19, small431, trivial⟩) (by decide +kernel)
    have prime263 := certWide 19 263761 17 [2, 2, 2, 2, 3, 5, 7, 157] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small5, small7, small157, trivial⟩) (by decide +kernel)
    have prime264 := certWide 19 263827 7 [2, 3, 3, 14657] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, prime125, trivial⟩) (by decide +kernel)
    have prime265 := certWide 19 268841 3 [2, 2, 2, 5, 11, 13, 47] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small5, small11, small13, small47, trivial⟩) (by decide +kernel)
    have prime266 := certWide 19 277421 2 [2, 2, 5, 11, 13, 97] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small11, small13, small97, trivial⟩) (by decide +kernel)
    have prime267 := certWide 19 289109 2 [2, 2, 72277] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, prime205, trivial⟩) (by decide +kernel)
    have prime268 := certWide 19 293107 11 [2, 3, 11, 4441] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small11, prime34, trivial⟩) (by decide +kernel)
    have prime269 := certWide 19 331339 2 [2, 3, 7, 7, 7, 7, 23] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small7, small7, small7, small7, small23, trivial⟩) (by decide +kernel)
    have prime270 := certWide 19 334667 2 [2, 19, 8807] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small19, prime89, trivial⟩) (by decide +kernel)
    have prime271 := certWide 19 334681 11 [2, 2, 2, 3, 5, 2789] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small5, small2789, trivial⟩) (by decide +kernel)
    have prime272 := certWide 19 349291 3 [2, 3, 3, 5, 3881] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small5, prime21, trivial⟩) (by decide +kernel)
    have prime273 := certWide 19 354097 5 [2, 2, 2, 2, 3, 3, 2459] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small3, small2459, trivial⟩) (by decide +kernel)
    have prime274 := certWide 19 375103 5 [2, 3, 3, 7, 13, 229] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small7, small13, small229, trivial⟩) (by decide +kernel)
    have prime275 := certWide 19 376769 6 [2, 2, 2, 2, 2, 2, 7, 29, 29] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small2, small7, small29, small29, trivial⟩) (by decide +kernel)
    have prime276 := certWide 19 390343 3 [2, 3, 67, 971] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small67, small971, trivial⟩) (by decide +kernel)
    have prime277 := certWide 19 399647 5 [2, 13, 19, 809] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small13, small19, small809, trivial⟩) (by decide +kernel)
    have prime278 := certWide 19 413071 7 [2, 3, 5, 7, 7, 281] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small5, small7, small7, small281, trivial⟩) (by decide +kernel)
    have prime279 := certWide 19 414311 7 [2, 5, 13, 3187] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, small13, prime7, trivial⟩) (by decide +kernel)
    have prime280 := certWide 19 414929 3 [2, 2, 2, 2, 25933] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, prime164, trivial⟩) (by decide +kernel)
    have prime281 := certWide 19 424187 2 [2, 7, 41, 739] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small7, small41, small739, trivial⟩) (by decide +kernel)
    have prime282 := certWide 19 425801 6 [2, 2, 2, 5, 5, 2129] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small5, small5, small2129, trivial⟩) (by decide +kernel)
    have prime283 := certWide 19 442699 2 [2, 3, 73783] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, prime206, trivial⟩) (by decide +kernel)
    have prime284 := certWide 19 468697 7 [2, 2, 2, 3, 59, 331] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small59, small331, trivial⟩) (by decide +kernel)
    have prime285 := certWide 19 481009 29 [2, 2, 2, 2, 3, 11, 911] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small11, small911, trivial⟩) (by decide +kernel)
    have prime286 := certWide 19 505643 2 [2, 37, 6833] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small37, prime71, trivial⟩) (by decide +kernel)
    have prime287 := certWide 19 513047 5 [2, 71, 3613] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small71, prime14, trivial⟩) (by decide +kernel)
    have prime288 := certWide 19 514859 2 [2, 127, 2027] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small127, small2027, trivial⟩) (by decide +kernel)
    exact ⟨prime257, prime258, prime259, prime260, prime261, prime262, prime263, prime264, prime265, prime266, prime267, prime268, prime269, prime270, prime271, prime272, prime273, prime274, prime275, prime276, prime277, prime278, prime279, prime280, prime281, prime282, prime283, prime284, prime285, prime286, prime287, prime288⟩

  have block10 :
      Nat.Prime 519121 ∧ Nat.Prime 524099 ∧ Nat.Prime 575963 ∧ Nat.Prime 616069 ∧ Nat.Prime 650623 ∧ Nat.Prime 666073 ∧ Nat.Prime 696053 ∧ Nat.Prime 711947 ∧ Nat.Prime 725867 ∧ Nat.Prime 736357 ∧ Nat.Prime 770039 ∧ Nat.Prime 792991 ∧ Nat.Prime 856693 ∧ Nat.Prime 867007 ∧ Nat.Prime 870127 ∧ Nat.Prime 884881 ∧ Nat.Prime 891679 ∧ Nat.Prime 921197 ∧ Nat.Prime 962671 ∧ Nat.Prime 968089 ∧ Nat.Prime 979921 ∧ Nat.Prime 1088419 ∧ Nat.Prime 1148047 ∧ Nat.Prime 1163339 ∧ Nat.Prime 1172429 ∧ Nat.Prime 1177987 ∧ Nat.Prime 1418581 ∧ Nat.Prime 1429117 ∧ Nat.Prime 1429913 ∧ Nat.Prime 1475861 ∧ Nat.Prime 1494781 ∧ Nat.Prime 1500413 := by
    have prime11 := block1.2.2.2.2.2.2.2.2.2.2.1
    have prime36 := block2.2.2.2.1
    have prime94 := block3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime108 := block4.2.2.2.2.2.2.2.2.2.2.2.1
    have prime134 := block5.2.2.2.2.2.1
    have prime161 := block6.1
    have prime176 := block6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime192 := block6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have prime196 := block7.2.2.2.1
    have prime238 := block8.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime249 := block8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime253 := block8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime262 := block9.2.2.2.2.2.1
    have prime268 := block9.2.2.2.2.2.2.2.2.2.2.2.1
    have prime274 := block9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small13 : Nat.Prime 13 := by norm_num
    have small17 : Nat.Prime 17 := by norm_num
    have small19 : Nat.Prime 19 := by norm_num
    have small23 : Nat.Prime 23 := by norm_num
    have small29 : Nat.Prime 29 := by norm_num
    have small31 : Nat.Prime 31 := by norm_num
    have small37 : Nat.Prime 37 := by norm_num
    have small53 : Nat.Prime 53 := by norm_num
    have small61 : Nat.Prime 61 := by norm_num
    have small71 : Nat.Prime 71 := by norm_num
    have small89 : Nat.Prime 89 := by norm_num
    have small103 : Nat.Prime 103 := by norm_num
    have small109 : Nat.Prime 109 := by norm_num
    have small157 : Nat.Prime 157 := by norm_num
    have small193 : Nat.Prime 193 := by norm_num
    have small283 : Nat.Prime 283 := by norm_num
    have small353 : Nat.Prime 353 := by norm_num
    have small421 : Nat.Prime 421 := by norm_num
    have small449 : Nat.Prime 449 := by norm_num
    have small521 : Nat.Prime 521 := by norm_num
    have small577 : Nat.Prime 577 := by norm_num
    have small641 : Nat.Prime 641 := by norm_num
    have small677 : Nat.Prime 677 := by norm_num
    have small739 : Nat.Prime 739 := by norm_num
    have small983 : Nat.Prime 983 := by norm_num
    have small1229 : Nat.Prime 1229 := by norm_num
    have small1361 : Nat.Prime 1361 := by norm_num
    have small2213 : Nat.Prime 2213 := by norm_num
    have prime289 := certWide 19 519121 23 [2, 2, 2, 2, 3, 3, 5, 7, 103] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small3, small5, small7, small103, trivial⟩) (by decide +kernel)
    have prime290 := certWide 19 524099 2 [2, 262049] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime262, trivial⟩) (by decide +kernel)
    have prime291 := certWide 20 575963 2 [2, 61, 4721] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small61, prime36, trivial⟩) (by decide +kernel)
    have prime292 := certWide 20 616069 2 [2, 2, 3, 3, 109, 157] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small109, small157, trivial⟩) (by decide +kernel)
    have prime293 := certWide 20 650623 5 [2, 3, 7, 7, 2213] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small7, small7, small2213, trivial⟩) (by decide +kernel)
    have prime294 := certWide 20 666073 5 [2, 2, 2, 3, 3, 11, 29, 29] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small3, small11, small29, small29, trivial⟩) (by decide +kernel)
    have prime295 := certWide 20 696053 2 [2, 2, 7, 24859] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small7, prime161, trivial⟩) (by decide +kernel)
    have prime296 := certWide 20 711947 2 [2, 31, 11483] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small31, prime108, trivial⟩) (by decide +kernel)
    have prime297 := certWide 20 725867 2 [2, 17, 37, 577] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small17, small37, small577, trivial⟩) (by decide +kernel)
    have prime298 := certWide 20 736357 5 [2, 2, 3, 61363] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, prime196, trivial⟩) (by decide +kernel)
    have prime299 := certWide 20 770039 7 [2, 521, 739] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small521, small739, trivial⟩) (by decide +kernel)
    have prime300 := certWide 20 792991 6 [2, 3, 3, 3, 3, 5, 11, 89] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small3, small3, small5, small11, small89, trivial⟩) (by decide +kernel)
    have prime301 := certWide 20 856693 6 [2, 2, 3, 3, 53, 449] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small53, small449, trivial⟩) (by decide +kernel)
    have prime302 := certWide 20 867007 3 [2, 3, 3, 7, 7, 983] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small7, small7, small983, trivial⟩) (by decide +kernel)
    have prime303 := certWide 20 870127 3 [2, 3, 145021] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, prime238, trivial⟩) (by decide +kernel)
    have prime304 := certWide 20 884881 19 [2, 2, 2, 2, 3, 3, 5, 1229] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small3, small5, small1229, trivial⟩) (by decide +kernel)
    have prime305 := certWide 20 891679 15 [2, 3, 353, 421] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small353, small421, trivial⟩) (by decide +kernel)
    have prime306 := certWide 20 921197 2 [2, 2, 17, 19, 23, 31] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small17, small19, small23, small31, trivial⟩) (by decide +kernel)
    have prime307 := certWide 20 962671 13 [2, 3, 5, 32089] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small5, prime176, trivial⟩) (by decide +kernel)
    have prime308 := certWide 20 968089 13 [2, 2, 2, 3, 11, 19, 193] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small11, small19, small193, trivial⟩) (by decide +kernel)
    have prime309 := certWide 20 979921 13 [2, 2, 2, 2, 3, 3, 5, 1361] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small3, small5, small1361, trivial⟩) (by decide +kernel)
    have prime310 := certWide 21 1088419 2 [2, 3, 283, 641] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small283, small641, trivial⟩) (by decide +kernel)
    have prime311 := certWide 21 1148047 6 [2, 3, 191341] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, prime249, trivial⟩) (by decide +kernel)
    have prime312 := certWide 21 1163339 2 [2, 11, 52879] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small11, prime192, trivial⟩) (by decide +kernel)
    have prime313 := certWide 21 1172429 2 [2, 2, 293107] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, prime268, trivial⟩) (by decide +kernel)
    have prime314 := certWide 21 1177987 3 [2, 3, 196331] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, prime253, trivial⟩) (by decide +kernel)
    have prime315 := certWide 21 1418581 2 [2, 2, 3, 3, 3, 5, 37, 71] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small3, small5, small37, small71, trivial⟩) (by decide +kernel)
    have prime316 := certWide 21 1429117 2 [2, 2, 3, 13, 9161] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small13, prime94, trivial⟩) (by decide +kernel)
    have prime317 := certWide 21 1429913 3 [2, 2, 2, 11, 16249] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small11, prime134, trivial⟩) (by decide +kernel)
    have prime318 := certWide 21 1475861 2 [2, 2, 5, 109, 677] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small109, small677, trivial⟩) (by decide +kernel)
    have prime319 := certWide 21 1494781 13 [2, 2, 3, 5, 7, 3559] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small5, small7, prime11, trivial⟩) (by decide +kernel)
    have prime320 := certWide 21 1500413 2 [2, 2, 375103] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, prime274, trivial⟩) (by decide +kernel)
    exact ⟨prime289, prime290, prime291, prime292, prime293, prime294, prime295, prime296, prime297, prime298, prime299, prime300, prime301, prime302, prime303, prime304, prime305, prime306, prime307, prime308, prime309, prime310, prime311, prime312, prime313, prime314, prime315, prime316, prime317, prime318, prime319, prime320⟩

  have block11 :
      Nat.Prime 1524871 ∧ Nat.Prime 1631519 ∧ Nat.Prime 1632781 ∧ Nat.Prime 1637633 ∧ Nat.Prime 1638311 ∧ Nat.Prime 1685833 ∧ Nat.Prime 1746181 ∧ Nat.Prime 1820837 ∧ Nat.Prime 1917511 ∧ Nat.Prime 1947733 ∧ Nat.Prime 2082727 ∧ Nat.Prime 2082863 ∧ Nat.Prime 2091871 ∧ Nat.Prime 2134589 ∧ Nat.Prime 2159719 ∧ Nat.Prime 2180683 ∧ Nat.Prime 2270449 ∧ Nat.Prime 2534009 ∧ Nat.Prime 2840161 ∧ Nat.Prime 2878409 ∧ Nat.Prime 3080159 ∧ Nat.Prime 3084989 ∧ Nat.Prime 3348419 ∧ Nat.Prime 3483913 ∧ Nat.Prime 3614671 ∧ Nat.Prime 3783709 ∧ Nat.Prime 3869111 ∧ Nat.Prime 3974681 ∧ Nat.Prime 3996439 ∧ Nat.Prime 4107419 := by
    have prime11 := block1.2.2.2.2.2.2.2.2.2.2.1
    have prime15 := block1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime26 := block1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime65 := block3.1
    have prime74 := block3.2.2.2.2.2.2.2.2.2.1
    have prime81 := block3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime87 := block3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime96 := block3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have prime132 := block5.2.2.2.1
    have prime139 := block5.2.2.2.2.2.2.2.2.2.2.1
    have prime168 := block6.2.2.2.2.2.2.1
    have prime175 := block6.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime183 := block6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime184 := block6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime223 := block7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime229 := block8.2.2.2.2.1
    have prime294 := block10.2.2.2.2.2.1
    have prime299 := block10.2.2.2.2.2.2.2.2.2.2.1
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small13 : Nat.Prime 13 := by norm_num
    have small17 : Nat.Prime 17 := by norm_num
    have small19 : Nat.Prime 19 := by norm_num
    have small23 : Nat.Prime 23 := by norm_num
    have small31 : Nat.Prime 31 := by norm_num
    have small43 : Nat.Prime 43 := by norm_num
    have small47 : Nat.Prime 47 := by norm_num
    have small61 : Nat.Prime 61 := by norm_num
    have small73 : Nat.Prime 73 := by norm_num
    have small89 : Nat.Prime 89 := by norm_num
    have small97 : Nat.Prime 97 := by norm_num
    have small107 : Nat.Prime 107 := by norm_num
    have small109 : Nat.Prime 109 := by norm_num
    have small113 : Nat.Prime 113 := by norm_num
    have small173 : Nat.Prime 173 := by norm_num
    have small193 : Nat.Prime 193 := by norm_num
    have small397 : Nat.Prime 397 := by norm_num
    have small463 : Nat.Prime 463 := by norm_num
    have small641 : Nat.Prime 641 := by norm_num
    have small761 : Nat.Prime 761 := by norm_num
    have small947 : Nat.Prime 947 := by norm_num
    have small1723 : Nat.Prime 1723 := by norm_num
    have small1783 : Nat.Prime 1783 := by norm_num
    have small2113 : Nat.Prime 2113 := by norm_num
    have small2129 : Nat.Prime 2129 := by norm_num
    have prime321 := certWide 21 1524871 3 [2, 3, 3, 5, 16943] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small5, prime139, trivial⟩) (by decide +kernel)
    have prime322 := certWide 21 1540079 7 [2, 770039] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime299, trivial⟩) (by decide +kernel)
    have prime323 := certWide 21 1631519 7 [2, 7, 116537] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small7, prime229, trivial⟩) (by decide +kernel)
    have prime324 := certWide 21 1632781 6 [2, 2, 3, 3, 5, 47, 193] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small5, small47, small193, trivial⟩) (by decide +kernel)
    have prime325 := certWide 21 1637633 3 [2, 2, 2, 2, 2, 2, 2, 2, 6397] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small2, small2, small2, prime65, trivial⟩) (by decide +kernel)
    have prime326 := certWide 21 1638311 11 [2, 5, 173, 947] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, small173, small947, trivial⟩) (by decide +kernel)
    have prime327 := certWide 21 1674209 3 [2, 2, 2, 2, 2, 113, 463] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small113, small463, trivial⟩) (by decide +kernel)
    have prime328 := certWide 21 1685833 5 [2, 2, 2, 3, 19, 3697] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small19, prime15, trivial⟩) (by decide +kernel)
    have prime329 := certWide 21 1746181 2 [2, 2, 3, 3, 5, 89, 109] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small5, small89, small109, trivial⟩) (by decide +kernel)
    have prime330 := certWide 21 1820837 2 [2, 2, 17, 26777] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small17, prime168, trivial⟩) (by decide +kernel)
    have prime331 := certWide 21 1917511 6 [2, 3, 5, 7, 23, 397] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small5, small7, small23, small397, trivial⟩) (by decide +kernel)
    have prime332 := certWide 21 1947733 2 [2, 2, 3, 23, 7057] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small23, prime74, trivial⟩) (by decide +kernel)
    have prime333 := certWide 21 2082727 3 [2, 3, 3, 3, 38569] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small3, prime183, trivial⟩) (by decide +kernel)
    have prime334 := certWide 21 2082863 5 [2, 107, 9733] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small107, prime96, trivial⟩) (by decide +kernel)
    have prime335 := certWide 21 2091871 3 [2, 3, 3, 5, 11, 2113] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small5, small11, small2113, trivial⟩) (by decide +kernel)
    have prime336 := certWide 22 2134589 2 [2, 2, 17, 31391] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small17, prime175, trivial⟩) (by decide +kernel)
    have prime337 := certWide 22 2159719 3 [2, 3, 11, 43, 761] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small11, small43, small761, trivial⟩) (by decide +kernel)
    have prime338 := certWide 22 2180683 2 [2, 3, 3, 3, 3, 3, 7, 641] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small3, small3, small3, small7, small641, trivial⟩) (by decide +kernel)
    have prime339 := certWide 22 2270449 7 [2, 2, 2, 2, 3, 3, 15767] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small3, prime132, trivial⟩) (by decide +kernel)
    have prime340 := certWide 22 2534009 3 [2, 2, 2, 89, 3559] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small89, prime11, trivial⟩) (by decide +kernel)
    have prime341 := certWide 22 2840161 19 [2, 2, 2, 2, 2, 3, 5, 61, 97] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small3, small5, small61, small97, trivial⟩) (by decide +kernel)
    have prime342 := certWide 22 2878409 3 [2, 2, 2, 13, 13, 2129] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small13, small13, small2129, trivial⟩) (by decide +kernel)
    have prime343 := certWide 22 3080159 11 [2, 1540079] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime322, trivial⟩) (by decide +kernel)
    have prime344 := certWide 22 3084989 2 [2, 2, 97, 7951] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small97, prime81, trivial⟩) (by decide +kernel)
    have prime345 := certWide 22 3348419 2 [2, 1674209] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime327, trivial⟩) (by decide +kernel)
    have prime346 := certWide 22 3483913 7 [2, 2, 2, 3, 17, 8539] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small17, prime87, trivial⟩) (by decide +kernel)
    have prime347 := certWide 22 3614671 3 [2, 3, 3, 5, 40163] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small5, prime184, trivial⟩) (by decide +kernel)
    have prime348 := certWide 22 3783709 10 [2, 2, 3, 3, 61, 1723] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small61, small1723, trivial⟩) (by decide +kernel)
    have prime349 := certWide 22 3869111 7 [2, 5, 7, 31, 1783] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, small7, small31, small1783, trivial⟩) (by decide +kernel)
    have prime350 := certWide 22 3974681 3 [2, 2, 2, 5, 99367] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small5, prime223, trivial⟩) (by decide +kernel)
    have prime351 := certWide 22 3996439 3 [2, 3, 666073] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, prime294, trivial⟩) (by decide +kernel)
    have prime352 := certWide 22 4107419 2 [2, 7, 73, 4019] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small7, small73, prime26, trivial⟩) (by decide +kernel)
    exact ⟨prime321, prime323, prime324, prime325, prime326, prime328, prime329, prime330, prime331, prime332, prime333, prime334, prime335, prime336, prime337, prime338, prime339, prime340, prime341, prime342, prime343, prime344, prime345, prime346, prime347, prime348, prime349, prime350, prime351, prime352⟩

  have block12 :
      Nat.Prime 4196147 ∧ Nat.Prime 4242109 ∧ Nat.Prime 4864603 ∧ Nat.Prime 5156609 ∧ Nat.Prime 5230213 ∧ Nat.Prime 5361157 ∧ Nat.Prime 5598553 ∧ Nat.Prime 5644193 ∧ Nat.Prime 5784761 ∧ Nat.Prime 6696839 ∧ Nat.Prime 6719441 ∧ Nat.Prime 7245551 ∧ Nat.Prime 7499153 ∧ Nat.Prime 7706869 ∧ Nat.Prime 7729663 ∧ Nat.Prime 7743217 ∧ Nat.Prime 8670071 ∧ Nat.Prime 9143689 ∧ Nat.Prime 9286663 ∧ Nat.Prime 9326711 ∧ Nat.Prime 10079717 ∧ Nat.Prime 10372619 ∧ Nat.Prime 10772893 ∧ Nat.Prime 11700761 ∧ Nat.Prime 15280387 ∧ Nat.Prime 15935707 ∧ Nat.Prime 16692259 ∧ Nat.Prime 16771169 ∧ Nat.Prime 16840093 ∧ Nat.Prime 17670691 ∧ Nat.Prime 17754533 ∧ Nat.Prime 18004957 := by
    have prime51 := block2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime66 := block3.2.1
    have prime72 := block3.2.2.2.2.2.2.2.1
    have prime76 := block3.2.2.2.2.2.2.2.2.2.2.2.1
    have prime112 := block4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime113 := block4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime140 := block5.2.2.2.2.2.2.2.2.2.2.2.1
    have prime149 := block5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime151 := block5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime152 := block5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime195 := block7.2.2.1
    have prime201 := block7.2.2.2.2.2.2.2.2.1
    have prime210 := block7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime220 := block7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime239 := block8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime261 := block9.2.2.2.2.1
    have prime284 := block9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime290 := block10.2.1
    have prime302 := block10.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime320 := block10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have prime345 := block11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small13 : Nat.Prime 13 := by norm_num
    have small17 : Nat.Prime 17 := by norm_num
    have small43 : Nat.Prime 43 := by norm_num
    have small47 : Nat.Prime 47 := by norm_num
    have small67 : Nat.Prime 67 := by norm_num
    have small71 : Nat.Prime 71 := by norm_num
    have small73 : Nat.Prime 73 := by norm_num
    have small83 : Nat.Prime 83 := by norm_num
    have small101 : Nat.Prime 101 := by norm_num
    have small127 : Nat.Prime 127 := by norm_num
    have small157 : Nat.Prime 157 := by norm_num
    have small181 : Nat.Prime 181 := by norm_num
    have small233 : Nat.Prime 233 := by norm_num
    have small251 : Nat.Prime 251 := by norm_num
    have small307 : Nat.Prime 307 := by norm_num
    have small383 : Nat.Prime 383 := by norm_num
    have small389 : Nat.Prime 389 := by norm_num
    have small479 : Nat.Prime 479 := by norm_num
    have small487 : Nat.Prime 487 := by norm_num
    have small661 : Nat.Prime 661 := by norm_num
    have small757 : Nat.Prime 757 := by norm_num
    have small1823 : Nat.Prime 1823 := by norm_num
    have small2579 : Nat.Prime 2579 := by norm_num
    have prime353 := certWide 23 4196147 2 [2, 101, 20773] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small101, prime152, trivial⟩) (by decide +kernel)
    have prime354 := certWide 23 4242109 6 [2, 2, 3, 13, 71, 383] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small13, small71, small383, trivial⟩) (by decide +kernel)
    have prime355 := certWide 23 4864603 2 [2, 3, 67, 12101] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small67, prime112, trivial⟩) (by decide +kernel)
    have prime356 := certWide 23 5156609 3 [2, 2, 2, 2, 2, 2, 2, 2, 20143] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small2, small2, small2, prime151, trivial⟩) (by decide +kernel)
    have prime357 := certWide 23 5230213 6 [2, 2, 3, 13, 13, 2579] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small13, small13, small2579, trivial⟩) (by decide +kernel)
    have prime358 := certWide 23 5361157 2 [2, 2, 3, 3, 148921] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, prime239, trivial⟩) (by decide +kernel)
    have prime359 := certWide 23 5598553 5 [2, 2, 2, 3, 479, 487] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small479, small487, trivial⟩) (by decide +kernel)
    have prime360 := certWide 23 5644193 3 [2, 2, 2, 2, 2, 233, 757] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small233, small757, trivial⟩) (by decide +kernel)
    have prime361 := certWide 23 5784761 3 [2, 2, 2, 5, 17, 47, 181] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small5, small17, small47, small181, trivial⟩) (by decide +kernel)
    have prime362 := certWide 23 6696839 7 [2, 3348419] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime345, trivial⟩) (by decide +kernel)
    have prime363 := certWide 23 6719441 3 [2, 2, 2, 2, 5, 7, 13, 13, 71] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small5, small7, small13, small13, small71, trivial⟩) (by decide +kernel)
    have prime364 := certWide 23 7245551 22 [2, 5, 5, 13, 71, 157] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, small5, small13, small71, small157, trivial⟩) (by decide +kernel)
    have prime365 := certWide 23 7499153 3 [2, 2, 2, 2, 468697] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, prime284, trivial⟩) (by decide +kernel)
    have prime366 := certWide 23 7706869 2 [2, 2, 3, 13, 127, 389] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small13, small127, small389, trivial⟩) (by decide +kernel)
    have prime367 := certWide 23 7729663 7 [2, 3, 17, 75781] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small17, prime210, trivial⟩) (by decide +kernel)
    have prime368 := certWide 23 7743217 5 [2, 2, 2, 2, 3, 13, 12409] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small13, prime113, trivial⟩) (by decide +kernel)
    have prime369 := certWide 24 8670071 7 [2, 5, 867007] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, prime302, trivial⟩) (by decide +kernel)
    have prime370 := certWide 24 9143689 19 [2, 2, 2, 3, 17, 73, 307] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small17, small73, small307, trivial⟩) (by decide +kernel)
    have prime371 := certWide 24 9286663 5 [2, 3, 7, 11, 20101] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small7, small11, prime149, trivial⟩) (by decide +kernel)
    have prime372 := certWide 24 9326711 7 [2, 5, 17, 83, 661] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, small17, small83, small661, trivial⟩) (by decide +kernel)
    have prime373 := certWide 24 10079717 2 [2, 2, 43, 58603] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small43, prime195, trivial⟩) (by decide +kernel)
    have prime374 := certWide 24 10372619 2 [2, 17, 47, 6491] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small17, small47, prime66, trivial⟩) (by decide +kernel)
    have prime375 := certWide 24 10772893 2 [2, 2, 3, 3, 3, 13, 7673] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small3, small13, prime76, trivial⟩) (by decide +kernel)
    have prime376 := certWide 24 11700761 3 [2, 2, 2, 5, 17, 17207] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small5, small17, prime140, trivial⟩) (by decide +kernel)
    have prime377 := certWide 24 15280387 3 [2, 3, 11, 127, 1823] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small11, small127, small1823, trivial⟩) (by decide +kernel)
    have prime378 := certWide 24 15935707 3 [2, 3, 3, 127, 6971] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small127, prime72, trivial⟩) (by decide +kernel)
    have prime379 := certWide 24 16692259 2 [2, 3, 11, 252913] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small11, prime261, trivial⟩) (by decide +kernel)
    have prime380 := certWide 24 16771169 3 [2, 2, 2, 2, 2, 524099] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, prime290, trivial⟩) (by decide +kernel)
    have prime381 := certWide 25 16840093 2 [2, 2, 3, 251, 5591] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small251, prime51, trivial⟩) (by decide +kernel)
    have prime382 := certWide 25 17670691 2 [2, 3, 3, 3, 5, 65447] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small3, small5, prime201, trivial⟩) (by decide +kernel)
    have prime383 := certWide 25 17754533 2 [2, 2, 47, 94439] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small47, prime220, trivial⟩) (by decide +kernel)
    have prime384 := certWide 25 18004957 2 [2, 2, 3, 1500413] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, prime320, trivial⟩) (by decide +kernel)
    exact ⟨prime353, prime354, prime355, prime356, prime357, prime358, prime359, prime360, prime361, prime362, prime363, prime364, prime365, prime366, prime367, prime368, prime369, prime370, prime371, prime372, prime373, prime374, prime375, prime376, prime377, prime378, prime379, prime380, prime381, prime382, prime383, prime384⟩

  have block13 :
      Nat.Prime 18653423 ∧ Nat.Prime 18847793 ∧ Nat.Prime 19708747 ∧ Nat.Prime 20208299 ∧ Nat.Prime 20745239 ∧ Nat.Prime 21776011 ∧ Nat.Prime 22627519 ∧ Nat.Prime 23123189 ∧ Nat.Prime 24705169 ∧ Nat.Prime 25795969 ∧ Nat.Prime 26235959 ∧ Nat.Prime 33542339 ∧ Nat.Prime 36324833 ∧ Nat.Prime 36961909 ∧ Nat.Prime 39165407 ∧ Nat.Prime 39752803 ∧ Nat.Prime 41078959 ∧ Nat.Prime 42535111 ∧ Nat.Prime 46803047 ∧ Nat.Prime 52418731 ∧ Nat.Prime 54476507 ∧ Nat.Prime 55945741 ∧ Nat.Prime 57081191 ∧ Nat.Prime 60310099 ∧ Nat.Prime 60689989 ∧ Nat.Prime 65573549 ∧ Nat.Prime 67422161 ∧ Nat.Prime 75309701 ∧ Nat.Prime 77303449 ∧ Nat.Prime 80949721 ∧ Nat.Prime 81088289 := by
    have prime23 := block1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime50 := block2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime59 := block2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime87 := block3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime102 := block4.2.2.2.2.2.1
    have prime115 := block4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime124 := block4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime127 := block4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime207 := block7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime226 := block8.2.1
    have prime277 := block9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime297 := block10.2.2.2.2.2.2.2.2.1
    have prime314 := block10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime328 := block11.2.2.2.2.2.1
    have prime340 := block11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime343 := block11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime372 := block12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime374 := block12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime376 := block12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime380 := block12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small13 : Nat.Prime 13 := by norm_num
    have small17 : Nat.Prime 17 := by norm_num
    have small19 : Nat.Prime 19 := by norm_num
    have small23 : Nat.Prime 23 := by norm_num
    have small31 : Nat.Prime 31 := by norm_num
    have small37 : Nat.Prime 37 := by norm_num
    have small41 : Nat.Prime 41 := by norm_num
    have small53 : Nat.Prime 53 := by norm_num
    have small71 : Nat.Prime 71 := by norm_num
    have small73 : Nat.Prime 73 := by norm_num
    have small79 : Nat.Prime 79 := by norm_num
    have small103 : Nat.Prime 103 := by norm_num
    have small193 : Nat.Prime 193 := by norm_num
    have small197 : Nat.Prime 197 := by norm_num
    have small211 : Nat.Prime 211 := by norm_num
    have small241 : Nat.Prime 241 := by norm_num
    have small263 : Nat.Prime 263 := by norm_num
    have small269 : Nat.Prime 269 := by norm_num
    have small271 : Nat.Prime 271 := by norm_num
    have small313 : Nat.Prime 313 := by norm_num
    have small379 : Nat.Prime 379 := by norm_num
    have small857 : Nat.Prime 857 := by norm_num
    have small859 : Nat.Prime 859 := by norm_num
    have small1103 : Nat.Prime 1103 := by norm_num
    have small1151 : Nat.Prime 1151 := by norm_num
    have small1699 : Nat.Prime 1699 := by norm_num
    have small1747 : Nat.Prime 1747 := by norm_num
    have small2687 : Nat.Prime 2687 := by norm_num
    have small2719 : Nat.Prime 2719 := by norm_num
    have prime385 := certWide 25 18653423 5 [2, 9326711] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime372, trivial⟩) (by decide +kernel)
    have prime386 := certWide 25 18847793 3 [2, 2, 2, 2, 1177987] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, prime314, trivial⟩) (by decide +kernel)
    have prime387 := certWide 25 19708747 5 [2, 3, 17, 23, 31, 271] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small17, small23, small31, small271, trivial⟩) (by decide +kernel)
    have prime388 := certWide 25 20208299 2 [2, 11, 73, 12583] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small11, small73, prime115, trivial⟩) (by decide +kernel)
    have prime389 := certWide 25 20745239 7 [2, 10372619] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime374, trivial⟩) (by decide +kernel)
    have prime390 := certWide 25 21776011 2 [2, 3, 5, 725867] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small5, prime297, trivial⟩) (by decide +kernel)
    have prime391 := certWide 25 22627519 6 [2, 3, 19, 73, 2719] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small19, small73, small2719, trivial⟩) (by decide +kernel)
    have prime392 := certWide 25 23123189 2 [2, 2, 11, 23, 73, 313] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small11, small23, small73, small313, trivial⟩) (by decide +kernel)
    have prime393 := certWide 25 23401523 2 [2, 11700761] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime376, trivial⟩) (by decide +kernel)
    have prime394 := certWide 25 24705169 13 [2, 2, 2, 2, 3, 19, 103, 263] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small19, small103, small263, trivial⟩) (by decide +kernel)
    have prime395 := certWide 25 25795969 7 [2, 2, 2, 2, 2, 2, 2, 3, 11, 31, 197] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small2, small2, small3, small11, small31, small197, trivial⟩) (by decide +kernel)
    have prime396 := certWide 25 26235959 17 [2, 7, 1103, 1699] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small7, small1103, small1699, trivial⟩) (by decide +kernel)
    have prime397 := certWide 25 33542339 2 [2, 16771169] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime380, trivial⟩) (by decide +kernel)
    have prime398 := certWide 26 36324833 3 [2, 2, 2, 2, 2, 79, 14369] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small79, prime124, trivial⟩) (by decide +kernel)
    have prime399 := certWide 26 36961909 2 [2, 2, 3, 3080159] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, prime343, trivial⟩) (by decide +kernel)
    have prime400 := certWide 26 39165407 7 [2, 7, 7, 399647] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small7, small7, prime277, trivial⟩) (by decide +kernel)
    have prime401 := certWide 26 39752803 3 [2, 3, 3, 3, 857, 859] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small3, small857, small859, trivial⟩) (by decide +kernel)
    have prime402 := certWide 26 41078959 3 [2, 3, 1747, 3919] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small1747, prime23, trivial⟩) (by decide +kernel)
    have prime403 := certWide 26 42535111 3 [2, 3, 5, 19, 74623] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small5, small19, prime207, trivial⟩) (by decide +kernel)
    have prime404 := certWide 26 46803047 5 [2, 23401523] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime393, trivial⟩) (by decide +kernel)
    have prime405 := certWide 26 52418731 10 [2, 3, 5, 7, 7, 13, 13, 211] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small5, small7, small7, small13, small13, small211, trivial⟩) (by decide +kernel)
    have prime406 := certWide 26 54476507 2 [2, 7, 37, 105167] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small7, small37, prime226, trivial⟩) (by decide +kernel)
    have prime407 := certWide 26 55945741 6 [2, 2, 3, 5, 53, 73, 241] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small5, small53, small73, small241, trivial⟩) (by decide +kernel)
    have prime408 := certWide 26 57081191 13 [2, 5, 379, 15061] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, small379, prime127, trivial⟩) (by decide +kernel)
    have prime409 := certWide 26 60310099 3 [2, 3, 3, 41, 71, 1151] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small41, small71, small1151, trivial⟩) (by decide +kernel)
    have prime410 := certWide 26 60689989 2 [2, 2, 3, 3, 1685833] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, prime328, trivial⟩) (by decide +kernel)
    have prime411 := certWide 26 65573549 2 [2, 2, 2687, 6101] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2687, prime59, trivial⟩) (by decide +kernel)
    have prime412 := certWide 27 67422161 6 [2, 2, 2, 2, 5, 13, 241, 269] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small5, small13, small241, small269, trivial⟩) (by decide +kernel)
    have prime413 := certWide 27 75309701 2 [2, 2, 5, 5, 71, 10607] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small5, small71, prime102, trivial⟩) (by decide +kernel)
    have prime414 := certWide 27 77303449 7 [2, 2, 2, 3, 3, 193, 5563] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small3, small193, prime50, trivial⟩) (by decide +kernel)
    have prime415 := certWide 27 80949721 7 [2, 2, 2, 3, 5, 79, 8539] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small5, small79, prime87, trivial⟩) (by decide +kernel)
    have prime416 := certWide 27 81088289 3 [2, 2, 2, 2, 2, 2534009] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, prime340, trivial⟩) (by decide +kernel)
    exact ⟨prime385, prime386, prime387, prime388, prime389, prime390, prime391, prime392, prime394, prime395, prime396, prime397, prime398, prime399, prime400, prime401, prime402, prime403, prime404, prime405, prime406, prime407, prime408, prime409, prime410, prime411, prime412, prime413, prime414, prime415, prime416⟩

  have block14 :
      Nat.Prime 91682323 ∧ Nat.Prime 92399287 ∧ Nat.Prime 97639037 ∧ Nat.Prime 109817003 ∧ Nat.Prime 114162383 ∧ Nat.Prime 119468273 ∧ Nat.Prime 127761121 ∧ Nat.Prime 129112699 ∧ Nat.Prime 162176579 ∧ Nat.Prime 173907259 ∧ Nat.Prime 180452249 ∧ Nat.Prime 181265639 ∧ Nat.Prime 196846789 ∧ Nat.Prime 237446383 ∧ Nat.Prime 246394249 ∧ Nat.Prime 247923119 ∧ Nat.Prime 255299017 ∧ Nat.Prime 268338713 ∧ Nat.Prime 292362673 ∧ Nat.Prime 309273161 ∧ Nat.Prime 323586259 ∧ Nat.Prime 349006289 ∧ Nat.Prime 361040209 ∧ Nat.Prime 364530613 ∧ Nat.Prime 433494437 ∧ Nat.Prime 509159659 ∧ Nat.Prime 511052323 ∧ Nat.Prime 512119709 ∧ Nat.Prime 560190437 ∧ Nat.Prime 644049169 ∧ Nat.Prime 660555029 ∧ Nat.Prime 692899309 := by
    have prime3 := block1.2.2.1
    have prime4 := block1.2.2.2.1
    have prime33 := block2.1
    have prime43 := block2.2.2.2.2.2.2.2.2.2.2.1
    have prime88 := block3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime141 := block5.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime158 := block5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime172 := block6.2.2.2.2.2.2.2.2.2.2.1
    have prime179 := block6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime212 := block7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime231 := block8.2.2.2.2.2.2.1
    have prime232 := block8.2.2.2.2.2.2.2.1
    have prime241 := block8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime259 := block9.2.2.1
    have prime303 := block10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime309 := block10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime311 := block10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime334 := block11.2.2.2.2.2.2.2.2.2.2.2.1
    have prime368 := block12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime375 := block12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime377 := block12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime397 := block13.2.2.2.2.2.2.2.2.2.2.2.1
    have prime408 := block13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime416 := block13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small13 : Nat.Prime 13 := by norm_num
    have small17 : Nat.Prime 17 := by norm_num
    have small19 : Nat.Prime 19 := by norm_num
    have small23 : Nat.Prime 23 := by norm_num
    have small29 : Nat.Prime 29 := by norm_num
    have small31 : Nat.Prime 31 := by norm_num
    have small37 : Nat.Prime 37 := by norm_num
    have small47 : Nat.Prime 47 := by norm_num
    have small53 : Nat.Prime 53 := by norm_num
    have small71 : Nat.Prime 71 := by norm_num
    have small89 : Nat.Prime 89 := by norm_num
    have small97 : Nat.Prime 97 := by norm_num
    have small103 : Nat.Prime 103 := by norm_num
    have small151 : Nat.Prime 151 := by norm_num
    have small157 : Nat.Prime 157 := by norm_num
    have small163 : Nat.Prime 163 := by norm_num
    have small199 : Nat.Prime 199 := by norm_num
    have small211 : Nat.Prime 211 := by norm_num
    have small233 : Nat.Prime 233 := by norm_num
    have small263 : Nat.Prime 263 := by norm_num
    have small293 : Nat.Prime 293 := by norm_num
    have small307 : Nat.Prime 307 := by norm_num
    have small331 : Nat.Prime 331 := by norm_num
    have small421 : Nat.Prime 421 := by norm_num
    have small499 : Nat.Prime 499 := by norm_num
    have small619 : Nat.Prime 619 := by norm_num
    have small947 : Nat.Prime 947 := by norm_num
    have small1607 : Nat.Prime 1607 := by norm_num
    have small1979 : Nat.Prime 1979 := by norm_num
    have small2011 : Nat.Prime 2011 := by norm_num
    have small2729 : Nat.Prime 2729 := by norm_num
    have prime417 := certWide 27 91682323 2 [2, 3, 15280387] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, prime377, trivial⟩) (by decide +kernel)
    have prime418 := certWide 27 92399287 17 [2, 3, 7, 37, 37, 1607] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small7, small37, small37, small1607, trivial⟩) (by decide +kernel)
    have prime419 := certWide 27 97639037 2 [2, 2, 11, 97, 22877] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small11, small97, prime158, trivial⟩) (by decide +kernel)
    have prime420 := certWide 27 109817003 2 [2, 3067, 17903] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime4, prime141, trivial⟩) (by decide +kernel)
    have prime421 := certWide 27 114162383 5 [2, 57081191] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime408, trivial⟩) (by decide +kernel)
    have prime422 := certWide 27 119468273 3 [2, 2, 2, 2, 7, 7, 7, 11, 1979] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small7, small7, small7, small11, small1979, trivial⟩) (by decide +kernel)
    have prime423 := certWide 27 127761121 7 [2, 2, 2, 2, 2, 3, 3, 5, 17, 17, 307] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small3, small3, small5, small17, small17, small307, trivial⟩) (by decide +kernel)
    have prime424 := certWide 27 129112699 2 [2, 3, 11, 13, 29, 5189] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small11, small13, small29, prime43, trivial⟩) (by decide +kernel)
    have prime425 := certWide 28 162176579 2 [2, 81088289] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime416, trivial⟩) (by decide +kernel)
    have prime426 := certWide 28 173907259 3 [2, 3, 7, 29, 71, 2011] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small7, small29, small71, small2011, trivial⟩) (by decide +kernel)
    have prime427 := certWide 28 180452249 3 [2, 2, 2, 151, 149381] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small151, prime241, trivial⟩) (by decide +kernel)
    have prime428 := certWide 28 181265639 7 [2, 2729, 33211] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2729, prime179, trivial⟩) (by decide +kernel)
    have prime429 := certWide 28 196846789 2 [2, 2, 3, 23, 233, 3061] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small23, small233, prime3, trivial⟩) (by decide +kernel)
    have prime430 := certWide 28 237446383 3 [2, 3, 19, 2082863] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small19, prime334, trivial⟩) (by decide +kernel)
    have prime431 := certWide 28 246394249 7 [2, 2, 2, 3, 37, 293, 947] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small37, small293, small947, trivial⟩) (by decide +kernel)
    have prime432 := certWide 28 247923119 11 [2, 23, 619, 8707] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small23, small619, prime88, trivial⟩) (by decide +kernel)
    have prime433 := certWide 28 255299017 10 [2, 2, 2, 3, 7, 7, 7, 31013] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small7, small7, small7, prime172, trivial⟩) (by decide +kernel)
    have prime434 := certWide 28 268338713 3 [2, 2, 2, 33542339] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, prime397, trivial⟩) (by decide +kernel)
    have prime435 := certWide 29 292362673 5 [2, 2, 2, 2, 3, 7, 870127] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small7, prime303, trivial⟩) (by decide +kernel)
    have prime436 := certWide 29 309273161 6 [2, 2, 2, 5, 7, 47, 71, 331] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small5, small7, small47, small71, small331, trivial⟩) (by decide +kernel)
    have prime437 := certWide 29 323586259 10 [2, 3, 47, 263, 4363] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small47, small263, prime33, trivial⟩) (by decide +kernel)
    have prime438 := certWide 29 349006289 3 [2, 2, 2, 2, 19, 1148047] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small19, prime311, trivial⟩) (by decide +kernel)
    have prime439 := certWide 29 361040209 7 [2, 2, 2, 2, 3, 97, 77543] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small97, prime212, trivial⟩) (by decide +kernel)
    have prime440 := certWide 29 364530613 5 [2, 2, 3, 31, 979921] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small31, prime309, trivial⟩) (by decide +kernel)
    have prime441 := certWide 29 433494437 2 [2, 2, 29, 89, 199, 211] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small29, small89, small199, small211, trivial⟩) (by decide +kernel)
    have prime442 := certWide 29 509159659 3 [2, 3, 7, 53, 228733] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small7, small53, prime259, trivial⟩) (by decide +kernel)
    have prime443 := certWide 29 511052323 2 [2, 3, 11, 7743217] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small11, prime368, trivial⟩) (by decide +kernel)
    have prime444 := certWide 29 512119709 2 [2, 2, 47, 53, 103, 499] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small47, small53, small103, small499, trivial⟩) (by decide +kernel)
    have prime445 := certWide 30 560190437 3 [2, 2, 13, 10772893] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small13, prime375, trivial⟩) (by decide +kernel)
    have prime446 := certWide 30 644049169 38 [2, 2, 2, 2, 3, 7, 29, 157, 421] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small7, small29, small157, small421, trivial⟩) (by decide +kernel)
    have prime447 := certWide 30 660555029 2 [2, 2, 7, 199, 118549] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small7, small199, prime232, trivial⟩) (by decide +kernel)
    have prime448 := certWide 30 692899309 2 [2, 2, 3, 3, 163, 118081] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small163, prime231, trivial⟩) (by decide +kernel)
    exact ⟨prime417, prime418, prime419, prime420, prime421, prime422, prime423, prime424, prime425, prime426, prime427, prime428, prime429, prime430, prime431, prime432, prime433, prime434, prime435, prime436, prime437, prime438, prime439, prime440, prime441, prime442, prime443, prime444, prime445, prime446, prime447, prime448⟩

  have block15 :
      Nat.Prime 794196757 ∧ Nat.Prime 827728777 ∧ Nat.Prime 852652039 ∧ Nat.Prime 928666301 ∧ Nat.Prime 947640259 ∧ Nat.Prime 956721517 ∧ Nat.Prime 985576997 ∧ Nat.Prime 1072359251 ∧ Nat.Prime 1082993629 ∧ Nat.Prime 1183947967 ∧ Nat.Prime 1212497941 ∧ Nat.Prime 1390856977 ∧ Nat.Prime 1529501243 ∧ Nat.Prime 1699794067 ∧ Nat.Prime 2046769867 ∧ Nat.Prime 2095717249 ∧ Nat.Prime 2174494897 ∧ Nat.Prime 2218263787 ∧ Nat.Prime 2423135927 ∧ Nat.Prime 2589302369 ∧ Nat.Prime 2649975127 ∧ Nat.Prime 2901110281 ∧ Nat.Prime 2957821103 ∧ Nat.Prime 3174346729 ∧ Nat.Prime 3934412941 ∧ Nat.Prime 4713999233 ∧ Nat.Prime 4717087901 ∧ Nat.Prime 4726577369 ∧ Nat.Prime 4765282139 ∧ Nat.Prime 6730323283 := by
    have prime17 := block1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime38 := block2.2.2.2.2.2.1
    have prime122 := block4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime133 := block5.2.2.2.2.1
    have prime155 := block5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime156 := block5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime162 := block6.2.1
    have prime166 := block6.2.2.2.2.1
    have prime187 := block6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime197 := block7.2.2.2.2.1
    have prime221 := block7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime257 := block9.1
    have prime264 := block9.2.2.2.2.2.2.2.1
    have prime279 := block9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime287 := block9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime307 := block10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime324 := block11.2.2.1
    have prime335 := block11.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime349 := block11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime353 := block12.1
    have prime371 := block12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime388 := block13.2.2.2.1
    have prime402 := block13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime411 := block13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime431 := block14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small13 : Nat.Prime 13 := by norm_num
    have small17 : Nat.Prime 17 := by norm_num
    have small19 : Nat.Prime 19 := by norm_num
    have small23 : Nat.Prime 23 := by norm_num
    have small29 : Nat.Prime 29 := by norm_num
    have small37 : Nat.Prime 37 := by norm_num
    have small43 : Nat.Prime 43 := by norm_num
    have small47 : Nat.Prime 47 := by norm_num
    have small53 : Nat.Prime 53 := by norm_num
    have small67 : Nat.Prime 67 := by norm_num
    have small83 : Nat.Prime 83 := by norm_num
    have small97 : Nat.Prime 97 := by norm_num
    have small131 : Nat.Prime 131 := by norm_num
    have small179 : Nat.Prime 179 := by norm_num
    have small229 : Nat.Prime 229 := by norm_num
    have small239 : Nat.Prime 239 := by norm_num
    have small271 : Nat.Prime 271 := by norm_num
    have small281 : Nat.Prime 281 := by norm_num
    have small373 : Nat.Prime 373 := by norm_num
    have small431 : Nat.Prime 431 := by norm_num
    have small443 : Nat.Prime 443 := by norm_num
    have small733 : Nat.Prime 733 := by norm_num
    have small853 : Nat.Prime 853 := by norm_num
    have small1031 : Nat.Prime 1031 := by norm_num
    have small1069 : Nat.Prime 1069 := by norm_num
    have small1187 : Nat.Prime 1187 := by norm_num
    have small1373 : Nat.Prime 1373 := by norm_num
    have small2207 : Nat.Prime 2207 := by norm_num
    have small2239 : Nat.Prime 2239 := by norm_num
    have small2969 : Nat.Prime 2969 := by norm_num
    have prime449 := certWide 30 794196757 2 [2, 2, 3, 3, 43, 513047] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small43, prime287, trivial⟩) (by decide +kernel)
    have prime450 := certWide 30 827728777 5 [2, 2, 2, 3, 3, 7, 7, 17, 37, 373] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small3, small7, small7, small17, small37, small373, trivial⟩) (by decide +kernel)
    have prime451 := certWide 30 852652039 12 [2, 3, 7, 7, 7, 414311] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small7, small7, small7, prime279, trivial⟩) (by decide +kernel)
    have prime452 := certWide 30 928666301 3 [2, 2, 5, 5, 9286663] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small5, prime371, trivial⟩) (by decide +kernel)
    have prime453 := certWide 30 947640259 3 [2, 3, 3, 239, 220279] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small239, prime257, trivial⟩) (by decide +kernel)
    have prime454 := certWide 30 956721517 2 [2, 2, 3, 19, 4196147] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small19, prime353, trivial⟩) (by decide +kernel)
    have prime455 := certWide 30 985576997 2 [2, 2, 246394249] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, prime431, trivial⟩) (by decide +kernel)
    have prime456 := certWide 30 1072359251 2 [2, 5, 5, 5, 97, 44221] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, small5, small5, small97, prime187, trivial⟩) (by decide +kernel)
    have prime457 := certWide 31 1082993629 6 [2, 2, 3, 67, 83, 16229] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small67, small83, prime133, trivial⟩) (by decide +kernel)
    have prime458 := certWide 31 1183947967 3 [2, 3, 3, 17, 3869111] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small17, prime349, trivial⟩) (by decide +kernel)
    have prime459 := certWide 31 1211567963 2 [2, 11, 2207, 24953] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small11, small2207, prime162, trivial⟩) (by decide +kernel)
    have prime460 := certWide 31 1212497941 2 [2, 2, 3, 5, 20208299] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small5, prime388, trivial⟩) (by decide +kernel)
    have prime461 := certWide 31 1390856977 7 [2, 2, 2, 2, 3, 3, 443, 21803] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small3, small443, prime155, trivial⟩) (by decide +kernel)
    have prime462 := certWide 31 1478910551 51 [2, 5, 5, 13, 13, 13, 13463] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, small5, small13, small13, small13, prime122, trivial⟩) (by decide +kernel)
    have prime463 := certWide 31 1529501243 2 [2, 23, 53, 131, 4789] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small23, small53, small131, prime38, trivial⟩) (by decide +kernel)
    have prime464 := certWide 31 1699794067 2 [2, 3, 2969, 95419] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small2969, prime221, trivial⟩) (by decide +kernel)
    have prime465 := certWide 31 2046769867 2 [2, 3, 3, 431, 263827] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small431, prime264, trivial⟩) (by decide +kernel)
    have prime466 := certWide 31 2095717249 13 [2, 2, 2, 2, 2, 2, 2, 3, 3, 29, 62731] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small2, small2, small3, small3, small29, prime197, trivial⟩) (by decide +kernel)
    have prime467 := certWide 32 2174494897 10 [2, 2, 2, 2, 3, 3, 3, 3, 7, 281, 853] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small3, small3, small3, small7, small281, small853, trivial⟩) (by decide +kernel)
    have prime468 := certWide 32 2218263787 2 [2, 3, 3, 3, 41078959] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small3, prime402, trivial⟩) (by decide +kernel)
    have prime469 := certWide 32 2423135927 5 [2, 1211567963] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime459, trivial⟩) (by decide +kernel)
    have prime470 := certWide 32 2589302369 6 [2, 2, 2, 2, 2, 17, 19, 67, 3739] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small17, small19, small67, prime17, trivial⟩) (by decide +kernel)
    have prime471 := certWide 32 2649975127 5 [2, 3, 271, 1187, 1373] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small271, small1187, small1373, trivial⟩) (by decide +kernel)
    have prime472 := certWide 32 2901110281 7 [2, 2, 2, 3, 5, 131, 179, 1031] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small5, small131, small179, small1031, trivial⟩) (by decide +kernel)
    have prime473 := certWide 32 2957821103 5 [2, 1478910551] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime462, trivial⟩) (by decide +kernel)
    have prime474 := certWide 32 3174346729 13 [2, 2, 2, 3, 3, 7, 29, 97, 2239] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small3, small7, small29, small97, small2239, trivial⟩) (by decide +kernel)
    have prime475 := certWide 32 3934412941 6 [2, 2, 3, 5, 65573549] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small5, prime411, trivial⟩) (by decide +kernel)
    have prime476 := certWide 33 4713999233 3 [2, 2, 2, 2, 2, 2, 2, 47, 733, 1069] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small2, small2, small47, small733, small1069, trivial⟩) (by decide +kernel)
    have prime477 := certWide 33 4717087901 2 [2, 2, 5, 5, 7, 7, 962671] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small5, small7, small7, prime307, trivial⟩) (by decide +kernel)
    have prime478 := certWide 33 4726577369 3 [2, 2, 2, 22129, 26699] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, prime156, prime166, trivial⟩) (by decide +kernel)
    have prime479 := certWide 33 4765282139 2 [2, 17, 67, 2091871] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small17, small67, prime335, trivial⟩) (by decide +kernel)
    have prime480 := certWide 33 6730323283 14 [2, 3, 3, 229, 1632781] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small229, prime324, trivial⟩) (by decide +kernel)
    exact ⟨prime449, prime450, prime451, prime452, prime453, prime454, prime455, prime456, prime457, prime458, prime460, prime461, prime463, prime464, prime465, prime466, prime467, prime468, prime469, prime470, prime471, prime472, prime473, prime474, prime475, prime476, prime477, prime478, prime479, prime480⟩

  have block16 :
      Nat.Prime 7187991259 ∧ Nat.Prime 7725845467 ∧ Nat.Prime 8187079469 ∧ Nat.Prime 9792875129 ∧ Nat.Prime 13100247971 ∧ Nat.Prime 14330495453 ∧ Nat.Prime 16587236927 ∧ Nat.Prime 18366760249 ∧ Nat.Prime 20567460049 ∧ Nat.Prime 21176476637 ∧ Nat.Prime 24994118449 ∧ Nat.Prime 37003136501 ∧ Nat.Prime 40493286919 ∧ Nat.Prime 41977087979 ∧ Nat.Prime 46165371073 ∧ Nat.Prime 47890766333 ∧ Nat.Prime 47901320191 ∧ Nat.Prime 65959104989 ∧ Nat.Prime 70819432939 ∧ Nat.Prime 72694077811 ∧ Nat.Prime 89164922669 ∧ Nat.Prime 90208520113 ∧ Nat.Prime 104780791459 ∧ Nat.Prime 114806582041 ∧ Nat.Prime 146643216439 ∧ Nat.Prime 151602937669 ∧ Nat.Prime 168497351221 ∧ Nat.Prime 212195823713 ∧ Nat.Prime 218506985227 ∧ Nat.Prime 227150265697 ∧ Nat.Prime 229602768949 ∧ Nat.Prime 269212931321 := by
    have prime6 := block1.2.2.2.2.2.1
    have prime16 := block1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime19 := block1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime22 := block1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime25 := block1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime40 := block2.2.2.2.2.2.2.2.1
    have prime55 := block2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime67 := block3.2.2.1
    have prime105 := block4.2.2.2.2.2.2.2.2.1
    have prime109 := block4.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime129 := block5.1
    have prime198 := block7.2.2.2.2.2.1
    have prime200 := block7.2.2.2.2.2.2.2.1
    have prime224 := block7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have prime243 := block8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime254 := block8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime273 := block9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime276 := block9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime280 := block9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime306 := block10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime308 := block10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime310 := block10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime321 := block11.1
    have prime341 := block11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime418 := block14.2.1
    have prime433 := block14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime437 := block14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime438 := block14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime447 := block14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime454 := block15.2.2.2.2.2.1
    have prime465 := block15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime469 := block15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime475 := block15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime480 := block15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small13 : Nat.Prime 13 := by norm_num
    have small17 : Nat.Prime 17 := by norm_num
    have small19 : Nat.Prime 19 := by norm_num
    have small31 : Nat.Prime 31 := by norm_num
    have small37 : Nat.Prime 37 := by norm_num
    have small53 : Nat.Prime 53 := by norm_num
    have small59 : Nat.Prime 59 := by norm_num
    have small67 : Nat.Prime 67 := by norm_num
    have small137 : Nat.Prime 137 := by norm_num
    have small163 : Nat.Prime 163 := by norm_num
    have small191 : Nat.Prime 191 := by norm_num
    have small227 : Nat.Prime 227 := by norm_num
    have small263 : Nat.Prime 263 := by norm_num
    have small269 : Nat.Prime 269 := by norm_num
    have small281 : Nat.Prime 281 := by norm_num
    have small389 : Nat.Prime 389 := by norm_num
    have small431 : Nat.Prime 431 := by norm_num
    have small547 : Nat.Prime 547 := by norm_num
    have small659 : Nat.Prime 659 := by norm_num
    have small821 : Nat.Prime 821 := by norm_num
    have small1483 : Nat.Prime 1483 := by norm_num
    have small1487 : Nat.Prime 1487 := by norm_num
    have small1511 : Nat.Prime 1511 := by norm_num
    have small1733 : Nat.Prime 1733 := by norm_num
    have small2357 : Nat.Prime 2357 := by norm_num
    have small2417 : Nat.Prime 2417 := by norm_num
    have small2909 : Nat.Prime 2909 := by norm_num
    have prime481 := certWide 33 7187991259 3 [2, 3, 7, 37, 1483, 3119] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small7, small37, small1483, prime6, trivial⟩) (by decide +kernel)
    have prime482 := certWide 33 7725845467 3 [2, 3, 3, 17, 3847, 6563] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small17, prime19, prime67, trivial⟩) (by decide +kernel)
    have prime483 := certWide 33 8187079469 2 [2, 2, 2046769867] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, prime465, trivial⟩) (by decide +kernel)
    have prime484 := certWide 34 9792875129 3 [2, 2, 2, 431, 2840161] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small431, prime341, trivial⟩) (by decide +kernel)
    have prime485 := certWide 34 13100247971 2 [2, 5, 53, 389, 63541] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, small53, small389, prime198, trivial⟩) (by decide +kernel)
    have prime486 := certWide 34 14330495453 2 [2, 2, 7, 13, 191, 206123] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small7, small13, small191, prime254, trivial⟩) (by decide +kernel)
    have prime487 := certWide 34 16587236927 5 [2, 13, 659, 968089] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small13, small659, prime308, trivial⟩) (by decide +kernel)
    have prime488 := certWide 35 18366760249 11 [2, 2, 2, 3, 19, 3701, 10883] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small19, prime16, prime105, trivial⟩) (by decide +kernel)
    have prime489 := certWide 35 20567460049 7 [2, 2, 2, 2, 3, 281, 1524871] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small281, prime321, trivial⟩) (by decide +kernel)
    have prime490 := certWide 35 21176476637 2 [2, 2, 7, 821, 921197] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small7, small821, prime306, trivial⟩) (by decide +kernel)
    have prime491 := certWide 35 24994118449 7 [2, 2, 2, 2, 3, 3, 13, 13, 67, 15329] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small3, small13, small13, small67, prime129, trivial⟩) (by decide +kernel)
    have prime492 := certWide 36 37003136501 2 [2, 2, 5, 5, 5, 11, 19, 354097] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small5, small5, small11, small19, prime273, trivial⟩) (by decide +kernel)
    have prime493 := certWide 36 40493286919 3 [2, 3, 3, 7, 17, 3889, 4861] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small7, small17, prime22, prime40, trivial⟩) (by decide +kernel)
    have prime494 := certWide 36 41977087979 2 [2, 7, 821, 1511, 2417] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small7, small821, small1511, small2417, trivial⟩) (by decide +kernel)
    have prime495 := certWide 36 46165371073 7 [2, 2, 2, 2, 2, 2, 3, 2357, 102013] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small2, small3, small2357, prime224, trivial⟩) (by decide +kernel)
    have prime496 := certWide 36 47890766333 2 [2, 2, 37, 323586259] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small37, prime437, trivial⟩) (by decide +kernel)
    have prime497 := certWide 36 47901320191 3 [2, 3, 3, 3, 5, 163, 1088419] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small3, small5, small163, prime310, trivial⟩) (by decide +kernel)
    have prime498 := certWide 36 65959104989 2 [2, 2, 7, 59, 263, 151813] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small7, small59, small263, prime243, trivial⟩) (by decide +kernel)
    have prime499 := certWide 37 70819432939 2 [2, 3, 3, 3934412941] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, prime475, trivial⟩) (by decide +kernel)
    have prime500 := certWide 37 72694077811 3 [2, 3, 5, 2423135927] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small5, prime469, trivial⟩) (by decide +kernel)
    have prime501 := certWide 37 89164922669 2 [2, 2, 31, 1733, 414929] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small31, small1733, prime280, trivial⟩) (by decide +kernel)
    have prime502 := certWide 37 90208520113 5 [2, 2, 2, 2, 3, 17, 17, 19, 59, 5801] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small17, small17, small19, small59, prime55, trivial⟩) (by decide +kernel)
    have prime503 := certWide 37 104780791459 2 [2, 3, 3, 3, 3, 7, 92399287] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small3, small3, small7, prime418, trivial⟩) (by decide +kernel)
    have prime504 := certWide 37 114806582041 26 [2, 2, 2, 3, 5, 956721517] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small5, prime454, trivial⟩) (by decide +kernel)
    have prime505 := certWide 38 146643216439 3 [2, 3, 37, 660555029] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small37, prime447, trivial⟩) (by decide +kernel)
    have prime506 := certWide 38 151602937669 2 [2, 2, 3, 3, 7, 13, 4007, 11549] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small7, small13, prime25, prime109, trivial⟩) (by decide +kernel)
    have prime507 := certWide 38 168497351221 2 [2, 2, 3, 5, 11, 255299017] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small5, small11, prime433, trivial⟩) (by decide +kernel)
    have prime508 := certWide 38 212195823713 3 [2, 2, 2, 2, 2, 19, 349006289] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small19, prime438, trivial⟩) (by decide +kernel)
    have prime509 := certWide 38 218506985227 2 [2, 3, 3, 137, 227, 390343] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small137, small227, prime276, trivial⟩) (by decide +kernel)
    have prime510 := certWide 38 227150265697 5 [2, 2, 2, 2, 2, 3, 547, 1487, 2909] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small3, small547, small1487, small2909, trivial⟩) (by decide +kernel)
    have prime511 := certWide 38 229602768949 10 [2, 2, 3, 3, 7, 53, 269, 63907] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small7, small53, small269, prime200, trivial⟩) (by decide +kernel)
    have prime512 := certWide 38 269212931321 7 [2, 2, 2, 5, 6730323283] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small5, prime480, trivial⟩) (by decide +kernel)
    exact ⟨prime481, prime482, prime483, prime484, prime485, prime486, prime487, prime488, prime489, prime490, prime491, prime492, prime493, prime494, prime495, prime496, prime497, prime498, prime499, prime500, prime501, prime502, prime503, prime504, prime505, prime506, prime507, prime508, prime509, prime510, prime511, prime512⟩

  have block17 :
      Nat.Prime 338870282339 ∧ Nat.Prime 358544038331 ∧ Nat.Prime 414988698461 ∧ Nat.Prime 505764355111 ∧ Nat.Prime 511319975359 ∧ Nat.Prime 570144539641 ∧ Nat.Prime 591592467091 ∧ Nat.Prime 756216926683 ∧ Nat.Prime 849570487921 ∧ Nat.Prime 920759748287 ∧ Nat.Prime 1322266954807 ∧ Nat.Prime 1364619128969 ∧ Nat.Prime 1403632549621 ∧ Nat.Prime 1463127316591 ∧ Nat.Prime 1593134748923 ∧ Nat.Prime 1675872893449 ∧ Nat.Prime 2134992482677 ∧ Nat.Prime 2550540778021 ∧ Nat.Prime 2757586237369 ∧ Nat.Prime 3208655361973 ∧ Nat.Prime 3236245691123 ∧ Nat.Prime 3309377916821 ∧ Nat.Prime 3529202005633 ∧ Nat.Prime 4622507403127 ∧ Nat.Prime 5477332620091 ∧ Nat.Prime 6899660299589 ∧ Nat.Prime 13156736499743 ∧ Nat.Prime 14154765543407 ∧ Nat.Prime 15129404824483 ∧ Nat.Prime 17850942772001 := by
    have prime1 := block1.1
    have prime2 := block1.2.1
    have prime11 := block1.2.2.2.2.2.2.2.2.2.2.1
    have prime39 := block2.2.2.2.2.2.2.1
    have prime41 := block2.2.2.2.2.2.2.2.2.1
    have prime42 := block2.2.2.2.2.2.2.2.2.2.1
    have prime45 := block2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime57 := block2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime117 := block4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime147 := block5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime154 := block5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime170 := block6.2.2.2.2.2.2.2.2.1
    have prime173 := block6.2.2.2.2.2.2.2.2.2.2.2.1
    have prime178 := block6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime211 := block7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime219 := block7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime222 := block7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime245 := block8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime256 := block8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have prime263 := block9.2.2.2.2.2.2.1
    have prime283 := block9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime286 := block9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime288 := block9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have prime305 := block10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime319 := block10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime331 := block11.2.2.2.2.2.2.2.2.1
    have prime339 := block11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime346 := block11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime352 := block11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have prime355 := block12.2.2.1
    have prime361 := block12.2.2.2.2.2.2.2.2.1
    have prime367 := block12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime381 := block12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime382 := block12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime391 := block13.2.2.2.2.2.2.1
    have prime405 := block13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime421 := block14.2.2.2.2.1
    have prime430 := block14.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime451 := block15.2.2.1
    have prime453 := block15.2.2.2.2.1
    have prime463 := block15.2.2.2.2.2.2.2.2.2.2.2.2.1
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small13 : Nat.Prime 13 := by norm_num
    have small17 : Nat.Prime 17 := by norm_num
    have small19 : Nat.Prime 19 := by norm_num
    have small23 : Nat.Prime 23 := by norm_num
    have small37 : Nat.Prime 37 := by norm_num
    have small43 : Nat.Prime 43 := by norm_num
    have small61 : Nat.Prime 61 := by norm_num
    have small71 : Nat.Prime 71 := by norm_num
    have small83 : Nat.Prime 83 := by norm_num
    have small103 : Nat.Prime 103 := by norm_num
    have small131 : Nat.Prime 131 := by norm_num
    have small139 : Nat.Prime 139 := by norm_num
    have small151 : Nat.Prime 151 := by norm_num
    have small223 : Nat.Prime 223 := by norm_num
    have small229 : Nat.Prime 229 := by norm_num
    have small397 : Nat.Prime 397 := by norm_num
    have small401 : Nat.Prime 401 := by norm_num
    have small461 : Nat.Prime 461 := by norm_num
    have small521 : Nat.Prime 521 := by norm_num
    have small563 : Nat.Prime 563 := by norm_num
    have small983 : Nat.Prime 983 := by norm_num
    have small991 : Nat.Prime 991 := by norm_num
    have small997 : Nat.Prime 997 := by norm_num
    have small1171 : Nat.Prime 1171 := by norm_num
    have small1723 : Nat.Prime 1723 := by norm_num
    have small1949 : Nat.Prime 1949 := by norm_num
    have small2707 : Nat.Prime 2707 := by norm_num
    have prime513 := certWide 39 338870282339 2 [2, 7, 71, 83, 4107419] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small7, small71, small83, prime352, trivial⟩) (by decide +kernel)
    have prime514 := certWide 39 358544038331 2 [2, 5, 151, 237446383] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, small151, prime430, trivial⟩) (by decide +kernel)
    have prime515 := certWide 39 414988698461 2 [2, 2, 5, 7, 131, 22627519] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small7, small131, prime391, trivial⟩) (by decide +kernel)
    have prime516 := certWide 39 505764355111 7 [2, 3, 5, 7, 23, 397, 263761] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small5, small7, small23, small397, prime263, trivial⟩) (by decide +kernel)
    have prime517 := certWide 39 511319975359 3 [2, 3, 61, 401, 3483913] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small61, small401, prime346, trivial⟩) (by decide +kernel)
    have prime518 := certWide 40 570144539641 14 [2, 2, 2, 3, 5, 13, 103, 997, 3559] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small5, small13, small103, small997, prime11, trivial⟩) (by decide +kernel)
    have prime519 := certWide 40 591592467091 3 [2, 3, 5, 1171, 16840093] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small5, small1171, prime381, trivial⟩) (by decide +kernel)
    have prime520 := certWide 40 756216926683 5 [2, 3, 7, 19, 947640259] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small7, small19, prime453, trivial⟩) (by decide +kernel)
    have prime521 := certWide 40 770417900521 17 [2, 2, 2, 3, 5, 12697, 505643] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small5, prime117, prime286, trivial⟩) (by decide +kernel)
    have prime522 := certWide 40 849570487921 41 [2, 2, 2, 2, 3, 3, 5, 7, 11, 71, 215833] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small3, small5, small7, small11, small71, prime256, trivial⟩) (by decide +kernel)
    have prime523 := certWide 40 920759748287 5 [2, 7, 43, 1529501243] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small7, small43, prime463, trivial⟩) (by decide +kernel)
    have prime524 := certWide 41 1322266954807 3 [2, 3, 3, 3, 7, 7, 5059, 98779] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small3, small7, small7, prime41, prime222, trivial⟩) (by decide +kernel)
    have prime525 := certWide 41 1364619128969 3 [2, 2, 2, 1723, 3023, 32749] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small1723, prime2, prime178, trivial⟩) (by decide +kernel)
    have prime526 := certWide 41 1403632549621 2 [2, 2, 3, 3, 5, 7, 229, 4864603] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small5, small7, small229, prime355, trivial⟩) (by decide +kernel)
    have prime527 := certWide 41 1463127316591 13 [2, 3, 5, 521, 3001, 31193] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small5, small521, prime1, prime173, trivial⟩) (by decide +kernel)
    have prime528 := certWide 41 1593134748923 2 [2, 23, 5987, 5784761] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small23, prime57, prime361, trivial⟩) (by decide +kernel)
    have prime529 := certWide 41 1675872893449 7 [2, 2, 2, 3, 3, 3, 3, 13, 103, 991, 1949] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small3, small3, small3, small13, small103, small991, small1949, trivial⟩) (by decide +kernel)
    have prime530 := certWide 41 2134992482677 5 [2, 2, 3, 3, 19, 19709, 158371] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small19, prime147, prime245, trivial⟩) (by decide +kernel)
    have prime531 := certWide 42 2550540778021 6 [2, 2, 3, 3, 3, 5, 5297, 891679] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small3, small5, prime45, prime305, trivial⟩) (by decide +kernel)
    have prime532 := certWide 42 2757586237369 13 [2, 2, 2, 3, 461, 563, 442699] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small461, small563, prime283, trivial⟩) (by decide +kernel)
    have prime533 := certWide 42 3208655361973 2 [2, 2, 3, 5101, 52418731] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, prime42, prime405, trivial⟩) (by decide +kernel)
    have prime534 := certWide 42 3236245691123 2 [2, 91571, 17670691] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime219, prime382, trivial⟩) (by decide +kernel)
    have prime535 := certWide 42 3309377916821 2 [2, 2, 5, 21407, 7729663] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, prime154, prime367, trivial⟩) (by decide +kernel)
    have prime536 := certWide 42 3529202005633 5 [2, 2, 2, 2, 2, 2, 2, 3, 4793, 1917511] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small2, small2, small3, prime39, prime331, trivial⟩) (by decide +kernel)
    have prime537 := certWide 43 4622507403127 5 [2, 3, 770417900521] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, prime521, trivial⟩) (by decide +kernel)
    have prime538 := certWide 43 5477332620091 12 [2, 3, 5, 131, 2707, 514859] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small5, small131, small2707, prime288, trivial⟩) (by decide +kernel)
    have prime539 := certWide 43 6899660299589 2 [2, 2, 7, 17, 17, 852652039] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small7, small17, small17, prime451, trivial⟩) (by decide +kernel)
    have prime540 := certWide 43 7077382771703 5 [2, 139, 223, 114162383] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small139, small223, prime421, trivial⟩) (by decide +kernel)
    have prime541 := certWide 44 13156736499743 5 [2, 11, 11, 37, 983, 1494781] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small11, small11, small37, small983, prime319, trivial⟩) (by decide +kernel)
    have prime542 := certWide 44 14154765543407 5 [2, 7077382771703] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime540, trivial⟩) (by decide +kernel)
    have prime543 := certWide 44 15129404824483 2 [2, 3, 3, 13, 28477, 2270449] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small13, prime170, prime339, trivial⟩) (by decide +kernel)
    have prime544 := certWide 45 17850942772001 3 [2, 2, 2, 2, 2, 5, 5, 5, 13, 43, 103, 77509] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small5, small5, small5, small13, small43, small103, prime211, trivial⟩) (by decide +kernel)
    exact ⟨prime513, prime514, prime515, prime516, prime517, prime518, prime519, prime520, prime522, prime523, prime524, prime525, prime526, prime527, prime528, prime529, prime530, prime531, prime532, prime533, prime534, prime535, prime536, prime537, prime538, prime539, prime541, prime542, prime543, prime544⟩

  have block18 :
      Nat.Prime 20451726985661 ∧ Nat.Prime 20921205398323 ∧ Nat.Prime 22160360068697 ∧ Nat.Prime 22221540969737 ∧ Nat.Prime 31676399593879 ∧ Nat.Prime 32529675488417 ∧ Nat.Prime 44768788352269 ∧ Nat.Prime 45217605158087 ∧ Nat.Prime 45688564527041 ∧ Nat.Prime 50402050964893 ∧ Nat.Prime 51073328790989 ∧ Nat.Prime 53473347575677 ∧ Nat.Prime 56422687484929 ∧ Nat.Prime 90776428946899 ∧ Nat.Prime 94245493726201 ∧ Nat.Prime 103349035454809 ∧ Nat.Prime 111120760997933 ∧ Nat.Prime 138259075194313 ∧ Nat.Prime 141798603193063 ∧ Nat.Prime 143848655648147 ∧ Nat.Prime 218418942510187 ∧ Nat.Prime 255105564008629 ∧ Nat.Prime 262253195954621 ∧ Nat.Prime 296831225810837 ∧ Nat.Prime 303377794892507 ∧ Nat.Prime 310670655634579 ∧ Nat.Prime 459350019799381 ∧ Nat.Prime 480405122406661 ∧ Nat.Prime 480685886602121 ∧ Nat.Prime 509136887517773 := by
    have prime20 := block1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime24 := block1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime70 := block3.2.2.2.2.2.1
    have prime101 := block4.2.2.2.2.1
    have prime107 := block4.2.2.2.2.2.2.2.2.2.2.1
    have prime119 := block4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime128 := block4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have prime136 := block5.2.2.2.2.2.2.2.1
    have prime144 := block5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime202 := block7.2.2.2.2.2.2.2.2.2.1
    have prime217 := block7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime266 := block9.2.2.2.2.2.2.2.2.2.1
    have prime267 := block9.2.2.2.2.2.2.2.2.2.2.1
    have prime351 := block11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime364 := block12.2.2.2.2.2.2.2.2.2.2.2.1
    have prime366 := block12.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime378 := block12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime383 := block12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime384 := block12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have prime392 := block13.2.2.2.2.2.2.2.1
    have prime403 := block13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime420 := block14.2.2.2.1
    have prime432 := block14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime435 := block14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime457 := block15.2.2.2.2.2.2.2.2.1
    have prime473 := block15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime477 := block15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime478 := block15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime484 := block16.2.2.2.1
    have prime485 := block16.2.2.2.2.1
    have prime488 := block16.2.2.2.2.2.2.2.1
    have prime494 := block16.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime502 := block16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime506 := block16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime508 := block16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime513 := block17.1
    have prime535 := block17.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime543 := block17.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small13 : Nat.Prime 13 := by norm_num
    have small17 : Nat.Prime 17 := by norm_num
    have small19 : Nat.Prime 19 := by norm_num
    have small23 : Nat.Prime 23 := by norm_num
    have small29 : Nat.Prime 29 := by norm_num
    have small31 : Nat.Prime 31 := by norm_num
    have small37 : Nat.Prime 37 := by norm_num
    have small41 : Nat.Prime 41 := by norm_num
    have small43 : Nat.Prime 43 := by norm_num
    have small61 : Nat.Prime 61 := by norm_num
    have small71 : Nat.Prime 71 := by norm_num
    have small73 : Nat.Prime 73 := by norm_num
    have small83 : Nat.Prime 83 := by norm_num
    have small97 : Nat.Prime 97 := by norm_num
    have small103 : Nat.Prime 103 := by norm_num
    have small107 : Nat.Prime 107 := by norm_num
    have small131 : Nat.Prime 131 := by norm_num
    have small151 : Nat.Prime 151 := by norm_num
    have small191 : Nat.Prime 191 := by norm_num
    have small227 : Nat.Prime 227 := by norm_num
    have small233 : Nat.Prime 233 := by norm_num
    have small251 : Nat.Prime 251 := by norm_num
    have small421 : Nat.Prime 421 := by norm_num
    have small541 : Nat.Prime 541 := by norm_num
    have small563 : Nat.Prime 563 := by norm_num
    have small971 : Nat.Prime 971 := by norm_num
    have small1319 : Nat.Prime 1319 := by norm_num
    have small1447 : Nat.Prime 1447 := by norm_num
    have small1873 : Nat.Prime 1873 := by norm_num
    have small1877 : Nat.Prime 1877 := by norm_num
    have prime545 := certWide 45 20451726985661 2 [2, 2, 5, 107, 1319, 7245551] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small107, small1319, prime364, trivial⟩) (by decide +kernel)
    have prime546 := certWide 45 20921205398323 3 [2, 3, 23, 151602937669] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small23, prime506, trivial⟩) (by decide +kernel)
    have prime547 := certWide 45 21258797000719 6 [2, 3, 29, 83, 191, 7706869] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small29, small83, small191, prime366, trivial⟩) (by decide +kernel)
    have prime548 := certWide 45 22160360068697 3 [2, 2, 2, 11173, 247923119] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, prime107, prime432, trivial⟩) (by decide +kernel)
    have prime549 := certWide 45 22221540969737 3 [2, 2, 2, 17, 17, 43, 227, 251, 3923] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small17, small17, small43, small227, small251, prime24, trivial⟩) (by decide +kernel)
    have prime550 := certWide 45 31676399593879 3 [2, 3, 13, 31, 13100247971] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small13, small31, prime485, trivial⟩) (by decide +kernel)
    have prime551 := certWide 45 32529675488417 3 [2, 2, 2, 2, 2, 17, 73, 233, 1873, 1877] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small17, small73, small233, small1873, small1877, trivial⟩) (by decide +kernel)
    have prime552 := certWide 46 44768788352269 6 [2, 2, 3, 29, 37, 83, 151, 277421] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small29, small37, small83, small151, prime266, trivial⟩) (by decide +kernel)
    have prime553 := certWide 46 45217605158087 5 [2, 541, 10457, 3996439] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small541, prime101, prime351, trivial⟩) (by decide +kernel)
    have prime554 := certWide 46 45688564527041 3 [2, 2, 2, 2, 2, 2, 5, 421, 3853, 88019] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small2, small5, small421, prime20, prime217, trivial⟩) (by decide +kernel)
    have prime555 := certWide 46 50402050964893 6 [2, 2, 3, 3, 11, 19, 61, 109817003] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small11, small19, small61, prime420, trivial⟩) (by decide +kernel)
    have prime556 := certWide 46 51073328790989 2 [2, 2, 7, 71, 1447, 17754533] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small7, small71, small1447, prime383, trivial⟩) (by decide +kernel)
    have prime557 := certWide 46 53473347575677 2 [2, 2, 3, 3, 7, 212195823713] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small7, prime508, trivial⟩) (by decide +kernel)
    have prime558 := certWide 46 56422687484929 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 18366760249] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small2, small2, small2, small2, small2, small3, prime488, trivial⟩) (by decide +kernel)
    have prime559 := certWide 47 90776428946899 2 [2, 3, 15129404824483] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, prime543, trivial⟩) (by decide +kernel)
    have prime560 := certWide 47 94245493726201 23 [2, 2, 2, 3, 5, 5, 6793, 23123189] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small5, small5, prime70, prime392, trivial⟩) (by decide +kernel)
    have prime561 := certWide 47 103349035454809 19 [2, 2, 2, 3, 11, 13, 103, 292362673] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small11, small13, small103, prime435, trivial⟩) (by decide +kernel)
    have prime562 := certWide 47 111120760997933 2 [2, 2, 7, 227, 971, 18004957] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small7, small227, small971, prime384, trivial⟩) (by decide +kernel)
    have prime563 := certWide 47 138259075194313 5 [2, 2, 2, 3, 17, 338870282339] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small17, prime513, trivial⟩) (by decide +kernel)
    have prime564 := certWide 48 141798603193063 3 [2, 3, 563, 41977087979] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small563, prime494, trivial⟩) (by decide +kernel)
    have prime565 := certWide 48 143848655648147 2 [2, 15217, 4726577369] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime128, prime478, trivial⟩) (by decide +kernel)
    have prime566 := certWide 48 151688897446253 2 [2, 2, 12821, 2957821103] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, prime119, prime473, trivial⟩) (by decide +kernel)
    have prime567 := certWide 48 218418942510187 3 [2, 3, 11, 3309377916821] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small11, prime535, trivial⟩) (by decide +kernel)
    have prime568 := certWide 48 255105564008629 6 [2, 2, 3, 21258797000719] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, prime547, trivial⟩) (by decide +kernel)
    have prime569 := certWide 48 262253195954621 2 [2, 2, 5, 13, 103, 9792875129] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small13, small103, prime484, trivial⟩) (by decide +kernel)
    have prime570 := certWide 49 296831225810837 2 [2, 2, 68521, 1082993629] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, prime202, prime457, trivial⟩) (by decide +kernel)
    have prime571 := certWide 49 303377794892507 2 [2, 151688897446253] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime566, trivial⟩) (by decide +kernel)
    have prime572 := certWide 49 310670655634579 2 [2, 3, 19, 41, 43, 97, 15935707] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small19, small41, small43, small97, prime378, trivial⟩) (by decide +kernel)
    have prime573 := certWide 49 459350019799381 10 [2, 2, 3, 3, 5, 541, 4717087901] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small5, small541, prime477, trivial⟩) (by decide +kernel)
    have prime574 := certWide 49 480405122406661 14 [2, 2, 3, 5, 11, 131, 19219, 289109] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small5, small11, small131, prime144, prime267, trivial⟩) (by decide +kernel)
    have prime575 := certWide 49 480685886602121 6 [2, 2, 2, 5, 17, 16619, 42535111] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small5, small17, prime136, prime403, trivial⟩) (by decide +kernel)
    have prime576 := certWide 49 509136887517773 2 [2, 2, 17, 83, 90208520113] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small17, small83, prime502, trivial⟩) (by decide +kernel)
    exact ⟨prime545, prime546, prime548, prime549, prime550, prime551, prime552, prime553, prime554, prime555, prime556, prime557, prime558, prime559, prime560, prime561, prime562, prime563, prime564, prime565, prime567, prime568, prime569, prime570, prime571, prime572, prime573, prime574, prime575, prime576⟩

  have block19 :
      Nat.Prime 665555993342831 ∧ Nat.Prime 688846502588399 ∧ Nat.Prime 833358801144907 ∧ Nat.Prime 1349813981053627 ∧ Nat.Prime 1558450527658669 ∧ Nat.Prime 1564874148956791 ∧ Nat.Prime 1780987354865023 ∧ Nat.Prime 1970279648476339 ∧ Nat.Prime 2272700482421023 ∧ Nat.Prime 5257480026438961 ∧ Nat.Prime 5307027867738937 ∧ Nat.Prime 6445370525529421 ∧ Nat.Prime 7935928479371311 ∧ Nat.Prime 8649086990162533 ∧ Nat.Prime 8990652324248347 ∧ Nat.Prime 9207609261398081 ∧ Nat.Prime 9208154892884357 ∧ Nat.Prime 10397607498059489 ∧ Nat.Prime 11367420335777953 ∧ Nat.Prime 12113768879051167 ∧ Nat.Prime 14650504071220189 ∧ Nat.Prime 20238150224323729 ∧ Nat.Prime 22897582004677841 ∧ Nat.Prime 24788343516808013 ∧ Nat.Prime 38957913000769327 ∧ Nat.Prime 43228653969564979 ∧ Nat.Prime 46415343154434259 ∧ Nat.Prime 113250342244667713 ∧ Nat.Prime 113372441659336661 ∧ Nat.Prime 125761338301342193 ∧ Nat.Prime 153518945996478899 ∧ Nat.Prime 186685297935164839 := by
    have prime18 := block1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime53 := block2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime77 := block3.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime142 := block5.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime153 := block5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime159 := block5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime169 := block6.2.2.2.2.2.2.2.1
    have prime171 := block6.2.2.2.2.2.2.2.2.2.1
    have prime180 := block6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime193 := block7.1
    have prime225 := block8.1
    have prime228 := block8.2.2.2.1
    have prime246 := block8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime251 := block8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime255 := block8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime260 := block9.2.2.2.1
    have prime271 := block9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime275 := block9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime293 := block10.2.2.2.2.1
    have prime318 := block10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime326 := block11.2.2.2.2.1
    have prime333 := block11.2.2.2.2.2.2.2.2.2.2.1
    have prime338 := block11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime347 := block11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime350 := block11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime379 := block12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime385 := block13.1
    have prime399 := block13.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime425 := block14.2.2.2.2.2.2.2.2.1
    have prime443 := block14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime449 := block15.1
    have prime452 := block15.2.2.2.1
    have prime461 := block15.2.2.2.2.2.2.2.2.2.2.2.1
    have prime467 := block15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime474 := block15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime498 := block16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime503 := block16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime512 := block16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have prime514 := block17.2.1
    have prime533 := block17.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime541 := block17.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime542 := block17.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime545 := block18.1
    have prime548 := block18.2.2.1
    have prime553 := block18.2.2.2.2.2.2.2.1
    have prime563 := block18.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime570 := block18.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small13 : Nat.Prime 13 := by norm_num
    have small17 : Nat.Prime 17 := by norm_num
    have small23 : Nat.Prime 23 := by norm_num
    have small29 : Nat.Prime 29 := by norm_num
    have small41 : Nat.Prime 41 := by norm_num
    have small43 : Nat.Prime 43 := by norm_num
    have small53 : Nat.Prime 53 := by norm_num
    have small59 : Nat.Prime 59 := by norm_num
    have small61 : Nat.Prime 61 := by norm_num
    have small67 : Nat.Prime 67 := by norm_num
    have small71 : Nat.Prime 71 := by norm_num
    have small83 : Nat.Prime 83 := by norm_num
    have small103 : Nat.Prime 103 := by norm_num
    have small131 : Nat.Prime 131 := by norm_num
    have small173 : Nat.Prime 173 := by norm_num
    have small191 : Nat.Prime 191 := by norm_num
    have small197 : Nat.Prime 197 := by norm_num
    have small199 : Nat.Prime 199 := by norm_num
    have small229 : Nat.Prime 229 := by norm_num
    have small281 : Nat.Prime 281 := by norm_num
    have small293 : Nat.Prime 293 := by norm_num
    have small313 : Nat.Prime 313 := by norm_num
    have small347 : Nat.Prime 347 := by norm_num
    have small443 : Nat.Prime 443 := by norm_num
    have small467 : Nat.Prime 467 := by norm_num
    have small509 : Nat.Prime 509 := by norm_num
    have small577 : Nat.Prime 577 := by norm_num
    have small911 : Nat.Prime 911 := by norm_num
    have small953 : Nat.Prime 953 := by norm_num
    have small1031 : Nat.Prime 1031 := by norm_num
    have small1117 : Nat.Prime 1117 := by norm_num
    have small1201 : Nat.Prime 1201 := by norm_num
    have small1811 : Nat.Prime 1811 := by norm_num
    have small1877 : Nat.Prime 1877 := by norm_num
    have small2053 : Nat.Prime 2053 := by norm_num
    have prime577 := certWide 50 665555993342831 17 [2, 5, 43, 953, 7723, 210299] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, small43, small953, prime77, prime255, trivial⟩) (by decide +kernel)
    have prime578 := certWide 50 688846502588399 7 [2, 7, 11, 23, 29, 71, 911, 103681] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small7, small11, small23, small29, small71, small911, prime225, trivial⟩) (by decide +kernel)
    have prime579 := certWide 50 833358801144907 2 [2, 3, 3, 59, 376769, 2082727] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small59, prime275, prime333, trivial⟩) (by decide +kernel)
    have prime580 := certWide 51 1349813981053627 2 [2, 3, 11, 20451726985661] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small11, prime545, trivial⟩) (by decide +kernel)
    have prime581 := certWide 51 1558450527658669 2 [2, 2, 3, 3, 3, 7, 53, 23741, 1638311] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small3, small7, small53, prime159, prime326, trivial⟩) (by decide +kernel)
    have prime582 := certWide 51 1564874148956791 3 [2, 3, 5, 7, 17, 577, 21163, 35897] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small5, small7, small17, small577, prime153, prime180, trivial⟩) (by decide +kernel)
    have prime583 := certWide 51 1780987354865023 3 [2, 3, 296831225810837] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, prime570, trivial⟩) (by decide +kernel)
    have prime584 := certWide 51 1970279648476339 10 [2, 3, 229, 1031, 1390856977] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small229, small1031, prime461, trivial⟩) (by decide +kernel)
    have prime585 := certWide 52 2272700482421023 3 [2, 3, 3, 173, 334681, 2180683] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small173, prime271, prime338, trivial⟩) (by decide +kernel)
    have prime586 := certWide 53 5257480026438961 7 [2, 2, 2, 2, 3, 5, 67, 103, 3174346729] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small5, small67, small103, prime474, trivial⟩) (by decide +kernel)
    have prime587 := certWide 53 5307027867738937 5 [2, 2, 2, 3, 3, 347, 1201, 5717, 30937] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small3, small347, small1201, prime53, prime171, trivial⟩) (by decide +kernel)
    have prime588 := certWide 53 6445370525529421 2 [2, 2, 3, 3, 3, 3, 5, 191, 197, 3821, 27673] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small3, small3, small5, small191, small197, prime18, prime169, trivial⟩) (by decide +kernel)
    have prime589 := certWide 53 7935928479371311 11 [2, 3, 5, 11, 650623, 36961909] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small5, small11, prime293, prime399, trivial⟩) (by decide +kernel)
    have prime590 := certWide 53 8649086990162533 2 [2, 2, 3, 1117, 162343, 3974681] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small1117, prime246, prime350, trivial⟩) (by decide +kernel)
    have prime591 := certWide 53 8990652324248347 3 [2, 3, 467, 3208655361973] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small467, prime533, trivial⟩) (by decide +kernel)
    have prime592 := certWide 54 9207609261398081 3 [2, 2, 2, 2, 2, 2, 5, 13, 61, 71, 511052323] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small2, small5, small13, small61, small71, prime443, trivial⟩) (by decide +kernel)
    have prime593 := certWide 54 9208154892884357 2 [2, 2, 17, 2053, 65959104989] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small17, small2053, prime498, trivial⟩) (by decide +kernel)
    have prime594 := certWide 54 10397607498059489 3 [2, 2, 2, 2, 2, 7, 443, 104780791459] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small7, small443, prime503, trivial⟩) (by decide +kernel)
    have prime595 := certWide 54 11367420335777953 5 [2, 2, 2, 2, 2, 3, 3, 3, 13156736499743] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small3, small3, small3, prime541, trivial⟩) (by decide +kernel)
    have prime596 := certWide 54 12113768879051167 3 [2, 3, 3, 1877, 358544038331] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small1877, prime514, trivial⟩) (by decide +kernel)
    have prime597 := certWide 54 14650504071220189 10 [2, 2, 3, 3, 3, 3, 45217605158087] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small3, small3, prime553, trivial⟩) (by decide +kernel)
    have prime598 := certWide 55 20238150224323729 7 [2, 2, 2, 2, 3, 3, 53, 83, 197, 162176579] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small3, small53, small83, small197, prime425, trivial⟩) (by decide +kernel)
    have prime599 := certWide 55 22897582004677841 7 [2, 2, 2, 2, 5, 199, 1811, 794196757] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small5, small199, small1811, prime449, trivial⟩) (by decide +kernel)
    have prime600 := certWide 55 24788343516808013 2 [2, 2, 29, 230107, 928666301] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small29, prime260, prime452, trivial⟩) (by decide +kernel)
    have prime601 := certWide 56 38957913000769327 3 [2, 3, 293, 22160360068697] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small293, prime548, trivial⟩) (by decide +kernel)
    have prime602 := certWide 56 43228653969564979 2 [2, 3, 509, 14154765543407] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small509, prime542, trivial⟩) (by decide +kernel)
    have prime603 := certWide 56 46415343154434259 2 [2, 3, 281, 1475861, 18653423] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small281, prime318, prime385, trivial⟩) (by decide +kernel)
    have prime604 := certWide 57 113250342244667713 5 [2, 2, 2, 2, 2, 2, 3, 7, 313, 269212931321] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small2, small3, small7, small313, prime512, trivial⟩) (by decide +kernel)
    have prime605 := certWide 57 113372441659336661 2 [2, 2, 5, 41, 138259075194313] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small41, prime563, trivial⟩) (by decide +kernel)
    have prime606 := certWide 57 125761338301342193 3 [2, 2, 2, 2, 3614671, 2174494897] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, prime347, prime467, trivial⟩) (by decide +kernel)
    have prime607 := certWide 58 153518945996478899 6 [2, 11, 17, 18439, 114467, 194479] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small11, small17, prime142, prime228, prime251, trivial⟩) (by decide +kernel)
    have prime608 := certWide 58 186685297935164839 6 [2, 3, 3, 3, 29, 131, 54517, 16692259] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small3, small29, small131, prime193, prime379, trivial⟩) (by decide +kernel)
    exact ⟨prime577, prime578, prime579, prime580, prime581, prime582, prime583, prime584, prime585, prime586, prime587, prime588, prime589, prime590, prime591, prime592, prime593, prime594, prime595, prime596, prime597, prime598, prime599, prime600, prime601, prime602, prime603, prime604, prime605, prime606, prime607, prime608⟩

  have block20 :
      Nat.Prime 195323903642151649 ∧ Nat.Prime 218721004417442167 ∧ Nat.Prime 226744883318673323 ∧ Nat.Prime 279763465695793003 ∧ Nat.Prime 400892271029643691 ∧ Nat.Prime 490273797132729521 ∧ Nat.Prime 717185107125886549 ∧ Nat.Prime 753249714226730309 ∧ Nat.Prime 812465736288015001 ∧ Nat.Prime 2271954387820488101 ∧ Nat.Prime 2329619860481944183 ∧ Nat.Prime 2515226766026843861 ∧ Nat.Prime 2687481981770655137 ∧ Nat.Prime 4155639346472501897 ∧ Nat.Prime 5327209930794877913 ∧ Nat.Prime 6447795731852113759 ∧ Nat.Prime 13903290938130869477 ∧ Nat.Prime 17886219931749291547 ∧ Nat.Prime 47726927083352285401 ∧ Nat.Prime 65793025732310527979 ∧ Nat.Prime 69853603411577861153 ∧ Nat.Prime 135403776705703220017 ∧ Nat.Prime 145001362021668389257 ∧ Nat.Prime 153063336737332635587 ∧ Nat.Prime 193258273409291289373 ∧ Nat.Prime 196392108054438935117 ∧ Nat.Prime 210354969134427291061 ∧ Nat.Prime 220678388143005284551 ∧ Nat.Prime 249493279838418475357 ∧ Nat.Prime 254030364482161135487 := by
    have prime13 := block1.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime35 := block2.2.2.1
    have prime48 := block2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime49 := block2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime52 := block2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime83 := block3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime106 := block4.2.2.2.2.2.2.2.2.2.1
    have prime137 := block5.2.2.2.2.2.2.2.2.1
    have prime165 := block6.2.2.2.1
    have prime189 := block6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime190 := block6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime194 := block7.2.1
    have prime216 := block7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime234 := block8.2.2.2.2.2.2.2.2.2.1
    have prime270 := block9.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime285 := block9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime291 := block10.2.2.1
    have prime316 := block10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime369 := block12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime427 := block14.2.2.2.2.2.2.2.2.2.2.1
    have prime429 := block14.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime434 := block14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime458 := block15.2.2.2.2.2.2.2.2.2.1
    have prime460 := block15.2.2.2.2.2.2.2.2.2.2.1
    have prime486 := block16.2.2.2.2.2.1
    have prime492 := block16.2.2.2.2.2.2.2.2.2.2.2.1
    have prime493 := block16.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime497 := block16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime504 := block16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime509 := block16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime516 := block17.2.2.2.1
    have prime525 := block17.2.2.2.2.2.2.2.2.2.2.2.1
    have prime530 := block17.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime534 := block17.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime539 := block17.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime557 := block18.2.2.2.2.2.2.2.2.2.2.2.1
    have prime562 := block18.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime571 := block18.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime572 := block18.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime575 := block18.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime580 := block19.2.2.2.1
    have prime585 := block19.2.2.2.2.2.2.2.2.1
    have prime597 := block19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime605 := block19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime606 := block19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime607 := block19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small13 : Nat.Prime 13 := by norm_num
    have small17 : Nat.Prime 17 := by norm_num
    have small19 : Nat.Prime 19 := by norm_num
    have small23 : Nat.Prime 23 := by norm_num
    have small29 : Nat.Prime 29 := by norm_num
    have small31 : Nat.Prime 31 := by norm_num
    have small37 : Nat.Prime 37 := by norm_num
    have small43 : Nat.Prime 43 := by norm_num
    have small53 : Nat.Prime 53 := by norm_num
    have small83 : Nat.Prime 83 := by norm_num
    have small101 : Nat.Prime 101 := by norm_num
    have small103 : Nat.Prime 103 := by norm_num
    have small131 : Nat.Prime 131 := by norm_num
    have small137 : Nat.Prime 137 := by norm_num
    have small139 : Nat.Prime 139 := by norm_num
    have small149 : Nat.Prime 149 := by norm_num
    have small167 : Nat.Prime 167 := by norm_num
    have small193 : Nat.Prime 193 := by norm_num
    have small197 : Nat.Prime 197 := by norm_num
    have small281 : Nat.Prime 281 := by norm_num
    have small283 : Nat.Prime 283 := by norm_num
    have small293 : Nat.Prime 293 := by norm_num
    have small373 : Nat.Prime 373 := by norm_num
    have small409 : Nat.Prime 409 := by norm_num
    have small421 : Nat.Prime 421 := by norm_num
    have small557 : Nat.Prime 557 := by norm_num
    have small1087 : Nat.Prime 1087 := by norm_num
    have small2411 : Nat.Prime 2411 := by norm_num
    have prime609 := certWide 58 195323903642151649 11 [2, 2, 2, 2, 2, 3, 3, 3, 7, 7, 13, 103, 2411, 1429117] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small3, small3, small3, small7, small7, small13, small103, small2411, prime316, trivial⟩) (by decide +kernel)
    have prime610 := certWide 58 218721004417442167 7 [2, 3, 29, 10949, 114806582041] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small29, prime106, prime504, trivial⟩) (by decide +kernel)
    have prime611 := certWide 58 226744883318673323 2 [2, 113372441659336661] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime605, trivial⟩) (by decide +kernel)
    have prime612 := certWide 58 279763465695793003 3 [2, 3, 3, 3, 3, 3, 7, 11, 17, 31, 37, 4483, 85523] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small3, small3, small3, small7, small11, small17, small31, small37, prime35, prime216, trivial⟩) (by decide +kernel)
    have prime613 := certWide 59 400892271029643691 7 [2, 3, 3, 5, 11, 19, 19, 43, 193, 281, 481009] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small5, small11, small19, small19, small43, small193, small281, prime285, trivial⟩) (by decide +kernel)
    have prime614 := certWide 59 490273797132729521 6 [2, 2, 2, 2, 5, 29, 5711, 37003136501] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small5, small29, prime52, prime492, trivial⟩) (by decide +kernel)
    have prime615 := certWide 60 717185107125886549 2 [2, 2, 3, 197, 303377794892507] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small197, prime571, trivial⟩) (by decide +kernel)
    have prime616 := certWide 60 753249714226730309 2 [2, 2, 7, 7, 557, 6899660299589] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small7, small7, small557, prime539, trivial⟩) (by decide +kernel)
    have prime617 := certWide 60 812465736288015001 14 [2, 2, 2, 3, 5, 5, 5, 5, 281, 334667, 575963] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small5, small5, small5, small5, small281, prime270, prime291, trivial⟩) (by decide +kernel)
    have prime618 := certWide 61 2271954387820488101 2 [2, 2, 5, 5, 16649, 1364619128969] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small5, prime137, prime525, trivial⟩) (by decide +kernel)
    have prime619 := certWide 62 2329619860481944183 3 [2, 3, 53, 137, 53473347575677] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small53, small137, prime557, trivial⟩) (by decide +kernel)
    have prime620 := certWide 62 2515226766026843861 2 [2, 2, 5, 125761338301342193] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, prime606, trivial⟩) (by decide +kernel)
    have prime621 := certWide 62 2687481981770655137 3 [2, 2, 2, 2, 2, 25951, 3236245691123] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, prime165, prime534, trivial⟩) (by decide +kernel)
    have prime622 := certWide 62 4155639346472501897 3 [2, 2, 2, 23, 293, 1087, 8179, 8670071] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small23, small293, small1087, prime83, prime369, trivial⟩) (by decide +kernel)
    have prime623 := certWide 62 4243815156432603289 22 [2, 2, 2, 3, 131, 1349813981053627] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small131, prime580, trivial⟩) (by decide +kernel)
    have prime624 := certWide 63 5327209930794877913 3 [2, 2, 2, 293, 2272700482421023] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small293, prime585, trivial⟩) (by decide +kernel)
    have prime625 := certWide 63 6447795731852113759 3 [2, 3, 7, 153518945996478899] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small7, prime607, trivial⟩) (by decide +kernel)
    have prime626 := certWide 64 13903290938130869477 2 [2, 2, 283, 56209, 218506985227] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small283, prime194, prime509, trivial⟩) (by decide +kernel)
    have prime627 := certWide 64 17886219931749291547 2 [2, 3, 139, 193, 111120760997933] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small139, small193, prime562, trivial⟩) (by decide +kernel)
    have prime628 := certWide 66 47726927083352285401 7 [2, 2, 2, 3, 5, 5, 29, 421, 5503, 1183947967] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small5, small5, small29, small421, prime49, prime458, trivial⟩) (by decide +kernel)
    have prime629 := certWide 66 65793025732310527979 2 [2, 101, 373, 409, 2134992482677] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small101, small373, small409, prime530, trivial⟩) (by decide +kernel)
    have prime630 := certWide 66 69853603411577861153 3 [2, 2, 2, 2, 2, 149, 14650504071220189] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small149, prime597, trivial⟩) (by decide +kernel)
    have prime631 := certWide 67 127015182241080567743 10 [2, 7, 11, 17, 3583, 50461, 268338713] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small7, small11, small17, prime13, prime189, prime434, trivial⟩) (by decide +kernel)
    have prime632 := certWide 67 135403776705703220017 11 [2, 2, 2, 2, 3, 196846789, 14330495453] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, prime429, prime486, trivial⟩) (by decide +kernel)
    have prime633 := elliptic 145001362021668389257 0 54059643207378864916 144953683861072978143 prime497 (by decide +kernel)
    have prime634 := certWide 68 153063336737332635587 2 [2, 7, 83, 5501, 132697, 180452249] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small7, small83, prime48, prime234, prime427, trivial⟩) (by decide +kernel)
    have prime635 := certWide 68 193258273409291289373 5 [2, 2, 3, 51839, 310670655634579] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, prime190, prime572, trivial⟩) (by decide +kernel)
    have prime636 := certWide 68 196392108054438935117 2 [2, 2, 1212497941, 40493286919] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, prime460, prime493, trivial⟩) (by decide +kernel)
    have prime637 := elliptic 210354969134427291061 0 162067856415184557254 109661682672831466935 prime516 (by decide +kernel)
    have prime638 := elliptic 220678388143005284551 0 158197044835728030120 72212934959556856867 prime623 (by decide +kernel)
    have prime639 := certWide 68 249493279838418475357 2 [2, 2, 3, 7, 37, 167, 480685886602121] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small7, small37, small167, prime575, trivial⟩) (by decide +kernel)
    have prime640 := certWide 68 254030364482161135487 5 [2, 127015182241080567743] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime631, trivial⟩) (by decide +kernel)
    exact ⟨prime609, prime610, prime611, prime612, prime613, prime614, prime615, prime616, prime617, prime618, prime619, prime620, prime621, prime622, prime624, prime625, prime626, prime627, prime628, prime629, prime630, prime632, prime633, prime634, prime635, prime636, prime637, prime638, prime639, prime640⟩

  have block21 :
      Nat.Prime 416885187022375252171 ∧ Nat.Prime 451403121920609353987 ∧ Nat.Prime 566601485597435695597 ∧ Nat.Prime 1065886459437482334373 ∧ Nat.Prime 1260268119477557615149 ∧ Nat.Prime 1639997756161969048753 ∧ Nat.Prime 2983962913874428718809 ∧ Nat.Prime 6556208367360005292317 ∧ Nat.Prime 6846903641213598098867 ∧ Nat.Prime 10828134612352446289367 ∧ Nat.Prime 17233285707648336618793 ∧ Nat.Prime 20759407670018530056451 ∧ Nat.Prime 21987155348186449336961 ∧ Nat.Prime 24521885291220342961153 ∧ Nat.Prime 26698303031240509089959 ∧ Nat.Prime 28789888081160518925831 ∧ Nat.Prime 40174947779324590791781 ∧ Nat.Prime 47536389337632129157351 ∧ Nat.Prime 49279722643391864192801 ∧ Nat.Prime 76353540114575854674919 ∧ Nat.Prime 90166509474958826619701 ∧ Nat.Prime 98570172035178418812151 ∧ Nat.Prime 147076229375583865657609 ∧ Nat.Prime 240649980513474606597517 ∧ Nat.Prime 385473995662444086480127 ∧ Nat.Prime 489113355625943990255341 ∧ Nat.Prime 824990206315408551634003 ∧ Nat.Prime 936123915630065577684649 ∧ Nat.Prime 2046273047149275640533601 ∧ Nat.Prime 5236198960663271232768133 ∧ Nat.Prime 8668732799416960409595257 := by
    have prime35 := block2.2.2.1
    have prime48 := block2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime58 := block2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime62 := block2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime75 := block3.2.2.2.2.2.2.2.2.2.2.1
    have prime82 := block3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime84 := block3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime92 := block3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime120 := block4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime138 := block5.2.2.2.2.2.2.2.2.2.1
    have prime150 := block5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime186 := block6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime235 := block8.2.2.2.2.2.2.2.2.2.2.1
    have prime248 := block8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime269 := block9.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime304 := block10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime336 := block11.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime348 := block11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime354 := block12.2.1
    have prime357 := block12.2.2.2.2.1
    have prime373 := block12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime389 := block13.2.2.2.2.1
    have prime396 := block13.2.2.2.2.2.2.2.2.2.2.1
    have prime398 := block13.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime409 := block13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime414 := block13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime415 := block13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime445 := block14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime456 := block15.2.2.2.2.2.2.2.1
    have prime464 := block15.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime487 := block16.2.2.2.2.2.2.1
    have prime499 := block16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime500 := block16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime501 := block16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime505 := block16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime527 := block17.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime536 := block17.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime537 := block17.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime546 := block18.2.1
    have prime550 := block18.2.2.2.2.1
    have prime552 := block18.2.2.2.2.2.2.1
    have prime558 := block18.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime559 := block18.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime560 := block18.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime564 := block18.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime565 := block18.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime567 := block18.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime582 := block19.2.2.2.2.2.1
    have prime583 := block19.2.2.2.2.2.2.1
    have prime584 := block19.2.2.2.2.2.2.2.1
    have prime589 := block19.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime602 := block19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime608 := block19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have prime611 := block20.2.2.1
    have prime618 := block20.2.2.2.2.2.2.2.2.2.1
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small13 : Nat.Prime 13 := by norm_num
    have small19 : Nat.Prime 19 := by norm_num
    have small29 : Nat.Prime 29 := by norm_num
    have small31 : Nat.Prime 31 := by norm_num
    have small43 : Nat.Prime 43 := by norm_num
    have small47 : Nat.Prime 47 := by norm_num
    have small53 : Nat.Prime 53 := by norm_num
    have small59 : Nat.Prime 59 := by norm_num
    have small61 : Nat.Prime 61 := by norm_num
    have small71 : Nat.Prime 71 := by norm_num
    have small103 : Nat.Prime 103 := by norm_num
    have small113 : Nat.Prime 113 := by norm_num
    have small127 : Nat.Prime 127 := by norm_num
    have small227 : Nat.Prime 227 := by norm_num
    have small353 : Nat.Prime 353 := by norm_num
    have small463 : Nat.Prime 463 := by norm_num
    have small521 : Nat.Prime 521 := by norm_num
    have small557 : Nat.Prime 557 := by norm_num
    have small1579 : Nat.Prime 1579 := by norm_num
    have small1657 : Nat.Prime 1657 := by norm_num
    have small2339 : Nat.Prime 2339 := by norm_num
    have small2371 : Nat.Prime 2371 := by norm_num
    have small2383 : Nat.Prime 2383 := by norm_num
    have prime641 := certWide 69 416885187022375252171 3 [2, 3, 5, 11, 59, 6067, 3529202005633] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small5, small11, small59, prime58, prime536, trivial⟩) (by decide +kernel)
    have prime642 := elliptic 451403121920609353987 0 250515476794650488766 158041338921458751264 prime505 (by decide +kernel)
    have prime643 := elliptic 566601485597435695597 0 444243908013514410472 546303940072428787720 prime589 (by decide +kernel)
    have prime644 := certWide 70 1065886459437482334373 2 [2, 2, 3, 7, 43, 20123, 181157, 80949721] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small7, small43, prime150, prime248, prime415, trivial⟩) (by decide +kernel)
    have prime645 := elliptic 1260268119477557615149 0 954885360319000087620 755526478334707971551 prime546 (by decide +kernel)
    have prime646 := certWide 71 1639997756161969048753 5 [2, 2, 2, 2, 3, 19, 8233, 218418942510187] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small19, prime84, prime567, trivial⟩) (by decide +kernel)
    have prime647 := elliptic 2983962913874428718809 0 1599212247032442135584 1905305186368259075363 prime584 (by decide +kernel)
    have prime648 := certWide 73 6556208367360005292317 2 [2, 2, 7, 5230213, 44768788352269] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small7, prime357, prime552, trivial⟩) (by decide +kernel)
    have prime649 := certWide 73 6846903641213598098867 2 [2, 36324833, 94245493726201] (by decide +kernel)
      (ofPrimeFactors ⟨small2, prime398, prime560, trivial⟩) (by decide +kernel)
    have prime650 := certWide 74 10828134612352446289367 5 [2, 2383, 2271954387820488101] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2383, prime618, trivial⟩) (by decide +kernel)
    have prime651 := certWide 74 17233285707648336618793 5 [2, 2, 2, 3, 3, 4242109, 56422687484929] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small3, prime354, prime558, trivial⟩) (by decide +kernel)
    have prime652 := elliptic 20759407670018530056451 0 8190332529125789860489 12476281525528885497054 prime583 (by decide +kernel)
    have prime653 := certWide 75 21987155348186449336961 3 [2, 2, 2, 2, 2, 2, 2, 5, 11, 2134589, 1463127316591] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small2, small2, small5, small11, prime336, prime527, trivial⟩) (by decide +kernel)
    have prime654 := elliptic 24521885291220342961153 0 12996466102396223494558 1163767995127999125503 prime564 (by decide +kernel)
    have prime655 := certWide 75 26698303031240509089959 13 [2, 113, 521, 226744883318673323] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small113, small521, prime611, trivial⟩) (by decide +kernel)
    have prime656 := certWide 75 28789888081160518925831 7 [2, 5, 7, 31, 463, 6199, 4622507403127] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, small7, small31, small463, prime62, prime537, trivial⟩) (by decide +kernel)
    have prime657 := certWide 76 40174947779324590791781 7 [2, 2, 3, 5, 13, 103, 2339, 12889, 16587236927] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small5, small13, small103, small2339, prime120, prime487, trivial⟩) (by decide +kernel)
    have prime658 := certWide 76 47536389337632129157351 3 [2, 3, 5, 5, 7331, 43228653969564979] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small5, small5, prime75, prime602, trivial⟩) (by decide +kernel)
    have prime659 := certWide 76 49279722643391864192801 13 [2, 2, 2, 2, 2, 5, 5, 7, 7, 7, 11, 71, 135281, 1699794067] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small5, small5, small7, small7, small7, small11, small71, prime235, prime464, trivial⟩) (by decide +kernel)
    have prime660 := elliptic 76353540114575854674919 0 48192658005427563817444 7365099204541430658240 prime608 (by decide +kernel)
    have prime661 := certWide 77 90166509474958826619701 2 [2, 2, 5, 5, 53, 227, 521, 143848655648147] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small5, small53, small227, small521, prime565, trivial⟩) (by decide +kernel)
    have prime662 := certWide 77 98570172035178418812151 3 [2, 3, 5, 5, 20745239, 31676399593879] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small5, small5, prime389, prime550, trivial⟩) (by decide +kernel)
    have prime663 := certWide 77 147076229375583865657609 19 [2, 2, 2, 3, 7, 11, 43, 1579, 1657, 9151, 77303449] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small7, small11, small43, small1579, small1657, prime92, prime414, trivial⟩) (by decide +kernel)
    have prime664 := certWide 78 240649980513474606597517 2 [2, 2, 3, 7, 29, 47, 353, 2371, 4483, 560190437] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small7, small29, small47, small353, small2371, prime35, prime445, trivial⟩) (by decide +kernel)
    have prime665 := certWide 79 385473995662444086480127 3 [2, 3, 11, 11, 61, 5501, 26235959, 60310099] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small11, small11, small61, prime48, prime396, prime409, trivial⟩) (by decide +kernel)
    have prime666 := certWide 79 489113355625943990255341 2 [2, 2, 3, 5, 13, 19, 103, 557, 8123, 70819432939] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small5, small13, small19, small103, small557, prime82, prime499, trivial⟩) (by decide +kernel)
    have prime667 := certWide 80 824990206315408551634003 2 [2, 3, 127, 16831, 884881, 72694077811] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small127, prime138, prime304, prime500, trivial⟩) (by decide +kernel)
    have prime668 := certWide 80 936123915630065577684649 33 [2, 2, 2, 3, 43399, 10079717, 89164922669] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, prime186, prime373, prime501, trivial⟩) (by decide +kernel)
    have prime669 := certWide 80 1083591599927120051199407 5 [2, 13, 31, 331339, 3783709, 1072359251] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small13, small31, prime269, prime348, prime456, trivial⟩) (by decide +kernel)
    have prime670 := elliptic 2046273047149275640533601 0 814165806284697412851628 199480430755799152564549 prime559 (by decide +kernel)
    have prime671 := elliptic 5236198960663271232768133 0 2255783897708078097221919 2564005232855494956132908 prime582 (by decide +kernel)
    have prime672 := certWide 83 8668732799416960409595257 3 [2, 2, 2, 1083591599927120051199407] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, prime669, trivial⟩) (by decide +kernel)
    exact ⟨prime641, prime642, prime643, prime644, prime645, prime646, prime647, prime648, prime649, prime650, prime651, prime652, prime653, prime654, prime655, prime656, prime657, prime658, prime659, prime660, prime661, prime662, prime663, prime664, prime665, prime666, prime667, prime668, prime670, prime671, prime672⟩

  have block22 :
      Nat.Prime 8792411403180231980930773 ∧ Nat.Prime 10350913123801641458817881 ∧ Nat.Prime 10856969995818452069839591 ∧ Nat.Prime 39976875509367513744237121 ∧ Nat.Prime 95159762808337220355550453 ∧ Nat.Prime 302506088567475234630182767 ∧ Nat.Prime 368446939157689891574795813 ∧ Nat.Prime 1066340417491710595814572169 ∧ Nat.Prime 1222701391012807928036370547 ∧ Nat.Prime 1324942784219119216527803923 ∧ Nat.Prime 1490778369537653639010423301 ∧ Nat.Prime 2690011502559998421082866961 ∧ Nat.Prime 11831472171626144236713865003 ∧ Nat.Prime 17190605129856195382252368673 ∧ Nat.Prime 57907365333787128886141126177 ∧ Nat.Prime 81172648156244249193325060843 ∧ Nat.Prime 171265428204982804696536074023 ∧ Nat.Prime 177647428607039358821461668881 ∧ Nat.Prime 235142398937851862428433070731 ∧ Nat.Prime 247504652472631887294636372799 ∧ Nat.Prime 454612863060298369153551220933 ∧ Nat.Prime 462755993551123640919414829081 ∧ Nat.Prime 895519309659146253723517761829 ∧ Nat.Prime 1370640253413013645946259484793 ∧ Nat.Prime 3142413299977506404070330936613 ∧ Nat.Prime 4240454753383421223834601062781 ∧ Nat.Prime 8009787363234292090826112968497 ∧ Nat.Prime 10725065267031680054712606353713 ∧ Nat.Prime 11681658779354000811392092681207 := by
    have prime46 := block2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime56 := block2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime64 := block2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have prime98 := block4.2.1
    have prime104 := block4.2.2.2.2.2.2.2.1
    have prime148 := block5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime160 := block5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have prime242 := block8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime250 := block8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime296 := block10.2.2.2.2.2.2.2.1
    have prime301 := block10.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime330 := block11.2.2.2.2.2.2.2.1
    have prime342 := block11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime356 := block12.2.2.2.1
    have prime359 := block12.2.2.2.2.2.2.1
    have prime406 := block13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime482 := block16.2.1
    have prime519 := block17.2.2.2.2.2.2.1
    have prime523 := block17.2.2.2.2.2.2.2.2.2.1
    have prime555 := block18.2.2.2.2.2.2.2.2.2.1
    have prime579 := block19.2.2.1
    have prime591 := block19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime595 := block19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime596 := block19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime599 := block19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime601 := block19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime614 := block20.2.2.2.2.2.1
    have prime619 := block20.2.2.2.2.2.2.2.2.2.2.1
    have prime624 := block20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime625 := block20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime630 := block20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime633 := block20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime635 := block20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime637 := block20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime639 := block20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime643 := block21.2.2.1
    have prime649 := block21.2.2.2.2.2.2.2.2.1
    have prime651 := block21.2.2.2.2.2.2.2.2.2.2.1
    have prime652 := block21.2.2.2.2.2.2.2.2.2.2.2.1
    have prime653 := block21.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime656 := block21.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime664 := block21.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime665 := block21.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime671 := block21.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small13 : Nat.Prime 13 := by norm_num
    have small17 : Nat.Prime 17 := by norm_num
    have small19 : Nat.Prime 19 := by norm_num
    have small37 : Nat.Prime 37 := by norm_num
    have small43 : Nat.Prime 43 := by norm_num
    have small53 : Nat.Prime 53 := by norm_num
    have small61 : Nat.Prime 61 := by norm_num
    have small67 : Nat.Prime 67 := by norm_num
    have small89 : Nat.Prime 89 := by norm_num
    have small103 : Nat.Prime 103 := by norm_num
    have small113 : Nat.Prime 113 := by norm_num
    have small131 : Nat.Prime 131 := by norm_num
    have small137 : Nat.Prime 137 := by norm_num
    have small181 : Nat.Prime 181 := by norm_num
    have small199 : Nat.Prime 199 := by norm_num
    have small211 : Nat.Prime 211 := by norm_num
    have small283 : Nat.Prime 283 := by norm_num
    have small521 : Nat.Prime 521 := by norm_num
    have small563 : Nat.Prime 563 := by norm_num
    have small617 : Nat.Prime 617 := by norm_num
    have small1087 : Nat.Prime 1087 := by norm_num
    have small1301 : Nat.Prime 1301 := by norm_num
    have small1637 : Nat.Prime 1637 := by norm_num
    have small2081 : Nat.Prime 2081 := by norm_num
    have small2179 : Nat.Prime 2179 := by norm_num
    have prime673 := elliptic 8792411403180231980930773 0 6416055231486133874272441 6519698010531872612894453 prime596 (by decide +kernel)
    have prime674 := certWide 84 10350913123801641458817881 6 [2, 2, 2, 5, 13, 103, 193258273409291289373] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small5, small13, small103, prime635, trivial⟩) (by decide +kernel)
    have prime675 := certWide 84 10856969995818452069839591 3 [2, 3, 3, 5, 7, 17233285707648336618793] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small5, small7, prime651, trivial⟩) (by decide +kernel)
    have prime676 := certWide 84 11708297192082872828066153 3 [2, 2, 2, 13, 131, 181, 5156609, 920759748287] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small13, small131, small181, prime356, prime523, trivial⟩) (by decide +kernel)
    have prime677 := elliptic 39976875509367513744237121 0 18752923455898786182637476 31123517953481532399386235 prime633 (by decide +kernel)
    have prime678 := certWide 86 67927855056267107113131697 10 [2, 2, 2, 2, 3, 7, 37, 10781, 856693, 591592467091] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small7, small37, prime104, prime301, prime519, trivial⟩) (by decide +kernel)
    have prime679 := certWide 87 95159762808337220355550453 5 [2, 2, 3, 11, 17, 19, 5303, 54476507, 7725845467] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small11, small17, small19, prime46, prime406, prime482, trivial⟩) (by decide +kernel)
    have prime680 := elliptic 302506088567475234630182767 0 147348768840073155024199081 247635127460630336799687301 prime652 (by decide +kernel)
    have prime681 := elliptic 368446939157689891574795813 101703047494455162434272607 45746850293423539507621784 193391732733915315602354442 prime624 (by decide +kernel)
    have prime682 := certWide 90 1066340417491710595814572169 3 [2, 2, 2, 11, 89, 131, 199, 521, 2081, 9901, 19801, 24571] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small11, small89, small131, small199, small521, small2081, prime98, prime148, prime160, trivial⟩) (by decide +kernel)
    have prime683 := certWide 90 1222701391012807928036370547 2 [2, 3, 3, 67927855056267107113131697] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, prime678, trivial⟩) (by decide +kernel)
    have prime684 := certWide 91 1324942784219119216527803923 5 [2, 3, 11, 283, 1820837, 38957913000769327] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small11, small283, prime330, prime601, trivial⟩) (by decide +kernel)
    have prime685 := elliptic 1490778369537653639010423301 0 121541726749033292442387764 1461133867210742171193862916 prime643 (by decide +kernel)
    have prime686 := certWide 92 2690011502559998421082866961 19 [2, 2, 2, 2, 3, 5, 1637, 6846903641213598098867] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small5, small1637, prime649, trivial⟩) (by decide +kernel)
    have prime687 := certWide 92 4940901415058972333443916567 5 [2, 211, 11708297192082872828066153] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small211, prime676, trivial⟩) (by decide +kernel)
    have prime688 := elliptic 11831472171626144236713865003 0 4067735472526915377477664576 4139657860702084139762133703 prime595 (by decide +kernel)
    have prime689 := elliptic 17190605129856195382252368673 0 8418954827567752546033052951 16805755611625879910992816768 prime579 (by decide +kernel)
    have prime690 := certWide 96 57907365333787128886141126177 5 [2, 2, 2, 2, 2, 3, 3, 2878409, 69853603411577861153] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small3, small3, prime342, prime630, trivial⟩) (by decide +kernel)
    have prime691 := certWide 97 81172648156244249193325060843 3 [2, 3, 3, 3, 7, 617, 149399, 2329619860481944183] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small3, small7, small617, prime242, prime619, trivial⟩) (by decide +kernel)
    have prime692 := certWide 98 171265428204982804696536074023 3 [2, 3, 13, 1301, 5981, 5598553, 50402050964893] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small13, small1301, prime56, prime359, prime555, trivial⟩) (by decide +kernel)
    have prime693 := certWide 98 177647428607039358821461668881 3 [2, 2, 2, 2, 5, 137, 563, 28789888081160518925831] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small5, small137, small563, prime656, trivial⟩) (by decide +kernel)
    have prime694 := certWide 98 235142398937851862428433070731 2 [2, 5, 11, 11, 61, 113, 113, 249493279838418475357] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, small11, small11, small61, small113, small113, prime639, trivial⟩) (by decide +kernel)
    have prime695 := elliptic 247504652472631887294636372799 180856909924178900202126316477 101980782341032691289976914718 235019149153739591268165343373 prime671 (by decide +kernel)
    have prime696 := elliptic 454612863060298369153551220933 0 418428835152852613154402521281 140729350514639165910326566429 prime591 (by decide +kernel)
    have prime697 := certWide 99 462755993551123640919414829081 22 [2, 2, 2, 3, 5, 17, 67, 1087, 6353, 490273797132729521] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small5, small17, small67, small1087, prime64, prime614, trivial⟩) (by decide +kernel)
    have prime698 := certWide 100 895519309659146253723517761829 2 [2, 2, 3, 193597, 385473995662444086480127] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, prime250, prime665, trivial⟩) (by decide +kernel)
    have prime699 := certWide 101 1370640253413013645946259484793 3 [2, 2, 2, 711947, 240649980513474606597517] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, prime296, prime664, trivial⟩) (by decide +kernel)
    have prime700 := certWide 102 3142413299977506404070330936613 2 [2, 2, 3, 53, 4940901415058972333443916567] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small53, prime687, trivial⟩) (by decide +kernel)
    have prime701 := elliptic 4240454753383421223834601062781 0 1691803772223239316674650776483 3694391185129963736490319632621 prime637 (by decide +kernel)
    have prime702 := certWide 103 8009787363234292090826112968497 7 [2, 2, 2, 2, 3, 3, 3, 3, 3, 43, 2179, 21987155348186449336961] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small3, small3, small3, small3, small43, small2179, prime653, trivial⟩) (by decide +kernel)
    have prime703 := elliptic 10725065267031680054712606353713 1 5731918401769998454813264337880 9186489298569729999392972116712 prime599 (by decide +kernel)
    have prime704 := elliptic 11681658779354000811392092681207 0 7272412503415388019670435571530 11147351337175999243120326438740 prime625 (by decide +kernel)
    exact ⟨prime673, prime674, prime675, prime677, prime679, prime680, prime681, prime682, prime683, prime684, prime685, prime686, prime688, prime689, prime690, prime691, prime692, prime693, prime694, prime695, prime696, prime697, prime698, prime699, prime700, prime701, prime702, prime703, prime704⟩

  have block23 :
      Nat.Prime 16316860365496446628261721818279 ∧ Nat.Prime 19976409022585680726110641786897 ∧ Nat.Prime 22442082504358289434321534408433 ∧ Nat.Prime 47269258184575254096243956430349 ∧ Nat.Prime 55678135331080359350346681814561 ∧ Nat.Prime 57866087175983770287425751276667 ∧ Nat.Prime 57878287489080926028018965532877 ∧ Nat.Prime 83067695181724334995659433354351 ∧ Nat.Prime 96762452894267652066288167562751 ∧ Nat.Prime 254131168519532098603231965099769 ∧ Nat.Prime 437858723156523183766514825217787 ∧ Nat.Prime 463982856861092128389046047778589 ∧ Nat.Prime 2000431595074894762369853945343139 ∧ Nat.Prime 2210268845816551255649130877980997 ∧ Nat.Prime 3787449105472202217426978406329679 ∧ Nat.Prime 5483092928998335664331677403451223 ∧ Nat.Prime 7915229838994673448077238835566097 ∧ Nat.Prime 13867844074560954519253581501701479 ∧ Nat.Prime 28844968277782194770558374099545733 ∧ Nat.Prime 61620982578215010321210634040156957 ∧ Nat.Prime 319312180414074540857597288368326881 ∧ Nat.Prime 479241609989095708599374537599903429 ∧ Nat.Prime 479414585707943654188601896024688467 ∧ Nat.Prime 633027806949337269128666203036540501 ∧ Nat.Prime 1589546141427272679433846364366380457 ∧ Nat.Prime 3265459874889974301958128640187194421 ∧ Nat.Prime 15577052792934062700510017493961825519 ∧ Nat.Prime 28239740933183761240827618406950395621 ∧ Nat.Prime 44997841494234772589241490986694331437 := by
    have prime60 := block2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime118 := block4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime233 := block8.2.2.2.2.2.2.2.2.1
    have prime300 := block10.2.2.2.2.2.2.2.2.2.2.2.1
    have prime313 := block10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime315 := block10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime362 := block12.2.2.2.2.2.2.2.2.2.1
    have prime394 := block13.2.2.2.2.2.2.2.2.1
    have prime410 := block13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime412 := block13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime417 := block14.1
    have prime428 := block14.2.2.2.2.2.2.2.2.2.2.2.1
    have prime442 := block14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime481 := block16.1
    have prime483 := block16.2.2.1
    have prime517 := block17.2.2.2.2.1
    have prime568 := block18.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime590 := block19.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime594 := block19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime610 := block20.2.1
    have prime612 := block20.2.2.2.1
    have prime621 := block20.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime626 := block20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime638 := block20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime642 := block21.2.1
    have prime645 := block21.2.2.2.2.1
    have prime647 := block21.2.2.2.2.2.2.1
    have prime650 := block21.2.2.2.2.2.2.2.2.2.1
    have prime654 := block21.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime660 := block21.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime670 := block21.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime673 := block22.1
    have prime677 := block22.2.2.2.1
    have prime680 := block22.2.2.2.2.2.1
    have prime683 := block22.2.2.2.2.2.2.2.2.1
    have prime684 := block22.2.2.2.2.2.2.2.2.2.1
    have prime685 := block22.2.2.2.2.2.2.2.2.2.2.1
    have prime686 := block22.2.2.2.2.2.2.2.2.2.2.2.1
    have prime691 := block22.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime692 := block22.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime693 := block22.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime696 := block22.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime701 := block22.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small13 : Nat.Prime 13 := by norm_num
    have small17 : Nat.Prime 17 := by norm_num
    have small23 : Nat.Prime 23 := by norm_num
    have small31 : Nat.Prime 31 := by norm_num
    have small59 : Nat.Prime 59 := by norm_num
    have small101 : Nat.Prime 101 := by norm_num
    have small109 : Nat.Prime 109 := by norm_num
    have small149 : Nat.Prime 149 := by norm_num
    have small163 : Nat.Prime 163 := by norm_num
    have small223 : Nat.Prime 223 := by norm_num
    have small281 : Nat.Prime 281 := by norm_num
    have small419 : Nat.Prime 419 := by norm_num
    have small461 : Nat.Prime 461 := by norm_num
    have small653 : Nat.Prime 653 := by norm_num
    have small1429 : Nat.Prime 1429 := by norm_num
    have small1549 : Nat.Prime 1549 := by norm_num
    have small1607 : Nat.Prime 1607 := by norm_num
    have small1933 : Nat.Prime 1933 := by norm_num
    have prime705 := elliptic 16316860365496446628261721818279 0 15145504536372910448012236808183 4572920925077375298733485609176 prime673 (by decide +kernel)
    have prime706 := elliptic 19976409022585680726110641786897 0 17096143283374539369095695772321 14665200681805789737980938646626 prime612 (by decide +kernel)
    have prime707 := elliptic 22442082504358289434321534408433 9079259418529088130370704305374 7803330888552299038050930342409 11839841768760239232821578907124 prime621 (by decide +kernel)
    have prime708 := certWide 106 47269258184575254096243956430349 2 [2, 2, 3, 23, 171265428204982804696536074023] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small23, prime692, trivial⟩) (by decide +kernel)
    have prime709 := certWide 106 55678135331080359350346681814561 17 [2, 2, 2, 2, 2, 3, 5, 281, 1607, 24705169, 10397607498059489] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small3, small5, small281, small1607, prime394, prime594, trivial⟩) (by decide +kernel)
    have prime710 := elliptic 57866087175983770287425751276667 0 5456772290875499098235449993958 9177894482848959095922173627485 prime680 (by decide +kernel)
    have prime711 := certWide 106 57878287489080926028018965532877 2 [2, 2, 3, 11, 163, 2690011502559998421082866961] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small11, small163, prime686, trivial⟩) (by decide +kernel)
    have prime712 := elliptic 62551246165217603568259311135811 0 33096874910205422206501017653612 17312712328513682113033120204558 prime654 (by decide +kernel)
    have prime713 := elliptic 83067695181724334995659433354351 0 10768206334017263530208706930410 63209938765121080696710976303668 prime670 (by decide +kernel)
    have prime714 := elliptic 96762452894267652066288167562751 0 92689471439901335342671243164496 70114207257723213808147236644145 prime638 (by decide +kernel)
    have prime715 := elliptic 254131168519532098603231965099769 0 196502051305746712049602273513602 63634829656017289659119151326264 prime610 (by decide +kernel)
    have prime716 := elliptic 437858723156523183766514825217787 0 312681680926486046103426704903040 37659923933495598059692562102355 prime712 (by decide +kernel)
    have prime717 := certWide 109 463982856861092128389046047778589 2 [2, 2, 1429, 81172648156244249193325060843] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small1429, prime691, trivial⟩) (by decide +kernel)
    have prime718 := certWide 111 1546955496914011708926068859553573 2 [2, 2, 3, 149, 653, 1324942784219119216527803923] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small149, small653, prime684, trivial⟩) (by decide +kernel)
    have prime719 := elliptic 2000431595074894762369853945343139 0 55880225213150312953006400629720 1224457539280764828546144354771007 prime647 (by decide +kernel)
    have prime720 := elliptic 2210268845816551255649130877980997 0 400311722829384182338406657619069 641965203052825278039874418126499 prime642 (by decide +kernel)
    have prime721 := elliptic 3787449105472202217426978406329679 0 734283025768790181613106315943830 2638530773498997222096472718952741 prime645 (by decide +kernel)
    have prime722 := certWide 113 5483092928998335664331677403451223 5 [2, 3, 3, 3, 23, 59, 223, 91682323, 509159659, 7187991259] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small3, small23, small59, small223, prime417, prime442, prime481, trivial⟩) (by decide +kernel)
    have prime723 := elliptic 7915229838994673448077238835566097 0 6887375589383633060574618838183275 821547871966561968513081048069057 prime660 (by decide +kernel)
    have prime724 := certWide 114 13867844074560954519253581501701479 3 [2, 3, 3, 3, 3, 7, 13, 12799, 792991, 181265639, 511319975359] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small3, small3, small7, small13, prime118, prime300, prime428, prime517, trivial⟩) (by decide +kernel)
    have prime725 := certWide 115 28844968277782194770558374099545733 2 [2, 2, 3, 7, 1933, 177647428607039358821461668881] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small7, small1933, prime693, trivial⟩) (by decide +kernel)
    have prime726 := certWide 116 61620982578215010321210634040156957 2 [2, 2, 6121, 127607, 1418581, 13903290938130869477] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, prime60, prime233, prime315, prime626, trivial⟩) (by decide +kernel)
    have prime727 := certWide 118 319312180414074540857597288368326881 3 [2, 2, 2, 2, 2, 5, 11, 31, 461, 1172429, 10828134612352446289367] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small5, small11, small31, small461, prime313, prime650, trivial⟩) (by decide +kernel)
    have prime728 := certWide 119 479241609989095708599374537599903429 2 [2, 2, 3, 3, 3, 3, 13, 109, 60689989, 67422161, 255105564008629] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small3, small3, small13, small109, prime410, prime412, prime568, trivial⟩) (by decide +kernel)
    have prime729 := elliptic 479414585707943654188601896024688467 0 85325235186861877757492690754403662 448157544156059790097775749487987812 prime677 (by decide +kernel)
    have prime730 := elliptic 633027806949337269128666203036540501 0 539591010433977409644580436084093379 25619764094991187652619420969896640 prime701 (by decide +kernel)
    have prime731 := certWide 121 1589546141427272679433846364366380457 3 [2, 2, 2, 419, 6696839, 8187079469, 8649086990162533] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small419, prime362, prime483, prime590, trivial⟩) (by decide +kernel)
    have prime732 := certWide 122 3265459874889974301958128640187194421 2 [2, 2, 5, 11, 17, 461, 1549, 1222701391012807928036370547] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small11, small17, small461, small1549, prime683, trivial⟩) (by decide +kernel)
    have prime733 := certWide 122 3749820124519564382436790915557860953 10 [2, 2, 2, 3, 101, 1546955496914011708926068859553573] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small101, prime718, trivial⟩) (by decide +kernel)
    have prime734 := elliptic 15577052792934062700510017493961825519 0 14381795796844431622577890151806978541 13034148501363520264712010530721324632 prime685 (by decide +kernel)
    have prime735 := elliptic 28239740933183761240827618406950395621 9455764650933138742288650309715484648 17480097233165247159654479822189333673 18038871157661476271576855871381175132 prime696 (by decide +kernel)
    have prime736 := certWide 126 44997841494234772589241490986694331437 13 [2, 2, 3, 3749820124519564382436790915557860953] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, prime733, trivial⟩) (by decide +kernel)
    exact ⟨prime705, prime706, prime707, prime708, prime709, prime710, prime711, prime713, prime714, prime715, prime716, prime717, prime719, prime720, prime721, prime722, prime723, prime724, prime725, prime726, prime727, prime728, prime729, prime730, prime731, prime732, prime734, prime735, prime736⟩

  have block24 :
      Nat.Prime 46235392144586222367191440726672730987 ∧ Nat.Prime 94033619414356105750167427545279516383 ∧ Nat.Prime 101675047681159604001685911445987456447 ∧ Nat.Prime 216913841513988014390392583520681471857 ∧ Nat.Prime 222086356675411948549378732319145734369 ∧ Nat.Prime 238851664605286932215434000248227768611 ∧ Nat.Prime 327911696021992969207720435808571417977 ∧ Nat.Prime 719752616501396474984719999782800325487 ∧ Nat.Prime 1122251665340051192841908176996562220097 ∧ Nat.Prime 2814643032691337193658115530480979369083 ∧ Nat.Prime 3936305209623645367566417846428600876161 ∧ Nat.Prime 4729957216642840270821735522022776813613 ∧ Nat.Prime 9085741958710109677500499026548091317197 ∧ Nat.Prime 34338958219704151606579382056349127958229 ∧ Nat.Prime 45256485501418016018276131060188178102273 ∧ Nat.Prime 60156744249968141944195450586186174900689 ∧ Nat.Prime 92128329358915199906679968163873835318321 ∧ Nat.Prime 145875761151596851688165550563965611680977 ∧ Nat.Prime 1442197588057865623227376780315823711743099 ∧ Nat.Prime 2643656794445411672732625898826887277068183 ∧ Nat.Prime 4134475931942944536241936649376419970944701 ∧ Nat.Prime 5679549550928357494093079492130256918590163 ∧ Nat.Prime 15918569172424565344075680728122279296922081 ∧ Nat.Prime 17620442452298608918397562469042649032019977 ∧ Nat.Prime 18541184402016585014395527076338145740762737 ∧ Nat.Prime 136135166280056062146839230142772770139813089 ∧ Nat.Prime 162751072978203956526214336056099206378553569 ∧ Nat.Prime 411621754393422554178701807233921743217967011 := by
    have prime130 := block5.2.1
    have prime204 := block7.2.2.2.2.2.2.2.2.2.2.2.1
    have prime209 := block7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime227 := block8.2.2.1
    have prime323 := block11.2.1
    have prime387 := block13.2.2.1
    have prime404 := block13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime424 := block14.2.2.2.2.2.2.2.1
    have prime468 := block15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime646 := block21.2.2.2.2.2.1
    have prime658 := block21.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime662 := block21.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime663 := block21.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime667 := block21.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime675 := block22.2.2.1
    have prime695 := block22.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime698 := block22.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime704 := block22.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have prime705 := block23.1
    have prime706 := block23.2.1
    have prime707 := block23.2.2.1
    have prime710 := block23.2.2.2.2.2.1
    have prime713 := block23.2.2.2.2.2.2.2.1
    have prime714 := block23.2.2.2.2.2.2.2.2.1
    have prime715 := block23.2.2.2.2.2.2.2.2.2.1
    have prime716 := block23.2.2.2.2.2.2.2.2.2.2.1
    have prime717 := block23.2.2.2.2.2.2.2.2.2.2.2.1
    have prime720 := block23.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime721 := block23.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime722 := block23.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime723 := block23.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime724 := block23.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime725 := block23.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime726 := block23.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime729 := block23.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime730 := block23.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime736 := block23.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small17 : Nat.Prime 17 := by norm_num
    have small31 : Nat.Prime 31 := by norm_num
    have small61 : Nat.Prime 61 := by norm_num
    have small67 : Nat.Prime 67 := by norm_num
    have small79 : Nat.Prime 79 := by norm_num
    have small89 : Nat.Prime 89 := by norm_num
    have small109 : Nat.Prime 109 := by norm_num
    have small281 : Nat.Prime 281 := by norm_num
    have small307 : Nat.Prime 307 := by norm_num
    have small479 : Nat.Prime 479 := by norm_num
    have small557 : Nat.Prime 557 := by norm_num
    have small1667 : Nat.Prime 1667 := by norm_num
    have prime737 := certWide 126 46235392144586222367191440726672730987 2 [2, 1667, 13867844074560954519253581501701479] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small1667, prime724, trivial⟩) (by decide +kernel)
    have prime738 := certWide 127 94033619414356105750167427545279516383 5 [2, 7, 109, 61620982578215010321210634040156957] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small7, small109, prime726, trivial⟩) (by decide +kernel)
    have prime739 := elliptic 95179473638027173449818601792654747793 0 39942946593409971074320484742499663761 63152333138127336414520707961823417649 prime675 (by decide +kernel)
    have prime740 := elliptic 101675047681159604001685911445987456447 0 32667400706054725143570926581402601654 85441376011350201051012892778271050068 prime706 (by decide +kernel)
    have prime741 := elliptic 152287523476760381504727606765852542657 110238014853034599593914868384480132060 112876266576177898023337356820029682617 145532795668648266367265827493977266377 prime720 (by decide +kernel)
    have prime742 := elliptic 198285636357600993311858012302687226263 0 45599775126374277997884382888272133441 160777294623575420234661139927896998275 prime716 (by decide +kernel)
    have prime743 := certWide 128 216913841513988014390392583520681471857 3 [2, 2, 2, 2, 61, 479, 463982856861092128389046047778589] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small61, small479, prime717, trivial⟩) (by decide +kernel)
    have prime744 := certWide 128 222086356675411948549378732319145734369 3 [2, 2, 2, 2, 2, 7, 7, 31, 281, 19708747, 824990206315408551634003] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small7, small7, small31, small281, prime387, prime667, trivial⟩) (by decide +kernel)
    have prime745 := elliptic 238851664605286932215434000248227768611 0 23314434289948119068449190448158725320 152713068036960214100675453108371164148 prime704 (by decide +kernel)
    have prime746 := certWide 128 327911696021992969207720435808571417977 3 [2, 2, 2, 79, 89, 307, 129112699, 147076229375583865657609] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small79, small89, small307, prime424, prime663, trivial⟩) (by decide +kernel)
    have prime747 := elliptic 719752616501396474984719999782800325487 0 209281589685118727724361550198006428739 167971699823062284761386283081214212349 prime730 (by decide +kernel)
    have prime748 := elliptic 1122251665340051192841908176996562220097 0 1093291446782424937623038972046397568803 745939927840351718069641369437816579704 prime646 (by decide +kernel)
    have prime749 := elliptic 2271435489677527419344864995847157938851 0 695534731756313075853175688146107821125 2126421613863912596064967699384369148423 prime721 (by decide +kernel)
    have prime750 := elliptic 2814643032691337193658115530480979369083 0 824446261852805927305880092018931036606 912034905685448372395061255244381936405 prime729 (by decide +kernel)
    have prime751 := certWide 132 3936305209623645367566417846428600876161 7 [2, 2, 2, 2, 2, 2, 2, 3, 5, 67, 557, 15461, 74747, 47536389337632129157351] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, small2, small2, small3, small5, small67, small557, prime130, prime209, prime658, trivial⟩) (by decide +kernel)
    have prime752 := certWide 132 4729957216642840270821735522022776813613 2 [2, 2, 3, 71887, 5483092928998335664331677403451223] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, prime204, prime722, trivial⟩) (by decide +kernel)
    have prime753 := elliptic 9085741958710109677500499026548091317197 0 2626438065803807182836888431346032799198 1226269780968719098811060645872835176587 prime749 (by decide +kernel)
    have prime754 := elliptic 34338958219704151606579382056349127958229 1 13981617438118345032796518059937362718270 22126751383347698925954507958892973988617 prime723 (by decide +kernel)
    have prime755 := elliptic 45256485501418016018276131060188178102273 0 15798847764054637746372138127024351043162 37740952377557758419607583544207559790088 prime705 (by decide +kernel)
    have prime756 := elliptic 60156744249968141944195450586186174900689 0 45476269403250840546174087860285111123737 32780645505401085026291254484908673062211 prime713 (by decide +kernel)
    have prime757 := certWide 137 92128329358915199906679968163873835318321 29 [2, 2, 2, 2, 3, 3, 5, 17, 1631519, 46803047, 98570172035178418812151] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small3, small5, small17, prime323, prime404, prime662, trivial⟩) (by decide +kernel)
    have prime758 := elliptic 145875761151596851688165550563965611680977 0 53210538942965259533764297455162481221491 55988748097375142694872473063016799472804 prime715 (by decide +kernel)
    have prime759 := certWide 141 1442197588057865623227376780315823711743099 3 [2, 3, 11, 11, 2218263787, 895519309659146253723517761829] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small11, small11, prime468, prime698, trivial⟩) (by decide +kernel)
    have prime760 := elliptic 2643656794445411672732625898826887277068183 0 1235097432330902016088138146279978216781741 276343714991771532226194189601759950571579 prime695 (by decide +kernel)
    have prime761 := elliptic 4134475931942944536241936649376419970944701 0 2705144530644441462056133669326011589318028 497160189079573553309403642161915345931703 prime710 (by decide +kernel)
    have prime762 := elliptic 5679549550928357494093079492130256918590163 5679549550928357494093079492130256866922288 3181045386069974474054806689220259617841154 2863653259001745712728658417950319803211997 prime739 (by decide +kernel)
    have prime763 := elliptic 15918569172424565344075680728122279296922081 0 12419386569337816299209902456899176740732191 3602682276688234301538448895552334628598661 prime742 (by decide +kernel)
    have prime764 := elliptic 17620442452298608918397562469042649032019977 0 12850384716286271828732749724651468421493696 14480213702149987865548567195775211919888323 prime714 (by decide +kernel)
    have prime765 := elliptic 18541184402016585014395527076338145740762737 3215085142048266918118726935167811823104751 7563138591860035356860073136751819729572122 9863432324857666381154657650597231361909703 prime707 (by decide +kernel)
    have prime766 := elliptic 136135166280056062146839230142772770139813089 27214159602900211576407586994601642579722894 91445087219298488531151086987406107717827407 123151521884566779323801475869408669235172890 prime725 (by decide +kernel)
    have prime767 := certWide 147 162751072978203956526214336056099206378553569 3 [2, 2, 2, 2, 2, 113027, 44997841494234772589241490986694331437] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small2, prime227, prime736, trivial⟩) (by decide +kernel)
    have prime768 := elliptic 411621754393422554178701807233921743217967011 411621754393422554178701804885643787658543011 338845776400333606520954629507754206161224472 215390814103007271778533678059891073676487165 prime741 (by decide +kernel)
    exact ⟨prime737, prime738, prime740, prime743, prime744, prime745, prime746, prime747, prime748, prime750, prime751, prime752, prime753, prime754, prime755, prime756, prime757, prime758, prime759, prime760, prime761, prime762, prime763, prime764, prime765, prime766, prime767, prime768⟩

  have block25 :
      Nat.Prime 1142059735200417842620494388293215303693455057 ∧ Nat.Prime 4437546468077747584057332569975397873458962129 ∧ Nat.Prime 5748088589991356719501705898183983594049160893 ∧ Nat.Prime 31964481616291258749270798305350062428010054451 ∧ Nat.Prime 95889908568024383019769730013855372288620107219 ∧ Nat.Prime 1011218726375462548923366001043658916630973046053 ∧ Nat.Prime 2246374980901549392809354814005974143299244841459 ∧ Nat.Prime 2503557480021275090919649516098944327787405990259 ∧ Nat.Prime 5634331055479241288396138324372884163592408695059 ∧ Nat.Prime 49112877772690986784155213416124904587079758531091 ∧ Nat.Prime 108374637487602189019153916665068012733827793168549 ∧ Nat.Prime 116424972365364425244971242987745213935179538398617 ∧ Nat.Prime 197197788140611781209503311338276667637976401152221 ∧ Nat.Prime 213846558931682242101209550332894898212201501847803 ∧ Nat.Prime 753796613489495428851158837198430743658419044611871 ∧ Nat.Prime 1726942990541168151435051895665602633815101559273741 ∧ Nat.Prime 2785744017328237218887215488900100322606364256447369 ∧ Nat.Prime 16862121499262991516660941695431965667167200288259789 ∧ Nat.Prime 24672815113338848645124560460479533667750595625847149 ∧ Nat.Prime 24963008729404011517606820747239583242277518605763159 ∧ Nat.Prime 172709051379837900559633587086572701631387266536935957 ∧ Nat.Prime 261945032287360012476734877303710369304363461535779609 ∧ Nat.Prime 267266469404299127287415869304789904708027420083682613 ∧ Nat.Prime 848414582826464304000708445484158160818094117767370413 ∧ Nat.Prime 2349537710382807411130476982283733091755542313749851541 := by
    have prime29 := block1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime157 := block5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime215 := block7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime265 := block9.2.2.2.2.2.2.2.2.1
    have prime281 := block9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime312 := block10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime390 := block13.2.2.2.2.2.1
    have prime400 := block13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime520 := block17.2.2.2.2.2.2.2.1
    have prime524 := block17.2.2.2.2.2.2.2.2.2.2.1
    have prime526 := block17.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime577 := block19.1
    have prime689 := block22.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime694 := block22.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime702 := block22.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime703 := block22.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime708 := block23.2.2.2.1
    have prime711 := block23.2.2.2.2.2.2.1
    have prime719 := block23.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime734 := block23.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime740 := block24.2.2.1
    have prime745 := block24.2.2.2.2.2.1
    have prime746 := block24.2.2.2.2.2.2.1
    have prime747 := block24.2.2.2.2.2.2.2.1
    have prime748 := block24.2.2.2.2.2.2.2.2.1
    have prime752 := block24.2.2.2.2.2.2.2.2.2.2.2.1
    have prime753 := block24.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime755 := block24.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime756 := block24.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime758 := block24.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime760 := block24.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime761 := block24.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime762 := block24.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime764 := block24.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime766 := block24.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime767 := block24.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small13 : Nat.Prime 13 := by norm_num
    have small17 : Nat.Prime 17 := by norm_num
    have small31 : Nat.Prime 31 := by norm_num
    have small53 : Nat.Prime 53 := by norm_num
    have small67 : Nat.Prime 67 := by norm_num
    have small73 : Nat.Prime 73 := by norm_num
    have small103 : Nat.Prime 103 := by norm_num
    have small131 : Nat.Prime 131 := by norm_num
    have small331 : Nat.Prime 331 := by norm_num
    have small349 : Nat.Prime 349 := by norm_num
    have small419 : Nat.Prime 419 := by norm_num
    have small1217 : Nat.Prime 1217 := by norm_num
    have prime769 := elliptic 677946372903852534547100780389336920422027341 0 442095038664580564284955348092303440952236751 400003138214189453926376593210327397538327297 prime689 (by decide +kernel)
    have prime770 := certWide 150 1142059735200417842620494388293215303693455057 5 [2, 2, 2, 2, 3, 3, 3, 2643656794445411672732625898826887277068183] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small3, small3, prime760, trivial⟩) (by decide +kernel)
    have prime771 := certWide 152 4437546468077747584057332569975397873458962129 19 [2, 2, 2, 2, 3, 3, 3, 7, 7, 13, 17, 103, 39165407, 235142398937851862428433070731] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small3, small3, small7, small7, small13, small17, small103, prime400, prime694, trivial⟩) (by decide +kernel)
    have prime772 := elliptic 4723146618041998696606575838801154454408070637 1465270963161321751531334644276316895241383609 1675569874336666459958550607825033138389189067 2178404706552464251952362834164926616228110874 prime756 (by decide +kernel)
    have prime773 := certWide 153 5748088589991356719501705898183983594049160893 2 [2, 2, 1163339, 1322266954807, 1403632549621, 665555993342831] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, prime312, prime524, prime526, prime577, trivial⟩) (by decide +kernel)
    have prime774 := elliptic 21990308154521888514010839467658728479204280033 12690156152702312760452945181581309923254248355 20413289782487479392055883923500949481319110394 14895738615359179845307385066808285022181496278 prime748 (by decide +kernel)
    have prime775 := elliptic 31964481616291258749270798305350062428010054451 0 18157675453990938390826487572914154862619220093 25481790548399673271471480186560083224126780561 prime734 (by decide +kernel)
    have prime776 := certWide 155 36114954513409376747263071465844961308249037359 3 [2, 3, 3, 424187, 4729957216642840270821735522022776813613] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, prime281, prime752, trivial⟩) (by decide +kernel)
    have prime777 := elliptic 95595495913686568738471578432994453242604713859 0 61146393076450868068384436882923366324949330514 58726640944636483708483292087106130995426310622 prime745 (by decide +kernel)
    have prime778 := certWide 157 95889908568024383019769730013855372288620107219 2 [2, 3, 3, 3, 13, 103, 85229, 268841, 57878287489080926028018965532877] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small3, small3, small13, small103, prime215, prime265, prime711, trivial⟩) (by decide +kernel)
    have prime779 := elliptic 288111943700561920493001642540624924016554853613 288111943700355142813893314511924729997341541613 264720539410045248723365748968699316703659263344 130975833651854770349530301056450632816402304673 prime772 (by decide +kernel)
    have prime780 := elliptic 804411331807275605754131274819633306526657736683 0 667488217530896137512550357971710875464317708515 729094188718436524541465462871383900706011153700 prime703 (by decide +kernel)
    have prime781 := certWide 160 1011218726375462548923366001043658916630973046053 3 [2, 2, 7, 36114954513409376747263071465844961308249037359] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small7, prime776, trivial⟩) (by decide +kernel)
    have prime782 := elliptic 2246374980901549392809354814005974143299244841459 2246374980901549392809354814005974143299094313459 1444101894818440919882562380757049567786434113755 415962587007312782799686727042772198317511834672 prime758 (by decide +kernel)
    have prime783 := elliptic 2503557480021275090919649516098944327787405990259 0 244105926253589807040117553785002422609220740125 1648689057431065968748510062981277410863161035694 prime761 (by decide +kernel)
    have prime784 := elliptic 5634331055479241288396138324372884163592408695059 0 2435859414229506517073672757393640350348352825762 4724266328705726949102573191530632503490149507490 prime747 (by decide +kernel)
    have prime785 := elliptic 49112877772690986784155213416124904587079758531091 0 6362788207033507838910445157378996139111782318847 40952659549747857927117421995777255110803199283856 prime764 (by decide +kernel)
    have prime786 := certWide 167 108374637487602189019153916665068012733827793168549 2 [2, 2, 3, 3, 53, 349, 162751072978203956526214336056099206378553569] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small3, small53, small349, prime767, trivial⟩) (by decide +kernel)
    have prime787 := elliptic 116424972365364425244971242987745213935179538398617 116424972365364425244971242987745213935179387870617 89810377441442303642404145790598502009084311527682 35992565866117002442925893839814680994827123812187 prime766 (by decide +kernel)
    have prime788 := certWide 168 197197788140611781209503311338276667637976401152221 2 [2, 2, 3, 5, 13, 17, 17, 73, 131, 419, 1217, 22397, 8009787363234292090826112968497] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small5, small13, small17, small17, small73, small131, small419, small1217, prime157, prime702, trivial⟩) (by decide +kernel)
    have prime789 := elliptic 213846558931682242101209550332894898212201501847803 213846558931682242101209550332894898212201450179928 73184710801231040445979665106555131420710798018646 56011704493589330611164473519115140771433955565222 prime719 (by decide +kernel)
    have prime790 := elliptic 753796613489495428851158837198430743658419044611871 0 550688741566444464579118748551207710651511404226189 209162970979765353323311205578384719203118667557886 prime740 (by decide +kernel)
    have prime791 := elliptic 1726942990541168151435051895665602633815101559273741 52741993599364791170942749721171766920871899453403 720710866772473478137888504899815303198223572637892 256708584423787462669100258168239587406741698228114 prime779 (by decide +kernel)
    have prime792 := elliptic 2785744017328237218887215488900100322606364256447369 0 123493590109590901269200747185906582533204433154831 1210954971803954504986471792228225314842262537130752 prime769 (by decide +kernel)
    have prime793 := certWide 174 16862121499262991516660941695431965667167200288259789 2 [2, 2, 17, 756216926683, 327911696021992969207720435808571417977] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small17, prime520, prime746, trivial⟩) (by decide +kernel)
    have prime794 := elliptic 24672815113338848645124560460479533667750595625847149 0 23227390968125285926402326611051204120021588225534472 18584000236689074190227634010719929056499210583190524 prime777 (by decide +kernel)
    have prime795 := elliptic 24963008729404011517606820747239583242277518605763159 0 7034280507258260249325642099400100883142502609704720 6943815180250544303591168899501153665202985876495398 prime753 (by decide +kernel)
    have prime796 := elliptic 172709051379837900559633587086572701631387266536935957 0 125054125104299181342635332470054763464068437107906803 112067413321326758205016843359722143711181424900707468 prime762 (by decide +kernel)
    have prime797 := elliptic 261945032287360012476734877303710369304363461535779609 1 178233552328992882558546496144523928654645746827103394 146699837989582320385046640296189272346590747412624468 prime774 (by decide +kernel)
    have prime798 := elliptic 267266469404299127287415869304789904708027420083682613 2352859840512 201823883159982822988426714187984591793304455434200176 124360673560957959064120431119930094775359868829266490 prime780 (by decide +kernel)
    have prime799 := elliptic 848414582826464304000708445484158160818094117767370413 0 95971051216434136810910235657211571984225135784908135 506610934219767839091952229677590200044635233934854830 prime755 (by decide +kernel)
    have prime800 := certWide 181 2349537710382807411130476982283733091755542313749851541 2 [2, 2, 5, 7, 11, 17, 31, 31, 67, 331, 4091, 21776011, 47269258184575254096243956430349] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small7, small11, small17, small31, small31, small67, small331, prime29, prime390, prime708, trivial⟩) (by decide +kernel)
    exact ⟨prime770, prime771, prime773, prime775, prime778, prime781, prime782, prime783, prime784, prime785, prime786, prime787, prime788, prime789, prime790, prime791, prime792, prime793, prime794, prime795, prime796, prime797, prime798, prime799, prime800⟩

  have block26 :
      Nat.Prime 5685409429881978264051189958530450429753391663473961961 ∧ Nat.Prime 1949451297172088990006815932944725165641955731022375894081 ∧ Nat.Prime 4040682215961447311394152483515350054364047762166028991229 ∧ Nat.Prime 4455719554884030240967972332590121895219730997677507994337 ∧ Nat.Prime 5996086812383398322557746546772499944741874012058987858857 ∧ Nat.Prime 9017621279747605082708881211155389300374441898714230859067 ∧ Nat.Prime 30000316704008113003399921012580735308588932985139747752171 ∧ Nat.Prime 38424026796062313302715302133778417447831106326786049717713 ∧ Nat.Prime 136140803975431579096921434427867417119576043373923793863351 ∧ Nat.Prime 1974821116509703280041147559220126010260920863013969669180449 ∧ Nat.Prime 9153377126508306673756433839282102516595581472885747157405511 ∧ Nat.Prime 11739610117429203651282768407085324070169775523763828726810201 ∧ Nat.Prime 12419612272955106811356207991726829826708946646468147276038541 ∧ Nat.Prime 26385118351330610076635663003178270068221155483651394543930301 ∧ Nat.Prime 30254939135758099900675503559817020925054862824196181168716157 ∧ Nat.Prime 45651308702597830308001103527569159750327469669665245801062421 ∧ Nat.Prime 267554889511894424901219527574629368080579970010067331815103097 ∧ Nat.Prime 10296912600503084781581596989019152185560396964484425026900288309 ∧ Nat.Prime 12137971399717786601051903230172402103382189127192598415172282761 ∧ Nat.Prime 66578543959565356796071128077854309547230606785544706201398796167 ∧ Nat.Prime 124507447674685403812173358369418865964827704771540013314077252717 ∧ Nat.Prime 207762856679979568516393585288261730887162183286199696137264190283 := by
    have prime85 := block3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime91 := block3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime98 := block4.2.1
    have prime146 := block5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime148 := block5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime160 := block5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have prime214 := block7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime332 := block11.2.2.2.2.2.2.2.2.2.1
    have prime365 := block12.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime401 := block13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime476 := block15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime496 := block16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime531 := block17.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime620 := block20.2.2.2.2.2.2.2.2.2.2.2.1
    have prime629 := block20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime632 := block20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime668 := block21.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime672 := block21.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have prime682 := block22.2.2.2.2.2.2.2.1
    have prime688 := block22.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime700 := block22.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime750 := block24.2.2.2.2.2.2.2.2.2.1
    have prime754 := block24.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime759 := block24.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime765 := block24.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime768 := block24.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have prime775 := block25.2.2.2.1
    have prime782 := block25.2.2.2.2.2.2.1
    have prime784 := block25.2.2.2.2.2.2.2.2.1
    have prime787 := block25.2.2.2.2.2.2.2.2.2.2.2.1
    have prime789 := block25.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime790 := block25.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime791 := block25.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime792 := block25.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime794 := block25.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime795 := block25.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime798 := block25.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime799 := block25.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small13 : Nat.Prime 13 := by norm_num
    have small17 : Nat.Prime 17 := by norm_num
    have small19 : Nat.Prime 19 := by norm_num
    have small31 : Nat.Prime 31 := by norm_num
    have small43 : Nat.Prime 43 := by norm_num
    have small47 : Nat.Prime 47 := by norm_num
    have small67 : Nat.Prime 67 := by norm_num
    have small89 : Nat.Prime 89 := by norm_num
    have small103 : Nat.Prime 103 := by norm_num
    have small107 : Nat.Prime 107 := by norm_num
    have small113 : Nat.Prime 113 := by norm_num
    have small131 : Nat.Prime 131 := by norm_num
    have small199 : Nat.Prime 199 := by norm_num
    have small307 : Nat.Prime 307 := by norm_num
    have small421 : Nat.Prime 421 := by norm_num
    have small521 : Nat.Prime 521 := by norm_num
    have small601 : Nat.Prime 601 := by norm_num
    have small1499 : Nat.Prime 1499 := by norm_num
    have small2081 : Nat.Prime 2081 := by norm_num
    have prime801 := certWide 182 5685409429881978264051189958530450429753391663473961961 3 [2, 2, 2, 5, 11, 89, 131, 199, 521, 2081, 9901, 19801, 24571, 1066340417491710595814572169] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small5, small11, small89, small131, small199, small521, small2081, prime98, prime148, prime160, prime682, trivial⟩) (by decide +kernel)
    have prime802 := elliptic 11672407673067755535549515769282320014862631565016868943 0 11075552204413809523767031990052335310808680452970521200 5504444226329825838577997053572361151389360688915370194 prime791 (by decide +kernel)
    have prime803 := elliptic 44117558306976143808036839160968399762505184626515006617 14150990747602890231177044619777157761039742422394710218 18299547233989997969974927464148712889634076144876022944 18482523948302820488468559184277018319964254868151581936 prime799 (by decide +kernel)
    have prime804 := elliptic 57054057707646836591298157616925071508735463461461775601 53783596580765259484937758225886687651581814438613566312 29777433469832605525695147590744783436464253798139396967 19582086202588217238942719411609138589630318624180793858 prime787 (by decide +kernel)
    have prime805 := elliptic 174560166926872354164256265237482937183081549764919770801 0 2213285457985747149160406923692487103364483379648613257 96519131955117479077645020598930867769747615775486003443 prime794 (by decide +kernel)
    have prime806 := elliptic 244843813994493467166618758552895104542617060204312411913 0 33715017074330701199202954840301601082131499198813169179 155799512651969306082222109348816120820651208452009058941 prime768 (by decide +kernel)
    have prime807 := certWide 188 266833519417099397935522931484572343387716016158236456373 3 [2, 2, 7, 19, 1947733, 7499153, 34338958219704151606579382056349127958229] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small7, small19, prime332, prime365, prime754, trivial⟩) (by decide +kernel)
    have prime808 := elliptic 342324346245881019547788945735303333630395640306034542011 342324346245881019547788945735303333630395640305884014011 86691469015530895673780389432815933129697060264015574573 292386193599703630845758748635405348964869970020421290965 prime804 (by decide +kernel)
    have prime809 := elliptic 406473516875008067576554635609135930652101690027222173029 406473516875008067576554635609135930652101690023831078245 331810361688698385085195371863173604174597530966410856713 261300845586248222453864842337375683763663155317594162389 prime790 (by decide +kernel)
    have prime810 := elliptic 1949451297172088990006815932944725165641955731022375894081 1949451297172088990006815932944725165641955731022225366081 1496421172883339738067034625210716724338574744555015293088 1053864228202020927079738662041228248536329711357119769034 prime775 (by decide +kernel)
    have prime811 := elliptic 2232366981644412537985025159053827075056812537175149815007 0 561557419872191734899001804394751393000985394438855858370 666436721938058805461712200761839069130584030233358905560 prime795 (by decide +kernel)
    have prime812 := certWide 192 4040682215961447311394152483515350054364047762166028991229 2 [2, 2, 3, 11, 13, 13, 19, 31, 47, 103, 1499, 8291, 19447, 83641, 3142413299977506404070330936613] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small11, small13, small13, small19, small31, small47, small103, small1499, prime85, prime146, prime214, prime700, trivial⟩) (by decide +kernel)
    have prime813 := elliptic 4455719554884030240967972332590121895219730997677507994337 0 3917934463050391651555123196992006187158802562722039322763 2781060326763110623730791359006042004529987938924853035619 prime792 (by decide +kernel)
    have prime814 := certWide 192 5996086812383398322557746546772499944741874012058987858857 3 [2, 2, 2, 113, 8999, 39752803, 18541184402016585014395527076338145740762737] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small113, prime91, prime401, prime765, trivial⟩) (by decide +kernel)
    have prime815 := elliptic 9017621279747605082708881211155389300374441898714230859067 0 8302792098643056773112447056893155943317838341707687370994 3847282139564860058159593294237685039898146445524083247892 prime782 (by decide +kernel)
    have prime816 := elliptic 30000316704008113003399921012580735308588932985139747752171 0 12964632330721477931740925301239823693952550290236186342016 8210511359842716329681843107125479466955952826962959477841 prime784 (by decide +kernel)
    have prime817 := certWide 195 38424026796062313302715302133778417447831106326786049717713 5 [2, 2, 2, 2, 3, 3, 266833519417099397935522931484572343387716016158236456373] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small3, prime807, trivial⟩) (by decide +kernel)
    have prime818 := certWide 197 136140803975431579096921434427867417119576043373923793863351 12 [2, 3, 5, 5, 11, 43, 47, 47, 2550540778021, 2515226766026843861, 135403776705703220017] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, small5, small5, small11, small43, small47, small47, prime531, prime620, prime632, trivial⟩) (by decide +kernel)
    have prime819 := elliptic 1035574729094598293750695608751177609930656062374098421524019 0 444474091098689181860305362737692600831686878382637571341996 669573005967335803471658613922438024294047844472603612530938 prime750 (by decide +kernel)
    have prime820 := elliptic 1974821116509703280041147559220126010260920863013969669180449 1974821116509703280041147559220126010260920863013969518652449 459044845276541402975309181614258440098384675310464243002629 730617043000398897164185141111089588350588347592647711731890 prime789 (by decide +kernel)
    have prime821 := elliptic 9153377126508306673756433839282102516595581472885747157405511 0 143245557646744612828579587675380359754789678221177169455153 4676115924316326957988562202305166609242261324601666614361839 prime809 (by decide +kernel)
    have prime822 := certWide 203 11739610117429203651282768407085324070169775523763828726810201 3 [2, 2, 2, 5, 5, 7, 307, 47890766333, 65793025732310527979, 8668732799416960409595257] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small5, small5, small7, small307, prime496, prime629, prime672, trivial⟩) (by decide +kernel)
    have prime823 := certWide 203 12419612272955106811356207991726829826708946646468147276038541 2 [2, 2, 5, 19, 19, 421, 601, 4713999233, 1442197588057865623227376780315823711743099] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small19, small19, small421, small601, prime476, prime759, trivial⟩) (by decide +kernel)
    have prime824 := elliptic 26385118351330610076635663003178270068221155483651394543930301 26385118351330610076635663003178270068221155483651391152835517 4650462256349433517842673702578439061544194775115499923810633 3293016669351395562304874201800445494184906883488819192402281 prime805 (by decide +kernel)
    have prime825 := elliptic 30254939135758099900675503559817020925054862824196181168716157 1 12558162310054964628450972661020714665481662743690411760418157 2589780829512914017022221121605203566745634393833944022207203 prime803 (by decide +kernel)
    have prime826 := certWide 205 45651308702597830308001103527569159750327469669665245801062421 2 [2, 2, 5, 17, 19, 67, 89, 107, 936123915630065577684649, 11831472171626144236713865003] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small17, small19, small67, small89, small107, prime668, prime688, trivial⟩) (by decide +kernel)
    have prime827 := elliptic 267554889511894424901219527574629368080579970010067331815103097 267554889511894424901219527574629368080579967661789376255679097 68207724659866058057389727692461379187626794297969561074828387 80824667383990324287753295466265667876886676074279517970978456 prime808 (by decide +kernel)
    have prime828 := elliptic 10296912600503084781581596989019152185560396964484425026900288309 0 8208751029308754006707377181075351768429461995255228841082005309 1061101913523616937874750843151803656170688338452658204377241759 prime798 (by decide +kernel)
    have prime829 := elliptic 12137971399717786601051903230172402103382189127192598415172282761 0 5431121806113631642891823532357188851681802841535046144086355830 8323167022775853811546272444403853989493710152836736172707941406 prime819 (by decide +kernel)
    have prime830 := elliptic 66578543959565356796071128077854309547230606785544706201398796167 0 37289917865652134718762523314857898786911634966122667806281134401 21115115187388216641590742848829154832490823593520571311198512311 prime802 (by decide +kernel)
    have prime831 := elliptic 124507447674685403812173358369418865964827704771540013314077252717 0 45652939553716642848058539353374586171532920434004474047108419431 14229890768268386133842955220191099569454787579198633647700989668 prime806 (by decide +kernel)
    have prime832 := elliptic 207762856679979568516393585288261730887162183286199696137264190283 207762856679979568516393585288261730887162183286199696133873095499 20642325913674148036064977344528637606477727729653578939335241501 79515068644203336019537448203105512995175472921716912195504141140 prime811 (by decide +kernel)
    exact ⟨prime801, prime810, prime812, prime813, prime814, prime815, prime816, prime817, prime818, prime820, prime821, prime822, prime823, prime824, prime825, prime826, prime827, prime828, prime829, prime830, prime831, prime832⟩

  have block27 :
      Nat.Prime 1210534124980723557604288375245058057819765649789140061566878829751 ∧ Nat.Prime 35980201101257391549860360923563262525974949247991832187257385201689 ∧ Nat.Prime 2872297080346491834119212643520709310481755938726839895616730958307669 ∧ Nat.Prime 159280258283129582046596948150438381851510661517294034812428213843869692643 ∧ Nat.Prime 3259931954574282886773385671043531986066352556606876253202065353538587276899549 ∧ Nat.Prime 31060079569208377514122294198026973414306830592884457560395953893681595228694521 ∧ Nat.Prime 106894796170581117511029434348925117835770027283475611563206998754815662895352497 ∧ Nat.Prime 231348021502391672055679701253883294957801259995836593016936611166941163087016501 ∧ Nat.Prime 4036141602565042506796807411189386353445847393842345956712607766030499464438698873 ∧ Nat.Prime 108480991030622504160441592048811537441875621595705916309178260338407689891946087063 ∧ Nat.Prime 116413290472394402926216875991548249057292238942295926977194737909310659185853512301 ∧ Nat.Prime 311093927523258861645582671343413942865911547212785109018425253193747243781584047707 ∧ Nat.Prime 778129562432085343631595095400708281235048561306593391435790266903969350048650804813 ∧ Nat.Prime 797656185749260503114159562923898502117832114104162903936488189623802251635971812793 ∧ Nat.Prime 52341312620589755225854011227357933181364621989442840670350656567859919883600138110693 ∧ Nat.Prime 80745016086769737900055410072796487222365086965941063895280704646632670620547232535671 := by
    have prime26 := block1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime61 := block2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime143 := block5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime145 := block5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime185 := block6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime244 := block8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime272 := block9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime282 := block9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime440 := block14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime448 := block14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have prime507 := block16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime604 := block19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime641 := block21.1
    have prime644 := block21.2.2.2.1
    have prime738 := block24.2.1
    have prime757 := block24.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime781 := block25.2.2.2.2.2.1
    have prime793 := block25.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime813 := block26.2.2.2.1
    have prime815 := block26.2.2.2.2.2.1
    have prime816 := block26.2.2.2.2.2.2.1
    have prime820 := block26.2.2.2.2.2.2.2.2.2.1
    have prime821 := block26.2.2.2.2.2.2.2.2.2.2.1
    have prime824 := block26.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime825 := block26.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime827 := block26.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime828 := block26.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime829 := block26.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime830 := block26.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime831 := block26.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small13 : Nat.Prime 13 := by norm_num
    have small23 : Nat.Prime 23 := by norm_num
    have small97 : Nat.Prime 97 := by norm_num
    have small131 : Nat.Prime 131 := by norm_num
    have small353 : Nat.Prime 353 := by norm_num
    have small751 : Nat.Prime 751 := by norm_num
    have small1427 : Nat.Prime 1427 := by norm_num
    have prime833 := elliptic 236854120250824282298295114810183823380757189320027280584875497819 0 221641613751988591353771600629761912162217022460061129390785168759 71314329678214845465205918513713819264237429308978324126905573736 prime820 (by decide +kernel)
    have prime834 := elliptic 1192224587665001557359834214872546613712534323711790534395601644621 1192224587665001557359834214872546613712534323711790534395601644620 323171062474166510166670512316845984153278389332343683909586417793 546877818092685058828350197216266434446447794004045051042194653903 prime827 (by decide +kernel)
    have prime835 := certWide 220 1210534124980723557604288375245058057819765649789140061566878829751 7 [2, 5, 5, 5, 23, 23, 9153377126508306673756433839282102516595581472885747157405511] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small5, small5, small5, small23, small23, prime821, trivial⟩) (by decide +kernel)
    have prime836 := elliptic 8854946346622192453877460034354617220186727125764522584936914801393 0 6686294842125582382653325532503939970588149652004977499202432343823 282773079719738576731268242694786035908448597922801442879473313497 prime830 (by decide +kernel)
    have prime837 := elliptic 22094592925742244877840097257851610806325101631721736371054090779993 0 10350413477229453634841754990044419359518516656899419689093641997810 9588592534801333100073767022945207133733722619293862847237165618599 prime816 (by decide +kernel)
    have prime838 := certWide 225 35980201101257391549860360923563262525974949247991832187257385201689 23 [2, 2, 2, 3, 3, 3, 13, 353, 6163, 349291, 16862121499262991516660941695431965667167200288259789] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small3, small3, small13, small353, prime61, prime272, prime793, trivial⟩) (by decide +kernel)
    have prime839 := elliptic 163767785825879262558304072384038937343755334905824196750310508620789 163767785825879262558304072384038937343755334905824196750310508620788 20569521121844198976607017230280640369908860097334244912706879973599 53755894920111919283345077627965463899679560855258508077406258924589 prime824 (by decide +kernel)
    have prime840 := elliptic 378019175920315554548079003237053415614368559562258248473439493692803 0 359475134986833363127034200052237837838726070350650090429440108739789 287599156970008352185404964539524102111173399344358491626654792841691 prime833 (by decide +kernel)
    have prime841 := elliptic 2872297080346491834119212643520709310481755938726839895616730958307669 1260942883332794884008037469980936623117250558999091587486105881500895 2330127503616809350756976448601021092989368070314785350971752826418721 240957921429330564901055120287309940659337455238167435403886560829799 prime837 (by decide +kernel)
    have prime842 := elliptic 10481138292856272803731460632578491876934986063805299871345569244674501 10481138292856272803731460632578491876934986063805299871345569193006626 6754725206883585186937660898042312182532875638437235563023482892202661 4827494689549799493880515263518625846157716314734490274604138876066880 prime839 (by decide +kernel)
    have prime843 := elliptic 8882798606182351678543706749614230487039571963927763172957444853569780529 0 5467836464852207580485505325766950366398003441250710090842719302556250632 3570434828870536358521416524026919628743599263040098429837371364085401661 prime813 (by decide +kernel)
    have prime844 := elliptic 12937878164376584228666003106788504005984666299954515497030362684459339313 6818679403193382457959664581129569576464155935100701684711696489702684813 947338781431941368191890926356154515192620457011367289893478031510769257 12157713370423329985286662693398473401798355929174179699638952351946009379 prime831 (by decide +kernel)
    have prime845 := elliptic 15272821991771106905224715425544186000105970608359455801257899205378700101 3428085368621936401407631413581095134370600876010014702865494062828478649 4089167475907953668025656772782743559671275933442418301297721770161324820 6239951436182510745086772343840009213906834616842963741556795405636308055 prime828 (by decide +kernel)
    have prime846 := elliptic 25322430115540755093815208888309636383724097812121405533241221730838274869 10964359625795756787763900337444402801224137445208227005144061516427872385 10212576337398477478545310359064835304560277736840889990736089297074202280 24653487210677423611790402726270305749324128610801346164314576745355072644 prime842 (by decide +kernel)
    have prime847 := elliptic 120486350516086480640785726880572008216273936264572640006505313162515312453 0 29939970417252413891405433909617184190740300055505963758159986323358173331 81757854775963924096814555174536732372172279562798865256790920069052613785 prime836 (by decide +kernel)
    have prime848 := certWide 247 159280258283129582046596948150438381851510661517294034812428213843869692643 3 [2, 3, 4019, 168497351221, 416885187022375252171, 94033619414356105750167427545279516383] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small3, prime26, prime507, prime641, prime738, trivial⟩) (by decide +kernel)
    have prime849 := elliptic 619084221390320720414148902209613460876881906484192739262210247063480112621 437380814764355608590720248618956497084128047606627268165919444664079826102 150686674443917425880511107955237481309996688211341492691377107488044131901 240566442852345034995331145075401495475131957824213823103842767712899028459 prime825 (by decide +kernel)
    have prime850 := elliptic 4327081586382727554432821454366971503663250450009344899045969595266002305837 0 1140684053792031781159085290944980167648876395580049908993358593888813986592 3057722913393765262210319718829538268555864461198173360240123225198959707277 prime829 (by decide +kernel)
    have prime851 := elliptic 3259931954574282886773385671043531986066352556606876253202065353538587276899549 0 643265428510554574471569029143899267666161580397766837001561159350391681962045 3129445636485022211989572752666413891898075869358085222024705784617775859703922 prime834 (by decide +kernel)
    have prime852 := elliptic 6548674123250332395787985827412849790565868001500195142335450742664373270358901 0 38728290589642506462560575963042799705429865021342134548622349207745384577895 3182976280660455176021144172565880524188119575354777678391298978674841092370066 prime847 (by decide +kernel)
    have prime853 := elliptic 16612856005296555085112728610788195333697287916379118333904859930442715598448549 0 4085566331027497985521519098176662765925036493599524154601877780354196785052139 3441136315715403668677972871506197083974383534378606107104686327685140118874583 prime840 (by decide +kernel)
    have prime854 := certWide 265 31060079569208377514122294198026973414306830592884457560395953893681595228694521 7 [2, 2, 2, 3, 5, 131, 40519, 425801, 113250342244667713, 1011218726375462548923366001043658916630973046053] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small5, small131, prime185, prime282, prime604, prime781, trivial⟩) (by decide +kernel)
    have prime855 := elliptic 106894796170581117511029434348925117835770027283475611563206998754815662895352497 87264301586665154247685730796268566202734948403753313652570485077698529992834002 102713478370713595586802204048547288875670593715570965497780757587643732508607953 105360409754960396858995934538448688731918512283700953158755290326599814167026852 prime849 (by decide +kernel)
    have prime856 := elliptic 231348021502391672055679701253883294957801259995836593016936611166941163087016501 215943938852303602181274220763968700034036372511267714880236717774077599345912619 83073794110580695582893435296711030936772705805108954035463717353480400127577489 3828412235186044679234762378717517917796841544620046853226594986447085403073580 prime844 (by decide +kernel)
    have prime857 := certWide 272 4036141602565042506796807411189386353445847393842345956712607766030499464438698873 5 [2, 2, 2, 3, 3, 7, 751, 156719, 692899309, 1065886459437482334373, 92128329358915199906679968163873835318321] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small3, small3, small7, small751, prime244, prime448, prime644, prime757, trivial⟩) (by decide +kernel)
    have prime858 := elliptic 108480991030622504160441592048811537441875621595705916309178260338407689891946087063 32152517020685108921947639291309621626639554902039196629137861388120348203466301419 73098741697826702923892437248076648323335510455513917843712444640323339008557317941 84267573280464534074195573477452321976425622294536436460782499162001742577631133827 prime843 (by decide +kernel)
    have prime859 := certWide 276 116413290472394402926216875991548249057292238942295926977194737909310659185853512301 2 [2, 2, 5, 5, 7, 97, 1427, 18919, 19319, 364530613, 9017621279747605082708881211155389300374441898714230859067] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small5, small5, small7, small97, small1427, prime143, prime145, prime440, prime815, trivial⟩) (by decide +kernel)
    have prime860 := elliptic 311093927523258861645582671343413942865911547212785109018425253193747243781584047707 251189348288658245558405312438681160395500383784913650814687323109607280046378717768 186953726786109583548118790590177026856804778915937862850457086100487758612997870194 14096333572951428827493346031210818494972592969822389738463724718948034837120378473 prime846 (by decide +kernel)
    have prime861 := elliptic 778129562432085343631595095400708281235048561306593391435790266903969350048650804813 0 509056963996695392105491169213011064979140742972488987249085691988200230311268330038 627884302820543670674788745555601822109831418226353593632375573822834225103651234561 prime853 (by decide +kernel)
    have prime862 := elliptic 797656185749260503114159562923898502117832114104162903936488189623802251635971812793 1 234255844325730803777977489952290876225130897655218504787280568330545021313304577706 23513662832923250401667898769935422088881901728508895307318834480689899971428264197 prime845 (by decide +kernel)
    have prime863 := elliptic 52341312620589755225854011227357933181364621989442840670350656567859919883600138110693 18093129017362122062405984249525091562268661460609118577233709355898039172328025688570 27878313914029516867768856052525474571219393019087516461725117388365314712811922361592 5438363293288150307285420985877263485201812948560438884299656231363886315064704535195 prime852 (by decide +kernel)
    have prime864 := elliptic 80745016086769737900055410072796487222365086965941063895280704646632670620547232535671 0 25270498939615975710209264889324444328081500844173502289582704025623157222344914128103 50438457791381835699539220573870254313730482364367025905796199291241646443437501760028 prime850 (by decide +kernel)
    exact ⟨prime835, prime838, prime841, prime848, prime851, prime854, prime855, prime856, prime857, prime858, prime859, prime860, prime861, prime862, prime863, prime864⟩

  have block28 :
      Nat.Prime 285809665827656462061359689537471254854679455632852724704875653927701601046927851107589 ∧ Nat.Prime 289119720205552467941526757798786019090981534080813186088744763255131499647293579586449 ∧ Nat.Prime 8228019283366277070501055486275876886810133303013218656073515564031086075210462502794801 ∧ Nat.Prime 131201440883614482281337343582542333331680164595088521457792131014467782167284048785804752561 ∧ Nat.Prime 1728525186000007230834503618331702204103611322587261621825551046116614831733147199485214518031733 ∧ Nat.Prime 348760399650290343533908346201308325397863986514431607781701548598162421331253350467686755878123389 ∧ Nat.Prime 4226978580508694766408803936284583191742361095038684056120776533560239451690784830985069292970833040421 ∧ Nat.Prime 4289610783385850165702794449564119360990679968947338398006514250415088900347739145941341702117901067481 ∧ Nat.Prime 5119534503423316454589843082601873799065361985022337048786675874901478241920306646647267696286732242967 ∧ Nat.Prime 25090233328914706241855704527063898914718480358455451435739466110542463525089719880795488854038160280177 ∧ Nat.Prime 42003469536304482253014647151572338269851297180281863362915155006404656304254154241237017370797189268021 ∧ Nat.Prime 120058530354467019227139544187051137291525391410453683978546750348050656109536931625327642873951594716058871 ∧ Nat.Prime 313696675314627581528222587447675344208759938882371545937715452133389778771133141004308523624741658593233669 ∧ Nat.Prime 1182970826195369291481346677584377967504717200267341658346539441367627647506952803075210334096261996296534593 ∧ Nat.Prime 3961025019054431769353307291160130063427592917863966066838687561481724562683338703416449751533600057387789053 := by
    have prime258 := block9.2.1
    have prime325 := block11.2.2.2.1
    have prime466 := block15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime528 := block17.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime573 := block18.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime576 := block18.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have prime627 := block20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime640 := block20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have prime681 := block22.2.2.2.2.2.2.1
    have prime796 := block25.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime797 := block25.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime832 := block26.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have prime835 := block27.1
    have prime841 := block27.2.2.1
    have prime848 := block27.2.2.2.1
    have prime851 := block27.2.2.2.2.1
    have prime855 := block27.2.2.2.2.2.2.1
    have prime856 := block27.2.2.2.2.2.2.2.1
    have prime858 := block27.2.2.2.2.2.2.2.2.2.1
    have prime860 := block27.2.2.2.2.2.2.2.2.2.2.2.1
    have prime861 := block27.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime862 := block27.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime863 := block27.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime864 := block27.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have small2 : Nat.Prime 2 := by norm_num
    have small3 : Nat.Prime 3 := by norm_num
    have small5 : Nat.Prime 5 := by norm_num
    have small7 : Nat.Prime 7 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small13 : Nat.Prime 13 := by norm_num
    have small23 : Nat.Prime 23 := by norm_num
    have small29 : Nat.Prime 29 := by norm_num
    have small43 : Nat.Prime 43 := by norm_num
    have small47 : Nat.Prime 47 := by norm_num
    have small197 : Nat.Prime 197 := by norm_num
    have small199 : Nat.Prime 199 := by norm_num
    have small211 : Nat.Prime 211 := by norm_num
    have small281 : Nat.Prime 281 := by norm_num
    have small307 : Nat.Prime 307 := by norm_num
    have small421 : Nat.Prime 421 := by norm_num
    have small521 : Nat.Prime 521 := by norm_num
    have small1049 : Nat.Prime 1049 := by norm_num
    have small1951 : Nat.Prime 1951 := by norm_num
    have prime865 := certWide 288 285809665827656462061359689537471254854679455632852724704875653927701601046927851107589 2 [2, 2, 7, 7, 29, 521, 368446939157689891574795813, 261945032287360012476734877303710369304363461535779609] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small7, small7, small29, small521, prime681, prime797, trivial⟩) (by decide +kernel)
    have prime866 := certWide 288 289119720205552467941526757798786019090981534080813186088744763255131499647293579586449 13 [2, 2, 2, 2, 3, 3, 7, 7, 7, 197, 228707, 1637633, 459350019799381, 172709051379837900559633587086572701631387266536935957] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small3, small7, small7, small7, small197, prime258, prime325, prime573, prime796, trivial⟩) (by decide +kernel)
    have prime867 := elliptic 418730500964718041806832089818863465450916986779153513311041987400430034185994803870469 418730500964718041806832089818863465450916986779153513311041987400430034185994803870468 261435069278198409008451671499176790030175288124875798048177401621167329406726013631053 279541703870401468401478128613093938442639035229298144223925765635153671196232569437818 prime863 (by decide +kernel)
    have prime868 := elliptic 1708277955038047149509235916293296819867713826233278143545246297833339065395742006449393 656167358216796072603419578854011044328439713385244117809545138197278654581605168064616 27838625736310240253627552133862166363784585657888867757058960260803183574515590188727 302682313225774247010687734503376553519939744512753389628521508220294471806608880755748 prime856 (by decide +kernel)
    have prime869 := certWide 293 8228019283366277070501055486275876886810133303013218656073515564031086075210462502794801 7 [2, 2, 2, 2, 3, 3, 5, 5, 11, 13, 29, 43, 199, 211, 307, 421, 1951, 1210534124980723557604288375245058057819765649789140061566878829751] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small3, small3, small5, small5, small11, small13, small29, small43, small199, small211, small307, small421, small1951, prime835, trivial⟩) (by decide +kernel)
    have prime870 := elliptic 27867279133825855389234855994282566222846138743336951098959362168645283879294331289771953 0 17466265446910440434560660887955028424522482761698375285077953176432377821698971475034381 23754201529683470451203076468827509227619470700886047130518914519344360142610583647051744 prime855 (by decide +kernel)
    have prime871 := elliptic 80772016934643689790252477516559752867709657766454515733145983069386478026520154447836661 0 76076691720311541120425031359357122269254431244106666571973894540333366257078989024205979 38547505910060594124379999191091024475136661037558390791624316781876745028062040011716153 prime858 (by decide +kernel)
    have prime872 := elliptic 569463459577925307756917862808966733979539195446714442629687276769972861485376976240945997 569463459577925307756917862808966733979539195446714442629687276769972861485376976240945996 391286994202893606630219176961111819810288693591910988643166329126809660000002970604247878 436954636372808210003884150851829991966343341530119083865672860627021809318139486651860038 prime851 (by decide +kernel)
    have prime873 := elliptic 2969636712841780352494053180995379696977903273487015332258607566548651827071085764275099873 2869033006290297216271134642177791008973390093431660440333375454489292614939715584824054117 248925917042138263818875081496297503429544218363928800443741655497211172522474048089995235 1827350099411475773609119510843098208135928567070311666105669810705718601054733506377112320 prime867 (by decide +kernel)
    have prime874 := elliptic 11397717165734774854197056101661569585144070743467005707714844304263015382620261381327655109 0 7355791431342441762731716789321056985651678549926881361536020157346043630086088840075010726 6782571572269739580931846100921909659346786183124778416914420324494682341537719632088269768 prime870 (by decide +kernel)
    have prime875 := certWide 307 131201440883614482281337343582542333331680164595088521457792131014467782167284048785804752561 3 [2, 2, 2, 2, 5, 23, 281, 1593134748923, 159280258283129582046596948150438381851510661517294034812428213843869692643] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small2, small2, small5, small23, small281, prime528, prime848, trivial⟩) (by decide +kernel)
    have prime876 := elliptic 228502527127067509718746323970647244569326948340724927063702567054676735044128476930784903689 72636000413468723636521674359295692416331303488942949462462795482829135641013436193075016205 204401911280519360690195178855140496609069847171925908244957579294107943486998116031501524790 160458351801809401251860440674215925829552286802827132889312074086954184937303023696904270782 prime862 (by decide +kernel)
    have prime877 := elliptic 1177932814228755183661196570664545062358862862631211555247965812458810924153192900584681426541 1177932814228755183661196570664545062358862862631211555247965812458810924153192900584681426540 46891327985679381301413333139729691879115590431575149901918332678028214525784353513293328774 775929607895650894579127754463254979665336034316466711130734503952521133147283281866398702748 prime868 (by decide +kernel)
    have prime878 := elliptic 27882004346123314599716139944338366688858012254718705047553370489700301816117270447160336142447 0 1297047469947776157495399235394033937637926585943134056947083387045771408859039832510753397568 13230637476044481459153135994253944069422092368383731786579614000329631542895157379030684621715 prime860 (by decide +kernel)
    have prime879 := elliptic 898140112659900258510728020810931683309352774584992724190842548889782125426167648489755226114481 1 173701073005110216350951221260193660641374249723309885608780019055063490434772098774223250502946 671948121011815598299441291189778681582827624305225529791815827935134779428986467653524965750678 prime874 (by decide +kernel)
    have prime880 := certWide 320 1728525186000007230834503618331702204103611322587261621825551046116614831733147199485214518031733 5 [2, 2, 3, 47, 2095717249, 509136887517773, 2872297080346491834119212643520709310481755938726839895616730958307669] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small3, small47, prime466, prime576, prime841, trivial⟩) (by decide +kernel)
    have prime881 := elliptic 6592190291460355290907500886786968382238534026108724192830332279810884037698368178538506406306437 3462831671496633522135121387190392581491830141601974882887392796843806189835268186320122902561439 5182275378380975020388854689594341796091748708665201545316368380879937177381211507213257307390696 4092178067449758201989507827832647635196578000311552453704146583164601599558856179369006572713197 prime861 (by decide +kernel)
    have prime882 := elliptic 348760399650290343533908346201308325397863986514431607781701548598162421331253350467686755878123389 348760399650290343533908346201308325397863986514431607781701548598162421331253350467686752487028605 246114959912797095767662415829144500350143615522372459086862269850020897883042045947743042851989466 256087437974034226655589534482937340969960566819026116001235880584178376081815347980168152645725930 prime871 (by decide +kernel)
    have prime883 := elliptic 1101448903490386500557195155465119147819570134471260951398171050674716077650524520863903299719537849 932441414185003715002163879935673758955254807792167716552292343355593622629932853395851699151281053 740004595679317608395377840708082322737071374273719545741207764406028469337433208397523064755969203 792205600040388918834406532149711950791866095623807335336062412247538650936065330826355252463453456 prime876 (by decide +kernel)
    have prime884 := elliptic 5952872666709818913409105321934855196974390189949245255279568931416694718199223021939141470328329733 1 3539995103088627679472879983576930393321725751249439769135547888865571552231007264455643440477660873 4332948664210619804905991948985680877683326911263251304390751674556105137424953493317090992055295454 prime879 (by decide +kernel)
    have prime885 := elliptic 8811591227923092004457561243720953182556561075769935496866725569032688294921261287974249411266572621 8811591227923092004457561243720953182556561075769935496866725569032688294921261287974249411266572620 1634761605296398961748147687545851115541042120285899655523658329986131390932486784507770153058929807 2394603679733708219275173741265984205181483975276745529190522272785606734461423296372535499429379240 prime883 (by decide +kernel)
    have prime886 := elliptic 87467986939228645617122210676470511992542958301383120126206524248653985954935954748340678624086059909 0 42621570636249669283151440992294163182271450438550652550059004930761070308337117102805311820864870354 3654194546001638391582993434537353799938817377651034364898156668896858502443608893531543629166691677 prime864 (by decide +kernel)
    have prime887 := elliptic 2136298146802100037347939274876618908790130529170925504620028707770373590018637451753566967645378406593 142183362357821630874587501512526791435878795304951811199098007836719259778827411308838450212302718351 1263312780415172031793110162508364738002105083684256416530935400478144737581424959575191681554436178008 1535326193412435563028242472479772109338503282474895810212493040419734989261653945547818788096483808467 prime881 (by decide +kernel)
    have prime888 := elliptic 4226978580508694766408803936284583191742361095038684056120776533560239451690784830985069292970833040421 0 656777018115889736865281423029798551837964133422322656522775004062738613365357563398508053534635103378 609041419746216104294885218575731956349435572658086122028013162166449674676283068055188167094575868941 prime878 (by decide +kernel)
    have prime889 := elliptic 4289610783385850165702794449564119360990679968947338398006514250415088900347739145941341702117901067481 1547368453125015931717457053618049031237684932220024947997598664218692510861205830657252898459924529202 1250353127116017549932727226944417022717346399828677483776532540043823960662676998782638867908674525916 2932744136042914604054067091923128335052834759683690114519075317462226256509493503694543135000468571919 prime872 (by decide +kernel)
    have prime890 := elliptic 5119534503423316454589843082601873799065361985022337048786675874901478241920306646647267696286732242967 5119534503423316454589843082601873799065361985022337048786675874901478241920306646647267693933872402455 2886615312572866101713341043855794563545130374395295005266719123917026896053726965819376797851414424627 4743430130928632710474742518055878827758678725341341660487767172817599924332357590650350191766481326665 prime885 (by decide +kernel)
    have prime891 := elliptic 25090233328914706241855704527063898914718480358455451435739466110542463525089719880795488854038160280177 0 19609670930570690232211510003271053921239931581212113164081706465368420170019327108071432646429116600080 16283562218847681791387400229066223819718425136837459449217993362982077963951456323489781511704132182045 prime877 (by decide +kernel)
    have prime892 := elliptic 42003469536304482253014647151572338269851297180281863362915155006404656304254154241237017370797189268021 0 26217527740187393925101232454957275909170477326218063859783111484932531818441614780843497180699609031971 13643003973015641678500906002830851054880716576527093046036329421924432524370491536458690289160152776516 prime884 (by decide +kernel)
    have prime893 := elliptic 120058530354467019227139544187051137291525391410453683978546750348050656109536931625327642873951594716058871 32775317060469940763399747794111948580942636703917128660336184316434293779839653129989413763652207507959756 89267470447972807415041473880856453827587050168816582824593761793941871850653003852148518158692482502161953 46483924190666249923244810355318356668650876659778337880696846431879891299419052302561465587724948128065990 prime873 (by decide +kernel)
    have prime894 := elliptic 313696675314627581528222587447675344208759938882371545937715452133389778771133141004308523624741658593233669 0 64886226942333004310958008664939591746854790352884607184528685032509552991620273988785809800081732284053329 126945913392211760607834900686102902408167691954725423611136294708606064599445022413189937302434968273213949 prime886 (by decide +kernel)
    have prime895 := elliptic 1182970826195369291481346677584377967504717200267341658346539441367627647506952803075210334096261996296534593 196760223781042474105465658616522181967635354786592349525440792913018352815974985054577232215813859386892514 625391538003188675073360341315393242249153085018302372771166837386226745949809946779402908899356427975392979 1144614191505714728291481220065318690530053373950959574331002324875053514916301063587210443748175964898433311 prime887 (by decide +kernel)
    have prime896 := certWide 361 3961025019054431769353307291160130063427592917863966066838687561481724562683338703416449751533600057387789053 2 [2, 2, 1049, 17886219931749291547, 254030364482161135487, 207762856679979568516393585288261730887162183286199696137264190283] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small1049, prime627, prime640, prime832, trivial⟩) (by decide +kernel)
    exact ⟨prime865, prime866, prime869, prime875, prime880, prime882, prime888, prime889, prime890, prime891, prime892, prime893, prime894, prime895, prime896⟩

  have block29 :
      Nat.Prime 19031690424983301115072593917614430984191183874148842593908990985341948977969472448850430532651431472207458331 ∧ Nat.Prime 116381466541726832746970579943087552701449937325359843564042924446795836824545724254237332940548799839456315671 ∧ Nat.Prime 543114184049568099466426395886054770774163944962181576895192466333569393190902830346308838313557313978577456387951745961 ∧ Nat.Prime 19338005059022819420814363507086095185588440648006142747197210399280372793509819537397576761504827518419522125554349451961348945741 ∧ Nat.Prime 675336461541447546749367400921327552114576189613227899154812276581131785768606824174692087765766467041923050564905036835648813259161 ∧ Nat.Prime 62441392362215806900917078690036050104522161247109927691578725611024368240644351529446750270495390224220115982769491158383804302951979 ∧ Nat.Prime 23218251885000037621291651963481876736713056398311617192697074527954661625245996667958576954303030873254056858318767279183521736684366853 ∧ Nat.Prime 2677471766320286303203229792690593915689132488989664230544354046682670858968023791257506215868552698411491856117950601986882487302776514267 ∧ Nat.Prime 15736950796027218020624864158407520861801344636420611771094815607507391645602172387750512815953792960685764721796511348450616873489805853019 := by
    have prime882 := block28.2.2.2.2.2.1
    have prime888 := block28.2.2.2.2.2.2.1
    have prime889 := block28.2.2.2.2.2.2.2.1
    have prime890 := block28.2.2.2.2.2.2.2.2.1
    have prime891 := block28.2.2.2.2.2.2.2.2.2.1
    have prime892 := block28.2.2.2.2.2.2.2.2.2.2.1
    have prime893 := block28.2.2.2.2.2.2.2.2.2.2.2.1
    have prime894 := block28.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime895 := block28.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime897 := elliptic 10565150671193097691988279888460500081654234444119924190898772834683450966914175642818402838668155620197277527 10565150671193097691988279888460500081654234444119924190898772834683450966914175642818402838668155620145609652 3318884864506161047888087355803433732301168156631471129721144935734548305990702365298091862069260329166506342 4663808130641130958424180374732875867457659885237464742568311784243083610819587930319836108252426708057106712 prime893 (by decide +kernel)
    have prime898 := elliptic 17262921937786706552201983803530412160849644925529682466201456258547894868637429326111984279094328116824990053 14331417412523645370917548164357571142192619627093612675411634820856263406159287766174393724607060366829604335 7786794604604837212270518376081465449997217641281289098401353023308610200488495057998529189821110957434565970 5359022270723559966067601265703140944386524091126935613033221598276574893843100440248020505181624910908011198 prime892 (by decide +kernel)
    have prime899 := elliptic 19031690424983301115072593917614430984191183874148842593908990985341948977969472448850430532651431472207458331 19031690424983301115072593917614430984191183874148842593908990985341948977969472448850430532651431472056930331 6520477314789573592150146012632943248858704179426956247868222705796733193422712743106224814541134474601681328 6488940634842086088354641908122203042161174026509254478608487782464307996165984529824763485776643186155501000 prime889 (by decide +kernel)
    have prime900 := elliptic 116381466541726832746970579943087552701449937325359843564042924446795836824545724254237332940548799839456315671 20374107458120752701457378747338753547006289628392010586902945643516580847761656689641603534159041776807998452 26302435794265304087430559270142174318466195479044693753805480688441963268314923612462978120805331038741714718 25391512813081186751829415521385008835736139561474181418222753440965339736934353198160673410190433609063017045 prime894 (by decide +kernel)
    have prime901 := elliptic 169554946918002734057974662667068925071927521215490710106584265091984758801813307883563380910087226538114360497 149573907952976076165281017700620883542755730902427947782754810639509805959021502691400549128510868149035311998 161163141212023566255585870216950562371615763573894373123981587267294678493658470869487462881270659775137194240 118708823839447761698255616856036392766055126293740004149461998953162843478418111136451536887339780854100715987 prime882 (by decide +kernel)
    have prime902 := elliptic 571041842885734137408583437287733038074805951117236525258000835485392770046165749861415107520997430659955824057 0 174873620415593547731973673830403640857526381250895436020713231996759666477561625382632580592201533953608383988 133272257859173237250099193376164086434282048382868542852452214417852391674546992051574391413856909656321427659 prime891 (by decide +kernel)
    have prime903 := elliptic 5139376585971607236677250935589597342673253560055128727178628653747255926064261333948807178365137168629368412819 5139376585971607236677250935589597342673253560055128727178628653747255926064054556269698850336436974610155100819 2790114960405809770066395986665510547888458490888595644280506427049392738049158556438318181197234554079994782126 2572702363908762214080110966546223403186470056819689571160143918029972907186915626409360964867353007505970338720 prime902 (by decide +kernel)
    have prime904 := elliptic 11736739125382164904413803600822279879056454292228808204137322878177524990314197749083368851286736853242480025893 0 5330246165066819604973582020304720200167792885649032420145631360319676147968811764065551309633007203300216692209 7728560086587410256614653475259848378874818621338688961067148770194104868000107446007452796157521977303388519617 prime890 (by decide +kernel)
    have prime905 := elliptic 48008185908984830921673716957618076219322862537898046938588058642601308323134547060105522688289591921114034354703 48008185908984830921673716957618076219322862537898046938588058642601308323134547060105522688289591921110643259919 13334399010433882936442054134214456230789629266547639427581630038141383595704540718200086072708495921062787448303 18923143159597840543684066213823754658094789468237739230356413705547317421798842072994108600782225981563482188193 prime898 (by decide +kernel)
    have prime906 := elliptic 1621962622217614153998585623073181337238058667947384132880967893932047944110795350802455850361848170146271491942593 991263245050252888923552698397375591734210093278641338031681580149979896920176875725408108333997430035413050014705 1230563647991074084761124302393937281712512726263095247749048595328868514647791723674548053249975137977104224666048 1511059128290584598429049865409574945659655454872615472800336807020842997752133416768578386348955679373516705712323 prime901 (by decide +kernel)
    have prime907 := elliptic 6448433122132267776329394806846323519766588694517292746734974459619781222144578554444452867804687827109510144922953 5485844874205736330714002220310036228090697567911255761961154399921016463153019078575245394988556987576337092656117 5471961003753267680162829459328100163079000899530234921075129117860510316742726519817819753479663432350749597207066 2507300302006494346488024411853313368421577322268105804174845873011666368813706622807370626748406531363563870759952 prime895 (by decide +kernel)
    have prime908 := elliptic 21583768174344474330014388738013613287313150284815919647997925423335743080896379869041533137178063279605444563552007 19439345126279472053349628901971872033463924837635274162473543846242504785347360042742566585808247093769625186887262 5866396101733063654051053224294205151876369202660805444221732384649705948785962984612640411555724105538744087778885 2121687787560195455754227874934072132754390921096902048273649035117735946211857203041091041248355385117532323856615 prime897 (by decide +kernel)
    have prime909 := elliptic 40998990766273045607109354281805837091301724607364932085564876774862651377369350116246688574272590149102290748848607 19872105259120152883784231879276588413878302135215164266779538973224230404465839270343119648982005231035512789568178 39582314100057737752103014259202597353817156476509534424416997370224604061627602412333347369877593362568234336089939 9562764758202474652978068518657047009181890921853026433505437207875055862189532301893711698817905595139762822356291 prime905 (by decide +kernel)
    have prime910 := elliptic 151086377220411320310100721166095293011192051993711437536008934281158238305227841341866444462460902589864218652548883 0 83029321731051952310113120209551980661657978426610123527650492628512544569961029002472026842988431295566384620405257 85346396946604998480305768852550993467116218105079653523057631450640359820629627304040367425200511127333057020321557 prime908 (by decide +kernel)
    have prime911 := elliptic 5876984329209112961246741532254143492959454583564900047290347638434654993153233526787763443431462699476663569206241397 1194104076057438755601290967930627689655987049702574793657026014620985925975600943160583577824633380476546043828876177 1891686364917619376912069379649744877107751278414549859669590158673678772418050829730313555537239990933275329486338264 2640380302128050089855868564750013890583049843958791655575790311347448232152480185305941258416211378272164482076888830 prime904 (by decide +kernel)
    have prime912 := elliptic 8914096256004267898295942548799622287660331067628974814624359785191484378330575958008412156658176391320055536212917219 7141363296623760037978630807364914194095919326696525985891797223203179560168966910683390613861338363415899155922081156 2827143127331274052356369839671620592122599042443970563226044720882389411543278594332547738542723226037088479814939586 633556317782691670177097462202384640573109273893702142103215878242709500213904395792529240737954502725315453118625116 prime910 (by decide +kernel)
    have prime913 := elliptic 403945872124551643228379584739680744009237142122010460047619628017337275543643435541386665786100603104418342647924329989 0 196579333340489626742670175238005790001274374531933061345099779606277660959491217341522746267217576393973587671534346390 27482676177359637442409510462419370732087450965862526799981583259239683506143566285929852043484788486264206612394603957 prime903 (by decide +kernel)
    have prime914 := elliptic 543114184049568099466426395886054770774163944962181576895192466333569393190902830346308838313557313978577456387951745961 522327776253850813108824134632924996875985472163549887641969095143888744278174419451470982432980795203595738432667154597 83495444961655775053290953019202372083724503876337930366458407924527584389033561496322345700570058420778007228781731859 263639064220355631269957418014253575546813696280473153364934576406790623373425715420653762874617899261829790069955748256 prime906 (by decide +kernel)
    have prime915 := elliptic 561588064128268877592644380574376204122600857260625413321333992175258709825707929453441068935670832299626782786475520177 0 441438690386445859385758566936438529628416508074781483105997791630778200338181236859350685317223436247373535058577734855 347812249001979023737588429429351129042640251608404996831321749760473652789312621495965729642983074041573687969847962113 prime912 (by decide +kernel)
    have prime916 := elliptic 11793349346693646429445531992061900286574618002473133679748009642159774268174235093039826149803569514056531316689723368493 0 7132925637282236683129791330724917644457759789581786450201156879651317351691154658415383740029960104842647443766170091571 6570315279026104177150142343972068701914505053716052991619392884336862079369580867396320110624413037526838964511960501480 prime915 (by decide +kernel)
    have prime917 := elliptic 437473379510889429616335090273074245762003824918137328231572045941941308462222212560725208598120035776212365527667334469953 0 228550225707378156886682046924412998091134269197799657397614395733870648731142014428755424131601096654793883361142601580796 206858763573254501288163101188543308036988827603499486162734788181053473892206651411989145580421988214687472938424142514645 prime913 (by decide +kernel)
    have prime918 := elliptic 466240240168421174956415766788177286898808912188547530618338303129507465098238346467397250346231655346891132043890498997399971 466240240168421174956415766788177286898808912188547530618338303129507465098238346467397250346231655346891132043890498945732096 212518532412851915821386862832560837408054002776254005869594531899070559454642002073384201902311379419670739114712488144239756 180956971391780959844977525931342722194579549939611069355326067094834598160139381578410089808537389866410009166486434766947434 prime888 (by decide +kernel)
    have prime919 := elliptic 631107206308906744295640334966224599717195681838614142799161444245526991327813941575993570712107178875776874447919325088441857 105979894521767591418902617705516908810564397121306259225415168290821108136657200194675586056620425042428774566242094170040861 153910944955741417048007471184948788635371847668745282583119411468807339139309742423824721688866804575278601999641034966342524 392588067181959739007600872042632215847150349694852259128383135736695611176007905678177378598310636860826478539360066888773409 prime907 (by decide +kernel)
    have prime920 := elliptic 7067819919377929624881509718451787514530933795377426674909277976086107230595266880341310524953541195900090889824240903092070629 0 3023056245600784429009498383061395713011067784752466201004657355555487381425804778318617123087564681517817327103423311751960543 4527546160004449337038363275921935049922736845786981360014155348975900362916349807207669508915939242823679295800939265140139689 prime917 (by decide +kernel)
    have prime921 := elliptic 7426330913234678586540167977152059667230982433516544707986472772594862501657598858555189881093413638690910633902374771572456539 7284582030820430999880257894306585517235892081905649094743234710295900105684285438178263776496775485163125811049968216371819614 4733719471557229480703219632843563357927171499736578502002237673733670112972591480966430682261140819956439353864629803668168713 7247386056697358097576122115614577463162003430526506813735029047245130664675166341670867577077132977098350073175127902510018619 prime909 (by decide +kernel)
    have prime922 := elliptic 1090535921753937128223056478517546674056314045609012674116293291050075994739771291830110102287405442648582384909675637169831877319 1053775866125784180404545839729762356370029036011313351941757499170071352894900312436027866629344595927837610266459008181292502528 14259312016929485272509905364721559860954857185409993113399806026724577583813937130273617686073144621930996982345447012953430071 683311390909379675962550077533252739715511269378110910175908676205543069185549571789655698371067834769867380580123860247074859196 prime918 (by decide +kernel)
    have prime923 := elliptic 19338005059022819420814363507086095185588440648006142747197210399280372793509819537397576761504827518419522125554349451961348945741 19338005059022819420814363507086095185588440648006142747197210399280372793509819537397576761504827518419522125554349451961348945740 4759507634939108560268162080960184276881700591440507563236245165502757053217097942345270070630307992864539092965993356455923548316 5425448072879101204833174157947082563012956508881467512156433956486178445324418901193838836142789415483142840058530030651563603184 prime911 (by decide +kernel)
    have prime924 := elliptic 675336461541447546749367400921327552114576189613227899154812276581131785768606824174692087765766467041923050564905036835648813259161 31138013236122898874628711862286211874680244146207125708660546489775167854721243285556034855084967974412095082439469889720331050350 175066976202926880270099480447759143171959656575951380985254038417477182874784483822279044081758287851416976069903004729952337367215 240063037847368058455760594673689534504367410719178549364865887945304964772979635553838516729128069203857274027339257190598975892894 prime919 (by decide +kernel)
    have prime925 := elliptic 62441392362215806900917078690036050104522161247109927691578725611024368240644351529446750270495390224220115982769491158383804302951979 62441392362215806900917078690036050104522161247109927691578725611024368240644351529446750270495390224220115982704489446401747207783979 13466467633919793270353179029386347451732771632626184194146923493391129660549306401270546723864515961585356323154018505376206214410617 36177585860193436511584484001271453966703820531331402189095234282333372257226560900066652504292018389658812099941371099195597044611182 prime921 (by decide +kernel)
    have prime926 := elliptic 23218251885000037621291651963481876736713056398311617192697074527954661625245996667958576954303030873254056858318767279183521736684366853 2348277955559424000 6528600459479205283489043880598028961806696705866142626823480958732893130568201982201561651528342727045393516068519976880238841228980498 4889094743416978526222616989424386054339187218244292901300581740334814778309343873704655655185961229332088875700746746792203216610791616 prime916 (by decide +kernel)
    have prime927 := elliptic 2677471766320286303203229792690593915689132488989664230544354046682670858968023791257506215868552698411491856117950601986882487302776514267 0 2158920633617508850992261889839644974467328861206266323632915287798419327624880742760605627349407670819050199576671004642965527208747976958 743797643422100824505192592348286029151269054539717478951743639124027058409200037124350033276087192858542759135617944469769575266334668472 prime920 (by decide +kernel)
    have prime928 := elliptic 15736950796027218020624864158407520861801344636420611771094815607507391645602172387750512815953792960685764721796511348450616873489805853019 12444836264457232696549297666405538011397605586262298158861885161022444461277963696093139349598435677506581361916253279076694073772448167440 7668868630815097519901780603010926001515192732041393848591919652631058158753020411436439276520848201926865118176401318475507881929014089142 5600524703608141705291051200111973727039221695897526355322015072890684664735237106092898018289575645201061670379175331005715941827352678774 prime922 (by decide +kernel)
    exact ⟨prime899, prime900, prime914, prime923, prime924, prime925, prime926, prime927, prime928⟩

  have block30 :
      Nat.Prime 13947987363248722088645416541522772029244355071628251354604354611648346348698106146125930112640333544617781580049783990652101588039887821698277 ∧ Nat.Prime 2112157348068066092634744913107558098271376260561597923369152716086700756520084618229799030139836189386836895456341506251655195403691108112679498318624798878662849 ∧ Nat.Prime 1506777345664901941766992525445555342606866299573823711877653786628768570242203898413834455769684453229450434259836666372336637058017241622679542750133054610711957320112525153 ∧ Nat.Prime 122471528807017225873992015816611751144073698709910152541500042128639834382233111001752987653122082909298299457646309889078603763350898344806916313006005116206601931210130000667 ∧ Nat.Prime 511125832770622135627503262700791544875655924434256296685142500775203000057372889373582560701231056943407976334172166520333547678021932181945694967215895096784487171265320475973052411 ∧ Nat.Prime 70245419690524515792550107176312359782190342648298051220224166879739976934444370232047310279536879031582510312319525473505725436003612210481097234787393992459314165427716726195803575107 := by
    have prime73 := block3.2.2.2.2.2.2.2.2.1
    have prime116 := block4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime295 := block10.2.2.2.2.2.2.1
    have prime358 := block12.2.2.2.2.2.1
    have prime471 := block15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have prime899 := block29.1
    have prime923 := block29.2.2.2.1
    have prime924 := block29.2.2.2.2.1
    have prime925 := block29.2.2.2.2.2.1
    have prime926 := block29.2.2.2.2.2.2.1
    have prime927 := block29.2.2.2.2.2.2.2.1
    have small2 : Nat.Prime 2 := by norm_num
    have small11 : Nat.Prime 11 := by norm_num
    have small19 : Nat.Prime 19 := by norm_num
    have prime929 := elliptic 2610534972162279145623149047873329067796904176764922624780745195515604185926873798065648221927097331941049028153257055795299527267883401428551 0 1766197726581049898700066238679233766842492878958758464101932909518120759129251821463407401312994892469249458649804451083633175616274056621053 538750576069205983806143715174247988695883546716242609686192566082153633884334986109698431706920569072384529529731706284574844390585130486265 prime927 (by decide +kernel)
    have prime930 := elliptic 3147352338188634210066631238865428022851083826963964275576344846225728208695639323864115610831571388982591768403364247632362762485446240938173 0 2304593621306463025181855073381509663289445554996388594890345870947397851318481133373836720941968926305952328756704233793171727138800803281467 2670496897610980892069245932504818747755637744845778056054393815748664362187497459592039007362700132461819900536647909181662423112262193103165 prime924 (by decide +kernel)
    have prime931 := certWide 473 13947987363248722088645416541522772029244355071628251354604354611648346348698106146125930112640333544617781580049783990652101588039887821698277 2 [2, 2, 11, 19, 7013, 12641, 696053, 5361157, 2649975127, 19031690424983301115072593917614430984191183874148842593908990985341948977969472448850430532651431472207458331] (by decide +kernel)
      (ofPrimeFactors ⟨small2, small2, small11, small19, prime73, prime116, prime295, prime358, prime471, prime899, trivial⟩) (by decide +kernel)
    have prime932 := elliptic 29151981941805872537131937251694909451370928001041308920731215126360418950779522339864452580617027283789752996653803455603100963700171610611949 29151981941805872537131937251694909451370928001041308920731215126360418950779522339864452580617027283789752996653803455603100963700171610611948 3049847628146406770870159067903150288958148422285349160592542423976114089352825784097374914484887612750103057402661551323852250048096999257291 28479838916240526940660659671294744221168076506819551349035697432403038178914131226242447226514543244179786576270523143142600121892023223437285 prime923 (by decide +kernel)
    have prime933 := elliptic 97567922483847660512065568404828268708383598635882892542866690232997575035983342197616827703741155585824019055904233972811068491402103433110267 43917563830631777712962693456780760800927072322421297764145961142815197987382903996095368625003106182972686950803641757294860662255349895995182 46184428682762380223740722636357638746116078357400067821606256222291982112070531510999621641057909039366035165961399308053551679340487526684724 97189770367928522032359074460891962090318282181645912373511809708417068444814526688394390295948526505620568749774739802240782167373153766498176 prime930 (by decide +kernel)
    have prime934 := elliptic 145759909709029362685659686258474547256854640005206544603656075631802094749390126027532272555089070951902780718787011349237063287570652946359419 145759909709029362685659686258474547256854640005206544603656075631802094749390126027532272555089070951902780718787011349237063287570649555264635 10843529919097072542688157187381087601513415741409406780044640225703868566096504333207393630056373001770435514661950518722519805195713941959856 94456116997320027585994354653257057727005096179050025382648914528711291327505144880681321216742967266705046318542097928263552087377462503370725 prime932 (by decide +kernel)
    have prime935 := elliptic 1524554477705231890677412444479023617446931219667541230837944872938894762414231674210782141176931230668123240186735548557083379805441523324782011 1524554477705231890677412444479023617446931219667541230837944872938894762414231674210782141176931230668123240186735548557083379805441523174254011 385789845389839019866370017614265905634571538141993264405184307609615980453655155499546833786352833718665755097407284919535976856648167244306312 317096147941940387622042202342718662000334027969541573938266073669568399508619018403015420980483153156257019368895320735579027710175604689011918 prime925 (by decide +kernel)
    have prime936 := elliptic 6477558304579896655799226238689600886227961854525707882460784038579340497210120937492305142249439604439090247503226507212771151340007344231004477 0 1120268818513414826202643701947380088968986720587686091730821017667743682390653726303895084176873997068778536519323207631195813631351967178408209 691620720722291655663041539872958746668296131287853437363287230305583044499944323028539464868716582800720744880127093191815773273877046012806290 prime926 (by decide +kernel)
    have prime937 := elliptic 8000569643675508161989376609195918034087455088142397188515068599105801158247428950134580757243059955733249753485698544295681688090172801913359107 5573766682369627275405218073324049308682199495294169681604864790952649059277648645623723653287669625219186093753185643434111959210962286738102233 6297899187270379226295374400430966859641315731861687204070300935175388071454020635505082676468601256831274822297415992233766271982839238639431562 5454280739262989772256496479517494324786926101969018875970039215752998987902529176562104389869940389401492856481546537665858501824559027204256577 prime933 (by decide +kernel)
    have prime938 := elliptic 544114897584711319087135004049926474443148795780159462126705859240664601722957322766446354436972277299645930768938239635192146965260199983234627833 177737217920656950141077095152245359988119834492121036001474604039662580135150871752196929069824992734545002541001656493389403393375857408086194749 32094575589945398040605700261224919853852760905971714120630536988636793837274779059715240816391603657758212165218719874367067024062170621455063997 973921416041853091687459109776033234787062046005141387288375244449831198517831843529886380865187421681737011372859743006552773960802137547230028 prime936 (by decide +kernel)
    have prime939 := elliptic 1137364575459556117036202531874876892245236755960626667542328358154951745290098186863850479217198230960479996152146576325457713158003993887569126947 0 421092098110949746306760438911632141122619871001511653318028328458420323472874858221225580558176777074648855707146553156628365104521869648623737650 807146408106432716454275070878118996196200465085889028259990655929571327939042627793316052424500381545024189134642009170572064958757941758127474400 prime934 (by decide +kernel)
    have prime940 := elliptic 533770386960176986650190390484288087015077996381305851262829073760313777332080280441350924576279785716859378200056862751605441592412030690123666495677 0 479255624343428820517787248629961968365951648351524504912061132770322613822705286024667697224040871677732640946983309247626787344418084285325747865638 169676002025456199547761618606503873979166555266255469301810687750115801198691319914853091194337531376031704867739505223391441509047864402957991683302 prime929 (by decide +kernel)
    have prime941 := elliptic 41977200379830638180767456407043661167602347616029994650566748653254744683205543035127323147917968997743348568165323263431925380442272658972837735051003 41977200379830638180767456407043661167602347616029994650566748653254744683205543035127323147917968997743348568165323263431925380377270946990780639883003 40987261120507952468293738511247749330882773163337859270918931955752179762282752184489482687976481244084282277600477321294080691966006702411415595567855 5279046740460869584996175668666483038887590972365754325511693925139257458853920269255868702066148425718860773062950430672684626227852306745150885259247 prime935 (by decide +kernel)
    have prime942 := elliptic 111024240487716813223239601220731922099136223247311617062668447342145265685083810513002058059161898243278085179377259857863778828939186238361254414665301 0 101973263212465456520425981869397895200058668823420515947308039817982365737534576529933874182514398384796819941111587739196058467243421024401733543148578 50391641375587462460811093247127635219705016036776654383979069512278232985510309499718255902850791919770329833464459726960115835402380439082363501352110 prime940 (by decide +kernel)
    have prime943 := elliptic 1511179213673902974507628430653571802033684514177079807420402951517170808595476500617110256211192289289220499910493304586603947668450457906534545685893509 51667875 469923365267829060368333723664874765509959043473645934266781036746771848553743848883123252268471370359931454471348505832012115219305984326937882313649055 1422213256633205988101782348922746881405042698659899937927441199548548809787476515118149765343144958574891056380789401256528571620327284739323329924763290 prime941 (by decide +kernel)
    have prime944 := elliptic 40254640882864812304500855064881158241370203258957080587284649166816302722257498136362757390440422273411202665216871670575505182011910891178472327225563353 38805105930137722979720478001224928958011638871188661099292137574496595006697802139499999797488605002542979195382747621683656135339462821111178796193884420 38543631680421698582304683438424369052342066059056752429532254656953354809818454801824897984890154470309446084171659172057604424023686191501298906645341820 39229845315057052503570934626409320079874010919241709865836486134143473523439018832162695827098348039465488445542726575386644888050874982844664024057009863 prime938 (by decide +kernel)
    have prime945 := elliptic 133354576345788371742907775207996969505565467385423746515563504065383789426974407282196500847296561558027042924061074526153013370760593287792496331292479327 34878551441624329964542063497175283234061679620658638227612321833794853943488776964431035828314856069476837639991563537409271829599221293530082928315031747 43656797001034336151629873500782757611772048967294848680429324751253232590381321634899865486053631478912076652447516676811713442439534210146903726029876648 86508765636925881569810606186759199495886739823359624323718754924760059628680602530889732833141710510167446705941882025085168791027990259745090692707470851 prime937 (by decide +kernel)
    have prime946 := elliptic 2897732676729408825126553591861103166787455426754833205335646475629991434380689555792269316845733351618152643692013994527624657616108910052579433189728006401 831333609804995768952438796533901666346822441166893753431206160926210142060481020468018361667315261936818459273762533240334338652539459897990450098108309041 2020626381499983223188135075762403047409493551033582429063476733840491116901875796948258167040538950500892070251021215304382002471984211161428991460567831933 2876436590785176832430944726094760805255218302910666057072129104768022122961268375816150035030780971274436501600342827400164688342621930310431339302283997645 prime942 (by decide +kernel)
    have prime947 := elliptic 276444036764819294623047818006177717785037213889983426526763143927540595482117933102149865324123118412247920168993850772903891448269343921689956738042819410719 0 162057845609347747670128467905420176128379844435182347497317141773143740694532697270286814796810523719748984215783389795889859741066493948298565615248770041329 95655787232844079458786384071162138887059491642771834217515916615340620599499327507119738557281632211768359224878662748967783026909536015661748441494291905619 prime945 (by decide +kernel)
    have prime948 := elliptic 4093011375687928385497037941286986407666039526964238039953928557983548028193697955832320234788711479034885109596304295800547632124917232279689259196325353104891 3738533371301825207972540431005564659579980442364595890416474396860286076644117648428632325228115558689025970014214737594858999587695111828189546093686560132408 2392152540495098113377000158292484057671150415916766367293671337700537795627694866112130039763324403187830550199368982199582490934787476482017370218537035117660 3556686022142110856003447622829533601119609945019566813588972448234077092022071553853243728477880357193064017162616959688973416404774872972562405223050940437321 prime944 (by decide +kernel)
    have prime949 := elliptic 2112157348068066092634744913107558098271376260561597923369152716086700756520084618229799030139836189386836895456341506251655195403691108112679498318624798878662849 228598196227159084496718048475856063097015788708303226833547530007837903390579477091594415817200230272817443913106753534375100942305217713022645079469271615935225 1623107543141752585546905762095427177826004271783147447255264370385416893502500801889137762606717691539765366022183360283114974814266196548029249430520798555189481 679716477698683645644843908770237737449358854336592153462743933450015243317470889745185095072549833863635442712681736167581455859452406967677850685379054681010864 prime946 (by decide +kernel)
    have prime950 := elliptic 22346504091089082719466977059509783447459415133729046869722358716104776190313296384721746938218085005640281030002802751231034564858125553348424505485252997710002937 0 14651436555758588250004089019808371106316607708679848159384883864278550768179684524743520009802299906793878389547116156983325724607836763132591487013593031006307023 10860011060407841654661614678801817564567507372801093973983626871726946427866973254302436425010843607415861511492690716364204560607579887386611141570318025466694242 prime939 (by decide +kernel)
    have prime951 := elliptic 204281501691092398709363024947870872037557950415148621403900402416908466664546674617647261095295486659799135952659928772683391414219890930788416354088668001883092281 0 67856598476533226283635227673906340419311952452835684926680473387626839997820994878972221722163124223097862027655382885076624235636027547975696773809393236485621694 150724402437940546279001880044691786001303113145688557861275708680091487434968766729674717330859197832112613908513734354968193245753239792980575100554806508415857354 prime943 (by decide +kernel)
    have prime952 := elliptic 3193328434435156376624762805985117471691105880889603249785771090581113150900193617623698532860122788982041141938525858386608633465958538104445647491251271293404218828137 3193328434435156376624762805985117471691105880889603249785771090581113150900193617623698532860122788982041141938525858386608633465958538104445647426249559311347123660137 1817569601880374327270594060844903940488745109317344627866113170757865774901159860528576497374634322476084209518321276490213339291021222112920836490829501992699682877102 216713201282473407737993295590262237866272690810552592369885605870150657870898048741925429673959529014717803974769050652668694996485816642487610684081868370294026983731 prime951 (by decide +kernel)
    have prime953 := elliptic 26344788058242807654034146707506199791629835204533450419726073848914640157764313815620470357458044008683664350395635324033157796783939237607795040455216336461316631803209 23878546867514151280028609788168875685853223570487671698528754360143712330397820177511335076077895163751603915865308042396690712222666246045181548406568783596323348743077 14958504425419076634153973390077285661706967906733172156490172484440787472735431308050989424303820816305646634962124760653754940901951268012630734681225484270233899362052 6024236687775037250411641911843355232427488670481658495634833543952146591228109605546358478901463841734509818638109341467942775073933432294783587366798817453573626416555 prime948 (by decide +kernel)
    have prime954 := elliptic 1018781166778162232432043627752234849632769641361611705123498165401466240866939755519832350753736989079229203350728440010539803681706935181593824889542878338929986118232761 0 126019803294071797375298993820471626900371703780455020365214929485448780317668531656664492376068878096039290414853412094805490331302861963924613732116600735021493351112110 513043581792850366633339130489618549881394856299477888349953820138139654602467339573157292220255134172692898790240264084979714441715345140113530913128261693160528610105839 prime947 (by decide +kernel)
    have prime955 := elliptic 51957839505686273854034225015363977331271251709442196961298406435474778284213927531511448720204783098133401799719653952502526826527487941491399782747446089754435624717213819 14923322552430407960127173879006374650482283965534429165615283843351950180486946043720906635125518176644591310701794645176439550107838358944176629639922562468339924836689687 42255296025275495700537308678635160102565520861350544207005588432873163779581378497520645948352433129208267576869419748580038804356424177919287539770338359965701695609821260 9728979974640443375056687393329086048122954653220150933244379099952804298487197471040857129272918683340694990106349978190931942622914100672635505027857865780452706001888642 prime954 (by decide +kernel)
    have prime956 := elliptic 1506777345664901941766992525445555342606866299573823711877653786628768570242203898413834455769684453229450434259836666372336637058017241622679542750133054610711957320112525153 1506777345664901941766992525445555342606866299573823711877653786628768570242203898413834455769684453229450434259836666372336637058017241622679542750132989608999975263017357153 1065145689271498776196718721842561846294769660445425783114698612719310318770619512366816747321333891532762553895187698566963856091161070870251212329556404009113164852550656986 102174461610865858321657635188528653616630879121548542172516751923005351158280809356103290613626747255253543422809475952955914193535194635194389355725034288021721037787683619 prime955 (by decide +kernel)
    have prime957 := elliptic 122471528807017225873992015816611751144073698709910152541500042128639834382233111001752987653122082909298299457646309889078603763350898344806916313006005116206601931210130000667 0 5167798474233522722736360350759026445553976110573409937669696078212896898797500389721704027687571929321719786070816895655500592232698429086813786006605858564196879517466824912 43679014486380756255352171749809314814500253935941213608737806755612426724342067901801398683393922870074257571626585141823332923579146871764358600729174369310303840011235853674 prime950 (by decide +kernel)
    have prime958 := elliptic 1366135224169086800736364095527854666369957567846945786831513606605022184362465626165559845832903971573871899034120908932221856785407797575266062744806144870731863952244523313023 587604984707530278209415361849692907021687730445577655206730228644054445515237314727642816309213168707897311233083357000830484133724338526941543437148258948411566277045404932565 987430277112555213366527981802882593211224177276196903830414480061155535879697224650396566007745830857977128817728229134635976499907665635887124060991354969033910625908296934612 239600888950061031615428496974619064375846100890991681509468021092454692499499450849967959014951255393954962529619437982818844657072984008092281008173966859620631791571990525299 prime953 (by decide +kernel)
    have prime959 := elliptic 511125832770622135627503262700791544875655924434256296685142500775203000057372889373582560701231056943407976334172166520333547678021932181945694967215895096784487171265320475973052411 479134339002218438359714779329108367955572892952597765865549941406289945350687274408879021958481904857953791605075788891663500263149078548642412635519008317753801502344583265975936726 77829362491714836878939869386355465000234742992636746890357607035892487691302197946735646380876745128249719511532791084256561868400605607769333014018597852698411450662195482605441136 65069282139693847353273207928807719782632420974538369012346316545069406280225315432518474751073006901845533655865336448339717018854073521158786781321072124819502119986389772035318512 prime958 (by decide +kernel)
    have prime960 := elliptic 70245419690524515792550107176312359782190342648298051220224166879739976934444370232047310279536879031582510312319525473505725436003612210481097234787393992459314165427716726195803575107 70245419690524515792550107176312359782190342648298051220224166879739976934444370232047310279536879031582510312319525473505725436003612210481097234787393992459314165427716726195653047107 68403427323151675430733619366022349151638789209863498337270476458898876861770150715216046484111154645877235590568867600139651130974980958916116416070528132192395860609888821184016846725 10556655620150648910849367639906205192197508751130475687989812466088538135978161425425968473626880680651728403508892722018757253511709721156678063499534618724857424770715483357433012682 prime952 (by decide +kernel)
    exact ⟨prime931, prime949, prime956, prime957, prime959, prime960⟩

  have block31 :
      Nat.Prime 244744968323758644854013330430364716557951671428336609328867890146354554644750998278757382134860424650694691801266133567857974264617118986588682330370234652381790426976604119110483188087329008844496095167785467699044871911243681844427 ∧ Nat.Prime 501987737132917298592872403960059736108330941465950207276600475182502243299801416141307798515251942619742446638966768263933719070417960300205895427669848569654036229483687262248508511547996481686020301932301806378639507070692162565613 ∧ Nat.Prime 21658755209385756224364501333980208475647733733446951317218953374753704835508008262371135234074958650251396690538493403874443104038642008430447854406255128209372419745736767076271502599122187618770931543317703900697464719451860499281261 ∧ Nat.Prime 798130676615423353639969634945632066481223678336917996797533616160540606553259221108632928365875695203363122176814448713353410006308286419910609764428681718823833221372557687043702684272951798044359677147968942196080114160892349318259868569 := by
    have prime956 := block30.2.2.1
    have prime957 := block30.2.2.2.1
    have prime959 := block30.2.2.2.2.1
    have prime960 := block30.2.2.2.2.2
    have prime961 := elliptic 549959674577441461984578702273387145755815000723354897595579659556313909153001804722679624553009354743516940385254617981140738991953737984145060252517595313670134765991082645035014310197 322418732816855130303224441141391931496508991035218643187226016580563807883555267758153795899329303794858433039404389783221604441679726422397092172820318477778876509617283870700795149359 102204093948833619259507176016030860588605478594847690089358570840668264914180046892597328083957267736054183372261462449067547837801418206272827237441453561175537675539309507207746911891 472406254970188917844037208765674455527722035240816413642805792001738572448377303602597746562946548031857081932318123649303643420996852077408389534191366092559440844091896247644357552493 prime956 (by decide +kernel)
    have prime962 := elliptic 15734974010677491537531224007493968591210636753218763473330213381061754833315538931978597502620775935525275017675416597075875440289501860943332431849134998646545413543773158273623687523949 15734974010677491537531224007493968591210636753218763473330213381061754833315538931978597502620775935525275017675416597075875440289501860943332431849134998646545413543773158273623635856074 14865833421404572672640704269195533050474580896705071888751541607081138132831063637436718839314504847440967519788760297899623805852927193464955592054749958047309299944817170664336505072537 10645357343215086794862102639062204376714853764439635661719441700060476448473799209496879646505544137213157290528727512773852723713106961502931830721641782912914940337778597610132731503515 prime960 (by decide +kernel)
    have prime963 := elliptic 91907069367983878073588244176017430058726318740296927475845528491891577049316391356932000987370382249756125331154773086577927955588405140066795318778196571126676615582592193895446308116393 72409636425319872760858525299101354570768461536344537764364258426202118363684681143018539855257897272964349383087340343576305052199073326002153009912068951026061939872300820900898383795122 15011221130110337273844550873181170377882274181850273884855828145987587243719517341105059862346342684840166775607724534869749900224762704699046102762008357208887608516701957792682838740094 1480809083332245544963255222026612007473993332460416682931785278098657888266979314580978764386334942560959326199906180003601185599110030734906184679154834011974810954455748279229443230620 prime959 (by decide +kernel)
    have prime964 := elliptic 10369347873036466923233076620938525301607809620371165128924610618119696435154940156173895754226985070071171202095036596066886328683429949019613802128317980209094070179624663309208651610337431 1749098316874103646936229428794353392857827240109622771838098226156115535168990261782088271233568442519574863818093400461179168238894643611617183261843497110982983135713230745552826725773042 3465942958257122729769166342219629814448814310747319909525388390634527963522103136933146331250074924700557837026455467183344367129657634496590435519757709096497722548616723364730244824309111 9220158749948853223180183599503249515443286252557293286472116896887565691775743842894992330701336345567208268236114984311789953874152150777508611104397325944185233744810292352390156530050133 prime962 (by decide +kernel)
    have prime965 := elliptic 16590696534030977734331855485677962404481040153723440160229731421242299922634397702187937090236147413490339656134716853350817332613571583298947124867526831414577041466722470762618216506749653217 594324784440478571580169189628306258988466716434149098481085903160915071145456760358888617335354959776715842623343315236289868097905457250192844056175876596337100929450490754144195412876250135 15469540494061229109442732111902512778825923919468770998298888837890667609891109649491209937165990598098167616616638230678043403576488967245005888558513614633290702180725566866011394556509022916 15157133497441734780724284657530895933379692696828790116918980866448835458446642346743054998617175852611304640296143435625050088022959318472839638086277210604182825208330832657936408831059525564 prime963 (by decide +kernel)
    have prime966 := elliptic 312624104412623261735764091186358759178320675012623802797624735177711059363529970499184435922534180499492692288670734213412333184236350014295983782897624314588938319249909391578641922568888784533 0 9638216861036003396486487930098090323636719587052457303513360613401867360245527495613131741914707861371104083533047792093956673900520403100537732702439748318106288025478289754887756264539909513 118523079015402284985242830208987411830582741909337632031698683584631803864668986517270137547122223019234946585810692440164090687231516260466216590693990184580601189683157302321036060083182458033 prime957 (by decide +kernel)
    have prime967 := elliptic 20267834028506220919949062465596853107794910213690896020509883592681195574885929634796091076150277101866738175059668467898273678888490144684252372792393620027820200925271710948144000919798752299033 0 19153480597928582277715413874900018402487562165680436211934114722096180201475844014282602599553761612942592505321288759760344490618788821278625762675365322736843263602058055057857306219950470207090 3680662273701344177476626752317832509285165361948929837844233156964999512493778093937883012481152237479132276135486043869032762477990745317260210962113016424577291805023481858607164299041055261321 prime964 (by decide +kernel)
    have prime968 := elliptic 126877795082311075403095635345197263514750934546196664844647025142153034613398127076309805030948331021203184884968724012320913571008595903258371433519261110022862869336718663316227596634670633129828023 71225730833396416200132466316010614781662594632079186290090249991204178734313025840196288098572060855085774526909148987628733001665351481102942117269381222827302572146737395976637869760494755036082122 108534429155620148020301209687102679803606938736230755729138660305504775602044856558642678516638160561296689463226488040001459855065794304115718897271350231484518884172131533345439305371412421123648740 99326016032017342471186151229647754021981048149665054968709097443909497850395910755869031543471780046653067322976169006193664506758373099187767341295525044950857734809554531428827622433493717653626083 prime961 (by decide +kernel)
    have prime969 := elliptic 167493179600767284523659389563152339900111684489691096805885746482879377515169617510603630982548637919695738753896917218763191405450708072281057990051797668369646301264013959171705531771150731832315167997 19480761422033661517950433069419148270431682943845890135466588732818525676206972444514724534616999386325200212871609192363103112242018898847074871582526875137594106733044154495316505210047749352285007957 14047239581276167754532413619305520088106889099392886720891443809566894682432227112721606109581112406897691048264463468817710776870953865894696460372898682249973667883081713151852781894047697713263241250 94147724589059345018251331836688732522266271210344674387124364674616532017285676107356068428846131208903799291251921976650445077456683590493694331800450944267117532978273091455372355685929248758935977330 prime966 (by decide +kernel)
    have prime970 := elliptic 607871516239352362256231188938840089499171727410828221270703897456055188832790426822600275903273453922481328904731578948891314618830366511979130743721965410825071761730312152830377075569113975292138443761 0 400114228305920088658351959270503442159273548155369199956477800884006288130772831377725785391856649019646513095445655177806146267422613172441384538296885454464920960708021864735131530182966287812730460532 564646272774815162930843782504245733623814703311938555927076283314747306728061614106001284016583384529263569438487419647833078704053946741226272478293360595009776719115071065479742238287675238593771340856 prime968 (by decide +kernel)
    have prime971 := elliptic 8549128171796267082848505276482863218280879639814722369677882538358221641156073693212164258676198172591460208409876296971514336779588344841930413619308303916462579295132213147766577207095463276429441475851 8549128171796267082848505276482863218280879639814722369677882538358221641156073693212164258676198172591460208409876296971514336779588344841930413619308303916462579295132213147766577207095463276429290947851 2098420197414603039157429872433310506719418655961130424050771005290842268279583879394238059508122832424624127432904329531542455289923759561330583505374424411298438072875928029906430613704235557566607334805 3000566423579850039578415701234513566005015756516562147493760703990510420201261868836523502021397467000462410543604679268874164206196688487188164235995972763547261118289935427206401702439773368827473717618 prime967 (by decide +kernel)
    have prime972 := elliptic 20346938026390879167620557724806559956275593015815963421334777298077682261688034663604292151455578771852520204462574614219183345396122738543003427739180417665545618592555589068385249997031181314510609857177 1 15247529743762149824548118353481177271818452756816589552511264878884255316724458045571671239311789862999537604007229436937827970844122779039477138131917626418657263877457232065950057946067877033313902803473 675902596926699689096066961774035489419531678397901865908459258728684656488840598598014430046081273614480500298240078322637506508660462200764152193825138310547671833493507535528273756543177485859158485243 prime965 (by decide +kernel)
    have prime973 := elliptic 204140829218779690688737055652984216041313024727681561006251820631613386131516051779941863155553821817995508389246868281630496965735952415020800796141134248754577024580145141569626053734115415581249516834062791 0 75922294891883732827066062089198527779979799355409888986741196399277033986049753748992225112949587539302217485628555629460057185204531311047454846226846939564212267109635365718586767722464713698785865476817723 158508707150949548655883521763498416422142744412691968265070226816358752563025211189996698512175361494965768117426920918855097509893632502595324109977462435683117124655048976836964705251459301596271690827232866 prime972 (by decide +kernel)
    have prime974 := elliptic 27722206681506194742125233055761163063252580073627457665220421126345995309890013074912525453421163288800372537690827973650016446626635168103799670191446307726138901898180660732735397008340166068494010749721019287 0 16762102408535196362101758191499668321630186072952107085932432777855629049126978248877699607716868304423868809690903207814791651403818844432586730416519340494438222146913047113280902412919127428962095531370784518 18275959907004158972660883537848439058060796884197232200981071778806496189647027940122503330806726165424825515759877763132018263145586522651443287996620366179300598255091924666767392223268349805692539275526578165 prime969 (by decide +kernel)
    have prime975 := elliptic 516546949382304822447020543124237856221597958291690218619755468715799679080648737266092056259695996043254338685255943623860840307019568989418694351602630714233230481342666483354842695168837419163563243121109803997 0 164525795205365120710576160183387277463367363975949325272607537602411614175865801814084540763993005396117445632442018896474814195765733865126972147992266821998545614351361537519571436716357228050600027050497013368 467323902786199549070668838061318224886248427609460240008364067636157855842364928040044593884373408621805605207157391865931809312368168086909669393314761790376976713026921028921080795415845595980268629630777456088 prime970 (by decide +kernel)
    have prime976 := elliptic 2530788521355554176254628161276617107834945248796608997461961850520087471968993677824333939021867656670964238911788759471337945788885525486851898846307239146736452518215379312158970173869181049626049425227012947723 2367519388735620043477161860494221111796697086069365114057515167214663921002420347333062579094332135060513633018825267434701141333674434422482540605163537093922922131945301896797008629993002130935080347218893875147 868722508760315047878038412119760298456616055230449015530069849911361581542033603116467386017740412432936986488808704974445989188349636743654960167018129502967668979484279850801548774379948747474778884740768170033 500844115530177549034797418446206441828305991449686145901348902893858899252186886413372364222968926889059166346429072042750972325428017567616898537212647205849272279667890427608390283804585840562610064492949735818 prime971 (by decide +kernel)
    have prime977 := elliptic 341954080491085792459927599548245460818697848389098924726278120289859387551389464070152941243918749380634373368889191534327739967094710943168698349848203712000478493881429567954980558065165925063018133519916751958931 158040679152636482842136630609259067966666904708162295266284022377352333981781110265539363663665740536733167489632910592048194132157380089448594787063709351931855630108021969807656516067940702165044511534421590266616 302397479662749550548387931632305966658893631743928659179263044058599358344179594307015302444493009434829833012495121519760720737753481330118648937131627343051174879997923842331158560044352870415816417679899859493167 170191742449725516373561885054516022072011887613964619020479449770463269247239389635851561782407273045438017732691437317943709293294669804707849522013040707820397714964269114596164908778215297086898238427631678234871 prime975 (by decide +kernel)
    have prime978 := elliptic 1184409027994399354487165979477456806466754376436813010812198146043400936881489041221788283462234063322011261777541376188004071395967226333981350982481949614217107115378215480128774720411011689473860655880348507525237 2348277955559424000 593388319940712298518206212482068736298431844743006525057018747839043363498018078030279587463746936517842658550563737354080105353714324796959038912853771807144251365119647140608461961717949994005457812026055448778005 508644151558252246120430929970557850079779045959273107307696439784114372088810941160203423293941479041266108721955863119014318031833801034170627918348430227361221500101909914366008712641671490037691653268951269688267 prime976 (by decide +kernel)
    have prime979 := elliptic 3656229821922815676312898638710368447075425947483961620218663176864824809646262019191897929872673437075321315328062126215622805313774813078809424967215058079024309835078344374061897402318235897923906646163847054539813 0 3236401134136170356534760219857210029597836404011953367967009425959145029209755354672620097731599625268900305853584281335915692982373477086807585163575459715763482352638165967755546778351872357175501295446191624595459 1779731649741616833594921137884609367245702892934138295712741725994944385329147747520634526722814812396413653716231745048470162613749732331947908004164281243227332191303768731072406764412420747687151702794977722238482 prime973 (by decide +kernel)
    have prime980 := elliptic 257562182008309671048989759997510663177370040626844433887082042864572403539752999992619407335704386234555199991931586020100018600128342345036502925501441473092479153621688791657198542518110992618775010673586231954178506791 223998898988031847001131695770683294504805193670761647706213472850706116502889502459974784930107770643962713591139755332550032379880906770745440185632669264197600884027611126444198350953186129737253342733268190370033725230 150933265996297008736831503541492203813079692851956827230602027782964165068947549032699907873178702725827909126638810574778147684757272130867548258533944518144339703734706773511738147391690177054553405521264609233551140242 207015245672931584221572143349355702988955694876498938336585237588587453250866554926509838430095259802815360860350628752745931332382519805940488516168171728050747824973593324840766062055397211577375539616059189146504969902 prime974 (by decide +kernel)
    have prime981 := elliptic 179281984619103681331759342444333492600505452877769352556662952399648308719964363765456191743738646034949824655366653401772140294191828587250963469855442958121703925580259192667700579968950621092962314339696806004033881094591 51946514411654820877961073034357955821632439871768340753830066285132850120838089373005908601401484991184350993607519910278572064518984683467834713481300954072964964304266847737652686589961563088106716984551575534454468728617 43193134751998768174841666971636533183301460661369483155275762737529569868607645958871543352637553840155506411991603193548518334491667026531777464680566136519011473414909078948428262289837334118632223456419153393207359166438 133416318614415861639510641046047487243699940409947659602564872713841103108664170935228448858910012326835678174015616759154015742315463968629275320508610570598366440547846312688283595138392898355968209393101151221471510292125 prime977 (by decide +kernel)
    have prime982 := elliptic 2137359589795442548004654959300224038547989492068771360611443125413580075106572257601699683759736851361566246181280285653714803989351906178077326000832983486183536510266314645346679817144036961362224825330334378997310621996109 2137359589795442548004654959300224038547989492068771360611443125413580075106572257601699683759736851361566246181280285653714803989351906178077326000832983486183536510266314645346679817144036961362224825330334378997307230901325 1942136167737594693915050654372591990246319227133992743405478880182331469948023301022050612509993983731912236291434827324301865867170262774606734084304516801090355116181573311471040235096173006823239202032408184968474506150166 816342862412263013150552118740636188254935237482526529670192547890227994818116838798868535278974556375507524517683813394999134865350753257826776638604020143120613171722012380738493769561653713345897654415073737382229442691964 prime979 (by decide +kernel)
    have prime983 := elliptic 4834903628317020418748253362459617321593774779158457794465349413946266181428907036028692276055199599904286281819850362198360543825974349020263975920874667127246247860943512063151478220890783787757660004832945118237541896084413 0 1617461414786470008564980562921447440341418769614017322049960909009971413973927150484075151471765122685401012186488760937004595788014537942033342992666058460681495807187570574851891176381189908998590205882686234522977856210011 4705443332205953797420588709885384179602988136780292649391882286612758791951412190268994634424638627667137041792040762028011800674281335357991854877501466496767524092806140895220754854866747552553356618455581605373895956162736 prime978 (by decide +kernel)
    have prime984 := elliptic 24174518141585102093741266812298086607968873895792288972326747069731330907144535180143461380275997999521431409099027793107126194068916704299735651945728678182047619561471297795484800494636518748298344376012124209560752326048721 13138441441812987212430870682698084676629819197056780556209787689933421820098265640797398002569655648033755762272250533365714297649943141998289067359718087101003937266453615894710269559959448501409142816698428100779695538141561 20160150168063818695970205052679646071902273787963743853881010968295808789957711765801670355848162530701937216801668063247133077399478173761097170967297240033127048475897130458877999189890891987433968708215433934973595424180862 18984122502276272883851935858651586394844102451013785077109206217718114105580165459285913325102428394340174578532456419811594258898105591463414887162199381683351100079232255673120558744685753252449682340045446647553405784279111 prime983 (by decide +kernel)
    have prime985 := elliptic 1640788723234036891548261502050540124279825904737345114598579340361581321405113857181455066838696088511860795245913092101761799097665602409377959964924357701377029080427158602325965507988592763480154394811357262125409001990828017 60482106961310033186834077333148220480428837772426983781294028608281955595305498605059208864690866788337290253708615928689815100488626485388081617682547850264168654686529014920321483879362194459627925951485096040081529735094230 969903139190711663774257167751594830243704900881345941886382327081421372292225767083407371372340827937469693540967341948259915394148386930980025560877621454149068468095202543988783471329645326785266546648431423795394265305051489 564535831711802241203169860144340629334574041320248573447434861250462640711366515483836293797610411369472388398657498296133343508562155571114577166216054613693882954131427066027971270223542097474072554985457713066185606350636983 prime981 (by decide +kernel)
    have prime986 := elliptic 1822114384379234468687920293471029276264429967093148381134541977291874344235455167339786262897776595058456318355720131419860463291982752609556179436652411519282971555732292710045462724810813714805996145399539484236141308399815489 1005940281497173414261218496006313789078736760889906812856822165905719875186955025132786809760036044584463565336733086635479208020262254505961451476089351601902670215697066246609117758071924987715716175450879880876643204573042627 1744823247864243072609143850254476984076543866706572051093729645209276078774252411646687004084702171761207247006782287484650619127515425683144386835184523800038970313049492718737354509009533870195651887685352481879079439766630830 70572966083681746996332880802284328358136108969084078767613233351166071721583837410398986138523626979204814378935696588914835147990906888292231862307184951012893113594626619924829874544765387964863619242957168294756784809038312 prime980 (by decide +kernel)
    have prime987 := elliptic 3280965602175930056162564731765096314433535565136929459324186112303936230717656314649070578531058448495048670842920046968035718648051158966689083833291957547365371834550855146081910248109339732854106177548570006929247466215645068613 3280965602175930056162564731765096314433535565136929459324186112303936230717656314649070578531058448495048670842920046968035718648051158966689083833291957547365371834550855146081910248109339732854106177548570006929247466215645068612 2113470401932162707390081563249623921292824544753511204506399193939066628555487753187794819094970200846754960529077791448211130690687868523989729630471965965612737990040499209004428371474216418471835126740866266336507128786195541799 2959212909128481884108485232786992912910977102042130426921963734315247799861573815116742838582570965865768011375426371600604271911554572150128765927448271078499249288329866945554807493639711851826874204343936501294968630798128895714 prime984 (by decide +kernel)
    have prime988 := elliptic 244744968323758644854013330430364716557951671428336609328867890146354554644750998278757382134860424650694691801266133567857974264617118986588682330370234652381790426976604119110483188087329008844496095167785467699044871911243681844427 43340588620634093343059005041875855649638632376575620015909252261612849961706111294647359336222430762769190417413527462323741423516617717652318709191389390641112497911685825494807869480968051714615125844951526965263908513604069733305 92683124720486146002675370030196216299526478857690710802146739576912686163311074704720792328197335088569776172662478796294673509156045134245794491443039275701704364507648246318585892072372295841950839639477394940596862919834466740968 47660566067614069642874430039554724425861354776468514974197396195341505205450514087733815432157769799062299091368154188898938879426246770984441474362685976264458477442151138470855363882381093930681782445353475688568746525770882919969 prime985 (by decide +kernel)
    have prime989 := elliptic 501987737132917298592872403960059736108330941465950207276600475182502243299801416141307798515251942619742446638966768263933719070417960300205895427669848569654036229483687262248508511547996481686020301932301806378639507070692162565613 267923266186056744636925988521526754196794004795117914259532448470356501329631217944214060392034391616250477852641151458100257636605776382204946255677080062808948235996336065453477706240070444026206481027746452250067527935903164146387 481041640305318018578953704118191714413861810370319310101534389953542093879821509621580185840797754693334400508360019254498721320324874779269705584992428547372795771137051255393612882896081481834910181206380538497157629662665623047133 93048550420399964332770216008313404226498272141830173825625622245322290082256910787223088877515928654872786027848447591188334400469228313960866883534355946687166310995254985003650593289390000133824488275221309483348506065693258128673 prime987 (by decide +kernel)
    have prime990 := elliptic 21658755209385756224364501333980208475647733733446951317218953374753704835508008262371135234074958650251396690538493403874443104038642008430447854406255128209372419745736767076271502599122187618770931543317703900697464719451860499281261 0 8391543094676743613942945002255543653049552810018751175109869529668183651527808049535269748386073016096435938941878956189563629477399876141506294195475694928664070121038039819265413379587662102975430949572985200529171045112842132654896 11541760476507090759234362807098741384907712784014041364103365899369183311512274578966845399083485580704756385845589242772203127364017729044493178674368253680113212354193096469126707169608657771597680313068610453616317897952273445223461 prime982 (by decide +kernel)
    have prime991 := elliptic 246032884283422735400730466999270057484964142520628235757562767003865785004087306137063171506126909742097140005183245595557058960743857336128334212490992761901680265774475864219536536099547440131233952838721317588425078895459179033905627 0 73867779709118370905141213436975511147071034453016018574725479775560464282043117644230923510576580247010488302101511330561869547902530850195273596758541982414595653030348613739597884379479839694361078097054530556255824052686605915992753 142748910908945751207876252196603962884427496266454918401312795758101003093471488003848811667778507735810658695478955986516866148417238929959905432579855619301901321461939335837218273700216890134735670961473184512627558945314969556088199 prime986 (by decide +kernel)
    have prime992 := elliptic 798130676615423353639969634945632066481223678336917996797533616160540606553259221108632928365875695203363122176814448713353410006308286419910609764428681718823833221372557687043702684272951798044359677147968942196080114160892349318259868569 126088606055095683785572612048755843823006895473459164196175910451423593017105910353243214790324769204456487375570787056907308739145115366406584133020315006789170084234516638368129928337509708943918616590316463241961635991004756243489134865 542252046575542013859319124027733784191911055908484383284578742564030813946388390818019484790453777943067848075965405963963192633573309173440798019010182784502583852308927494998847435075582705386405672791926359969140835451134188859488086138 334756449171362564138371376880213143627643731001245522177345540595880535754768404039163640840018860813857773435423747700488681095545928737707687085336575210245001361061472695484001592359320337665476182286890303478727233041885038419450865402 prime991 (by decide +kernel)
    exact ⟨prime988, prime989, prime990, prime992⟩

  have block32 :
      Nat.Prime 4354941999738491571720686029786050621638816037529838730562896032180265444829630312331687078101274494875925281711205260352364745375955281289497006224485486411563584501147376316570191809661834607294062966744057085797509621225901318467359823588741754756659705073094983300382582572901 ∧ Nat.Prime 1502480465295887547386826234060517504147780130109597357994948959301474106579048268206655152406870600730112270792078240375578049262824764659932104413859944577855210015755824403032504937503526209859422934234229482411295415619443086964481616039432366428627906881096981894374556767281677655244777 ∧ Nat.Prime 346583870412588707238251795024530361649651772496385378646529378848341851845037164006845463236605619358841345311268306778759617176374203081338272273837684699830188993941455770900289259997213279453945320885994131359435965824546438672388824163347878088293872224963305679811593338141740476187895825171 ∧ Nat.Prime 182631052535334274299402303344818051877009116330706806220474072570807758882620554157344925007500250600379409978999874582200504509541543044781895890599880842322965843502501362324540369577917828696576629800669892060589728788942307994430099636954168458163927947515140301530492395408928992778673735249781098069 := by
    have prime988 := block31.1
    have prime989 := block31.2.1
    have prime990 := block31.2.2.1
    have prime992 := block31.2.2.2
    have prime993 := elliptic 1250403255748258478345011391013345395716094963899359393445684616231280887563548333003210379333615512796313633738168301193617571607494157719537891209380093068015291920695689557019479374789555523190983475347423925824268261134406832910732562873 143211355597917571634438177788848096267190743899632704244106770570576052614554424039510472562790209076887039339697393131404875904773787745101880665413578646257401166377966563122792564385431350406065631000960457817868915514171878559807497801 701959941739708066176447022822561785533400845640227700115149060757479726477074271964978537912731131947428554347499329634740210717418245006879383605751462048844989798138317852755847719382987689287142707218765375753694384548068387821400988977 211118990690911979793512598533988159648203714094435329162869514233813195902974238848937371620667125325528264476105642929988152183359715002459688084410433013389835233521424830086115816676235985298732554305950450805084158659532163232895716285 prime990 (by decide +kernel)
    have prime994 := elliptic 1390716866707776742367665565379028694109242206856097773243239488455107864882635839306201951162624286872586869017526314132433906471935111602422541731644664368875551736953785597738429826288503556103480955595696607288368366311450078093755781267 79670267263022167336833717437943218386848759087070476172905018294391429203185663224800568665551246009541066538088691467716376226994553891602638999361993725344764983789188168825632954183435400900858728400676236586090439224616558165606543097 1215112957161177536645522600042543147748246900665027422011808983283264207240471035575689942796402571206529059474943970120594952203007988548730681812022747722395773427716526860077418927413066714418706172600562709488600068936975069757417878626 1254053287270709706834668811948833986164632883566726725811791382165100131270695757653440934884901796483192255579298573825435895241075365421984229193539707102035149851453201174192901349399291073191739151052723843367200199921694181174292023232 prime989 (by decide +kernel)
    have prime995 := elliptic 266684785992410957961149164744208676973222514991770605659327611961622145969407326439751698570943286960457282601570006826312807805434184225195140068047050645701452231298575915769142016978050038331947275175126081434803034467885174567441414101962441297 0 250709048631479394359306872760103480270231874421558678959186120106861572674837476699060129589587203662849440844069033520972090632027633934821052201399535804780782413610307543209103610173163228479336814627415628242588325725259449637426552923464395459 176851657505707046462898136546646777717007741433987578737186865432359123918312735025365076110113536210911360500111152196106068613911938181412937783059835212551278853661927250693704079274875547493842618796996814031302996126873228083120515515080712802 prime993 (by decide +kernel)
    have prime996 := elliptic 337242970941768723579860676958165526502117792404448870783054504392637331818488605996387037181760186957206236362416974107253710579078151881077230967995538080936925695657538490656139175584133111106019123868864960200826753700910875687843478562011442039 167210872456396866625624591731795525100514751705067525821740612356280306152299730623382030601343777971320983592231848750671197778718394704954175278543498035394706355704140809890581365284740327372407620601089267903993379101499888556587646226773676732 148738705133261241583066371106494222075216414859056955157368207101776009096437451155379294571889553187318341916531007658409982081214944706967816136664123367650401984205753806054796778292923285325603998235798144109229342106545970467136826348960118701 332093071779893131457073535443080417998694227342568554974426139316106280881102466795235859508081139734477482233710073166704581730143169427210369013296615502309199998175538322528945913597213575111111108943170097166538753672350826514278162231301752 prime992 (by decide +kernel)
    have prime997 := elliptic 36498613376276805035887937561459210172311741993877755277354103760170975088769553628156946386856274068992135096038835604641110840098429782827202737016125317215724693876584541131991411872778399476471177955454850830004846888319595060273257566859354040163 4408492771502220312522440236910404070891352379793873786716380837039990956724201368034361892822951871184307188320935130037222559478110916536364310814047162866141688873638786815447293103616384205442642984983028100569480252514444053101821554209973318132 24624812533413651833370026034861006812422144220196579483267984204083535162093508491126791867783830383984025553820922684341417290505969639437223066246407586988234776624491330723479528067555879687765874680517815703730796676991469347820061283545707433732 23869441566262301646722692001855800277168457360884949717327547459048990101376464268574968234993256701446920520889007457921082674120960319207108797469297679717822075487299632480595381813705033078981841762021737924794848020456779356380745766765839159672 prime988 (by decide +kernel)
    have prime998 := elliptic 3879401301847126560726771723385099569040349970971793892472534520831724208359199495866701853872878318928357776848336597926695536059092547868665079343705018906789693825779798017940360829720971777301937770161447787161444838417397017376233772866577937578299 1367477893620439745459788471863825482773281645750585301889377554658082012528791047620771432609761848753884300470289119982174533875750698938034219911398253957686581785378102144107421072338455367071910443523537445726079792053618774334459383726625196454602 1062381616956903779961332779340098137990810736885412474487680804043228231231389852195981228461702351592420103501463157333663548523651854032550859946369853113528811267561197826884942249223704136174935344023505778408646009479966109346182638397131739269597 3273137764437240327569530846165427352569645914949130534944191092488542164612632738856787812145881205824988061938636715823477478643413202433904740658388680988510445962437395173978903207901685498847378690274371550718722221874564944817983184706479675202338 prime994 (by decide +kernel)
    have prime999 := elliptic 13819615977113191797958393350645546584383084118109909991685693723128576981761171168443577238240938475838768079953568480327682361613291334673522947267144122549803903273040449166806692569513665198580960587024328229191429366586103291194222871133444614884201649 9169415374034621806623631240918342208277350174323590427940659310556308458116482406141494106456452519283785606982570388397706078996473687620597570754120052275391251759568865393538192861537392135792208800022587701258060013411600486325780080740839463340793265 11831416071125818249616096037741538691543950996749135259940751981332902534258984281511713812173417595524840999723580995506153051581854305950935654062062945387991540333794089141512344934035481121713831443081976747252938024003539032868225549090822594365843623 8699678824328393335660270830036368268199378819408249747123219929714865806585546998101479154609953474102100752339955675992859941349094370094351993496234868822722604226566821767473654187560233781237238855187654150869243309060387987184660677282113044328626103 prime997 (by decide +kernel)
    have prime1000 := elliptic 920348781760091351330318748166355044664628585312514616089384263642322880960064962784586288260325302565264105708146785458619219637018951617177521390198923371664522265724275297886527843876918529832582697351541878369279403468202635426860000007747678038530898901 2348277955559424000 178346162722353438483524813601887260434026291764705591894560176785881276221373717643075308897958983346983472234358735548844903504216453140788074761806749973092934675373857711460712621459683363014839125479856191735638088851942928786945802568632877458120577663 214230391675846815523961483283868158151789896501023335922420090108795801851237590021913187367608495930052012259221502467001363561912086149779777857808647166675681681343132333016594965470052167678587683645675878178657073249780333651566277599527461995025981256 prime996 (by decide +kernel)
    have prime1001 := elliptic 1168223511031734456864456402921571958722965788508591153809716682930661269484247540187819262766009212570491019131223841416655460252968420885309237308406046741990183933781898279169601453708895216540246860481125230651454165919877291705784365543869489145557131539 1168223511031734456864456402921571958722965788508591153809716682930661269484247540187819262766009212570491019131223841416655460252968420885309237308406046741990183933781898279169601453708895216540246860481125230651454165919877291705784365543869486792697291027 1046270446307509974474732637572000520890906169302917675008603374905077329768249548178119931159869153551713283847615460715923203126503501553969324902824438031860802575621517453205372049890467776566778525830047394641704751951728490656017458776079036016449692238 407364468098527475960586091831040412788973096559788502809251318482839233266314289138853775548414482760558292582693816683772033124452350826049451949381018372374826685271998111857315748754777610942697581454957814100101588185258259528719636378273206469235942831 prime998 (by decide +kernel)
    have prime1002 := elliptic 3629855595261800289646777142768104296157295140472557645856531535805321442506496213222408320898722993317401632912930921848794202248456931606137115300850480364365707674427739774515868467717317717811931077961931421547720885511924771176378130363046970474289548503487 27325991648164555513517020962003187067355765363730803804168330584805664409751616396172295334584325195514355903402862990260719803770816902779410976315320176273326063818493108727303579021983660201172409605082237425786039264720232127782596176316693329598324403257 1590081396611775618846969910055265297314800292162379432075688662934708402245917910111381436219367390482264512768709325251379839483650925842999997018265774914956926171491033582976927178625606258797257057494113751781773332054221131697776594543950873853734291014350 1034780158639704787807565444654833076834157333817485535291613424606838330483708566520205056442963957608555713170852608039928888676746643628009702017250630399726736631951348889442769055054297481640320694289470549509816001905120942134312023512832640029601183858765 prime1000 (by decide +kernel)
    have prime1003 := elliptic 40458918416733411837194285650315944253771456265418727162799441843002484956461086564755582499403560302660012651812770133611632978248431258216630361478858405356564397393901066631654984003000803786130504249596864498269225482277210404829779684999065397117823828827089 11582587055523172157581787180985438908254743929469916438292057728183934534257805719565719203829059955254570128166079289167245806434331971490347543180596378168962090749551873037887164479373060088813388351014260199123543840857360193485146125277169099972641184814063 13536346188051427523936817070030731860823706766962172130585591502494961453297557506417893330664051139957374737275010228257245425498156353910648493169372925095628615028779088570146344411719240464183659603420676766230666704282247980282087740929410583248157821959047 36660582850157774711059267354371970677889672148544309513160200907048676309587684780109784731009662566016520557868780643315777507845693257801603364496987461966941171983590218976527347397319896108626581626246148470649394683487372316516410648572023022089007628782768 prime995 (by decide +kernel)
    have prime1004 := elliptic 381680090359799675460917639642947819715486188611440415175659511259151968529129911612144827097772534060479224906407140905427287066654759962846578848913166537102528606731540330192504572868371437248478426004249929066451061275957349415508425394410593513366828639613091 315337049602777067820420576745204225950889895424433045010835476515908915606387873496860440624369745316417714798449687332298814124371026134326388624231995158104439571109307394515742347940357870453909217458370990707804847738135805536190692718640010746214581172878384 86503133923872552975281684537150284432392792564562735519989051774147905513506973278101340218142013347559381932201208786823493752076168624811803378767587406708024782946356916972300404636089048891989747718155818451039411882978815192763806658409322883338755403775518 302942320042897386453605807495561232725410947323487067777684588982790154321037258459286732296520639385834674716788452087023037769702222395335470315199146356309862621689587757333655198490726141064200595350669695993930885198978328683653754064604142349780216102507194 prime999 (by decide +kernel)
    have prime1005 := elliptic 3435120813238197079148258756786530377439375697502963736580935601332367716762169204509303443879952806544313024157664268148845583599890645519874340955432438554280429064136876578243983160496357174842228051110349650524609008158035304506241767328874076959220969262828399 2740019791456309609230135337284138194649808582547764751039936747678735242390421132969637744483717424751156569075155126981649893312279341489941273705720889283469194194450985642147296489577050972428672370478881000181269801814464024066443408849609306647364536271248116 2550347096279665781654066647745568622275980116593970304628100486433390252606180522338787882989492783754742744604204153464475685943987490695840417841988763101297900853150725580405654014206881781260590431363231866618800511896927592151500333296707069129587532322780720 3234095443429377970672480795340600525488555730678098206773160979435950092435260820366884931938458472424642124789487065152068869871088253511366087678772332637791814687357507572059451841043951108610555734496480066014168702543489333373868098104610247733205322448665499 prime1004 (by decide +kernel)
    have prime1006 := elliptic 101222130318004892159837976107735914093045755750204667848409781271980028349308548185116905781114712966243704082829885470603495173481684853736171769053129898732081254554236143325529606058872865294697604149517334920682321126308587519586814916453203278872967849839360627 67658011028285750876807874430074426009121981857043553061133599341951809476980036092562963171521477078586201286900148847536021575408168089798773108182896841178562534641132185459769884347668777760357616911544129424920498749945117140291509552704005800524814378538158926 46570226455845016595660298401775204677529563019808009996618560790737775146643257897573247850169621628962886796266943232713278319565528373930843686335807629224219492409219825589940919336183618800422414421776486449122542289058873918170581883402648943335686190242997410 38440558778287353720590165492268481269763876562808347460504266761109512418226180076792387428085677054564533150743063186566074009546282769424327523938142091383981899407905577694849339040008041052820579888070375755762458335381807276274171250566890166403092364480159186 prime1001 (by decide +kernel)
    have prime1007 := elliptic 1619554085088078274557407617723774625488732092003274685574556500351680453588936770961870492497835407459899265325278167529655922775706997170571911827009041083344840110198124544434557545152408665902792621598076536328217011344411020394942174156622911545429394557468763397 0 496595945418792531555732320432251632008948188880510727877336919542145681502416080944107970960182270609921595601452572271310773107905920057599757448065627107521419674412004474139035562645298778965413044138390431418187531602192052795476620070768364216721228394693394823 360866527756663938511368303781790531247215799891148356775738310000786833803653777610686564345003521154378810660559489190575827277513839024287323626128058289476026179484966954233083309034720756505849910913527689251696451104625831079272706714656561526247432520804020428 prime1006 (by decide +kernel)
    have prime1008 := elliptic 4265782151541943252342736623425994226875144501671030357970602673694568884865979133941446704158676322371814303619545966943935242355035265773310560240926241023988079125169870522010410560971612997968081679438947764416234368547619809534522039895169054194198197503442323639718713 0 3520626212560774197612356153772394137379567590932529034656803458733768401080876448466163498444457081854986630481516542300218799321288210071350377129874312151328164387095149979258229291134448001533873515924565267686852023082885821407197571789892023048073629847511830870724395 3440271105427586895275459765002368461540238809228202915058720615973282407121114645475320365066863712220285975992352941658686214780166163896540442166421454585352525294493222235660630179542261279570771574484419497820503667728746824505216616522594823902012386707077962701755227 prime1005 (by decide +kernel)
    have prime1009 := elliptic 36221155763344962836189084684493733961331559298105651827823674497473762765566823410836441863241686862698160903180561417529149855079806385067472105952029875481985237006171581631341546169853327561592836674784353823187861633859393793333881492211971022715625554629540913657130657 0 30875646926639457694437032197989317010408871083819505695519736404008386369486926047645662038599080571572055237178101544160574485979710482193938200433612037343184028584868391353862944023098926507580714533968890878944552897526409793627669456337871719051643882119806747554215372 10268206754139978830515370510137237817516299029219746194297299205526234645577018342841296211788244926372712741080622081766587507634930137679600857248320384843316457282494266401119330447370967152802890833351588757687744504986524955981333571287598497261662416950124043626171442 prime1002 (by decide +kernel)
    have prime1010 := elliptic 2415705835194776955626115699695127758917058162328277003567126021186620451243702902918752663126260299515021859948798559572332754525621761457838114738598692667654113010411734628023160781787422785354463085061529936870568908759068730833575107558458753768878805891466320579043476273 2415705835194776955626115699695127758917058162328277003567126021186620451243702902918752663126260299515021859948798559572332754525621761457838114738598692667654113010411734628023160781787422785354463085061529936870568908759068730833575107558458753768878805891466320578892948273 757887897257800324058424591212578577480499715919284850562170610387409565426661894385392580799223770290788382929225416499124076904822450467410337170124770849361074622541914258862586726243294305174323066025220269127419877120619131931257905395132141684308710840179262500220882748 998661511863919356408472535180905037868945161306265912179769781575890340707406825613772245542812719512835867508943336285649885039495208353782742043588966064923696524198034147174828111580669258292707850909835901782763317388940899871391645224048550819227548265989452395428525094 prime1003 (by decide +kernel)
    have prime1011 := elliptic 227928772514959487799055692408514843861716860438906495605232090524257870509137252687631214087659922951749105805310460296659916349894634492078773907313828349790309435416746615787671344891307231409307033892254498329888131351845035449502237766711620764663684753679460084840885521593 114335136912860661191507927844432169213818065948007312872383011075065905424852489546517301199824589635460553067081449304450414499521556842508061099571462251156821295288149252996820976936778366453731036312862795920747420418580837581439093411958811260895255946150824179721300385561 109941264928729296781559942607084580118406845535796341289302126923320698561484890712707897076894068815038840749411202629221763314543912947354047173043368183724719746150998304582292625574603728699735654432267557697407932558945008370413672980935881426390495726772357507174574427335 150991946758347060392109387604493882177893797643887787837469777702627039444464302829679491896105712560907564243348040686866815010673587720594146825205520172124164604957426074498395611477437390728193219074078071880894291877352327328101692049198829898944546060470893334613990776482 prime1007 (by decide +kernel)
    have prime1012 := elliptic 4354941999738491571720686029786050621638816037529838730562896032180265444829630312331687078101274494875925281711205260352364745375955281289497006224485486411563584501147376316570191809661834607294062966744057085797509621225901318467359823588741754756659705073094983300382582572901 841184186901110034359627815877721546134889584998539326998332520579510152924494889604326155780713439013231721425612694219069218472848776991917310602174952474977888030117369703370096870201156332111072242636538462871307511281805683943449331240248342418409844645301181011172616802305 2448933754754822979384687609872617263514305255608187843868396507906718216007102189548987127364805136569998221302547827848213372255337263043057326984627010673856198858719113098440135930211799752605405549245806786695521067366634984145812428456294550066888519239252515463374808183465 626387601835424491726258970197391829569712761653302324065653740318304988417975613354296045331314902309921025954874434211092235746865387992159821134201856648922856288388692357204650088106636990381513582644043331597690318293289617688785189094773415269070092608630129072494914652981 prime1009 (by decide +kernel)
    have prime1013 := elliptic 23704592341555786731101792010485543761618553485646275542944137414522818532950274279513646265116631986981907003752287870852631300389041987175964394379020154990672859422199550533168279656835220460445288521778675878179085004176308707085446134415081199088462875011739516702959626195501 23704592341555786731101792010485543761618553485646275542944137414522818532950274279513646265116631986981907003752287870852631300389041987175964394379020154990672859422199550533168279656835220460445288521778675878179085004176308707085446134415081199088462875011739516702959626195500 7036160785881672865739141399342346284455416439019606893604430008425177286748485233960163500905666176203530889757362174550830275491625797648335627033565031400237658681756884804740039253062298828035036868010372440037680821663996724908041158232979994708297755365153149456306550110752 22356561893495691753807231624143555715267496649650977148897362827829497964819158083554290377096147094720705966230778032106365418532723361591856671408998615319612545522557729574392540579774122046998642509928636866694884791060436046920334031345571916400040451038812344642574174468453 prime1011 (by decide +kernel)
    have prime1014 := elliptic 6630167893278639640817880751955956302642859555233634949104060556949908873811209744181816871958040500468384629342962542285147539276818010893839409356787690020432050269337461949648634873569175442378206973848081421817053650385892685838970788904737242383927959082595682644851280060321562413 1 2218185378608862825475921910092021334586343393290247841908750306083317814347538546081979026723773581449545344583401716113105622834727863995977004050997529055624595831166581561801557605700386004162407783302840010503108538613425448091293420142757999818309411446129081713085658145484147065 3620235360700994678308201805632712600523081691436215204577233224490808781928538984791332588247879664727800544285445570058708339764415026279776047191316392730345477342653714963865082235391943505298177269996305219725462514409795463079915396291843204652913636753965096828361863590216719015 prime1008 (by decide +kernel)
    have prime1015 := elliptic 32077552153032463276048298086221258014641220566399738636498408576217983017977503110797735912527393854055643177524674744883068580943759786928245788026192532894319911206640010569873989408232128887757525291277487827796200967893813005247968838298789235786308314520565207474977452047188552233 19446744028185891486669632925052541356988040248326772002436981634691599756758286897132969308281903322634371083272195895544891591882294891356033716782365193627735787046583208818387422709644452595951802026323611172211065396290662140182048759917575155208348888455421904161194796976305552021 13603781138252559684586470259463536666384546869717422969966940974952129582387781038637339817530988167508728668185036491279922593268587977382167937918198231817582699267710055892845889524073955477518199442367598683101734102085985046169496884485552939137757788089557117028696535266437395908 20294159719839179050618838761021216003124032932253792714311334157130486260795574367675747675688593071696801363222879036306241248078389276203021569576560874119430652695775659729613489017353968085806164981481441810025162787636793233489776953295357695469124095336679076181883863666933922037 prime1013 (by decide +kernel)
    have prime1016 := elliptic 90810508271494239198040043376484188048404208541661804605751002641397082641330077864282278816795885123184571092696234144362996844497208839618212957727020005916295294342822810807164677510790428824324631595438267914494428266400501589320049053777201659042455465696104016700137316898542819157 88505771067533997429365660128429163950019113163275858427621986415664802536643571988407668232366780926999518205921074232132083087370124691915662244024903996285197425477861671464370544548675311524878838249341943743650195995493327372406835062969657420354145698454181521065840932913253438018 80921705328795835041616386069877983337335896939050265994904845031117651693962573828075639730148826373172966204371662000040740369197126979981539920275388290913095804094031805747202724962467790990206427477779946452539128994116799874187973702538707996878294118321630269999039347001324641551 49953474399317982423402258313178786071705740893290244688055294315205484635704888832244864201720511339725905441253111917359418814699673721127367935772840617787782327877079345926904883480734288819934539749353743827849611029274664509722673969076613682060222599563225836063644520618143781755 prime1010 (by decide +kernel)
    have prime1017 := elliptic 27276510712948323482324761413546804229072724210231174180614105131291925106859316887563994611235378618926934365116947898961096976584829296817255329321822618463107844829350715395979051125701055181859215914911639272430005434175341604514163065471179836523535037718679512110106253923959025794377 17398883233240465569873713186276282230457176501712208704948372157936203681726826705355281530665986927347240932836065135904676353843678635650415758430646963655624884069948114599753379504175562763536283098080880927180080351778345260769087040520417346459128549519372273578541201290771978773397 26228655309373203686798848178181634324820268233212111369845414725154606564039550338174403321853955634148326898393878206245046322678237186340066793554765413755626704986146124457885005675546423791514812916205163506998260350315641485500038205748402860751512677638473577870871071674006467431360 18249952672655374894427206005503885172460631726981435850192469192552352650977015104213785896540825174279714878563137080117193119208941230807669105122649456075398074354978516617016085608320908991894309005862401355643739178848972510207460140535741101430051322250377641007041120897962609250885 prime1014 (by decide +kernel)
    have prime1018 := elliptic 1502480465295887547386826234060517504147780130109597357994948959301474106579048268206655152406870600730112270792078240375578049262824764659932104413859944577855210015755824403032504937503526209859422934234229482411295415619443086964481616039432366428627906881096981894374556767281677655244777 0 432803798911559603915963058197554323908819965865549595008952837382897560431247368611383197409605964219289618125192042735149728316425266656812886721922812725013241327996220943881928009643848828018118362967790579565088270461962102191024261640269889162193617757065726711146048501458888197762925 766008577736571561893184156418896198991145776746119494791592350798233806493650932481467774100075720181704689014097159456700406631704834925953786355147429870210638181970522146229566489605663915930192594608448601117635259291707088788006735994343604030838345055998030897876033219730115474158963 prime1015 (by decide +kernel)
    have prime1019 := elliptic 40169665091862390732296221027414274646459408031569932620135533014411433918061794622953808905494392600700202284569808388822394202175962341369758028955585887013234706899929233009839175170412513896934771585020409463825018736782019784196672451990010396200920148920148127806919355903024297393818779 35433930726411539274336761826679228362109727058850469859469420063182534986381594243745392162201490461857192357174957082967335577757666011268081763526315069069477780584111957650311154516220783681898261424467783907995187416726519653448123069214535559538622913059441596246366679250901915753065528 16780656152855095656801506980435296253993937817845160329843519135396608551701685169881497227114039102355442290632845413163072026221887204929542039296433488237196862058600518125215693157964143120837533989190660432780539625807145052806663066980032340340667427243949551183465966866114408387882751 7273869742360443827775282734906008920973866620115297990230580152218238978945255562476385147225645297166505239768266836555194201953567133725154329856964646671433086803359400397165597296569953972700011936029321417749618418398455571592677996208039263215871751564430826124990604075460551941838110 prime1016 (by decide +kernel)
    have prime1020 := elliptic 346583870412588707238251795024530361649651772496385378646529378848341851845037164006845463236605619358841345311268306778759617176374203081338272273837684699830188993941455770900289259997213279453945320885994131359435965824546438672388824163347878088293872224963305679811593338141740476187895825171 346583870412588707238251795024530361649651772496385378646529378848341851845037164006845463236605619358841345311268306778759617176374203081338272273837684699830188993941455770900289259997213279453945320885994131359435965824546438672388824163347878088293872224963305679811593338141740476184504730387 132951195990610201171282334562744384300038843181358534840906870832935505291079742204794892527788598114269752405929906458260182860902756138404206587264928959255773898691160018619973626961309280005143443918646112335894791506242577704740513823640684232151922471071565377550379961922704617336866911532 331410504460382693165740726523390336496997299821590277138721875151752179872218354769959593343796244912119424754716922139111184775699813066611723085373780378705371255282508626891575016159138072802586496081742341271004377603671435919488048136367084974900167715337115662297009686767595396333154320727 prime1019 (by decide +kernel)
    have prime1021 := elliptic 879047448127567403963896831435193103980664303685932602504505351260425187946608950491767609050832969069006805129968096398804092799485995067610531339770450822468202748383716018965063511517144906975647512743041607710392642045223655537122620068588804127899717233833510999138828408326195564769162418277 540877268209551831995812444612639339705756549830826314499031628475115223478357295374274695037269745122511685520351337017011079144854482409170465845813696591429898275580720171291544450912975724203648833113473308237272023897813829864727945701606200938940980155656103796259626384883704773187254145880 672270666336592014236647492676831922727621561651387506995093573722542190959386237206768172753664097209030698543723802059442329846172031150974130913690187104669008410962038039185292235141999106478432198990169873907314932265216904179308758421230930402857558982977293058646643355681570471796990275633 424782541895837352244489230726251085030179233427509578497234332635461303637012848387024320674593716263400677877560524157781646572675227536949508168538198797237509510294736214568300801809934983326351315882212764070075108482141362964167106809947304440450059539790644399784257721055594958913645357399 prime1017 (by decide +kernel)
    have prime1022 := elliptic 1758094896255134807927793662870386207961328607371865205009010702520850375893217900983535218101665938138013610259936192797608185598971990135221062679494057765480540813269968539762190158678744735274843451229199972546242789556159943134757365137399968483246755299932907390229262214013382898807144730859 1621380686808419370755454704855711922864692084125071086937915320505617179878655818717403554130051425972949940605365593279272284103402152013688412024162943544420684901803852893998850005651620205741609159377084585585786079716039928043940973603161257192962686619713688481702586202331867258505990350827 1284159889651942872008646760744199982384183080775260782229962950252665244261679217107770772949713402209289163437729258485025502941145502611937180007759892252099359098033953024232868218592193574946928501817584745764127782396489281833269399992573282943251662000319028863913397625721446598793759645357 1071752883630678759955133316488015008298224246246848508679265474596707990171334631059465423631474676290169710543074968285571480525380478081985430510467430691471039061610851942120080913552891803430037185695801968543046881574785859768711002793711891501528633716770741830321145695085768382960072356993 prime1021 (by decide +kernel)
    have prime1023 := elliptic 302392322155883186963580510013706427769348520467960815261549840833586264653633478969168057513486541359738340964709025161188607923023182303258022780873841371713550992292746592756614863912682544024423048742439478323615748357600787805933228261336860960115041143374107575352073933373584231222826214098849 276382570508558462964260588716862811034194518662958918010683635181936284933729592860645684688320775082055556345389758648426636242196582677102863783452006881667861845617793972726261757166369920181176210439133414780524110351451272378044948205978121658693901170382427175404467359001066096962231307504023 246115069800529208662164601786769736442790606307999748590838350540836132962742909662261218632748305442454842131541213972413071212246503728098551892696792256090172779760185493369168130089168970000810159949823014223584318935810946230411640248009163638745190405044428817360887918333380130327468783384981 141234165036026772567997313003553227053366941455774001476464410485115498161085049545545436560771868431579274577948013657241982064701448164946555918717863255710396899937654000045819406670034023085949080671276853837329174419774360118562208270509954754688037765356355755315079282722804449524108034908033 prime1022 (by decide +kernel)
    have prime1024 := elliptic 182631052535334274299402303344818051877009116330706806220474072570807758882620554157344925007500250600379409978999874582200504509541543044781895890599880842322965843502501362324540369577917828696576629800669892060589728788942307994430099636954168458163927947515140301530492395408928992778673735249781098069 179145400850676618501320570534801129692729627503276384330136622503739275361673416157538601659157481999059008285953818980795825378985109119157830048553410298930824614068893474862253380772652486944682682201009395577569271722480051363256672371138093240635223455893506032534708080610439123680262999421275319851 40088033465016713230728014019745613072211519188845055381874376078480053151783578425222699686385954749595620245129039084425166779472073469220559842180038170790271130340798808876241820688804818508425223772550217792898817372179949277110909901747490500567509437641952662945578259137749418065523214179832098957 80991723667061875924558932497090615799321130247758619870082240126169380571335249569444709030780253154877560428425449223945175279069193324526700476120125804109022379168990737242596035783160994121057492586839538277658389137999252606807160531866121205966650120056726945037389433847700696132127389179720207054 prime1023 (by decide +kernel)
    exact ⟨prime1012, prime1018, prime1020, prime1024⟩

  have block33 :
      Nat.Prime 136595625451636548656087447636342783983622227881497866765117676891173373431464214593626289587760636154905001765046980716732837210756787542661116616647961537855363522007769265975832858487159783358347896319375463520320273218429600921527376442430410387650990011758533411675226312014707388167622790205931529227745637373564299432337503376538204952561 ∧ Nat.Prime 1882516353097184606764502657045544504015697768775418964428378855537158505170534576617074550687627170813636457552586572289891326773036185154807540240133513872462209697050687164092787964424243909301185953554753585846206108479119446741213829383641417621553118153777516226709387884361423527455099853288994253171789236723714810926723851625309029155031 ∧ Nat.Prime 3953557069230085774229284410904234270390468222537032342274998040486942491911016485106526005715976503491357928698851633144698920124509351483453042840723287204694848246046763803912430433397095535235989716557980086049522802585882044593103848991585916456054890212091977752776455776879041629260921672162638173808605515703036370098834534048318864414854852727227562584351730620471882928447272881126262705575559656763 := by
    have prime1018 := block32.2.1
    have prime1020 := block32.2.2.1
    have prime1024 := block32.2.2.2
    have prime1025 := elliptic 704342340951420030736279001967464214261376461998419004223167110099154918871651645040207974747723318436147253774389344901950042495941593088826235208274206679285977428528239609944549065071658489088494656657661670820376770104985423299680462884834235325546223036281753990038998429785865630667631530120073099929 94283541337459965201544895627350211681797736523059620763830765236101256782254873189173577333748534372213116132367649805114829821060336918086189164691484458998664890150159064920557434174033549530617237399514776922272980245973543313822764546558879502688533661148116972720082387877879980279932817136321957022 203094760473087014010889798505323531654932101693891950282388632461844457895013642090201812911442052569141324879928937737164961644310654255378653917549124869159564403891213159731336938631373765657758630956564258939761801382236009382417951584587663034595737823897621833437018698405710494689355085370999998333 107355282712742353880706277775085128947580821426035647217506519445733116975195576665231829730392346421672520267624200139796716363873024479576714638222026944980203382488678434394170479478269437521799004782555400724872562087596089407166932661085316328645502820533377511331989344750307913608703906397793016273 prime1020 (by decide +kernel)
    have prime1026 := elliptic 164111765441680867161553007458419161922900715645631627983997936653103096097094833294368458116219533195622310129432717362154359901554391189696512803527890181679452948873490836234787183589713143502688093203618847931048485924394435375477083072854727838923310172323654569776424257655300648345284759394173829858701 164111765441680867161553007458419161922900715645631627983997936653103096097094833294368458116219533195622310129432717362154359901554391189696512803527890181679452948873490836234787183589713143502688093203618847931048485924394435375477083072854727838923310172323654569776424257655300648345284759391820970018189 72801897444934228363314952875206314978467155485764313980332641921842717798141785862587643896105376546023687441848452517890490826442090983548629971435602573018617728887772541216213745803053745193616227063141384709638460851169337126225282386653467720312411688714665715020561537116089564993872708307300049143409 54125413801359412380103480602366732780599402441001760336897398819083584106553714560471413073102108383688562866211936975162445677555521098937396253639719248653731576435134077171950613477148529557381287623861268867102208919638106716346196469271514030747400180828328943480208479419039330575437362520854149063411 prime1025 (by decide +kernel)
    have prime1027 := elliptic 590616388157851831449182042241381903538660575932810213693572245515372892404847145953565785001707331439888410746620823550975520447122960507966249526568407232785400259255452143592476673399093833848885498580346580107380330811690042828334865367585637249792165392634934802454572758719330105441016768311958849014997 378670652844714479605362367900775689730715184360984591636619647083970699220707799627750962004135354911015447807318634445971837703864068924124151561543230867110208222962098706902286271261160133729054078013421085292377583509653541491608342515243881507587840406126736307329290181826209006110123886743791004838236 525277025484625929770017118447298476281009085078569123168554470749203139722636683754237462672430947194809294913850106375382776882557600153376481880820836759128567986872855685190526310124566584128883653768948643306152903368099719407457523231341045419782372865608352142734184028063115424669119984354842441942769 218926003162993128339807680540014629200381142646519103154324580583948391862842734706309672651055301976392715280716882991202343733355241807540158482742959523690732589225714315098239841629261304077986253854036865759385911258673919591822282840185412609890766818434403962459112623864855221087141221379489430002291 prime1018 (by decide +kernel)
    have prime1028 := elliptic 99223553210519107683462583096552159794494976756712115900520137246582645924014320520199051880286831681901253005432298356563887435116657365338329920463492414564095656665104748445699650661255523629377076090295869139972951239212152185569349661378016043329647357759919804896135665716327123084973073436748119363873303 13028647707746715160615169656963360483909828665416972668800435988738056564568407639995192897353500059099984912232885773825401579242138959940864629529928394757657124923427419713462891764517717340250512079252885364263829274614028312384042814704836681715205406701421002499790197720997732533123966073254788396867358 69780027535410637990604494328510802518633433890158760727879805277806547286082554845896986994820845840014006083809370178594946812420795323171986833472091311663271018570375324333512822549624345504442543917477107646067723197294925500365529802991343888497973494641214173364943327537893903055242472791491727259734177 95112070704420384074896069241275582978774060810981892250405142237648145315847621780064591226951491862722722825047342296178477479175813453499579706051022751843287829478299190411341433832333611800016323193577624119320171313333856799366585004440344193108576873650424079564808156791424671241441394924547891492837012 prime1027 (by decide +kernel)
    have prime1029 := elliptic 13009564039587474526618786677306174437581072350479878753681483057155667352223214522483486911705410940129824403254126218305074640570922009262859125117765777825707836503130101846516237141921811270797697836756719253393079805347602254865588803754195399970219078763897426003099784834052219094034760623594336864735675090101 10129393716257144373650256578653634548019154897671271312777323138421937813502485728138549372669278777679135443468890097966818398662700411693571588827251248870646121761690209808529614832027345294934074056681225956219222087436251407929707660910535899236685599937906437144688877082374751517758190247864144945930872798711 2398574545956449390230440616814843931994283283445192590198639640052388284501349700607639321195897596517172539502920505915955948739387369599127422502773331406342530217499027654958270796299759811058339772409030550815596572555878245485743190016994109024284240572664897506938854073637426150776605142508299738330896066678 5311176450127747549259028491159351993166764809677934448303142317854138524115189450298408408468286782608324937635421707568608381447398587454088992763386593684426046925356308514419872719328918463077042459707229279907135281703531038837592939937186326278084300050334969155797680157827838548890412586014924518820995482511 prime1026 (by decide +kernel)
    have prime1030 := elliptic 5756383416554170370141785455686848751911732141219920651178338334091414951024968150667563258128713112403237290922274101424011653658697058882932708494062553873639415997597180279059318473150382034724229751840627804875195990094598908126268732515512207262936634099251963490277673391273021570789174262301613771838127082320349 2843212261859231706384366100819173264938761587289252053559226995572102537198050946100466953064819752658304464847682811593726348722616778868723436096427368395889488067907734077277218836384702401452152826524551164536047401547103445725424324467249523418739447183547248342589657251413898462948503500730032160371147674956370 1682972569625140918965917194975916753682047177994973592167660595533907053392963806819156135029214748907785391287839094691661651992526593884527849729871566302583236832135358001115949982572364609734846590440676285151657171680847847441580918462454246210915152936196475183819824085857181204373715987440849401686594420820467 2138068523417982446554367829556496808683699286227212607414171686153430803832116199387967348484447091092530147974683115395006895680539268331961045286082597613372764807855192070657153724201756776484539479869252258704798796709172114457036274328889569343840305262975609228043644940190071941336060351100184098739485655071566 prime1024 (by decide +kernel)
    have prime1031 := elliptic 120228773898524031388458509626515136414312483235138066154242564875883265282854260727797225109818519216678664336261282716845079128522906407801802226871228824433836286708092340905761108175004186214460177953604527445703916826441570802123747682813967743728877126670665200603532864681573040440926478401100825887258712253367567 120228773898524031388458509626515136414312483235138066154242564875883265282854260727797225109818519216678664336261282716845079128522906407801802226871228824433836286708092340905761108175004186214460177953604527445703916826441570802123747682813967743728877126670665200603532864681573040440926478401100823538980756693943567 52836393633566010289521523583429477341339537246217886642340847850504193423575711779597216219319458398872497220201548262217689571330775627965705243802523023522360825069206471578468114342196641111250873308883175909352134317794628491497004519165110975981449688445405295190416513068511353512448342744807665324484169763016879 13149805011514778896153224758287809811768359608643029584497214747265230709694265556092284357994473268931869587610520470972429004286924122590058502028744437344215282855283423120178335324599211565910315409245914920420514799647740595387257843576049680497591847791992868852139905458252488694493181478023766685905152561503381 prime1028 (by decide +kernel)
    have prime1032 := elliptic 1082058965086716282496126586638636227728812349116242595388183083882949387545688346550175025988366672950107979026351544451605712156706157670216220041841059419904462717061739083863883963653088961473679538831793746019759767561105419500428007267119406579130549992399994949900352407246355708769749669987920735772403031269718129 1082058965086716282496126586638636227728812349116242595388183083882949387545688346550175025988366672950107979026351544451605712156706157670216220041841059419904462717061739083863883963653088961473679538831793746019759767561105419500428007267119406579130549992399994949900352407246355708769749669987855734060420974174550129 114023742631961352337991497839347761954762931646464157250445453887211831309685207989319185982726244359299152430532591272827728549787523742848284998138266190770856295636210125458620391188622088346620829412261134623448194889509743805456150818787671488113821248997862005802698244083562409826047353092723394415398519673659752 638053472004795928956471417884659233838054212073202517414556532362767737868572353447215559067247609446229121380505684312606439715041971278723152281362199146123965122742583013928251811117438374108052727012098155058649797840818703392213219557264848179282325164448226824014211582836008166418653418773681803920888722875816771 prime1031 (by decide +kernel)
    have prime1033 := elliptic 85442913742798656448474205260543761853701208876246699690553876274481276469196406019314796990007627431490647733252124763962238716877644480235679876035950299025901940041546941877878944874832100664827926394145882363963664004126410131920047986507865857003534009868499922749650239822361425009617766976508686332243036716815711921 31986155793505217923379703004761028727066010335374285531911506871963487994814062901406372649030620268160053663525424374424758581838571533840844170000941779787726780766402704748349017882902232503594191561856063796949905908821356949127768116516788586023690155871244808692103860418793476525336220060766762336972493609041789897 4043219709946938534945899561451425585386104304175207054717031445696409504088191817852932973297151037716878388692595655578214328271710554711822641393959688487740339713721627086597347507275053046560113198623778026493876046594514417366742001462148395741190032660631281260815553087120701105776679001946485917676909423059645541 61725643120781863981071576621216357967907082081819481942878377785103648793289476256216981155945828179991721126557150788823173876664392070606278918283378895789406126585999105986195899839290565434724755493367506274272946912674999769086414447310837198603019159806061407596613109516072775958968388943067944189799172154879295958 prime1029 (by decide +kernel)
    have prime1034 := elliptic 1092207709425338488723262227579773290137106060736920679994183001705809062090431923325863002554786560648237211965502186132504317520542940360537790873300692861716407756025022579049098991622394766607388913352738240054527853246761141782021701639685878955298151362712859856879827156813996154009671741883226582252987063453264885033282259 35825679544041673278960073167563451075675737165411260987078037637833475533289158661031136965997943913009322438119343093904169050772136077144704082967480910881205742427060987912483422926374095944750682502948816991513685540856847744489780255441450672658611399591160555617047398345298138545349113762150460728649464998752059814320650 350546035433099113757931782905238807839548663218430257506888432624941585301373650964998625879299161839318031477493903777900849647875875103383800740730481117890463036894417932839102396034963223398152773073553074508547329499589356190564481546293837181408992058350228978640468832751691332820935613371998412421533775509477915473529916 842787339527281260135029229202068697041832450818556067133879184252978652941212348676285106360868662047818921564377401845597780633285159327227333918497842001407476608984384014298077584855708041037229235407906691244674652476035261587964494723361045506549390533766466886485650465426179916580435709388242138751854319372590901491592729 prime1033 (by decide +kernel)
    have prime1035 := elliptic 41075192829331253327572870614317753396215352437952992884193128345116528702855092412079991805951781363895127360742599008553181829974561468086959578749656283792381480645359135637884508378400975108467265186911867566374498004195850454359594309831708247348825601046843552887718331966845662403430723320084737942081891757369816438496409313 37190343388214721006488512932910103387491470941819394365380450791671585915176192973272731761022777272685048580239787939582222058087496523866360588532065669858069349459600064230525502150500766912472295833873537320698363136120500314192854526255883806839696545266774185872605952464753835479310225023922130622798079018885545469704533362 10440982420378321472539125665934495196925296565029093157987128709798372424979883366839966466791061059917687172017482591083331986447574650841752029677538643978456867869980469967113761314541600743555536430147898202423924320717713981885302046914648082756341310536228983518844490575145222786443174279704963280829598188250793051633991087 28412839509651808102689579099250782877257841627471244651284805415960432765208427312695281146158028813483324241850277168733326041924776464581604437677909619331964733931299653796840754410444468880382641378388595173389645387773043734275566658625681486656973147148486798243781971822045925655839958761773566545789562979037205894279750829 prime1032 (by decide +kernel)
    have prime1036 := elliptic 258556928736771812712639499595575968168885534509744211177584094058628380525201996202207627461216422780437254902606437093948205963953790540717616158712779742296732012129035796361393266932154982357202245642410504139104065411253351057018240986725048352951762958915900730263859700453711813486318006903195247715089657496612289299770583481146451 258556928736771812712639499595575968168885534509744211177584094058628380525201996202207627461216422780437254902606437093948205963953790540717616158712779742296732012129035796361393266932154982357202245642410504139104065411253351057018240986725048352951762958915900730263859700453711813486318006903195247715089657496547287587788526385978451 38964439943379827730847012728109332030763832537698984365322654807727425804120427313655304820011162386665239977826167064790628800791522804206533522159585839592230064222715763606164903848846813765401037837398894025679354818911580823965322459547388556791522038148234113318274695485251784568789725927102025381347407592251949436494921438923472 145685860464564432486483781575209339366243607085886307316545911741521918125573617800256712697883383602993610799903189532164809041357798728647346540430886804421208982484123548865495167872748935553801598582834146555349414755810174820462988125527005997659762681921998445244399029468558227317554975559250056782621965986043425506349961477998967 prime1030 (by decide +kernel)
    have prime1037 := elliptic 17822808765973496617856762260902299704761207384452576729042441637669076205886300240637303554946102882049879360302455618892404441916952445985832199501377659172746816036608036482289992220434831852507300175958196179099991238437537163409032771673593733641195446336270198544698519097548491932618449788602124008396490069745303799438804336452618057 17166760607484320891150943488717378201825831438665735545591111981026454617478144138459424208814857381478144079290863179868227052166014886699831145639443996149172896601991389749551889602795816713538010314958010127628549186045727179273513941287874212946153751272443924429986679159132736931514342299425812295842899460646167499515523714909586839 8252121672025132515924839068041727355264530272244105400325578094761846972484231923811373650670974127668162435551622288441566005211664916814736566922654234912117952843484747365664765335021909983539799882285389606170063944010124855541349726208718951806739082654597614004125556661004338365838345959895732044921843519876884013721719342023359295 11926682317760554595452772308434904791108853141073886641000811170943179170599001266673861677887479029314684440688617559330312243879825370343615855043066685122240375809785107730518027422241583519168775894202965128964539248890502703895125005395821000313203888531158734239382820896679347658013189624873021182872112245190660906489169398994231859 prime1035 (by decide +kernel)
    have prime1038 := elliptic 607091668673940216249277545050412373260543235028879407844967452849659437473174287082783509278936160688466674511319914296590387603363500189604962740657606834912726764478974496530175329198976683295862130087099420948906440336518992975497844376452132997228405120779398341237907332534869514879966899852806463360584686422212306162709849048123607329 61159720546011009545408687053367383387136889012004969519280586986017877981067546924533095312166625460277714147957406325840112233821202699045776291128733980635170018204874558119636843915182510462737312011207143855756514322653726739333465817255425943561687746168268726931994515830037582931955693053369009575426068621505463402134284019872355391 468268550374553588661520759101522970003867538678878635859588887116382571655105208708663633814669791382203426775087920801272718182924728087755606771825509703884308278827931123672163815153762831258785609846228729581896220676806610786743172207245243641399428834202745632139469912249303416104829451100993016425996714648988362986216164545674251584 25829532988981816856110172400463632369529080455023913028157391957308158656630757037644975248874201015173527555376673591610309592067905056308446870038998564945373740793769015756908713666950659004234368102623856638290677868199814385575737483595651881791305463639135087647865940109579384356610370590155984207958000268995986137436513883003333114 prime1036 (by decide +kernel)
    have prime1039 := elliptic 24892675758269258586290071471276823816734859591792476734887782928416859980991983581574868231987486337861864802092936934523201942868028249203669756972315627058999917479512431527209868597666185411763149842316304613452476247680096196133802563526237226601592536800854892781504246764449621984891590001984219330711279592793032543530595132219747886383 24670494262129568299109093390266324404172927543724951339471008769197172975279255314208362460084283124965664377848403311888813359897533055727863032191066671980833147601251822004060010533756671154830434388080479253836101327418237012561956769837493030599997935746146052384747002787933547468809212461768325474140617896851403403307105754499219757069 779745510297412730615780984177114696684893223525264618061928093861363155427797021244837312070622523600496190094290330559985388613736793145459423035602129786271743895266406832720182821153687914856419293766486961577013153523662537458715376621595842194969127288763954588768076469673130046601864582852605753182055952791226957114117056223765391308 18421125027604888722158997593879194907998966760464745382988911317242355076421291349258484542766034344823466296723848081612040379471167161236913678764540502756129342197494090020667104224551119194115330895168440309501238137406947521047087162878510437598694926779314088401218505246381147086533995784921981743019909404005293138030995022752983209898 prime1034 (by decide +kernel)
    have prime1040 := elliptic 136595625451636548656087447636342783983622227881497866765117676891173373431464214593626289587760636154905001765046980716732837210756787542661116616647961537855363522007769265975832858487159783358347896319375463520320273218429600921527376442430410387650990011758533411675226312014707388167622790205931529227745637373564299432337503376538204952561 55601296192960255887900312576647523639290559522648553909925968951303459371528443137987831409283974758171209122230895731124441525300883568656223780510349012289715785648744420968172384811537311493808319057996893046911943074137130392420632008116321162794635288961048698958196403698405619171145539115523710146186840054500675096054257945823962584368 17726001337819083679740696020465811558735912276189352957287375109280145832973930047959399287061467585043669746916828001234496454884854067597056858400654648417194178126167574211699688784318324424025112584113142683769382309075297800465358524700948549150189091665172673997770041088093294477877996174902864387662460957714399445106407617230176906284 27757975976038207287845450260288397252844947281287549673986221562374660144286314805092421258475362221497837106106229212956660223564365888192406696914030650464161182171418765407516035517810171812689245845813391879438320964950756858637677820598072741980320149640499275518031621091458518091073646775289602240711608504385639543853253177215712746189 prime1038 (by decide +kernel)
    have prime1041 := elliptic 470629088274296151691125664261386126003924442193854741107094713884289626292633644154268637671906792703409114388146643072472831693259046288701885060033378468115552424262671769485901419613354305021110751813837634923549716832840841041822700050015070832389517327311897988823133470039283828963947066990487342837444067365600793217630394230605162255069 437707116155292851175438279904136169531339973706139795642586147033053900314184582001953340821026064241812176121116668522070984033616846745892113822979933539359163934672206099096044948300444489222132399856892902047366569676783924872719933167650249805329343785934142710683208122362447808711163636756962657203879166607764455123701095317519386864619 338975368731001613459718881372745249279293900868205869011814153462844102587578330128760636162430697913896221291586164426215362029509625380112040690265235372030473295731772200346964968221075794738437189349213476179645063679296653205472669297804612151990610477624625305006605674040642707878354745097077602756638172901290826229548801896326450317283 157870802154737396511240073235524574922517721971747873830984218790060419778585522687983781484926036737550588418962132802028469010285251602415491501230650106591485702426195700142130390158751440148735563038951879884693236453335619194025676339416641958740235479699259565335947175411202130734300034110660802823456192260301103938375297239887634607734 prime1037 (by decide +kernel)
    have prime1042 := elliptic 1882516353097184606764502657045544504015697768775418964428378855537158505170534576617074550687627170813636457552586572289891326773036185154807540240133513872462209697050687164092787964424243909301185953554753585846206108479119446741213829383641417621553118153777516226709387884361423527455099853288994253171789236723714810926723851625309029155031 182909899815637249895756211994365804072624971170285423738070520508254701820008044277190656585285375483220602690574530265308372402442356833258753641708890513856875123626059547471708298236105456425609119876703489689615081922635357456543744053162315400098783331772528434434709334596687298050190618246881514251482427155033712440636733091730431536595 1787173176778784485336165620062721438131539891321134719894066985256210152123084992918157750757306500390198589882077630624174969729214910754116505517861549348423595474599086477004917069288202857370134690971846438219086182818058166933839272359016929360335475284507592991579640614490665797653860764693229061928396743196001780533924369736154879946122 757492166297875701461191540181996169567892193374819370154965078637842458187790954218807270229667059213908568620403567842539279193352989692806690925153589643955368829094538960201650666570201118627577985603936309112391574266203370555631395294900748030651484601505653963296831662341407987603581959617686214582793567856355016614578911377600630833323 prime1041 (by decide +kernel)
    have prime1043 := elliptic 8784151354317558973051207847751610718425057142864930544390655400085096898413060711255858220300332536257597066260265315281555018782976153787466813469030872668799423603874008587311059152636060766993715088756832747444000362604925588408307041199662244806088705928985534413085796122571260410380461290690344967353701083087199934801632314390248386357575985301327 8784151354317558973051207847751610718425057142864930544390655400085096898413060711255858220300332536257597066260265315281555018782976153787466813469030872668799423603874008587311059152636060766993715088756832747444000362604925588408307041199662244806088705928985534413085796122571260410380461290690344967353701083087199934801632314390248386355223125460815 922388729719887644616509922849609065857982179858648911981321424713833799298958811959789575659178532128689383356256436285735450553853950242169908621525600165247373382403396009766477895851244311169023547566996145080856669044678432435870752901876137100885233125859527389419295439211080544493514456876321936610434711688947651739223218562280624120635896752832 7162185803037567135678572521343924223500874414679487838763889525693719356561330535800886355949973557728316208935337696862343483246894821710633887708854546858462708227484891047825324939070185585531621361633695324730559521045758997087170549801310408451792580572792669458603546899814050540610521011391701780375359134173366063324468305370340860281434142156455 prime1039 (by decide +kernel)
    have prime1044 := elliptic 930882634299008110477063376867169553370169183124282427227586226165522171317911025601277859271715191755847854947678307229168717403502824804963068362149645005497119259988903007424882979779069705554662223140288378668876052595887676674138382677526286442543075524064661238448062719929107965468642336433859893551470525310894767669768978593328333171026182284885924864253 0 279985435024095903849519493107166901649917070101562556662714219550715409211746217733752328732627601446308999967805271758895024419807066456746548562325411627865558155041848903726487389199071349365652188536175673558800252592854082682403956084835686546790660101558177905417131059188508319028866757960790866478076581722780244480510502003476338548362078946495213616989 644510568508211762869034706718283175061542997723309077511154547445060603863343961342553584441941347155062893504197099200316269285262259646051894320727390060854682713391740709497088905233953777887521329469980933412128922370951729706049260729153363497096538345075518792033282008482698053857472432079864321921330723608163177394929690290540937693246428560501232316130 prime1043 (by decide +kernel)
    have prime1045 := elliptic 17591577356524539123173137919638581993361205033196150398229357415491263151971814781581950986138264839714145409968438244319010906536051552169671851867660970374769841902759890125446824997680186445100118304957113986076356014909615872385804591258675993367277727968439240218864043324566721041462504837279834992801362027519724222189742912029428261213715987541312529876076571104003637 1 1048547752663813352414586533019892586086737683788470749231183929213287705160206149883629280892169056286576027184007321387095689847416311294359106587458814365033504848048559291681008465245790192698555218699197194272307052502857885512815408814559195819121483195750606007137254265903199596203011729545073719250858811779405822892486372645992898966404342839589838147357880979892307 347762779467012449600517990137721421983175373765343300389442180951573965966782425321395799522281065476909302927845767959045530956978599233250622327678271321375633570448462628501432840223717807337704217068170059798438234830042417505308036106879958602926289195821773402735021967244817236787533807682526375776572786139938389634937381260088349571027414622391536189328856088679128 prime1044 (by decide +kernel)
    have prime1046 := elliptic 243806912874125832020715224023371160143426962194165340821879336769803232419596668658749170138284081616520576052084756222613979218933286204882028757245769951393106920343236339695824930796699012447997706329339112691666389019705054154653418574256770816850972765603960618091741614297123939237698422861033965181863121753342476092496630107374638354152617133908457423108188881960073628497819 215298566449564372353426272946097647463522118328807073817162898960593070688360680716319988559726880094559981494083454544733235483622898420735563792435762631193725857889169609639862260551304024527331103183075318044119123833800632057894556407662606101878133132178385340826630408040074617367046233080919004191513813825317979330496594383819617921112097845007274965582821299301601699156383 53552194297493500930580192075972389605380878822092856867104284351065910089026527533122420689283815961975100894565360031342705193483677606658092657829987599805781990801489246334979769739620441720253111396667879943600896868652608190361071609914620177516179246237019759852007366400403771628552207836204248700218061227483303568435684711535373122742520327217661925741959959841540832738146 227701028253678693770771113645799473482323539528418807632153276551236343629539153619957956954672986824224436004501118355753734210105707580774446946905306823225346505273918896028640964114991776458719712959553014009649986548385873395510548493569162789443815485605016634412140907419847867530848965255596931949913361913736541806992124557362628457063228327009941948626528829416450459732433 prime1045 (by decide +kernel)
    have prime1047 := elliptic 323460484242640584698206245147509095783101640787911833324977562375457398955645289244244330516154542039658133804678841924689258096000854700992144655656518062364865538831966260470632623957454634727242833477267235402111559973185961341687687536193196082463672559598611860836288901538698899969001972412771299513237354633613795015363927937580775630083368025060800986112431492422864273616190774589453 126294720429640998198238104991760983080840007598079155168955342305698496740121924504364658176509846853432124616629649117581279142490342308601878855174022431272167198550307027373216982438392613026651264888285721797922744053843981735425428385058657821471015184355331715931525141584368934426850320280740512818282313090803975418822940286076077560020841303188320272742379263422538490443614957904628 145330850345305319167103925121525208397523612208621170946043870476348986585709943438711549773604218324990057663221041485778409317255351911591900596815526242247098558174175335233076406768152260215808634531434828636007332050111802692754728379808183504578129943019975597208037328854739392475050396025811553864194802586484317377377829533191410641141255882785136362798358512225110454859670341063970 120946824371277375639077538238204629227117099846341166982555219336771192712664824156902152163899567081847492951799647421074698568183881308723048568336152619714206842808376180003942961503168873071547505422115287434629743596973342813166767417589966429613583047358739990016769396214858032035636789663067598680276346453590030310101147709108318628576593280538839691996776943980968636153919968677945 prime1046 (by decide +kernel)
    have prime1048 := elliptic 1111887328071970943885466512538433829027017312667427229258777246226575422475056790644858780041018334397773843500238402145071207473550538013292972450202889426427666168096413221211287879038151370509029032921928166769657794978566005338342919721995011338804785284737955296946502946389002413248078209346769336497226169960559379230480499736975879061245943937823612764437835904511370391489426178680710643631 694154203429699822642801615125556726160719642079904272385393357921986612873569048066678627852492888316405285048001557609774376833278551470642208810971119287434676268009356186260027414310646085167654274027906580371727643634028881999258988483411817440800459314196609686670792714740171839649265925751015455889550868292635169231102025917156443311805811329969685656999067953439775624077571561934724508974 118789652047801616138577715299353662726305127493139295242381238912700043060759462333153143380327580696660011329442296334410967111974326259133855501709536145175393245730241650509356022326288588171259518142329011801674252235692632249788706888111874113731806278570222428724308971743418762055951255100585508362082762381914278868986931167674701740854899470062381109371123640757500137317737882543248289903 1064872207194338323413361643851040654438517976177928488158448286063717580960728966761092815816816744754947128134657658608474106250654736630019676618580118048680733051857371570874783994769768908545479899371908072996891042836754435142546704751700764136693775984364773849180687549589390802211648733091076043656738673356844841524812392567126620629887116199681912137462095498636133259828061078242565299062 prime1047 (by decide +kernel)
    have prime1049 := elliptic 3953557069230085774229284410904234270390468222537032342274998040486942491911016485106526005715976503491357928698851633144698920124509351483453042840723287204694848246046763803912430433397095535235989716557980086049522802585882044593103848991585916456054890212091977752776455776879041629260921672162638173808605515703036370098834534048318864414854852727227562584351730620471882928447272881126262705575559656763 3511237873866901920765261936914027435251151015005250629127144232148550481668488449574283087730528753956996894963822994844472222715712016131265172670710024966520432759764991902288852041458548801776211994399379966500906915521881982288050268515502688659155512829941946766292787172551141120093751767899065961167930300190228803650750934254766504623099189945226099324425037146384692325761005845928803431532735834512 1470090101664898047239492548963215055243520112870411576707921284266601715825663710155612052165258019374006308991335017359257854065669189708560586750018718446825364128550290924870744388057920686892729284309541090271918641828882145560888384871144824427773964260692735349211141335153183905544008837341216530235776463201486894742900083201040762804952033381648870593370669111392577589746431979094550905563234967900 3211052912010082088757180275728839706288395480976869262204231647915594771031939167121732583327173598740151086964826975133729835747982973078900228816079211662071061882760813973268003056451654177385693048367701496118514176301036414480774101259720620275562932999185873382011978903028661641137938827385290234119663751849187037113713253527554430191740802574403852119322484801222062835938931538499402398869874469470 prime1048 (by decide +kernel)
    exact ⟨prime1040, prime1042, prime1049⟩

  have fib353 : Squarefree (Nat.fib 353) := by
    let ps : List ℕ := [736357, 35980201101257391549860360923563262525974949247991832187257385201689]
    have hf : Nat.fib 353 = 26494272942318589069480525788592273303839335703403521573912286394960106973 := by norm_num1
    have product : ps.prod = Nat.fib 353 := (show ps.prod = 26494272942318589069480525788592273303839335703403521573912286394960106973 from by decide +kernel).trans hf.symm
    have distinct : ps.Nodup := by decide +kernel
    have primes : ∀ q ∈ ps, Nat.Prime q := by
      intro q hq
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact block10.2.2.2.2.2.2.2.2.2.1
      · exact block27.2.1
    exact squarefree_fib_of_factors ps (by decide) product distinct primes

  have fib477 : Squarefree (Nat.fib 477) := by
    let ps : List ℕ := [2, 17, 317, 953, 55945741, 97639037, 229602768949, 1558450527658669, 108374637487602189019153916665068012733827793168549]
    have hf : Nat.fib 477 = 2175802127494856116713672426425688880595219724476419600966267302098624954951397614199316858899137282 := by norm_num1
    have product : ps.prod = Nat.fib 477 := (show ps.prod = 2175802127494856116713672426425688880595219724476419600966267302098624954951397614199316858899137282 from by decide +kernel).trans hf.symm
    have distinct : ps.Nodup := by decide +kernel
    have primes : ∀ q ∈ ps, Nat.Prime q := by
      intro q hq
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact block13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block14.2.2.1
      · exact block16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block19.2.2.2.2.1
      · exact block25.2.2.2.2.2.2.2.2.2.2.1
    exact squarefree_fib_of_factors ps (by decide) product distinct primes

  have fib557 : Squarefree (Nat.fib 557) := by
    let ps : List ℕ := [753249714226730309, 3936305209623645367566417846428600876161, 38424026796062313302715302133778417447831106326786049717713]
    have hf : Nat.fib 557 = 113928037680978527777140672732116305813154440303874734475431773320488593551486986201473617910150485189153870299086037 := by norm_num1
    have product : ps.prod = Nat.fib 557 := (show ps.prod = 113928037680978527777140672732116305813154440303874734475431773320488593551486986201473617910150485189153870299086037 from by decide +kernel).trans hf.symm
    have distinct : ps.Nodup := by decide +kernel
    have primes : ∀ q ∈ ps, Nat.Prime q := by
      intro q hq
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact block20.2.2.2.2.2.2.2.1
      · exact block24.2.2.2.2.2.2.2.2.2.2.1
      · exact block26.2.2.2.2.2.2.2.1
    exact squarefree_fib_of_factors ps (by decide) product distinct primes

  have fib679 : Squarefree (Nat.fib 679) := by
    let ps : List ℕ := [13, 193, 389, 3084989, 361040209, 28239740933183761240827618406950395621, 116413290472394402926216875991548249057292238942295926977194737909310659185853512301]
    have hf : Nat.fib 679 = 3573738143885559459576277059838545923766193315082427297305196759414595291151234536087083019631488005869345070035543779127810449716730965436621 := by norm_num1
    have product : ps.prod = Nat.fib 679 := (show ps.prod = 3573738143885559459576277059838545923766193315082427297305196759414595291151234536087083019631488005869345070035543779127810449716730965436621 from by decide +kernel).trans hf.symm
    have distinct : ps.Nodup := by decide +kernel
    have primes : ∀ q ∈ ps, Nat.Prime q := by
      intro q hq
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact block11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block23.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block27.2.2.2.2.2.2.2.2.2.2.1
    exact squarefree_fib_of_factors ps (by decide) product distinct primes

  have fib922 : Squarefree (Nat.fib 922) := by
    let ps : List ℕ := [26737, 21176476637, 2757586237369, 9208154892884357, 57907365333787128886141126177, 319312180414074540857597288368326881, 3265459874889974301958128640187194421, 2503557480021275090919649516098944327787405990259]
    have hf : Nat.fib 922 = 2173298139984245840201191817043311505120070007991740943253108394921961491967636871217997227633856951092177081184541384733728399010104229670726810175590319370578333788435971516707120328347565911 := by norm_num1
    have product : ps.prod = Nat.fib 922 := (show ps.prod = 2173298139984245840201191817043311505120070007991740943253108394921961491967636871217997227633856951092177081184541384733728399010104229670726810175590319370578333788435971516707120328347565911 from by decide +kernel).trans hf.symm
    have distinct : ps.Nodup := by decide +kernel
    have primes : ∀ q ∈ ps, Nat.Prime q := by
      intro q hq
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact block6.2.2.2.2.2.1
      · exact block16.2.2.2.2.2.2.2.2.2.1
      · exact block17.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block22.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block23.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block23.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block25.2.2.2.2.2.2.2.1
    exact squarefree_fib_of_factors ps (by decide) product distinct primes

  have fib946 : Squarefree (Nat.fib 946) := by
    let ps : List ℕ := [89, 199, 6709, 31219, 144481, 2159719, 433494437, 400892271029643691, 136140803975431579096921434427867417119576043373923793863351, 8228019283366277070501055486275876886810133303013218656073515564031086075210462502794801]
    have hf : Nat.fib 946 = 225331897728885386831385907404374792487729316726237735896487366037775430145267263939265712977397493337008882180748529437982082901232330048377499158577905215949788844686333663613677308751130190276103 := by norm_num1
    have product : ps.prod = Nat.fib 946 := (show ps.prod = 225331897728885386831385907404374792487729316726237735896487366037775430145267263939265712977397493337008882180748529437982082901232330048377499158577905215949788844686333663613677308751130190276103 from by decide +kernel).trans hf.symm
    have distinct : ps.Nodup := by decide +kernel
    have primes : ∀ q ∈ ps, Nat.Prime q := by
      intro q hq
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact block3.2.2.2.2.1
      · exact block6.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block8.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block20.2.2.2.2.1
      · exact block26.2.2.2.2.2.2.2.2.1
      · exact block28.2.2.1
    exact squarefree_fib_of_factors ps (by decide) product distinct primes

  have fib981 : Squarefree (Nat.fib 981) := by
    let ps : List ℕ := [2, 17, 653, 616069, 1746181, 827728777, 32529675488417, 24788343516808013, 196392108054438935117, 479241609989095708599374537599903429, 1589546141427272679433846364366380457, 1949451297172088990006815932944725165641955731022375894081]
    have hf : Nat.fib 981 = 4649326900163660310919854588034777960785795767174042210878678322288756043258320098018630118437425368286091440984485413634511629642042032827880286278313342328421326891037271717682651493171103066962116698306 := by norm_num1
    have product : ps.prod = Nat.fib 981 := (show ps.prod = 4649326900163660310919854588034777960785795767174042210878678322288756043258320098018630118437425368286091440984485413634511629642042032827880286278313342328421326891037271717682651493171103066962116698306 from by decide +kernel).trans hf.symm
    have distinct : ps.Nodup := by decide +kernel
    have primes : ∀ q ∈ ps, Nat.Prime q := by
      intro q hq
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact block10.2.2.2.1
      · exact block11.2.2.2.2.2.2.1
      · exact block15.2.1
      · exact block18.2.2.2.2.2.1
      · exact block19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block23.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block23.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block26.2.1
    exact squarefree_fib_of_factors ps (by decide) product distinct primes

  have fib994 : Squarefree (Nat.fib 994) := by
    let ps : List ℕ := [13, 29, 6673, 9941, 173907259, 46165371073, 849570487921, 51073328790989, 688846502588399, 1370640253413013645946259484793, 49112877772690986784155213416124904587079758531091, 5996086812383398322557746546772499944741874012058987858857]
    have hf : Nat.fib 994 = 2422308238804407089268820758059737271890428034963283291423237466738923487762205937312441964529423332944990116110066323372235058978516564015277004931960761593992730308301490464065917906637454573375206452747367 := by norm_num1
    have product : ps.prod = Nat.fib 994 := (show ps.prod = 2422308238804407089268820758059737271890428034963283291423237466738923487762205937312441964529423332944990116110066323372235058978516564015277004931960761593992730308301490464065917906637454573375206452747367 from by decide +kernel).trans hf.symm
    have distinct : ps.Nodup := by decide +kernel
    have primes : ∀ q ∈ ps, Nat.Prime q := by
      intro q hq
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact block3.2.2.2.1
      · exact block4.2.2.1
      · exact block14.2.2.2.2.2.2.2.2.2.1
      · exact block16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block17.2.2.2.2.2.2.2.2.1
      · exact block18.2.2.2.2.2.2.2.2.2.2.1
      · exact block19.2.1
      · exact block22.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block25.2.2.2.2.2.2.2.2.2.1
      · exact block26.2.2.2.2.1
    exact squarefree_fib_of_factors ps (by decide) product distinct primes

  have fib1042 : Squarefree (Nat.fib 1042) := by
    let ps : List ℕ := [9377, 26698303031240509089959, 90166509474958826619701, 4036141602565042506796807411189386353445847393842345956712607766030499464438698873, 285809665827656462061359689537471254854679455632852724704875653927701601046927851107589]
    have hf : Nat.fib 1042 = 26039709703414712754047317582916826200575971350677637434651103805141090925985918192204795605659478472605708019919616915490704447143445652893013873069928384473508724435372957921450710433238302199392594876180784158121671 := by norm_num1
    have product : ps.prod = Nat.fib 1042 := (show ps.prod = 26039709703414712754047317582916826200575971350677637434651103805141090925985918192204795605659478472605708019919616915490704447143445652893013873069928384473508724435372957921450710433238302199392594876180784158121671 from by decide +kernel).trans hf.symm
    have distinct : ps.Nodup := by decide +kernel
    have primes : ∀ q ∈ ps, Nat.Prime q := by
      intro q hq
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact block3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block21.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block21.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block27.2.2.2.2.2.2.2.2.1
      · exact block28.1
    exact squarefree_fib_of_factors ps (by decide) product distinct primes

  have fib1124 : Squarefree (Nat.fib 1124) := by
    let ps : List ℕ := [3, 1123, 7867, 174221, 119468273, 20567460049, 46415343154434259, 812465736288015001, 55678135331080359350346681814561, 1142059735200417842620494388293215303693455057, 131201440883614482281337343582542333331680164595088521457792131014467782167284048785804752561]
    have hf : Nat.fib 1124 = 3569625363791542317446289548549801195793192898133562038134749965251047698843013684074580611586560962152761354298903153220947185855837226770345052476235860023321756605787004287232049609550430834615074022411647420812496161603308597367693 := by norm_num1
    have product : ps.prod = Nat.fib 1124 := (show ps.prod = 3569625363791542317446289548549801195793192898133562038134749965251047698843013684074580611586560962152761354298903153220947185855837226770345052476235860023321756605787004287232049609550430834615074022411647420812496161603308597367693 from by decide +kernel).trans hf.symm
    have distinct : ps.Nodup := by decide +kernel
    have primes : ∀ q ∈ ps, Nat.Prime q := by
      intro q hq
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact block3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block14.2.2.2.2.2.1
      · exact block16.2.2.2.2.2.2.2.2.1
      · exact block19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block20.2.2.2.2.2.2.2.2.1
      · exact block23.2.2.2.2.1
      · exact block25.1
      · exact block28.2.2.2.1
    exact squarefree_fib_of_factors ps (by decide) product distinct primes

  have fib1228 : Squarefree (Nat.fib 1228) := by
    let ps : List ℕ := [3, 613, 1229, 9143689, 127761121, 5307027867738937, 216913841513988014390392583520681471857, 11739610117429203651282768407085324070169775523763828726810201, 543114184049568099466426395886054770774163944962181576895192466333569393190902830346308838313557313978577456387951745961]
    have hf : Nat.fib 1228 = 19379261578542726349363904716535423517425627659112471239157836080576671014485470559054735436709645030881891021937937625628516107240418136223713239274336353302973927720337458998766573105678383032781355383698089322063685500150155841019143128468402124817520211 := by norm_num1
    have product : ps.prod = Nat.fib 1228 := (show ps.prod = 19379261578542726349363904716535423517425627659112471239157836080576671014485470559054735436709645030881891021937937625628516107240418136223713239274336353302973927720337458998766573105678383032781355383698089322063685500150155841019143128468402124817520211 from by decide +kernel).trans hf.symm
    have distinct : ps.Nodup := by decide +kernel
    have primes : ∀ q ∈ ps, Nat.Prime q := by
      intro q hq
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact block12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block14.2.2.2.2.2.2.1
      · exact block19.2.2.2.2.2.2.2.2.2.2.1
      · exact block24.2.2.2.1
      · exact block26.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block29.2.2.1
    exact squarefree_fib_of_factors ps (by decide) product distinct primes

  have fib1263 : Squarefree (Nat.fib 1263) := by
    let ps : List ℕ := [2, 11789, 70729, 644049169, 985576997, 45688564527041, 47726927083352285401, 12419612272955106811356207991726829826708946646468147276038541, 13947987363248722088645416541522772029244355071628251354604354611648346348698106146125930112640333544617781580049783990652101588039887821698277]
    have hf : Nat.fib 1263 = 399856935793590283703395099213451214395775671248554702323500485745066002158565535105774265527362256266170416161874146602611228681093122399791520847032410078297509920061365089546785731832105769735355496274918288438028108404610023769173630771113138506569058124876642 := by norm_num1
    have product : ps.prod = Nat.fib 1263 := (show ps.prod = 399856935793590283703395099213451214395775671248554702323500485745066002158565535105774265527362256266170416161874146602611228681093122399791520847032410078297509920061365089546785731832105769735355496274918288438028108404610023769173630771113138506569058124876642 from by decide +kernel).trans hf.symm
    have distinct : ps.Nodup := by decide +kernel
    have primes : ∀ q ∈ ps, Nat.Prime q := by
      intro q hq
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact block4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block7.2.2.2.2.2.2.2.2.2.2.1
      · exact block14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block15.2.2.2.2.2.2.1
      · exact block18.2.2.2.2.2.2.2.2.1
      · exact block20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block26.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block30.1
    exact squarefree_fib_of_factors ps (by decide) product distinct primes

  have fib1310 : Squarefree (Nat.fib 1310) := by
    let ps : List ℕ := [5, 11, 1049, 2621, 149341, 2901110281, 414988698461, 5477332620091, 480405122406661, 1066340417491710595814572169, 197197788140611781209503311338276667637976401152221, 5685409429881978264051189958530450429753391663473961961, 31060079569208377514122294198026973414306830592884457560395953893681595228694521]
    have hf : Nat.fib 1310 = 2656585056063261845925441087089381397199711460897810136004049354709873203202922177080225758287925809721621376396253592679690579613853774204780094090293450330593757593299410585282164693076130455697168090804896983418064241497973752664778684709115529192892074510381850081719705 := by norm_num1
    have product : ps.prod = Nat.fib 1310 := (show ps.prod = 2656585056063261845925441087089381397199711460897810136004049354709873203202922177080225758287925809721621376396253592679690579613853774204780094090293450330593757593299410585282164693076130455697168090804896983418064241497973752664778684709115529192892074510381850081719705 from by decide +kernel).trans hf.symm
    have distinct : ps.Nodup := by decide +kernel
    have primes : ∀ q ∈ ps, Nat.Prime q := by
      intro q hq
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact block8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block17.2.2.1
      · exact block17.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block18.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block22.2.2.2.2.2.2.2.1
      · exact block25.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block26.1
      · exact block27.2.2.2.2.2.1
    exact squarefree_fib_of_factors ps (by decide) product distinct primes

  have fib1773 : Squarefree (Nat.fib 1773) := by
    let ps : List ℕ := [2, 17, 4729, 15761, 25795969, 227150265697, 22221540969737, 6445370525529421, 20238150224323729, 717185107125886549, 4155639346472501897, 6556208367360005292317, 15918569172424565344075680728122279296922081, 289119720205552467941526757798786019090981534080813186088744763255131499647293579586449, 3961025019054431769353307291160130063427592917863966066838687561481724562683338703416449751533600057387789053]
    have hf : Nat.fib 1773 = 15332082979135036739843137798358937175509301093286512558757721691321892402958312027407706216272608513636842020067065465884602555142280061976556074795164009740259985894632666823676059904031325970291684496544762036038962919487434864985937020108045900112902887799053574023853089732553471730717909947855557804551299351358438457016022464680139421628768620170186554686572281218 := by norm_num1
    have product : ps.prod = Nat.fib 1773 := (show ps.prod = 15332082979135036739843137798358937175509301093286512558757721691321892402958312027407706216272608513636842020067065465884602555142280061976556074795164009740259985894632666823676059904031325970291684496544762036038962919487434864985937020108045900112902887799053574023853089732553471730717909947855557804551299351358438457016022464680139421628768620170186554686572281218 from by decide +kernel).trans hf.symm
    have distinct : ps.Nodup := by decide +kernel
    have primes : ∀ q ∈ ps, Nat.Prime q := by
      intro q hq
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact block2.2.2.2.2.1
      · exact block5.2.2.1
      · exact block13.2.2.2.2.2.2.2.2.2.1
      · exact block16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block18.2.2.2.1
      · exact block19.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block20.2.2.2.2.2.2.1
      · exact block20.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block21.2.2.2.2.2.2.2.1
      · exact block24.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block28.2.1
      · exact block28.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    exact squarefree_fib_of_factors ps (by decide) product distinct primes

  have fib2278 : Squarefree (Nat.fib 2278) := by
    let ps : List ℕ := [269, 1597, 3571, 4021, 13669, 116849, 1429913, 2589302369, 4765282139, 24994118449, 462755993551123640919414829081, 2349537710382807411130476982283733091755542313749851541, 45651308702597830308001103527569159750327469669665245801062421, 116381466541726832746970579943087552701449937325359843564042924446795836824545724254237332940548799839456315671, 2112157348068066092634744913107558098271376260561597923369152716086700756520084618229799030139836189386836895456341506251655195403691108112679498318624798878662849]
    have hf : Nat.fib 2278 = 53010205434410306688377525854145327498702012395161143171224252428746342218593411792359860196484516273568730138379937675205614941663883706330020129124957219033873662651543696479071999716947590477756037526487393714789697297555561980103033349328722508007748358836643966219811481856868740916860925862958450263867963046426810507707310296093826079848485931907810272594894442770208929554359134193436409360748164226813382561161808311122097654676661043245740026907365072982763550271439 := by norm_num1
    have product : ps.prod = Nat.fib 2278 := (show ps.prod = 53010205434410306688377525854145327498702012395161143171224252428746342218593411792359860196484516273568730138379937675205614941663883706330020129124957219033873662651543696479071999716947590477756037526487393714789697297555561980103033349328722508007748358836643966219811481856868740916860925862958450263867963046426810507707310296093826079848485931907810272594894442770208929554359134193436409360748164226813382561161808311122097654676661043245740026907365072982763550271439 from by decide +kernel).trans hf.symm
    have distinct : ps.Nodup := by decide +kernel
    have primes : ∀ q ∈ ps, Nat.Prime q := by
      intro q hq
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact block1.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block8.2.2.2.2.2.1
      · exact block10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block16.2.2.2.2.2.2.2.2.2.2.1
      · exact block22.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block25.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      · exact block26.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block29.2.1
      · exact block30.2.1
    exact squarefree_fib_of_factors ps (by decide) product distinct primes

  have fib2485 : Squarefree (Nat.fib 2485) := by
    let ps : List ℕ := [5, 13, 4261, 6673, 141961, 6719441, 75309701, 309273161, 46165371073, 9207609261398081, 49279722643391864192801, 1370640253413013645946259484793, 5996086812383398322557746546772499944741874012058987858857, 136595625451636548656087447636342783983622227881497866765117676891173373431464214593626289587760636154905001765046980716732837210756787542661116616647961537855363522007769265975832858487159783358347896319375463520320273218429600921527376442430410387650990011758533411675226312014707388167622790205931529227745637373564299432337503376538204952561]
    have hf : Nat.fib 2485 = 965608364243628611060061305344631169452738172844928143409509464764282447500276982663580692006685216235507504263525605321263831668469271646205670893055406564807431232014401338592253926196560564321457005550980272096773803831983022847501509075590484637785543647317811553416041018193758836745263545271854663184665495161160932537288200260999835977330158531809882483803133159419562972558579509936414110895675317548179100637754017358809693653947135823935424859014860535433278696271037297580476025618296635048504559752787424985 := by norm_num1
    have product : ps.prod = Nat.fib 2485 := (show ps.prod = 965608364243628611060061305344631169452738172844928143409509464764282447500276982663580692006685216235507504263525605321263831668469271646205670893055406564807431232014401338592253926196560564321457005550980272096773803831983022847501509075590484637785543647317811553416041018193758836745263545271854663184665495161160932537288200260999835977330158531809882483803133159419562972558579509936414110895675317548179100637754017358809693653947135823935424859014860535433278696271037297580476025618296635048504559752787424985 from by decide +kernel).trans hf.symm
    have distinct : ps.Nodup := by decide +kernel
    have primes : ∀ q ∈ ps, Nat.Prime q := by
      intro q hq
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact block1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      · exact block3.2.2.2.1
      · exact block8.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block12.2.2.2.2.2.2.2.2.2.2.1
      · exact block13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block21.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block22.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block26.2.2.2.2.1
      · exact block33.1
    exact squarefree_fib_of_factors ps (by decide) product distinct primes

  have fib3934 : Squarefree (Nat.fib 3934) := by
    let ps : List ℕ := [13, 29, 174221, 413071, 18847793, 119468273, 20567460049, 46415343154434259, 95159762808337220355550453, 55678135331080359350346681814561, 222086356675411948549378732319145734369, 1142059735200417842620494388293215303693455057, 4354941999738491571720686029786050621638816037529838730562896032180265444829630312331687078101274494875925281711205260352364745375955281289497006224485486411563584501147376316570191809661834607294062966744057085797509621225901318467359823588741754756659705073094983300382582572901, 1882516353097184606764502657045544504015697768775418964428378855537158505170534576617074550687627170813636457552586572289891326773036185154807540240133513872462209697050687164092787964424243909301185953554753585846206108479119446741213829383641417621553118153777516226709387884361423527455099853288994253171789236723714810926723851625309029155031]
    have hf : Nat.fib 3934 = 642527531310148946851686501243512842477781546713197476041603399859601240731483169764503464900779501511341606491183849865828317493967529771939485865376485365833352077760183776307637118034333721477853687525698171274600413499289126896678494112390346511472949113190257450101848951575739222465547294907601503004942976772832849561178009599563613535328489280724223075836860868302032550868390721040455810326789408929746527940931558125324024868984949318138241406284095496120818345861627148525354184940605713243877451795986513625612306408728088908387718336921680816906846775779174240743070319066789237308922155839333754278936214507135286128402504061510143339428305399353717456231104106770258260488106924215072940409035241249229975261464996354777483466545853503671332929110068508718639909515411348678261588422230980722426146059601087 := by norm_num1
    have product : ps.prod = Nat.fib 3934 := (show ps.prod = 642527531310148946851686501243512842477781546713197476041603399859601240731483169764503464900779501511341606491183849865828317493967529771939485865376485365833352077760183776307637118034333721477853687525698171274600413499289126896678494112390346511472949113190257450101848951575739222465547294907601503004942976772832849561178009599563613535328489280724223075836860868302032550868390721040455810326789408929746527940931558125324024868984949318138241406284095496120818345861627148525354184940605713243877451795986513625612306408728088908387718336921680816906846775779174240743070319066789237308922155839333754278936214507135286128402504061510143339428305399353717456231104106770258260488106924215072940409035241249229975261464996354777483466545853503671332929110068508718639909515411348678261588422230980722426146059601087 from by decide +kernel).trans hf.symm
    have distinct : ps.Nodup := by decide +kernel
    have primes : ∀ q ∈ ps, Nat.Prime q := by
      intro q hq
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact block8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block13.2.1
      · exact block14.2.2.2.2.2.1
      · exact block16.2.2.2.2.2.2.2.2.1
      · exact block19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block22.2.2.2.2.1
      · exact block23.2.2.2.2.1
      · exact block24.2.2.2.2.1
      · exact block25.1
      · exact block32.1
      · exact block33.2.1
    exact squarefree_fib_of_factors ps (by decide) product distinct primes

  have fib5356 : Squarefree (Nat.fib 5356) := by
    let ps : List ℕ := [3, 233, 521, 619, 1031, 2677, 81163, 90481, 195493, 519121, 5644193, 512119709, 570144539641, 1675872893449, 17850942772001, 103349035454809, 262253195954621, 5257480026438961, 195323903642151649, 153063336737332635587, 40174947779324590791781, 489113355625943990255341, 10350913123801641458817881, 46235392144586222367191440726672730987, 4437546468077747584057332569975397873458962129, 5748088589991356719501705898183983594049160893, 95889908568024383019769730013855372288620107219, 4040682215961447311394152483515350054364047762166028991229, 1728525186000007230834503618331702204103611322587261621825551046116614831733147199485214518031733, 15736950796027218020624864158407520861801344636420611771094815607507391645602172387750512815953792960685764721796511348450616873489805853019, 3953557069230085774229284410904234270390468222537032342274998040486942491911016485106526005715976503491357928698851633144698920124509351483453042840723287204694848246046763803912430433397095535235989716557980086049522802585882044593103848991585916456054890212091977752776455776879041629260921672162638173808605515703036370098834534048318864414854852727227562584351730620471882928447272881126262705575559656763]
    have hf : Nat.fib 5356 = 973455664754795768097619793322981786864080332128459535514435301759550552150593831276286480123145916342405199871094112401629720304185132530196059108172608678864376892472597046968276211327017094067969204980532747273582528768720840629575498508069911146224903637395740683602099975875658099572993964932313149209497637088058433501485427837766943483600176518861255406531971292200495286908814710831622291247623408365118004180027325380170265683176850136820053664086611502346990427980721732540560564973024119418895575447104323039271695352594261750454989294317918925403739713205737981971435693794364302481881178742496049962804748043778775783022341044002266699745209617161650865682582987142531945979373069974483398686997711454704529583770345664713770665323909754305731470361794739011785643353000617945309119867269648793666908447243220958250253541573288849151870633335495248372885898592466944456100994872775258208257347027075536585242382101046698081774380634469659785061988890810187790171724458096518122068923509188464640349144452981002980702285673545732959641405142274811506391108567730062646010737177682534619106177172060141746067 := by norm_num1
    have product : ps.prod = Nat.fib 5356 := (show ps.prod = 973455664754795768097619793322981786864080332128459535514435301759550552150593831276286480123145916342405199871094112401629720304185132530196059108172608678864376892472597046968276211327017094067969204980532747273582528768720840629575498508069911146224903637395740683602099975875658099572993964932313149209497637088058433501485427837766943483600176518861255406531971292200495286908814710831622291247623408365118004180027325380170265683176850136820053664086611502346990427980721732540560564973024119418895575447104323039271695352594261750454989294317918925403739713205737981971435693794364302481881178742496049962804748043778775783022341044002266699745209617161650865682582987142531945979373069974483398686997711454704529583770345664713770665323909754305731470361794739011785643353000617945309119867269648793666908447243220958250253541573288849151870633335495248372885898592466944456100994872775258208257347027075536585242382101046698081774380634469659785061988890810187790171724458096518122068923509188464640349144452981002980702285673545732959641405142274811506391108567730062646010737177682534619106177172060141746067 from by decide +kernel).trans hf.symm
    have distinct : ps.Nodup := by decide +kernel
    have primes : ∀ q ∈ ps, Nat.Prime q := by
      intro q hq
      simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact (by norm_num)
      · exact block7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block10.1
      · exact block12.2.2.2.2.2.2.2.1
      · exact block14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block17.2.2.2.2.2.1
      · exact block17.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block17.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      · exact block18.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block18.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block19.2.2.2.2.2.2.2.2.2.1
      · exact block20.1
      · exact block20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block21.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block21.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      · exact block22.2.1
      · exact block24.1
      · exact block25.2.1
      · exact block25.2.2.1
      · exact block25.2.2.2.2.1
      · exact block26.2.2.1
      · exact block28.2.2.2.2.1
      · exact block29.2.2.2.2.2.2.2.2
      · exact block33.2.2
    exact squarefree_fib_of_factors ps (by decide) product distinct primes

  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fib353
  · exact fib477
  · exact fib557
  · exact fib679
  · exact fib922
  · exact fib946
  · exact fib981
  · exact fib994
  · exact fib1042
  · exact fib1124
  · exact fib1228
  · exact fib1263
  · exact fib1310
  · exact fib1773
  · exact fib2278
  · exact fib2485
  · exact fib3934
  · exact fib5356
