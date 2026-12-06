import OMAReductions.R_OeisA242775_conjecture_R1_H2_R1_H1_R1_H4_R1

/-!
# A forced 107-digit prime for suffix 2593

Multiplying the phase at exponent −104 by 10^104 gives the difference
2221·10^104−1. It is three times a prime. Any finite set of primes at least seven
covering the decimal prefix sequence must contain this prime. Every smaller sieve
therefore leaves arbitrarily long positive prefix lengths. The elliptic certificate
uses Kim Morrison's Hex ECPP with the adaptation by @Mapika under the license below.
-/
-- Credit: @rongou
-- uses note #1194409


/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Authors of Hex ECPP computational replay and its soundness theorem: Kim Morrison.
Adapted from the Apache-2.0 licensed leanprover/hex-ecpp and leanprover/hex-ecpp-theory.
This adaptation computes missing inverse witnesses and uses the elementary point count.
-/

namespace Hex.ECPP

def bitLength (n : ℕ) := n.log2 + 1
theorem lt_two_pow_bitLength (n : ℕ) : n < 2 ^ bitLength n := by
  simpa [bitLength, Nat.log2_eq_log_two] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)


/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving Repr, BEq, DecidableEq

/-- Natural subtraction interpreted modulo `n`, for canonical operands. -/
def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/
def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

/-- A canonical point has both coordinates below the modulus. -/
def Point.canonical (n : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => x < n && y < n

/-- Infinity belongs to every short curve; finite points satisfy its equation. -/
def Point.onCurve (n a b : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => Hex.ECPP.onCurve n a b x y

/-- Complete one division branch, consuming exactly one inverse witness. -/
def addWithInverse (n x₁ y₁ x₂ d v : Nat)
    (inverses : List Nat) : Option (Point × List Nat) := do
  let u := (inverses.head?).getD ((Nat.gcdA d n % (n : ℤ)).toNat)
  let rest := inverses.tail
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- Partial affine addition with explicit inverse witnesses. -/
def add? (n a : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  match P, Q with
  | .infinity, Q => some (Q, inverses)
  | P, .infinity => some (P, inverses)
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ == x₂ then
      if (y₁ + y₂) % n == 0 then some (.infinity, inverses)
      else if y₁ == y₂ then
        addWithInverse n x₁ y₁ x₂ (2 * y₁ % n)
          ((3 * x₁ * x₁ + a) % n) inverses
      else none
    else
      addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
        (modSub n y₂ y₁) inverses

/-- Replay accepts only canonical points on the supplied curve after each
addition. This makes both arithmetic invariants local, executable checks. -/
def checkedAdd? (n a b : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) := do
  let (R, rest) ← add? n a P Q inverses
  if R.canonical n && R.onCurve n a b then some (R, rest) else none

/-- Accepted checked additions satisfy the raw branch and both local arithmetic invariants. -/
theorem checkedAdd_facts {n a b : Nat} {P Q R : Point}
    {ws rest : List Nat}
    (h : checkedAdd? n a b P Q ws = some (R, rest)) :
    add? n a P Q ws = some (R, rest) ∧
      R.canonical n = true ∧ R.onCurve n a b = true := by
  unfold checkedAdd? at h
  cases hadd : add? n a P Q ws with
  | none => simp [hadd] at h
  | some pair =>
      rcases pair with ⟨S, tail⟩
      simp [hadd] at h
      rcases h with ⟨⟨hcan, hcurve⟩, rfl, rfl⟩
      exact ⟨rfl, hcan, hcurve⟩

/-- Modular subtraction returns a canonical residue for a positive modulus. -/
theorem modSub_lt {n a b : Nat} (hn : 0 < n) : modSub n a b < n := by
  exact Nat.mod_lt _ hn

theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, True ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  unfold addWithInverse at h
  dsimp only at h
  generalize _val : ws.head?.getD ((Nat.gcdA d n % (n : ℤ)).toNat) = u at h
  split at h
  · contradiction
  · rename_i hguard
    simp only [Bool.not_eq_true'] at hguard
    have hvalid : (u < n && d * u % n == 1) = true := by
      cases hb : (u < n && d * u % n == 1) <;> simp_all
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨u, trivial, hvalid.1, hvalid.2, h.1.symm⟩

/-- Replay the remaining `bits` of `q`, from high index to low index. -/
def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- Calculate `q • Q` by binary doubling and addition modulo `n`, verifying
the supplied inverse for every division. Return the resulting point and any
unused inverses, or `none` if a required arithmetic check fails. -/
def replay (n a b q : Nat) (Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  replayBits n a b q Q (bitLength q) .infinity inverses

/-- Verify `q • Q = O` modulo `n`, with every supplied inverse used exactly
once. The certificate for `q` and the curve's nonsingularity are checked
separately by `check`. -/
def replayDone (n a b q : Nat) (Q : Point) (inverses : List Nat) : Bool :=
  match replay n a b q Q inverses with
  | some (.infinity, []) => true
  | _ => false

/-- Every point returned by an accepted replay prefix is a canonical point
on the supplied curve. The induction follows the actual bit schedule. -/
theorem replayBits_facts {n a b q : Nat} (Q : Point) :
    ∀ bits R S ws rest,
      R.canonical n = true → R.onCurve n a b = true →
      replayBits n a b q Q bits R ws = some (S, rest) →
      S.canonical n = true ∧ S.onCurve n a b = true
  | 0, R, S, ws, rest, hcan, hcurve, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hcan, hcurve⟩
  | bits + 1, R, S, ws, rest, _, _, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
          rcases pair with ⟨D, ws₁⟩
          have hDf := checkedAdd_facts hD
          cases hbit : q.testBit bits with
          | false =>
              have hrec : replayBits n a b q Q bits D ws₁ =
                  some (S, rest) := by
                simpa [replayBits, hD, hbit] using h
              exact replayBits_facts Q bits D S ws₁ rest hDf.2.1 hDf.2.2 hrec
          | true =>
              cases hT : checkedAdd? n a b D Q ws₁ with
              | none => simp [replayBits, hD, hbit, hT] at h
              | some pair =>
                  rcases pair with ⟨T, ws₂⟩
                  have hTf := checkedAdd_facts hT
                  have hrec : replayBits n a b q Q bits T ws₂ =
                      some (S, rest) := by
                    simpa [replayBits, hD, hbit, hT] using h
                  exact replayBits_facts Q bits T S ws₂ rest
                    hTf.2.1 hTf.2.2 hrec

/-- A successful scalar replay returns canonical coordinates satisfying the curve equation. -/
theorem replay_facts {n a b q : Nat} {Q S : Point} {ws rest : List Nat}
    (h : replay n a b q Q ws = some (S, rest)) :
    S.canonical n = true ∧ S.onCurve n a b = true := by
  exact replayBits_facts Q (bitLength q) .infinity S ws rest
    (by rfl) (by rfl) h

/-- Scalar acceptance means infinity with no unused inverse witnesses. -/
theorem replayDone_eq_true_iff {n a b q : Nat} {Q : Point}
    {inverses : List Nat} :
    replayDone n a b q Q inverses = true ↔
      replay n a b q Q inverses = some (.infinity, []) := by
  unfold replayDone
  cases h : replay n a b q Q inverses with
  | none => simp
  | some pair =>
    rcases pair with ⟨P, ws⟩
    cases P <;> cases ws <;> simp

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

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A consumed inverse witness is an actual inverse in every prime residue field. -/
theorem inverse_witness {p n d u : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (h : d * u % n = 1) : (u : ZMod p) = (d : ZMod p)⁻¹ := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hdu)

/-- The coordinates produced by a checked division branch are the field
secant or tangent formulas over every prime divisor. -/
theorem addWithInverse_reduced {p n x₁ y₁ x₂ d v : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ X Y : ℕ, R = .affine X Y ∧
      (X : ZMod p) = ((v : ZMod p) / d) ^ 2 - x₁ - x₂ ∧
      (Y : ZMod p) = ((v : ZMod p) / d) * ((x₁ : ZMod p) - X) - y₁ := by
  obtain ⟨u, _, _, hdu, rfl⟩ := addWithInverse_spec h
  let s := v * u % n
  let X := modSub n (modSub n (s * s % n) x₁) x₂
  let Y := modSub n (s * (modSub n x₁ X) % n) y₁
  have hs : (s : ZMod p) = (v : ZMod p) / d := by
    dsimp [s]
    rw [cast_mod hp, Nat.cast_mul, inverse_witness hp hdu, div_eq_mul_inv]
  refine ⟨X, Y, rfl, ?_, ?_⟩
  · dsimp [X]
    rw [cast_modSub hp hn, cast_modSub hp hn, cast_mod hp, Nat.cast_mul, hs]
    ring
  · dsimp [Y]
    rw [cast_modSub hp hn, cast_mod hp, Nat.cast_mul, cast_modSub hp hn, hs]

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

/-- A raw point represents an actual nonsingular affine point after reducing
its coordinates into a prime field. -/
def Point.Rep (p a b : ℕ) (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .affine x y =>
      ∃ h : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
        P = .some _ _ h

/-- The checked starting point represents a nonidentity group element over
every prime divisor of the candidate. -/
theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  letI : Fact p.Prime := ⟨prime⟩
  letI : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨.some _ _ hnon, ⟨hnon, rfl⟩, ?_⟩
  exact WeierstrassCurve.Affine.Point.some_ne_zero hnon

/-- The witness quotient in the distinct-abscissa branch is Mathlib's
secant slope. -/
theorem secant_slope {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) (hne : (x₁ : ZMod p) ≠ x₂) :
    (shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂ =
      ((modSub n y₂ y₁ : ℕ) : ZMod p) /
        ((modSub n x₂ x₁ : ℕ) : ZMod p) := by
  rw [WeierstrassCurve.Affine.slope, if_neg hne,
    cast_modSub hp hn, cast_modSub hp hn]
  have hy : (y₁ : ZMod p) - y₂ = -((y₂ : ZMod p) - y₁) := by ring
  have hx : (x₁ : ZMod p) - x₂ = -((x₂ : ZMod p) - x₁) := by ring
  rw [hy, hx]
  simp only [div_neg, neg_div, neg_neg]

/-- The witness quotient in the equal-point branch is Mathlib's tangent
slope. The inverse witness excludes a vertical tangent in every field. -/
theorem tangent_slope {p n a b x y u : ℕ} [Fact p.Prime]
    (hp : p ∣ n)
    (hu : (2 * y % n) * u % n = 1) :
    (shortCurve p a b).toAffine.slope x x y y =
      (((3 * x * x + a) % n : ℕ) : ZMod p) /
        (((2 * y) % n : ℕ) : ZMod p) := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) hu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  have h2y : (2 : ZMod p) * y ≠ 0 := by
    intro hz
    simp [hz] at hdu
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro hy
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at hy
    apply h2y
    have hsum : (y : ZMod p) + y = 0 := by
      nth_rw 1 [hy]
      exact neg_add_cancel _
    simpa only [two_mul] using hsum
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne,
    cast_mod hp, cast_mod hp]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_mul]
  congr 1 <;> ring

/-- If raw coordinates equal Mathlib's affine addition formulas, they
represent the actual group sum. -/
theorem formula_rep {p a b x₁ y₁ x₂ y₂ X Y : ℕ} [Fact p.Prime]
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (hxy : ¬((x₁ : ZMod p) = x₂ ∧
      (y₁ : ZMod p) = (shortCurve p a b).toAffine.negY x₂ y₂))
    (hx : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂))
    (hy : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂)) :
    (Point.affine X Y).Rep p a b
      (.some _ _ h₁ + .some _ _ h₂) := by
  have hsum := (shortCurve p a b).toAffine.nonsingular_add h₁ h₂ hxy
  have hXY : (shortCurve p a b).toAffine.Nonsingular (X : ZMod p) (Y : ZMod p) := by
    rw [hx, hy]
    exact hsum
  refine ⟨hXY, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hx, ← hy]

/-- A checked secant branch is the actual affine group sum in every prime
residue field. -/
theorem secant_rep {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (h : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
      (modSub n y₂ y₁) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ h₁ + .some _ _ h₂) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one,
    cast_modSub hp hn] at hduF
  have hneq : (x₁ : ZMod p) ≠ x₂ := by
    intro heq
    have hz : (x₂ : ZMod p) - x₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := secant_slope (a := a) (b := b)
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) hp hn hneq
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep h₁ h₂ (fun hxy => hneq hxy.1) hxF hyF

/-- A checked tangent branch is the actual affine group sum in every prime
residue field. -/
theorem tangent_rep {p n a b x y : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (hpoint : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (h : addWithInverse n x y x (2 * y % n)
      ((3 * x * x + a) % n) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ hpoint + .some _ _ hpoint) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hduF
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro heq
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at heq
    have hz : (2 : ZMod p) * y = 0 := by
      have hsum : (y : ZMod p) + y = 0 := by
        nth_rw 1 [heq]
        exact neg_add_cancel _
      simpa only [two_mul] using hsum
    norm_num only [Nat.cast_ofNat] at hduF
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := tangent_slope (a := a) (b := b) (x := x) (y := y) hp hdu
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x x
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x x y
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep hpoint hpoint (fun hxy => hne hxy.2) hxF hyF

/-- Every accepted raw addition agrees with Mathlib's group law after
reduction to a prime divisor. -/
theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    {ws rest : List ℕ} (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q ws = some (R, rest)) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | affine x₂ y₂ =>
      obtain ⟨h₁, rfl⟩ := hP
      obtain ⟨h₂, rfl⟩ := hQ
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hzero : (y₁ + y₂) % n = 0
        · have hfield := congrArg (fun t : ℕ => (t : ZMod p)) hzero
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_zero] at hfield
          have hy : (y₁ : ZMod p) =
              (shortCurve p a b).toAffine.negY x₁ y₂ := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve,
              zero_mul, sub_zero]
            exact eq_neg_of_add_eq_zero_left hfield
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := h₁) (h₂ := h₂) rfl hy
          simp [add?, hzero] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Point.Rep, hgroup]
        · by_cases hy : y₁ = y₂
          · subst y₂
            have h' : addWithInverse n x₁ y₁ x₁ (2 * y₁ % n)
                ((3 * x₁ * x₁ + a) % n) ws = some (R, rest) := by
              simpa [add?, hzero] using h
            exact tangent_rep hp hn h₁ h'
          · simp [add?, hzero, hy] at h
      · have h' : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
            (modSub n y₂ y₁) ws = some (R, rest) := by
          simpa [add?, hx] using h
        exact secant_rep hp hn h₁ h₂ h'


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


/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ (bitLength q)
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ bitLength q) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ bitLength q) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (lt_two_pow_bitLength q)] using hrep


end Hex.ECPP

namespace Hex.ECPP.Hints
-- Fractions modulo n provide addition and multiplication without modular inverses.
structure Frac where
  num : Nat
  den : Nat

def Frac.lit (k : Nat) : Frac := ⟨k,1⟩
def Frac.plus (n : Nat) (a b : Frac) : Frac :=
  ⟨(a.num*b.den+b.num*a.den)%n, a.den*b.den%n⟩
def Frac.minus (n : Nat) (a b : Frac) : Frac :=
  ⟨modSub n (a.num*b.den) (b.num*a.den), a.den*b.den%n⟩
def Frac.times (n : Nat) (a b : Frac) : Frac :=
  ⟨a.num*b.num%n, a.den*b.den%n⟩
def Frac.recip (a : Frac) : Frac := ⟨a.den,a.num⟩

abbrev FPoint := Option (Frac × Frac)

-- Each division records its denominator and preceding product for one batch inversion.
structure Trail where
  prod : Nat
  steps : List (Nat × Nat)

def Trail.record (n : Nat) (t : Trail) (d : Frac) : Trail :=
  ⟨t.prod*d.num%n,(t.prod*d.den%n,d.num)::t.steps⟩

def add (n a : Nat) (left right : FPoint) (t : Trail) : FPoint × Trail :=
  match left,right with
  | none,Q => (Q,t)
  | P,none => (P,t)
  | some (x,y), some (u,v) =>
    let dx := u.minus n x
    if dx.num == 0 && (y.plus n v).num == 0 then (none,t)
    else
      let d := if dx.num == 0 then (Frac.lit 2).times n y else dx
      let top := if dx.num == 0 then
        (((Frac.lit 3).times n x).times n x).plus n (Frac.lit a)
        else v.minus n y
      let s := top.times n d.recip
      let X := ((s.times n s).minus n x).minus n u
      let Y := (s.times n (x.minus n X)).minus n y
      (some (X,Y), t.record n d)

def loop (n a q : Nat) (Q : FPoint) : Nat → FPoint → Trail → Trail
  | 0,_,t => t
  | k+1,R,t =>
    let (D,t) := add n a R R t
    let (S,t) := if q.testBit k then add n a D Q t else (D,t)
    loop n a q Q k S t

def denominators (n a q x y : Nat) : Trail :=
  loop n a q (some (.lit x,.lit y)) (bitLength q) none ⟨1,[]⟩

def recover (n inv : Nat) (steps : List (Nat × Nat)) : List Nat :=
  (steps.foldl (fun (acc : Nat × List Nat) (pair : Nat × Nat) =>
    ((acc.1 * pair.2)%n, ((acc.1 * pair.1)%n)::acc.2)) (inv,[])).2

def batch (n a q x y inv : Nat) : List Nat :=
  recover n inv (denominators n a q x y).steps

end Hex.ECPP.Hints
namespace Hex.ECPP

private def pointCode (p a b : ℕ) [Fact p.Prime] :
    (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val ≤ (-y).val))

private theorem pointCode_inj (p a b : ℕ) [Fact p.Prime] :
    Function.Injective (pointCode p a b) := by
  rintro ( _ | ⟨x,y,hy⟩) ( _ | ⟨X,Y,hY⟩) h
  · rfl
  · contradiction
  · contradiction
  · have hh : x = X ∧ (y.val ≤ (-y).val ↔ Y.val ≤ (-Y).val) := by
      simpa [pointCode] using h
    obtain ⟨rfl, hh⟩ := hh
    have ey := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
    have eY := (WeierstrassCurve.Affine.equation_iff ..).mp hY.1
    simp [shortCurve] at ey eY
    have e : y^2 = Y^2 := by rw [ey,eY]
    obtain h | h := sq_eq_sq_iff_eq_or_eq_neg.mp e
    · subst Y; rfl
    · have vv : y.val = Y.val := by
        have hh' := hh
        rw [h,neg_neg] at hh'
        rw [h]
        omega
      have he := ZMod.val_injective p vv
      subst Y; rfl

theorem elementary_prime_step {n a b x y dinv q : ℕ} (hint : ℕ)
    (hq : q.Prime) (h3 : 3 < n) (hmod : n % 6 = 1 ∨ n % 6 = 5)
    (hc : onCurve n a b x y = true)
    (hd : ((4*a*a*a + 27*b*b) * dinv) % n = 1)
    (hs : 2 * n.sqrt + 1 < q)
    (hr : replayDone n a b q (.affine x y) (Hints.batch n a q x y hint) = true) : n.Prime := by
  by_contra hnp
  let p := n.minFac
  have prime : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have dvd : p ∣ n := Nat.minFac_dvd n
  have small : p ≤ n.sqrt := (Nat.le_sqrt).mpr (by
    simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp)
  letI : Fact p.Prime := ⟨prime⟩
  have hp3 : 3 < p := prime_divisor_gt_three prime dvd hmod
  letI : (shortCurve p a b).toAffine.IsElliptic := shortCurve_elliptic prime hp3 dvd hd
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep prime hp3 dvd hd hc
  have hz : q • P = 0 := replay_zero dvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  classical
  letI := Fintype.ofInjective (pointCode p a b) (pointCode_inj p a b)
  have ho := prime_order_le_card hq hP0 hz
  have hb := Fintype.card_le_of_injective (pointCode p a b) (pointCode_inj p a b)
  simp only [Fintype.card_option, Fintype.card_prod, ZMod.card, Fintype.card_bool] at hb
  omega

end Hex.ECPP
namespace ThreesDigits
open OeisA242775

abbrev places (p : ℕ) := max 1 (Nat.digits 10 p).length
def threes (k : ℕ) := (10^k-1)/3

theorem triple (k : ℕ) : 3*threes k+1=10^k := by
  have h : 10^k ≡ 1 [MOD 3] := by
    simpa only [one_pow] using (show 10 ≡ 1 [MOD 3] by decide).pow k
  change 10^k%3=1%3 at h
  have pos : 0<10^k := by positivity
  unfold threes
  omega

theorem three_dvd (k : ℕ) : 3∣threes k := by
  have h : 10^k ≡ 1 [MOD 9] := by
    simpa only [one_pow] using (show 10 ≡ 1 [MOD 9] by decide).pow k
  change 10^k%9=1%9 at h
  have t := triple k
  omega

theorem clear_concat (p k : ℕ) : 3*concatThrees k p + 10^places p = 10^(places p+k)+3*p := by
  change 3*(threes k*10^places p + p)+_ = _
  rw [pow_add,←triple k]
  ring

theorem small_free {p q : ℕ} (hp : p.Prime) (lo : 7≤p) (hq : q.Prime) (small : q≤5)
    (k : ℕ) : ¬q∣concatThrees k p := by
  have term : q ∣ threes k*10^places p := by
    by_cases three : q=3
    · subst q; exact dvd_mul_of_dvd_left (three_dvd k) _
    have div : q∣10 := by interval_cases q <;> norm_num at *
    have d : places p ≠ 0 := by unfold places; omega
    exact dvd_mul_of_dvd_right (div.trans (dvd_pow_self 10 d)) _
  intro h
  change q∣threes k*10^places p+p at h
  have qp := (Nat.dvd_add_right term).mp h
  rcases hp.eq_one_or_self_of_dvd q qp with r | r <;> have z := hq.one_lt <;> omega

theorem large_coprime {q : ℕ} (hq : q.Prime) (lo : 7≤q) : Nat.Coprime 10 q := by
  apply Nat.Coprime.symm
  apply hq.coprime_iff_not_dvd.mpr
  intro h
  rcases hq.dvd_mul.mp (show q∣2*5 from h) with h | h
  · have := Nat.le_of_dvd (by decide : 0<2) h; omega
  · have := Nat.le_of_dvd (by decide : 0<5) h; omega

theorem divisor_iff {q : ℕ} (hq : q.Prime) (lo : 7≤q) (p k : ℕ) :
    q∣concatThrees k p ↔ 10^(places p+k)+3*p ≡ 10^places p [MOD q] := by
  rw [←clear_concat]
  constructor
  · intro h
    have z := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h 3)
    simpa only [zero_add] using z.add_right (10^places p)
  · intro h
    have div := h.symm.dvd'
    rw [Nat.add_sub_cancel] at div
    exact (hq.dvd_mul.mp div).resolve_left (fun e => by have := Nat.le_of_dvd (by decide : 0<3) e; omega)

theorem period {B q : ℕ} (hq : q.Prime) (lo : 7≤q) (hi : q≤B) :
    10^B.factorial ≡ 1 [MOD q] := by
  have base := Nat.ModEq.pow_totient (large_coprime hq lo)
  rw [Nat.totient_prime hq] at base
  have div : q-1 ∣ B.factorial := Nat.dvd_factorial (by omega) (by omega)
  obtain ⟨c,hc⟩ := div
  rw [hc,pow_mul]
  simpa only [one_pow] using base.pow c

theorem lift_anchor {p B j : ℕ} (hp : p.Prime) (lo : 7≤p)
    (anchor : ∀ q, q.Prime → 7≤q → q≤B → ¬(10^j+3*p ≡ 10^places p [MOD q])) :
    ∀ T, ∃ k, T<k ∧ ∀ q, q.Prime → q≤B → ¬q∣concatThrees k p := by
  intro T
  let s := places p+T+1
  let e := j+B.factorial*s
  have big : places p+T<e := by
    have h := Nat.mul_le_mul_right s (Nat.factorial_pos B)
    dsimp [e,s] at *
    simp only [one_mul] at h
    omega
  refine ⟨e-places p,by omega,?_⟩
  intro q hq qB
  by_cases small : q≤5
  · exact small_free hp lo hq small _
  have qlo : 7≤q := by
    by_contra bad
    have h : q=6 := by omega
    subst q
    norm_num at hq
  have pp := (period hq qlo qB).pow s
  have eq : 10^e ≡ 10^j [MOD q] := by
    dsimp [e]
    rw [pow_add,pow_mul]
    simpa only [one_pow,mul_one] using pp.mul_left (10^j)
  have fix : places p+(e-places p)=e := by omega
  intro d
  have h := (divisor_iff hq qlo p _).mp d
  rw [fix] at h
  exact anchor q hq qlo qB ((eq.add_right _).symm.trans h)

end ThreesDigits

namespace ThreesDigits

theorem phase_reduce {q B : ℕ} (hq : q.Prime) (lo : 7≤q) (hi : q≤B) (e : ℕ) :
    10^e ≡ 10^(e%B.factorial) [MOD q] := by
  have h := (period hq lo hi).pow (e/B.factorial)
  calc
    10^e = 10^(e%B.factorial+B.factorial*(e/B.factorial)) := congrArg (10^·) (Nat.mod_add_div _ _).symm
    _ ≡ 10^(e%B.factorial) [MOD q] := by
      rw [pow_add,pow_mul]
      simpa only [one_pow,mul_one] using h.mul_left (10^(e%B.factorial))

end ThreesDigits


namespace ThreesReverse
open OeisA242775 Hex.ECPP


/-- Binary modular exponentiation with a bound on the number of digits. -/
private def modPow (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % p
  | t + 1, a, k =>
    let b := modPow p t (a * a % p) (k / 2)
    if k == 0 then 1 % p else if k % 2 == 0 then b else a * b % p

-- adapted from `cast_modPow` in oeis-a341541.lean
private lemma cast_modPow (p t a k : ℕ) (hk : k < 2 ^ t) :
    (modPow p t a k : ZMod p) = (a : ZMod p) ^ k := by
  induction t generalizing a k with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [this, modPow, ZMod.natCast_mod]
  | succ t ih =>
    rw [pow_succ] at hk
    by_cases h0 : k = 0
    · simp [h0, modPow, ZMod.natCast_mod]
    have hhalf := ih (a * a % p) (k / 2) (by omega)
    have hpow : k = 2 * (k / 2) + k % 2 := by omega
    have hrec : (modPow p t (a * a % p) (k / 2) : ZMod p) =
        (a : ZMod p) ^ (2 * (k / 2)) := by
      rw [hhalf, pow_mul]
      simp [ZMod.natCast_mod, pow_two]
    conv_rhs => rw [hpow, pow_add]
    rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h | h <;>
      simp [modPow, h0, h, hrec, ZMod.natCast_mod, mul_comm]

private def powerIsOne (p a k : ℕ) : Bool :=
  modPow p 256 a k % p == 1 % p

-- adapted from `test_iff` in oeis-a341541.lean
private lemma powerIsOne_iff (p a k : ℕ) (hk : k < 2 ^ 256) :
    powerIsOne p a k = true ↔ (a : ZMod p) ^ k = 1 := by
  rw [← cast_modPow p 256 a k hk]
  simpa only [powerIsOne, beq_iff_eq, Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff' (modPow p 256 a k) 1 p).symm


private def rowOK (p a : ℕ) (f : List ℕ) : Bool :=
  (p < 2^256) && (f.prod == p-1) && powerIsOne p a (p-1) &&
    f.all fun q => !(powerIsOne p a ((p-1)/q))

private theorem certify (p a : ℕ) (f : List ℕ) (hp : ∀ q ∈ f, Nat.Prime q)
    (ok : rowOK p a f = true) : p.Prime := by
  simp only [rowOK,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨lim,prod⟩,full⟩,checks⟩ := ok
  apply lucas_primality p (a : ZMod p) ((powerIsOne_iff _ _ _ (by omega)).mp full)
  intro q hq hd he
  have inside := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
    (fun z hz => Nat.prime_iff.mp (hp z hz)) (show q ∣ f.prod by rwa [prod])
  have test := (powerIsOne_iff p a ((p-1)/q) ((Nat.div_le_self _ _).trans_lt (by omega))).mpr he
  rw [checks q inside] at test
  contradiction

private theorem primes_nil : ∀ p ∈ ([] : List ℕ), Nat.Prime p := by simp

private theorem primes_cons {p : ℕ} {l : List ℕ} (h : p.Prime) (hs : ∀ q ∈ l, Nat.Prime q) :
    ∀ q ∈ p::l, Nat.Prime q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl|hm
  · exact h
  · exact hs q hm

private theorem leaf2 : Nat.Prime 2 := by norm_num1

private theorem leaf3 : Nat.Prime 3 := by norm_num1

private theorem leaf2017 : Nat.Prime 2017 := by norm_num1

private theorem leaf48409 : Nat.Prime 48409 :=
  certify _ 17 [2, 2, 2, 3, 2017] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf2017 primes_nil))))) (by decide +kernel)

private theorem leaf4259 : Nat.Prime 4259 := by norm_num1

private theorem leaf7 : Nat.Prime 7 := by norm_num1

private theorem leaf59627 : Nat.Prime 59627 :=
  certify _ 2 [2, 7, 4259] (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf4259 primes_nil))) (by decide +kernel)

private theorem leaf9973 : Nat.Prime 9973 := by norm_num1

private theorem leaf281 : Nat.Prime 281 := by norm_num1

private theorem leaf97069424699375509 : Nat.Prime 97069424699375509 :=
  certify _ 2 [2, 2, 3, 281, 9973, 48409, 59627] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf281 (primes_cons leaf9973 (primes_cons leaf48409 (primes_cons leaf59627 primes_nil))))))) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem forced_point_11 : Nat.Prime 128228710031057690407 := by
  apply elementary_prime_step 61588470988583151077 (a := 0) (b := 97965381339202486918)
    (x := 115613735843579113749) (y := 78950552595504563435) (dinv := 41879978352130211521) leaf97069424699375509
    <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem forced_point_10 : Nat.Prime 1650775849967304312399027441487 := by
  apply elementary_prime_step 1350856058992383237279105276352 (a := 0) (b := 1518877918629904677734725382071)
    (x := 781941673861279435075818924415) (y := 1408301742382553410307124649668) (dinv := 181694619524062683578613588072) forced_point_11
    <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem forced_point_9 : Nat.Prime 2763761437556256004126170206153827010508559 := by
  apply elementary_prime_step 2634915914483911624038705411102797827218327 (a := 0) (b := 1)
    (x := 2165249216385829641239831712643128765430748) (y := 84310250676045139307034529021134161310729) (dinv := 1740146090313198224820181240911668858468352) forced_point_10
    <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem forced_point_8 : Nat.Prime 181253942919160951629635354732132233982058172869658622335927 := by
  apply elementary_prime_step 137709049568309511342221049288441462288578743003067826823632 (a := 181253942919160951629635354732132233982055824591703062911927) (b := 181253942919160951629635354732130848908656096783152789887927)
    (x := 8674858366226632232148063565076677527219737143007496857773) (y := 3876713505076196103125882375879643176315069351388525811121) (dinv := 79596739031649073165422606543901776375872955119651705372894) forced_point_9
    <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem forced_point_7 : Nat.Prime 9425205031796369484741038446067723971832191791109434269390893 := by
  apply elementary_prime_step 1540942196598553190282786480647938188460751252265409751896574 (a := 0) (b := 9073266853215540755083574188990968717560377003466662585160802)
    (x := 2514124971777047340484911818007455220718002492671209636876786) (y := 9173088632578569060424499014878894941450709991607247821827307) (dinv := 1396326671377239923665339029047070218049213598682879151020873) forced_point_8
    <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem forced_point_6 : Nat.Prime 1535554403780264516454009983633352189949532220221195257916573705573 := by
  apply elementary_prime_step 1068975218641067202523691015593071107285841429836703297513968479930 (a := 1535554403780264516454009983633352189949532220221195257916573705572) (b := 0)
    (x := 577408911048488752329315102287339639493576568258783134877633919949) (y := 1139562935120754279897794186180530835392612566943789984585473769815) (dinv := 383888600945066129113502495908338047487383055055298814479143426393) forced_point_7
    <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem forced_point_5 : Nat.Prime 20795684681753713369730136050209991177834916445914288714862862708116384873 := by
  apply elementary_prime_step 2907377239588475955200908893900487534818123274287886042878068377027586037 (a := 8376580822454917297171152060715004085902643586055788036527697233008510233) (b := 0)
    (x := 5509078623440980016046517177639241379466150637013230421493698913974885661) (y := 11437955033233005541588033458466667930961395294820689592841722461445437617) (dinv := 3104775964824699018139745997373746772983068214964625169583791368776968660) forced_point_6
    <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem forced_point_4 : Nat.Prime 2117812788642715510221571654029326098026239446082064761345017782389290914644476623979 := by
  apply elementary_prime_step 610616274312512380425920171330979745072486756368353102968535251655347906773184023479 (a := 0) (b := 2117812788642715510221571654029326098026239446082064761345017782389290914644476623978)
    (x := 1847686575299419577637729243903079689485310561817680648054575544451124686273867938045) (y := 797844048866513502287052714420102079346785599886988419565497232854823987866284600140) (dinv := 1804062745880831730929486964543500009429759528143981092997607740553840408771220827834) forced_point_5
    <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem forced_point_3 : Nat.Prime 891866028429952211957569584374753982357398114106769760636598552528892451010312876608982043 := by
  apply elementary_prime_step 298959941416670929619088044290028005143354036650983499891390553065698299598157705439478755 (a := 891866028429952211957569584374753982357398114106769760636598552528892451010312876458454043) (b := 629407744000)
    (x := 401534644109184898329114793509632799545922785431348357354752404048239513403904612167687625) (y := 253304219813494773375294009861014846894676732219932172388915268507529315590243799919741361) (dinv := 279552873008280836236047927264151877844084395460248924937813718338330679903967332774452881) forced_point_4
    <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem forced_point_2 : Nat.Prime 201892865146597013719092875994816071168389416848730473179733989383103161473408150282928286957701439 := by
  apply elementary_prime_step 78602544470122061575795335036137916391028764556165079013459520131014677013513324954753081062249662 (a := 0) (b := 201892865146597013719092875994816071168389416848730473179733989383103161473408150282928286957701438)
    (x := 176769929361934553204161421928853540014687280935357547244257845021597086131460519789977069928687206) (y := 174649593033784338963917504186902542804154988684295004748783204868192655986455337729070434807966829) (dinv := 171982811050804863538486523995584060624924318056325958634588213178198989403273609500272244445449374) forced_point_3
    <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem forced_point_1 : Nat.Prime 481514483374633877720036509247636329736608759184222111410068865806146991037254772992486988461834799583 := by
  apply elementary_prime_step 273785228184370312767995723552916771914993071696440903932344905005712468733302612307249205209369543491 (a := 481514483374633877720036509247636329736608759184222111410068865806146991037254772992486988458443704799) (b := 481514483374633877720036509247636329736608759184222111410068865806146991037254772992486910475697687007)
    (x := 199366811016202239194146724587502047419978483118222339050937384709783648876381245181954820728196999341) (y := 224041266892194433982790091048536187608555534147182687790852109493760050512195801329708335581611331797) (dinv := 38273925335835814593313682829785742511313988026806476719827187004277425376965576928761261771529874066) forced_point_2
    <;> decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem forced_point_0 : Nat.Prime 74033333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333 := by
  apply elementary_prime_step 24652297756795911692892407189378770995686752976723689909022412640173079714804691638885040257834938714046328 (a := 62967839457519682792057061149161771457458675239748485288965022672519054678731881160477241293375481929823655) (b := 38620850660242948546903657395794974404962480891317616119972640708957466165665020499517272045585608815098380)
    (x := 26198658898542400993297503957577901912330042689264233577031707374211871147026888403117731048442784876959018) (y := 74011694519429712510963474971905519707050392500484777740778085518611360203316468566758033769501234039703649) (dinv := 51523034812547265566715628171742515824385505149485777496716164822958020031637584734061454050677961740631819) forced_point_1
    <;> decide +kernel


/-- A cover by the allowed primes must also cover every negative phase after its
denominator is cleared. The predicate preserves the identity of each eligible divisor. -/
theorem negative_member {B p d r : ℕ} {allowed : ℕ → Prop}
    (cover : ∀j<B.factorial,∃q,q.Prime ∧ 7≤q ∧ q≤B ∧ allowed q ∧ (10^j+3*p ≡ 10^d [MOD q])) :
    ∃q,q.Prime ∧ 7≤q ∧ q≤B ∧ allowed q ∧ (1+3*p*10^r ≡ 10^(d+r) [MOD q]) := by
  let j := B.factorial*(r+1)-r
  have le : r≤B.factorial*(r+1) := by
    have b : 1*(r+1)≤B.factorial*(r+1) := Nat.mul_le_mul_right _ (Nat.factorial_pos _)
    omega
  obtain ⟨q,hq,lo,hi,ok,eq⟩ := cover (j%B.factorial) (Nat.mod_lt _ (Nat.factorial_pos B))
  have exp := ((ThreesDigits.phase_reduce hq lo hi j).add_right _).trans eq
  have power : 10^(j+r) ≡ 1 [MOD q] := by
    rw [show j+r=B.factorial*(r+1) from Nat.sub_add_cancel le,pow_mul]
    simpa only [one_pow] using (ThreesDigits.period hq lo hi).pow (r+1)
  have mul := exp.mul_right (10^r)
  rw [Nat.add_mul,←pow_add,←pow_add] at mul
  exact ⟨q,hq,lo,hi,ok,(power.add_right _).symm.trans mul⟩

/-- Every finite cover for suffix 2593 must actually include this specified prime. -/
theorem forced_member {B : ℕ} {allowed : ℕ → Prop}
    (cover : ∀j<B.factorial,∃q,q.Prime ∧ 7≤q ∧ q≤B ∧ allowed q ∧ (10^j+3*2593 ≡ 10^4 [MOD q])) :
    allowed ((2221*10^104-1)/3) ∧ (2221*10^104-1)/3≤B := by
  let P := (2221*10^104-1)/3
  have prime : P.Prime := forced_point_0
  obtain ⟨q,hq,lo,hi,ok,eq⟩ := negative_member (r:=104) cover
  have dv := eq.dvd'
  rw [show 10^(4+104)-(1+3*2593*10^104) = 3*P by decide +kernel] at dv
  have qp := (hq.dvd_mul.mp dv).resolve_left (fun h => by
    have := Nat.le_of_dvd (by decide : 0<3) h
    omega)
  rcases prime.eq_one_or_self_of_dvd _ qp with one | same
  · omega
  · change allowed P ∧ P≤B
    exact same ▸ And.intro ok hi

theorem survivor {B : ℕ} (below : B<(2221*10^104-1)/3) :
    ∃j<B.factorial,∀q : ℕ,q.Prime → 7≤q → q≤B → ¬(10^j+3*2593 ≡ 10^4 [MOD q]) := by
  by_contra no
  have cover (j : ℕ) (hj : j<B.factorial) :
      ∃q,q.Prime ∧ 7≤q ∧ q≤B ∧ True ∧ (10^j+3*2593 ≡ 10^4 [MOD q]) := by
    by_contra missing
    exact no ⟨j,hj,fun q hq lo hi bad => missing ⟨q,hq,lo,hi,True.intro,bad⟩⟩
  exact (Nat.not_le_of_lt below) (forced_member cover).2

theorem suffix2593_escape {B : ℕ} (below : B<(2221*10^104-1)/3) (T : ℕ) :
    ∃k>T,∀q : ℕ,q.Prime → q≤B → ¬q∣concatThrees k 2593 := by
  obtain ⟨j,_,good⟩ := survivor below
  exact ThreesDigits.lift_anchor (by norm_num1 : Nat.Prime 2593) (by decide) (j:=j) good T

end ThreesReverse

theorem OMA.solution : OMA.R_OeisA242775_conjecture_R1_H2_R1_H1_R1_H4_R1.H2 := fun _ h => ThreesReverse.survivor h

/- License for the Hex ECPP portions adapted above.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for describing the origin of the Work and
      reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may accept and charge a
      fee for acceptance of support, warranty, indemnity, or other liability
      obligations and/or rights consistent with this License. However, in
      accepting such obligations, You may act only on Your own behalf
      and on Your sole responsibility, not on behalf of any other Contributor,
      and only if You agree to indemnify, defend, and hold each Contributor
      harmless for any liability incurred by, or claims asserted against,
      such Contributor by reason of your accepting any such warranty or
      additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
   implied. See the License for the specific language governing permissions and
   limitations under the License.

-/

