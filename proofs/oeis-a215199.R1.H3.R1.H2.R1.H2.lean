import OMAReductions.R_oeis_a215199_R1_H3_R1_H2_R1

/-!
The 391-digit cofactor is prime. PARI supplied the 49 elliptic steps and Lean checks their complete replay.

Credit: @rongou
-/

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

namespace OMA.ConsecPowerCurve
open Hex.ECPP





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

private theorem leaf5 : Nat.Prime 5 := by norm_num1

private theorem leaf11 : Nat.Prime 11 := by norm_num1

private theorem leaf617 : Nat.Prime 617 := by norm_num1

private theorem leaf29 : Nat.Prime 29 := by norm_num1

private theorem leaf178931 : Nat.Prime 178931 :=
  certify _ 2 [2, 5, 29, 617] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf29 (primes_cons leaf617 primes_nil)))) (by decide +kernel)

private theorem leaf1771416901 : Nat.Prime 1771416901 :=
  certify _ 10 [2, 2, 3, 3, 5, 5, 11, 178931] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf11 (primes_cons leaf178931 primes_nil)))))))) (by decide +kernel)

private theorem leaf1087 : Nat.Prime 1087 := by norm_num1

private theorem leaf866488577124151 : Nat.Prime 866488577124151 :=
  certify _ 3 [2, 3, 3, 5, 5, 1087, 1771416901] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf1087 (primes_cons leaf1771416901 primes_nil))))))) (by decide +kernel)

private theorem leaf167 : Nat.Prime 167 := by norm_num1

private theorem leaf1063 : Nat.Prime 1063 := by norm_num1

private theorem leaf13 : Nat.Prime 13 := by norm_num1

private theorem leaf12497 : Nat.Prime 12497 := by norm_num1

private theorem leaf224947 : Nat.Prime 224947 :=
  certify _ 2 [2, 3, 3, 12497] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf12497 primes_nil)))) (by decide +kernel)

private theorem leaf2890496981356609 : Nat.Prime 2890496981356609 :=
  certify _ 23 [2, 2, 2, 2, 2, 2, 3, 13, 29, 167, 1063, 224947] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf13 (primes_cons leaf29 (primes_cons leaf167 (primes_cons leaf1063 (primes_cons leaf224947 primes_nil)))))))))))) (by decide +kernel)


set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_48 : Nat.Prime 14891753733054905338109 := by
  apply elementary_prime_step 1235019043870612519051 (a := 10913121117369335166359) (b := 0)
    (x := 532567596221372987348) (y := 13155926173801392699430) (dinv := 6451218712606060126117) leaf2890496981356609
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_47 : Nat.Prime 245501534395950528639207400059195592211 := by
  apply elementary_prime_step 54665410532572426299706342233997053495 (a := 245501534395950528639207400055804497427) (b := 245501534395950528639207322073058479635)
    (x := 76961117599699028546720135513069205116) (y := 180309930608208942981503340633660332486) (dinv := 33241237075481002880372244849173738949) p1280r_48
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_46 : Nat.Prime 33633710212245222423796084341045106588061 := by
  apply elementary_prime_step 20209418029970282711858193261394824350100 (a := 2352859840512) (b := 5086059506926229601479658690240007328492)
    (x := 14258548052670427992237227387063157809235) (y := 28341008992402246673766247369830585519134) (dinv := 11810547362069576664497759021135142491871) p1280r_47
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_45 : Nat.Prime 5020937831877292526814532478506296994909431807799 := by
  apply elementary_prime_step 2240543611126540401603604330838398603245055000540 (a := 5020937831877292526814532478506296994906040713015) (b := 5020937831877292526814532478506296916923294695223)
    (x := 1779379547187051671339048846675493535190537532087) (y := 217903884427638982884367303687514752487087942955) (dinv := 2310305995167196187617510125815646614666082023581) p1280r_46
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_44 : Nat.Prime 466947218364588204993751562907071309169877179920767 := by
  apply elementary_prime_step 37385155000049613237790053293285046474249743600115 (a := 0) (b := 381539068080923674191647682939398937689629835902501)
    (x := 173900619446630551856698135366610107347173059902437) (y := 67094789606527415672292356364255990523153921289554) (dinv := 50820396706444784986574920689691645857915759206039) p1280r_45
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_43 : Nat.Prime 680011710014936186260956492203989186285786624084552647826803799 := by
  apply elementary_prime_step 635315003716712265217920473162776615975599611843994361339607292 (a := 0) (b := 237275591235975889838134571599681632983489075457818412371678871)
    (x := 224372018281063757785327743931033609707869847402789310962879907) (y := 401194006274128655820955169806458839072208961304050024998233041) (dinv := 495417169553916658433733143146449794947715998191961560687900103) p1280r_44
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_42 : Nat.Prime 1697309228197280720907347404541156294642407208254534363478743254097 := by
  apply elementary_prime_step 1448464596706699253446716908579788058691333514695260676762803069748 (a := 0) (b := 1)
    (x := 426611333226457106827529096612569057246795896287426803078589623338) (y := 437688668580907518379597547474221070786267355498587250765371698568) (dinv := 314316523740237170538397667507621536044890223750839696940508010018) p1280r_43
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_41 : Nat.Prime 60421801739337609920239320983045524714577016473180517376786263274748027659 := by
  apply elementary_prime_step 40571374721202583377864612668416535038499222951829395292474075408968468258 (a := 60421801739337609920239320983045524714577016473180517376786263274597499659) (b := 629407744000)
    (x := 20566836946858370884269290358937818725379507622202734897048805594339191277) (y := 35655211831761353736072343756418177464638866584727481707811612523088612389) (dinv := 42804440559811027154628005359330580542180960269352560886821341464946415204) p1280r_42
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_40 : Nat.Prime 9262412543755668657768497477826576994636433832396273240953425934526695540828293093 := by
  apply elementary_prime_step 3525999098240806136257917808614348440715979327082422007532229323071088445219002549 (a := 5240992652468942619699502625555882591341211004593321377335675832290927668073762612) (b := 5342366781534871846955124292130761052990271859161080070272181256760007691497498882)
    (x := 3959618516195999880160893313206965954636972665944211255477236024533667703208539317) (y := 314148562533787139523510442660825187765232604819189680413736367394867273566215964) (dinv := 8969194410528653119543892539567396003451920749399272347925652492996830926296839987) p1280r_41
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_39 : Nat.Prime 1041185950564130955216535183133969503099115438647843595688165862124059655244203560369947842743 := by
  apply elementary_prime_step 159232916644340678275532050455129131128358654321923402261731096491184731546600022456072519078 (a := 0) (b := 1041185950564130955216535183133969503099115438647843595688165862124059655244203560369947842742)
    (x := 783876939084021564224284983956425909210854563824825681445381686119912300900362290263462183397) (y := 957836882654554004890135793101503311985480802839667716588791852200138119776695723220950410729) (dinv := 308499540907890653397491906113768741658997167006768472796493588777499157109393647517021583035) p1280r_40
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_38 : Nat.Prime 505084707604107029045797702107467996163936798762354171485396402648218779467833253851184773250446917593428619 := by
  apply elementary_prime_step 485157576897951432503267104356142132358812392936971616044967117987051167192314598644532620248445736561168241 (a := 505084707604107029045797702107467996163936798762354171485396402648218779467833253851184773250446917541760744) (b := 505084707604107029045797702107467996163936798762354171485396402648218779467833253851184773250446741819317869)
    (x := 330225946432826027417806728908207969856221033050866440699810903674936113037535745506339795143759463929772632) (y := 308522850803318213625451690736034363537130487265460550531825683761869821865915826966339850751170822544677791) (dinv := 302592208335258343137493307725892128542635896516427679352165028593307962352206207368661473556287924141140069) p1280r_39
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_37 : Nat.Prime 60172256471000082691313017645168984786998282646955539511999008626727070928057771660446619399979180352149894785623 := by
  apply elementary_prime_step 7866696030553740509649007111342852810104551409311067644727403065975573126823530565804428100846966842521092994732 (a := 46755447528566557248914749493182676002617955954884089644603022045815925366328088776336239758787760366663939772596) (b := 26272956265365776861857907319718481197815950402982949089321914487898709685409576996797308271035135735888355954940)
    (x := 31998746200718002050715827242611008109667340125306963435681855852627496294342587632813579142134232157390571593143) (y := 27107528395474525338594412353279408352533645612254061066708667984832732794915889537769782574998627559135359357516) (dinv := 49710195152816393868964251648786368220263392720459623165973105247465521369465981295030547641076711450330185012330) p1280r_38
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_36 : Nat.Prime 482822185923304663515095653584835933930874219959171249044311662072353706201769812816253590180164295436648200190810053 := by
  apply elementary_prime_step 284228989742139927159468646158655948434368270920804991867695889026328026332419853388124089825379911156187359225807584 (a := 221860029979124062994891937047055032185902636046422405222323397668458721128534517504329231212748776431408281028704040) (b := 471876295335442150392614695706703744811785354351770514567674726281267370323127909109414153927452495727997388739845619)
    (x := 401586085799619815502783224065357229977544962181001219640298610914198508788158958328742152029341538444646450779019757) (y := 169473786805113340561612781789215637265762390111049880431252414752525873513799791611285666178337688070347426479901634) (dinv := 105460992456733528100431709368182996516036931333427415965897048701468767997553447405546020495495058097301609824344082) p1280r_37
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_35 : Nat.Prime 5421865945317037069952404564165808814628615770798058499634614689489141234452192749898439489605525318339761250715038190500097201 := by
  apply elementary_prime_step 3859446888256262830158694765050833695585101885351448321667404659199634211932835026397010160389060011086791156250967656666866519 (a := 4461906480829363499401453712235962671290487651207742900429527100088903487470849196227378108741421556224367583604681595520579090) (b := 4139677030727686723162171681880108582316789670010215893172707220163254006638764954764292398683597495552094260136425762950820515)
    (x := 5140168365304028082117718515255519405305925936630789506776434468486140001121415904155403656601668994826978039426531313991301160) (y := 3484412195585518686015116627534194639457414525795103264945750611221649708831968402939038628354230672210336695556971585097437884) (dinv := 3223303094721989039624373020134409184882479586762377329823796588158139180458692563305925196839683606049114070841099666881578084) p1280r_36
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_34 : Nat.Prime 1453060073344965934747244423196436762320469026573879677902076736843255364384296261606996151888556602044474442004332022829400318349 := by
  apply elementary_prime_step 866666359351074010866499166452666954054659059494230305158902494690019711253358750112395939030177874672623114382659633170441484380 (a := 1453060073344965934747244423196436762320469026573879677902076736843255364384296261606996151888556602044474442001983744873840894349) (b := 1453060073344965934747244423196436762320469026573879677902076736843255364384296261606996151888556602043089368602255936323567870349)
    (x := 1104911016499998102087909871144625839533516004442422532531748605347165156472930637018461752260009558351058067170788548432987958168) (y := 1197186500923719990882852034499199201682891042752064114959663533423655306572421975850989319444070352964720117825296024160928200633) (dinv := 129650815651293941723040905461380841892737238237003218426966269275679072328365816791508811772352811165880560362844904550568788182) p1280r_35
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_33 : Nat.Prime 767768118559492613774721533703004383242194097313307176079143799831779893691483543866277886509507790689783649117808658271868136540842131118297714407970831679863857723 := by
  apply elementary_prime_step 346592665005344345095549648638271153955610082444084510745494154294753145744003012633258209750439579191122986475989910235411291770894959571511963510528426728940164284 (a := 729470543828660632133240723613770693162818479870824471535732881525831389113767352620244269604413708436318869641029688803828175572561519924514399517876216214438453719) (b := 365611057288959992341084226786753718807727533553037241434723218284792439709422688217830677839262080823655583001951437848672092513038575406298596485744244347610401726)
    (x := 357033150730216683231946725729899547807331013337281584311973613825702040783680252123461123617952338668604801771959227676546736753218805224785300514356709885060815385) (y := 248957727903609994102326888800468540906949939874107451814599128928963119691446546108860430686619925451123908419042329713881723682877781654559006495205303298732330537) (dinv := 112795199226188106011982417357601417878716011124354333045063329424984169224343018291625585945620521854553032150961092587774184198185017930762013006253011009223819087) p1280r_34
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_32 : Nat.Prime 22159323437864075818766012905736112509136206036656671715996248350744831291723598043070950691263243378312408599621916624142656348681055373549458016016229135101707418022843 := by
  apply elementary_prime_step 4264911647880956927722796380762915285858537445460774226807437728864492875218009285565796932692317469242310582062929392602031546358427322138210222235598233962146063486186 (a := 592780629489258451126015483353721743258865057789503387392534378395126129283135860261819766929704958191814663787404211145455040454633687235423468788938087522219837213359) (b := 17732169651516539704835076562962557554309184502818509852321893553043816679513220338819046225836760172323907265514826894241627885410444782588420924195824871542942751484285)
    (x := 14018197107975230244384583148261142915916227410222973781299444585526838250582310349478917155906758863609294205414317565882639250652429443922057089791810200690144822487285) (y := 7989304889702872996253566897568587982768951699883624878728526939438306383827518064488649821499669622612553343700534803619619425818668405690607066838622426028666564982615) (dinv := 5896038428794845728622867082008189941270175807725070048019552677747797788320492353614590907193089854411989154991157370300063652969250636116170595252201427774605687319498) p1280r_33
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_31 : Nat.Prime 1436824093217050648903189361607827845593247190774913027948286932766285516792108631954722726616392243299050073357927835973278019667021217247380412464017945615529828663717937655973 := by
  apply elementary_prime_step 674977621428926314104729239935015402807335270242671813269393723441342944916266357059640457341153521360373061557968234463391658293392745554278578518066702665413761752520736098394 (a := 1436824093217050648903189361607827845593247190774913027948286932766285516792108631954722726616392243299050073357927835973278019667021217247380412464017945615529828663717885988098) (b := 1436824093217050648903189361607827845593247190774913027948286932766285516792108631954722726616392243299050073357927835973278019667021217247380412464017945615529828663542163545223)
    (x := 1009045850893857726679520185954682299961597501378226682195340578569709056823321674011611385048248190706264267557818708075225681246675364931358854991755971354442968543723836566103) (y := 1044419618847717293974861768663445376651588025683370836324594853058793203056210440003050448208717825212669505850914626142350011991683556590584553359311854173984720380462330382879) (dinv := 971696050530397563383053518195406284004619468083577035581545652719961368392233222644989881307789801485811513646854810040366756854250754749170709345010767876403652633434122672796) p1280r_32
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_30 : Nat.Prime 1346304175344376458022288431826534691320872617756093507187544856002009529234205788141575195782603070354419654172999451235100956315826663678393218285811918952023915170082721346733621 := by
  apply elementary_prime_step 575252016052302787805432301681998601016981033353552260913887740258251411688449468476079933783503007901170020882713584802693370347672082901749993476762084805162990048818933531469922 (a := 0) (b := 44922974537244620161228881563328286637126350040732831654854275955230160042557361240620247129470171366446210721741084608151375516859492411074772985249140705726235969686200688746088)
    (x := 577229093007794955159410984739469163679081082612473851108312088757562076661142928707988971046668444921132786266225027566089882264800761791256264820828790247901347168021309239584456) (y := 1119776379684427608097581951078592889650627760080391343145456273833561347681109888586755590973639519425701011944509967223157874965508388316833859588140827180121888744090150169232595) (dinv := 980322618818353582011231107456462653436742166828653856135562571432949822048600578679669717273008282148292176557455895941387678683496043864633560278054109387443681435612945739202164) p1280r_31
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_29 : Nat.Prime 41735429435675670198690941386622575430947051150438898722813890536062295406260379432388831069495324605586811214710970046589234064393503876209805070483801053571029322909363138285191493961 := by
  apply elementary_prime_step 20891857685334718527757758019672070730023130679499311633459066505314311058042206076236373454675452720699659511054857493734329052165636827321664737607792857676091931006471791277597174100 (a := 12643538503868640867106168559542312030661840357527365047089009342525650985969077841454765006721288614707229968333805694873331880771026272552192295098423097244196681720440214033897663563) (b := 37677763273171353539448292000156941780367409941342835909097949548709321188225760124217798576153370751973019006686770791859187963722795062732149192751027031000777031144452167255166738828)
    (x := 3177466413100809970286782144864166620973527905770008986783148158824818428445689487746607928288671123302526601088198439169419183303185129347579316290375114830935460390849937603392612604) (y := 20271629917476821327605998356639352653207065527218558167004575599907785610842789948243980761025653843400135997146479731026410679279919361676272440444095797111766207460314568328552667445) (dinv := 6747846228823140815000652905384093055079722998126449494878763245867219430031945068339956603722380726973122234588555718872012161559088790701969272854160394105756489656580523954331565831) p1280r_30
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_28 : Nat.Prime 1344006034117063607408444385473406796602787888197583855570775716932814098967802998861217526931030803918108945876016046646045666820438585362479050115636870687793612298782020499986327669302343 := by
  apply elementary_prime_step 335492853955460380907972337347311804788802085961557589263301033178316320770304069140535935498082682849994211227229840830743542900848136130713430355016148708864101920607675003846117678029844 (a := 310351744883702700718113086602897870319142117361419858373053465155901840726820600490349290129493490190840167784962139405547239913262011456850837139175013491794657802081477952851515164958242) (b := 1336390139731959436479294561808006033097611012549401662658769794966741545028101072540177738510903803402650794951413237011060016501064344482051631813628389643940426761870355000464646887923990)
    (x := 790900530329782618380594692089267530599922697862358948421483710675778119061191761908751551093933504841367480082122375303835132948598110003571248839184829416938347059272865567679327415502532) (y := 956839592936504005590569771028242867926885040792690162552422154341089660474706508441113832159831240870488085083918255106964854243077399064696950377112411293575371878832508795144776618686287) (dinv := 538239338428888563217501906736560065913862973737599714639391323009644629489778764672745424770451444172971214303892894038037446760433650948679202923467674250522531980557738042368758752453311) p1280r_29
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_27 : Nat.Prime 7020493962122662995715455641376898557442346255715173921555677345723273229653205220373598286885198732406333315146090325043746163489724105662397814172421220935894578308275790430144555166021966294495167 := by
  apply elementary_prime_step 6079514250315934991271446909193803078197894497629226559610308108576179893293986638160548853168568221575007883210187779348619806292690814616392467908838565065000075055129121035982971895519357620562805 (a := 3733448155168489484309688008286526787858506462397352900026087818655350827018493944537624625766135476214286527463198657261944064770860948098142310313536687198703505744247640525186175338605855495855182) (b := 6462611913667289806609436009103075003328199645219816677005943387924899555865752460209848819015703638387943368522935655351600475763977409213466612393639704182391730675950475782326877898428363158620913)
    (x := 3762249321061250137303628418117967156228385043281156999335831799394878963198464586640356793206087165514184765231742462223591711659443451713326326186513903604574449146671574700044531893593089896567) (y := 6720261515618432798523527671685849716045265975892316258934728545330061488411693069326973649484462945484634073209060549476289673719122497820080646572551776601220321893084821008215398315018278060151919) (dinv := 473297028285280604549716555918290218868524405516507881455603292161944421456308020423902564681705859581047932784819462261261959398801028335756831187975837154411461864193933516774149466071718311501711) p1280r_28
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_26 : Nat.Prime 14040987924245325991430911282753797114884692511430347843111354691446546459306410440747196573770397459761344521378100881820590043665831999701450762615766168189299016823652779563494995141512379919406429 := by
  apply elementary_prime_step 1782163444887617407062638967088877354755863661327387210185607749338975918431840259360040486592895824090003116970253754042656174177591028529011147808143695217931606111725246018957257721228419147757299 (a := 7702305668969079897218813162001854904240632776525522724538556873937476945123394367025031275568108678755783699679949333785921263022881574661903502208347334035708404859189674990104591246174095352132297) (b := 7020054258529944108789723080990357232675575441957110568592164107705406392047893777926707173648750514963462773753256834209617390311696708612094731876324314359432514150629257706839477159472085118871797)
    (x := 3520049553310923887583065218975472999263360381671101897244376726836742269331493337301439623061164249512511547696238965321275191294000507326623968416983885951532699930532497193777811482774871652450210) (y := 13624777390651066895198829208036572665037845710691191555600821000845564966965372097649710642779771201807013202143995608321715895890390315316524225305024637554237745202916295354289282840487805846125922) (dinv := 377314929560083223951892239581791137208468598231087342828195750283228672925858507644261760855640814093720447703136102664393802050639953183936985586339181188980941317786318136788987252849275778050605) p1280r_27
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_25 : Nat.Prime 4530236155123952443128177596330318462657751116403254606084988558547125187387055105257201859716638249184030287451465701489856254265378336721073818931931275403714015716908441377957240873178805353615081794380707 := by
  apply elementary_prime_step 2328663775261500599245403702386176867497157010273956070563770664962091228716758487559813419699947450299660869834377053393051940414264476726382049063695361771991930994796596048415751686425625045991676052638983 (a := 2324002143799410587316301189011961180717553184614048253482139527644021503004106507137125787018161203502622534395014733996970662277302444403571901365411389073128046333328523771470087695051159033080542689110409) (b := 566554442248269659876996886190335932410162452268076939190806329740153743217924210746071618029192064050085996173002481618043103429244958243691468797372296581452694882391984435916489184869531655628042135173383)
    (x := 3312989239674193484552200687319087473318820195382637554387062172292759871639987043981542813335066622565400830071335172772032199250317227754646925291629286463283825045785764023219917527338881469366471723906618) (y := 1480265493224980488110085790983971678830591443936859314752054550750063515190061595041918923872491387232120530623874765888365255444676770255048391771589453585721743264784910544193178952006152746869889070958502) (dinv := 2911504377989918294616287492591548947403555106114999960230579571871589698358806137275935311138718266937909086435185898033763348794662521617619625608465253638799152399801469861431592091487290424793246812640945) p1280r_26
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_24 : Nat.Prime 1388260716485886721169168563245344918281780379630346593972086642082920824009515788767288917974585517518259512093184326941912309962069128793777538211760958812536081073225758727665879205124615910663028633301632759459327 := by
  apply elementary_prime_step 1299010787987043154267351951326907106580907644437871977586609828945782263556821027425127119011714850403028942630206596341346130455140271707173073616812842573367785166762104899283558742566784053673478301047467607804563 (a := 546087190287817277810655680713468372102527462518552205275075465833374263502108019198452721627907869095396340247603204289807843970814315327528417335108510370776421821523407738129371909099887221200173147178349813330851) (b := 535944549577750009384594584569380881144423954765173130757842446202486056964903602868115965280054896100584187332871570123264180205565470361096184342989137627983951364946999003684372489871189707879868273167703413263685)
    (x := 630030042250495131775014504509989877540042184693852095966124065308207965247348740993946394198693496449352269624131567925647620153913944525730794469076712072378389292585886618883809225395123050622253752957461285840996) (y := 907740309469603134606708903322928023256121363843791942635969428532552950604103861113238572986205629621191210441209126990375425267225194588644537813328542700731424368751438993640006028799612876959433067786031178763831) (dinv := 335370715652465365044163421735297280482283150658065269571624162002204617840991972588809607871575125770370585576733912925801448991721288169064583701967041968080991538957757397880662587691140979205115623145645831200034) p1280r_25
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_23 : Nat.Prime 191756045040420690104757541530891189592146779185634448674928466495825240146818185689796282097514928225779065931453112737913351985548648693438412746171729226885332463334613047298282273283447559534031336381097218836674378189261 := by
  apply elementary_prime_step 60016769424468921141382758359469134639847090542868593342235694013934223899205479228413239789427918941527580153437236000253358868046330002562481990041803262861513219835237844305068909141056019408717584432992475335377856095774 (a := 3391094784) (b := 83211749637126749493289597803952232490428109759061468417201561861924777027202331195302372427251059242089023190304245425848609598036467873964344455676383185898939031562111713032185826393994735284626463473229681566300665659799)
    (x := 46038550232675959021883603555274074580686095112719883582291923038421954601866732350595294552543039511738367115472700321356855280980397637455394006425427012701137571852127515166102437667785781934851625075608499829689772864899) (y := 42760900400157474916274704138273967907283352831469221189096978883979194369951472009457949646589454667802775501160758877945975561281182799953383426081431209631703621127576203700983454456956563893957227605573035683983718769169) (dinv := 147023374349321591578786352181110220157437253407559288299891013791857548007718994187855197240518234259484729127106934292821279553318274317256122577079765630271033851476687178975172845954935512384558073326976117952374012622624) p1280r_24
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_22 : Nat.Prime 1298188424923648072009208556164133353538833695086745217529265718176736875793959117119920829800176064088524276355938224738073488395431708140819024199299942228226663863358365937844316317619553023197617684537663107011762518137533757 := by
  apply elementary_prime_step 986863602218265043447367761579345102871369238214848480164655575852341801951033043854358108270404093223394804460698207167203189283936565141289367477984805285953535037466706834586765791326975131357789876873702566679622031095425434 (a := 1182224416672089645168179534919393601114563303468895073362582724927024665605913518861997182780903431719280232717397605065629824300297721675984186002051708755092047862365322469653450244230223437371390399323653821752158567824681667) (b := 0)
    (x := 801713371290767539390079888627070169987921764803467923758037875074642200860016878906962294062922487742720403392340102961255057628508172733870406735336970897033118499963655259547816710227732161934789557324020816151755189341049099) (y := 592850282669565171705319181392253998556790730283676379079016956753404376066535690203631552313356948302236709156354071350302841015340837046023759330728460498030818258064646657385198953834395289771184254585165791447143555342003384) (dinv := 620103210398934429294347022770881738663349249638910072722962110775940385349968158995479503145269873951951127268333957450925828173932357454200802550337912745829677931430922101874441640462444115142252020965329232190980271490553856) p1280r_23
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_21 : Nat.Prime 1526013995623248170154036808572247896576524969441187162035931447463618266650354339637859479959130174331267255311868603825305526487865465674640872744540521320273215205143245951105460461838747767688398405109593366469834092499085869108103700489321 := by
  apply elementary_prime_step 617063205504906248684258172370157274206958207902796233845213207358805978048756514780435994391268111345419908439544627905806605858754582990699462653873924969750741595652493395136805454661528310435577802742310783959457795501692990281489481963738 (a := 1446258577324180972206471533670621531742314728648237797833302635034829714246304754449797191398250154960497028991334779742519834922645314080985187685153957917580849659598301244053101246663359908422991497541992595195915060738449280664543236267056) (b := 954076528216947409498441940812186516434763238059554805281956075506655133163325643023154942357307060664432857058460843103976917319028958626257057997790667143780068358165197392426238901818868153494086582267672740911556865197661233487814319328349)
    (x := 666977107991770211692567515286550945876455103321141804084377967314674343924761383882144688365125860151126552357672566600776920562650319313282373489552316874656317781634224467755859251057214547461611491983091995941601290597829035052308373230644) (y := 123217115512184995941586981796945155922066033740659656799373352275883995474295085344784513097322509974047902301751387011464481155279327392621268076944817085834280528226577630949331923663600964196600908142799791479894989121327651183461078202992) (dinv := 210616459377658645805223645752949959445391160688078754864891989461920811139457496561182502491605002868243404982145940533949636137821856277724407127668350599497952599112948857184119039195462614060531912128516619570012766083654008957735832617631) p1280r_22
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_20 : Nat.Prime 68543671542666295902167521139425178609940043053495793284484173783159638813953702404063165240866178050923362378461160951774898414981216137505914580834465870468991645899220373587758117909074722500583255828903981728549568157337243136270187337464415146841 := by
  apply elementary_prime_step 43019104743477165350262881054399185764191970206672383417607346259171924870981499559728944838852012465804411114256213289855351299458890533582558840884201451321626620437972659859746930559362267889407344026479305996141041790294244180016336759959525214327 (a := 0) (b := 1)
    (x := 35558999309156056141291089982928684498571523351201432095547174022574592554197680128313381092356730455394181271386100787469836285250879199229435506964928216671633994606477535211976833036542605648625488441359691884603446619814557730516618003581792006672) (y := 61529832994990625170134456387329967245000970076250294065527483540587891494687055985194696411959840720996837796632842240141980603683931542293124554457920948944569532604089133318666447053049785856933966270251229238895032191949445341631188626763148801510) (dinv := 58389053536345363175920480970621448445504481119644564649745777667135988619293894640498251871848966487823604989059507477437876427576591524542075383673804260029141031691928466389571730070693282130126477187584873324320002504398392301267196620803020310272) p1280r_21
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_19 : Nat.Prime 1028155073139994438532512817091377679149100645802436899267262606747394582209305536060947478612992670763850435676917414276623475993910070983010512900644763761138619640332813370026089695483344400079627526014468303176061645007332788686026741559625217278957 := by
  apply elementary_prime_step 81544822611684195437489824884397149359472405080203005249358553685316841532591181074084331942589067169692293547197542045340106255649150985377388814916317201403584801171181573993632495899853001698928345861071215669427292757244541643289350530482333161079 (a := 413490034645414965054821455190376222743005091313520419310628236848276256849860095483264363103404664671522146151730742199478232413606126674886453574627435994865688252613463167308464960603167458407411226221031348777054489028076723369096709215294682917735) (b := 809088337539306149770520072261934280546696589533111565332815598498900996795113442119930217655229915461304878114448141271564053276074377775784128684244796689445593493606001098337058747762135987991079169773663608350921153726069282341212028559270579230639)
    (x := 702747327881770410650960918319457053872728595088077976619121719619652445974305145438249674018118568834331069235636901786427434333711528261818036449926918063370865878752592799366997807289279689758125799305929253040978939819417621834141555969181461972409) (y := 125893091176442065118027815364647115999054992711353052195158656599180122204675289893613916068579527086544822045082574573719320069731491694626719373283652042019602239346872640487030072999196376368152318603683311718262173989445210563530921454331220977327) (dinv := 501251751966292208067226337678538188633298426935387631745515142590349091465503524903000848446773956834885342666907672401251337487223333127904110296243683823145400655719108157934965302631583522691437338779079079889521671322042257306903398199032766611706) p1280r_20
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_18 : Nat.Prime 3496309803396732358139404976937873717882703434452398409860691492468649866776707779542564632247452159470331620486074621301283781794136931685651904547124717761093793563704144388691071761138457073000837353525320376075441174591350928439313808952232607447754348299549 := by
  apply elementary_prime_step 3364590281098879569349655895910901042989273021231116820604319195560615159885671804460730837063103216770897626237169189236054717932809439819628827473923478602656470753945906194408957255675988851126154866093910835659561737552864453835828191026546442799482087744059 (a := 3085294265945518434442353597621098803568519063501690070604188045766385901974099295051918422366330807284491221267499374395976114225004789813811176478085959982620923252868653961787714640662645378573821670705201823526825969691017367979021776967482321724043092465228) (b := 0)
    (x := 969875795360417385774567566833435926542986243956670864410414901215867492766093473315672160282503180228419253152843422594221696170275399965169443500807999971191989021681864111982215422101355188904564842478795373307207943792525322270474269574153720497433074233) (y := 1224938530325658590527781842753725505154882671282474319086709454133929873808405782190486719101894238190630969861757108855201954473810062604529843773443084954654610694409991124447476256174590149842078013619955077751961980251074559715602987108987779057332919008007) (dinv := 771323566486379608610588399405274700892129765875422517651047011441596475493524823762979605591582701821122805316874843598994028556251197453452794119521489995655230813217163490446928660165661344643455417676300455881706492422754341994755444241870580431010773116307) p1280r_19
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_17 : Nat.Prime 972673387304970942034382464584116468314968095464657237623244373204778392937280104268741480691241190764646256819225959646017148095128832822328489349479153825752291108100111571738585110263555247995400948399431789214526061360809576942419628949786886612650864740090702121 := by
  apply elementary_prime_step 649772857610150117391058459587742365602447668890866767414791006098154619017185029078590495532062143816559858194566980724240566134233499041769273795146406341001819445076868252863582529585908640578606163732262585025532597121187181317007230152050349257567725904379576361 (a := 918482986502935859837237783276416738743944971880968008714099463474434993032487181009542635761756695046008039489247809239712882238494629489460304928429383615467712955861879298327550751280739615957031730822450566120299487918435683550132283742039721203141865942240373642) (b := 715004629773450108817399682530076011722787201802102280334049853098735688221785508319220322006349570477692142902306663360047975367541416440015026051025185413328100444827398601431433601827123005587096641462762869035902762419295634552059916770122425422503671609037926098)
    (x := 890116511210779780848733608690858410251170553625354153066212829834154515116883737689093940865257715073961868440951753959061823928715967378160657737240609855327883022025256378584181215638648311320270842435005310825573501033256863093593583936509432697035951647163178216) (y := 846834619957573990681228718652141440433649325383568501237250368797832245691055590680922797186383844905599986661383111686969299329224109080751673937869767769439642615019117827388930112951698184497914025105783554802785794610850558511128161218525440254259147146395668819) (dinv := 869240683556354625612849614787054054147467049162188705481092978071512311336091216344852470748180530863889321480999112795347594298217456096903481783640816310960424485685908773784409559160425692929560087659096244912699396007257246677213505552587748747396677820284239224) p1280r_18
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_16 : Nat.Prime 507197619790015182811002633009993780053435168475759122586927908674512078661965898530622438882005645200652496679614918979536703822760644504993128496463068240348888040401852842550469300621837483950940107090790634523656551018842108968105171601800956639532896689202381764784253 := by
  apply elementary_prime_step 242795324210412969596586716380723947583832480420636862187787498860633319395106882712161744641491071328282543334884749817969569269630263914844063769394991713058393093721711013357232879083692358457933635106872111577100698431585686066947765812758348314405174803561588664020328 (a := 320527771307846725481497314238311959400514682598098976544943469799931970111436807371583279944481416869461474956774823829542782744123153037693633761516138219896497550084462644864270143271372241446154719303695491300898503941633764724206844730003435983417428664577054773548188) (b := 36282971680372563736444229223777816002587432709510284100066205576516290667388631331671814604587920922742144933773452193512339396460001139807250340978477584949917083448531524649680899630269484425366018474682474570868674141581793009351503857451639383174938990706815196918243)
    (x := 66204000477041032182580008774818563822132633689617328943088925601216804393657509767322193099620335485677002104224845788240496838231252690359704452964231067929185700033483370005411350152438492310504021451743067352253547401030933645021243557406794840601360559873235736774061) (y := 113719757652476976442419413599498594852319916347274166640001044940135143363716410261905992365784332421548819412835517846713895802933285398588544239632400740870807808777198787131837508490367233057366084593328800174745051839149745291488373390036003389271275028097863479671347) (dinv := 171842313159076831844910661626008838949608109198722470596074711844946749991526767201152630304273562854155863860058812324905090283768023081849878033642071360380699749513207795921095744558896321153961718723487051771530945565572504164360286770468323841357217228642238164869740) p1280r_17
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_15 : Nat.Prime 168389609770285040693252874159317934977740475933952028698860065679938010115772678312166649708825874206616628897632153101206185669156533974886024893726491135628187259291265230604068857659276591441477730941115266171310791970920406717278129206543024691419659654071209424322571477 := by
  apply elementary_prime_step 134766615417194810320976627357525932003323690404379464290801776684906982225830452433814732744615337082288336864015962536092350520568799065384725032166636207936814367346734917080518092094670062222143421570391445558580801673289178371254095144308103990796406163244707358121939014 (a := 128486130306210313095786738124080981672485177933548445377976204262710988702803142717706977029369252709846972563437735757978266038657706627024911259131357960136411706814505856104862069437913563093327721731677328255898683841331854632825301193437945272052049935058409401825083808) (b := 56632197265720860064164666011795235983101804397883765673412832426238069989852559410773944818304226281954762550723184549120944598191106676763893731461241126480446793230040789266370048772743330823309854309891896613424925438491716031519795511973112806768264447230603992322684010)
    (x := 102563844975363694257371066319613594976659480638797378952848744527822565735070371616246144448779074991387284515310186473751658787986932999850119345886026142853360598008660478188346119638427662382790032288848355294570103931817880101148138072446705888949597682542348914765972714) (y := 132682480556154272306706681396647666728999985011092671262216181197470803269931752335986209701709943096455716791376827156431555386801838273613621168854667550220025410352748031678249940962867190211894679440257512206686578061825510998934348277809027989946127447883324993363947354) (dinv := 136722755848173945661034141943222077703720284258133858477568236819818836930051200052547786224643118414660411716590029496064715006949491346150948306021698616030877397148626244512623870602976312374340178535334804986666659220933568989647401283222501508276450951265771621649082701) p1280r_16
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_14 : Nat.Prime 10776935025298242604368183946196347838575390459772929836727044203516032647409451411978665581364855949223464249448457798477195882826018174390637207220245272161134443168571218080526542333715929372850887111141897583097790330010770642145403971451119923174102662397481173997226546769 := by
  apply elementary_prime_step 4366862191158172918209584172489701623354646731756418353167915106311056915727553509622459696930519978743713524130417073764730026196189343237916304024671607273522966968117450656019531412285803171025824166426562577245953749599602342267906731365868672363732863947588385847565715390 (a := 9485592679838136952076536946588795894632140989422128937875933725992776360979626978557152853778193245244258305746523931674642832581201179574392079198672132755311004999053004203543162950831120558437921502443163205475264062751028663176042659974422844217056822582011282853290305406) (b := 7620016288673036283226013162396623957213746569111021610659704169500699992741510767896500083987378388771848033671823982680982444684330345005195053945782171035791641962825705985482847360841081935184842864554857930864835468120711820403216265473948386135089751818914097044505841175)
    (x := 3146942108261374989785245130678193415769615170253488368322927209109457608288099342590906150497320088167422580006114678148943788987548862282396134720128236443046845757411187207155204891134292546753147091356257467318915843208750688429829372273301236068409949040616151800224886416) (y := 8341884841128360830992013310456169124750225867091155137177683830797012362267498245898474984856392818888517310612971720046070731750877706557886816128438839597900700035293808561424073156877496781846877349748157677816673890928759448507463203600659381052968071456441689778800903328) (dinv := 1987361553976140475515774725564713637822413099672527465305082344045251675694348553596389084960750941927792653807731372043336282944879002593538343528226671921754647383982411369284824374440108563574647605263838006294161402563020975729540141989894445968489338745468055901112699535) p1280r_15
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_13 : Nat.Prime 24461918197822962993099078648434318177911964281210987060596514014908831544395869192965654283205204627785388091968087449295478302673809092958843296209759668866122919961947665354388507451181375926061181739425320474459018247672077823671400913648816957965340391502779834249843566883855889 := by
  apply elementary_prime_step 13203962146953162462437948649560773058168811409998853424071117670373301049561471324915305609570374128751912584400105051790022793277128833678817759804831923203097483278860874111188495767407172038181293516905866883824592784904350867063524031348268328563215110194412018325176895096127725 (a := 1) (b := 0)
    (x := 6080163809436271338509334709007055454905330570985336989659143789202263406507256063577308625303356494095678685116880133840179457032473964249419653916938663557833335904700057913574931235473551876609055033889531547066345017908586158104271602907358295431320095519910487277801667393376922) (y := 23109144000481835223287183690518909752408284063226785040958019696147818960936042749427593891315675192260408123103528112787233293360083254771017049512089954700821261363649722835392370821203642286424354556406144234216737543777495638473147006683843487029573863793319685881953226161680493) (dinv := 18346438648367222244824308986325738633433973210908240295447385511181623658296901894724240712403903470839041068976065586971608727005356819719132472157319751649592189971460749015791380588386031944545886304568990355844263685754058367753550685236612718474005293627084875687382675162891917) p1280r_14
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_12 : Nat.Prime 41192329349767519695423172344040801096406812090270085880032003329734250789609531754120306197609218644222761940821725247636214420651643805029832084545984607361298183557615659929249050518020123763863745513391657966890055182612320676205231729263682144934745038997808596677467719287663607060651270621 := by
  apply elementary_prime_step 19303077163713276036989085070348533124679890478252870978685719396329092695536799957408203132684729895745834519614113125986669129588078927394392535366545615837328925627581963477104591341406889461550197996241850258996852741388409000296740067445265672088756771587308020044727356831043401796106704106 (a := 26858795201749391775180851841990436168789177152617049454457606635819732990160950685543731154994499956672018456763939801086229217699353517871346458804858586677991886625701246410404943335823944092615161162869495217954319605804382382826477778517734533561877617544365669703958179280029132815813399693) (b := 26084494526671040769135487870766358997785634712512987030607911843810664589254796439331917608667943215965646859035002477695600984883266073314564038749188251680061643616155987563346009547994326371315779268553482834572428930219380211659884079524834936278713812714908695950449708845284735811549811401)
    (x := 14397901350628331382092294733446265624834498449442102827952278802799699191057365662624315881880441075185322933864322009937274228282344090643297129784900476451350970865797258314435001951176498777138398797697976693327742824047915148418088118655575699508091747902686195666461088469667123851429201273) (y := 16568681848142029528996797559217552820582960946795348189757598465968118469471243116884376798380499070038133760911909950499665932655692612569658857584434356037203520079935315469796568538250471711098977183185491990324242457152906498513658751008002101275603431553058322636674062208312054425657174897) (dinv := 36098253939065484489674296402257380657110963109039252175646467502281194932677464326647503561905572924179879617610456715118934798945869884125326259055717855385899238341278019570248864340143051069027576742478818564220571855251974719730780309887328128357739591097006283434410942827666906376969056585) p1280r_13
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_11 : Nat.Prime 660430396423090828381245713292982213817724860814674656131585224553126453037940391574515997100032763530808264560141656814839032737930286727828738306880954742463322249168303184833462770533141482764257476449102333719544311580675031227329063747127643502935327971882196718297174734735635645659939433141273047 := by
  apply elementary_prime_step 657229892298280220519906603121356901428250420310532517638287939912094141391080125941301473180876768347508247173540111721170347694453569885248025673633601797764478126750139718492498506548576964768471666838730143003042318732512810708309962013266134787670591492376719003288655153814851374650914998033859913 (a := 404836096520143173249043545364988607773825732100307987025922490912317836194718098843252299511297533461575948406760587177938029724088481919079699004514904227378875062772961754165735248107249631053349610269630412890633666027871949942899266695663502758244684869494972874249401169016438539029717625076081666) (b := 625396324659176689994203010550744441523628413630786073312469001533991011451706404362983670771318013219071291671251509555896240081662369478289135529638700994073377200887101478340250214625124558164738824613027657460999656653004752365281591507165237917839482458545093794683287935609386673734150181860186704)
    (x := 425990595570674411474407502881521372066910417855780279834324910220047100920463671496356267217821015016635763996413873979587767063247732503347921881265564187806335358390208356081776977832761807103055099230937342247586516254766703018104396622466573876181037871684065973217867288166290081724804110360234161) (y := 420859721994816395660035021953329632910945009944108499417843039535479267751554845810021568131463367194830132248727790001680440212818305851287273267687610030951957421233648822338572366672994608624879520235523901926443946576078708417434908012455101426854198334678588165967923413638958383791772579297789866) (dinv := 21163616608152906617054504032193983547665538221170320164507983249891957771977071267088885228173574642944436893636765272748350336224888015164324600964277729992058963850044369618869653297751030921432230978603784021686735891884905805759487674295235786722474029518326128661389496668278711661045542748534535) p1280r_12
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_10 : Nat.Prime 9077373420879896161766206412035262004452157106873784162929838619705312099598225758068014532769014622706743789746053500931911459057836970658776894881120097436083494086903585407985916245971382857559668026950037062018199630411123723942869923767401884658345074023335607598043954881643244565202969599252550823269613 := by
  apply elementary_prime_step 8681175838797522674077017993393251520446837185894996758741063458647251716464972555262056428355221242805281649122709409078552694049823202122779813095274773619220314282614902826264720135680178203907937890567968325909246191643051215036141800126811227781130470782960891236153378158800203095478356541249707785779066 (a := 2341506944132926315734118330313938604157029868076948353474304896557576880825751410926051305026671396363048232788049570607797750093922509808883403964701008030519225603043055515641204050061464746291690065006958493914789031727439768577670044255504738496309349973370124240394718743413091300106863284752240154751515) (b := 3408551939908670844648795775666252332089834443421243821963852318902682735712583159240872955507334439490455023560075811651330891980359228406779508236506976938869551513817497722961182739764746624435874563879629957945389396261044826872059696320296729885267880096644821226725737284459431517452605127483253219929607)
    (x := 4609428772997974818204478983223149135509016393776736087283376224812512445281355833858292032502123714408270933186987507897448002436334923449408959113551697386235630467864288627097258666168618829635415088808137927286141143310744028777501253473018802437747356846924920750069193483760285079866688654547342511454469) (y := 5938844312379326652182727807506427515132525843463338762673196571307839252181159136456566993198726597891504141628116058829022017855573341426730349412685571170870881366144140946622209897368797739491049816737744160422027900386190311702065160631254782395158319248690698074189219499292286292828164388156441363369421) (dinv := 3083351307901816605212171292133164373546877800027477578238952142351619310781453339080948399129971281077374514270695057725954611342925536656274324647914006504695255465309758880130494560344842664194880265943129893265129367832647473094499918809177250386832354843326528310081508264313192779080752169170350317174426) p1280r_11
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_9 : Nat.Prime 64921061117447963935250163820450372054569851519287076107006746674644906781631297978272542375184884752927824749533119263869545289189458401976479275716675209870808085541673825337310471451253954909794326632980362443470297854603060658711791037524891493753090062569736061403420526328938651327333307000186653257942513451865331601 := by
  apply elementary_prime_step 26795583316215035747080530858745362281766843277126649041111415173318318286425794133073538214825723618909820676076280744491028748030094500788799075451766359914828757027628381841868871570361557009960910559002503084468147276902721411588588647111730796252017024499887162873656539184254884761667251473282331621482054076248281733 (a := 7533632040431238478119943754149272329237954483309264401710984673402960012343852226008570788843751599577736815562892577357955703394717210899628174831504013840956330906026830624837447883693794524939606665266342460022470047438537575580481696185906770934358521693277535472484153830516963968755259587889879320921913099089612215) (b := 50251745876308805606172829838705325620083498049636850310739329564795150458811600849580004405023031703444251091582093022138237828816639031907185677698849171611363977764031079231916782720805147778123096867063688170549618074134138015834033057150456486516667999678841201872371406746429181053057033131442029876333364734832004982)
    (x := 43221873651743152225204958836860679494073347646584323020388999969920582074582889204043740993960223907024663567973986804241192941783493865884084505215775874554044696633755247924389981959044054311609027398251837054540749011195020182235198071595252859046856227746221861187817864065096378303456776413681578353818255894921765022) (y := 60983379311106404573170585992067732193773871624305883579063310902147594029353975896593795941341112771374264986603197974431384609522137103564251003112544983418698902882419431895074751092263331216504958734674039789525927147751001295732822004571926868256803149532254325433203640981813511956405514613629935114040402918615549089) (dinv := 33475509062776304085975121806971590137945026585707957086786729240646579406919133007074987605459613841805212570745446820732390344742046994804292519680970418225366596336451881422343288148768581513445614174529156457198330108573978348284531158601942083466515282650934028273041173856342073938144715495734829097707726444509439605) p1280r_10
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_8 : Nat.Prime 575689547863698419262420523166380325552325105803698003026487308498370230237561176272044177010741620876374237542564127335661121767188171242195823902622173694861515499754842328438772817461391536571121503118508696357871133270235190433068487270103105449987801320983693108105123801788510357760106519799963174536861765583926793635329696683087281201 := by
  apply elementary_prime_step 198178824556932051558862296187302265933779220261421291394467414566518649511152452603095987481257810103203552070340681145726641182788933055857395675233585476279189787649021805459372704993635563484350264701105756581066840925247518806746184966136989894658426212675754757457706104672029029856930635236010225585567760734527695594859195097282397219 (a := 0) (b := 239734157674171980897457334972203879931540102634638101013049707367599142425760166139604776528128277013468505659095371668099779667477091338016574197224285864658515972285833129135954993282634941931575614923806021015975147843045459629954752508360451084452870359181161190425157110685807287129475401236462566951188672402507496871737390189823170648)
    (x := 573931548054470902820780861285389510681100121425947246928516832596804884393414363435659955004421050435667718709375496409036554858575839989373676389658100174822766392572691806635841856340724114557659191500803835675391510513539141839595374701898643369710761328639709286772283373712150070365361184126305190960547543558016437590383757509404708926) (y := 535715525335642118659238745761154877692052479061926116889458189385486740355107772158942600123411959826181723269191150620873392138246870524346820624158282262756941957053971506583975113551718927044258819467622121402418795560675916604163759497351698152858656224920534720892978783582074271458529249545754953098052441644275665575756535493359815190) (dinv := 447398341181331576052265759338983938547259118138842670380748212066103522865330634826869586097115876756133956048867331911526380955136046829261864544540162134634984922849761435805426878309977195465244577254966105458357686816248421136263545124282476320137681118005873396828978809227897467643404785871509951585769958889699176440294469867087895311) p1280r_9
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_7 : Nat.Prime 2064208562127417235663074375640021953949532364472702063195857634996394251906246005353977218326671456579712004611269126770311916719839388074812127668311339421158906098354955786900928787133489388739125185975886404928167022906334969615846572211913538868407608507372474400019803872134203961939647176902431306461491641269350886946191475067949978641693237 := by
  apply elementary_prime_step 1608010604176357150400642549228810674972548479067357041852987531711703098716413193830633894126324123838351181448324906201707494410335747482512941918837210129178902527549537835929838900473561373683732754590833814204810012393333873827157914408873092106975749878660215290577548550319507696050309823852381220949079913065937049304762642119946678394436777 (a := 0) (b := 977582480858581146542187909393985103030797521681354944802428470728888609300647615509714178698761290485958963528126185023897560881676095983599660208234650646879575881401450288363690634872242289744355161773672214907340136775782650129691291243574644639343217361171206536455637534462941289010301319155811660145362491811694313336051120150188355704101949)
    (x := 777966044314722972803111074045649114233575321815772476123637077322390436205458079840367980948101414609607123622982747678872718367572146216881696075976899676186183245199248361341553473301412202338130293356789369288047182435000660001386131086325352405497334102822120568770278742239857824779677314266100451323955701711227232674874743657829422201046669) (y := 1907674206920967087763018654280297618362022882862345571271668921824951917231083093684051560849465465861859468546134433378991244279673308659417694005942481608776321954242141914142582212413831822179347556927141696355912668957012044581993805693259309188496838923493384055862141304153508934928686483879757292472875214192198369924860483894762955729681396) (dinv := 993878196579867557911850625308158718568293360672041734131338861294560195362266595170433475490619590205046520738759209185705737679922668332316950358816570832409843676985719452952299045656865261244763978432834194965413751769716837222444645879810222418122181873920080266676201864360913018711681974064133591999977456907465241862981080588272211938593040) p1280r_8
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_6 : Nat.Prime 418175941109722136636988080101963304802249064853257274621183228898470052580101230498022934602027596013805776858394045690544138424183284009334727443000589968619647849182867313086807288973850136392768808037710212155034420280360541495345423314054593036990083858066332882709331483801520356373832962138009578173113715548110392828216954875948869733505720927504211 := by
  apply elementary_prime_step 1293723327719894563785597369214527583882071196085571405090054932933400441572438718473682617527487151508505090300395079215730865994065683109621816097273557830778715239853584105653887671701411048672942858031968880043446913087889652796347243898162829783181775384042517980718295723868508537789662241291817063000687703312256847118127996509679418778239620035977 (a := 418175941109722136636988080101963304802249064853257274621183228898470052580101230498022934602027596013805776858394045690544138424183284009334727443000589968619647849182867313086807288973850136392768808037710212155034420280360541495345423314054593036990083858066332882709331483801520356373832962138009578173113715548110392828216954875948869733505720875836336) (b := 175774110750)
    (x := 305224827388811474064333467605565893102535424767023766707315605868099016487770443724487938789782959205324614665784742339603774162027844274183237304520244457734410796092226747850843432367420228776732242440544376415553152791624402157478595869446886766889017652883198682816634300832422980447194387088449879149289179038429227730173057849832371296288940090660186) (y := 119478249878026931145166795821030954274308077073437772695715548103285533270434565458476075310138593463616997016575700051344242821775571898277785850527894129704829359979757883165032017538156823765166102127295906348782728189155818120618069109103763193633312905627014771799448207738904700245121845513254840685136299842968742306344431112417506913812438581557419) (dinv := 126861423492836535280990373341968369336194603536665132921780962632302910825455539246350030004573375278801579969422720686660105055310295663492162201117450869382172586119244143062664737692402744790458142573202674229700995527264788962757160288174722693492001335771161588557846318939391903843866706292099630258072655531177065841845089901321500385352709742694866) p1280r_7
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_5 : Nat.Prime 22577635619701318216688420644681636012495162313969454172554570763932674280629468571219745242524963643675556343557776331125065775434442610409977001036276203852381032450804837664112732488529761945801885095658442676120057409343360873346316737320430071640940851878515442490441706319385407010889006659079802237010650501004331471799883331606525243550557547484400372958983 := by
  apply elementary_prime_step 12622067469847775317838650066114475429181814785569218403026352305036373613445219578398777260098698829015891670162148055506616592902048265246211296863234773440030708430226989969720534393532264443367270260431266095265529841942243522502595177043348569019613560123612701923144938384760754035121532456242506426203654916952963341794831879079611461730142815472499018221703 (a := 20544660849474114616157387120448044085088149542047990133274904977302148507460350575306361942575650573748704953333577882659964657871662938480775114106705158367623846126814640108889875540478886769552593836636327124620792755037962745271171585621406500840775900775240521720631192405327976388018822416349983166216116904517937245606301151415216361873480480820464633854005) (b := 10541516914720406271447377544418820664634973287184722125416104166778494930490401108108868882379348221674602519845997000955192918140926258247485217983504549373164044743970307961007008192164870107103991969112671325419389365581032243860383392787128609244628359851080224010894646499957225766274338495691299508645837132106914062583412903756066105658032238315379508819251)
    (x := 7016869179360514371799379374860648600436809523605884747535698858941625163118592230087748006069277055796733731506436439769188485533997396715605664725735240992670370376155649255283705475142510438096667365564435947707024418453260977616786793075580223295403685840936954602203788361992727493632630170459722817428718530114809271196213671864701431222239326778300299531114) (y := 15523552847292406775650442914173220201276957016789402598852117109965002582163595671290644450900878003165881730877869661305906602941688910275722005213837686789024893144881095990235973296844888051230839289538449400943007793021709357308525146277431437140209408276802766799259267328233212480755816164887588172283810169268547734698537063907336821197474262001782959068987) (dinv := 480123538048747130817807473746039166316315848860567506907706108093222864196647272023471181601266326150728105928713527606885956047118360020071128906313617616156539495360433870974953714673324897382930233994528890683856160433964756115118364849798187245405265746332015382987862022066810958728675315209875511184459838848558007847250689397685703810318192475397800876245) p1280r_6
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_4 : Nat.Prime 18920058649309704665584896500243210978470946019106402596600730300175581047167494662682146513235919533400116215901416565482805119814062907523560726868399458828295305193774453962526469832448121088582991827990830778826258484161555915499378067245082140098970285521489347692961669828878732551916464925963330871330922718222844340808641416695683263922526806878298137237135307 := by
  apply elementary_prime_step 8801652348764639924713991813488218801965299320704095498241467467231469121189196293538639918985741930326229487684413587227394576957221986449616506109123889527863745033517654240694460553651466973083592980684814393932731466793567332268402153798111253478882614387680421034170958206498550519316693413726192037939763079280216915144272909969411237263442100315362007253660187 (a := 9525032559312021323983324426496451242000077744170008272320222557255259578335049600580280085979845451629328428678549003719668959045736198101951188103723137680064620765494709560845748738008081060668408143861610316469035551183743573847963328158948546097808871079073584010626212128849998812306833066214410319537683436828130925726931433609349554510801518379978597693021367) (b := 745622651353881135013676228938315373369157768848842931972793978458621405255241487222747641468170049555793624223010572943320097606577724389889296523333913090522840777990672631995194996499483965737508719374828382016885569342766465528620613291086559679323395189678887571444360433934997882311334441382020202152043517111946727501563379729558691852125089241932510658734461)
    (x := 16659852444359448736544560363634362055081887009520515543029440074967074230467339512500199506932279218118129090192567919455981513526728087759063755261964518857656199478078389352026588755927244672394992148438482603131973107921136823455355151506358274168067704199292105537344956388102400845660683727627709824834024518954823853630618677256719470387263328579038128227483200) (y := 872188328430011636819687759830879634653345188099292744394338045017979000574154814308623477888560976242228784120596287303346074620538431334485453753379544735276351144495637640453726881026030782599075405893901128647044676870491657051936723646477500183636231550127336893999537121834461174100564527426753096803062103844599220182932165735813458381034547811802917542580005) (dinv := 17982720978214955398612438263486844321327409518500309029277410074687015790481548669664520175385087838313853287798097752625393728691251853662353362135815854643402011438805152609929601622865738554463402618340768484232327116900957737939056454645449566937732647690470897516962798279077285605131566108366889001861931774307400931328807393103058519958308311009393092225801022) p1280r_5
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_3 : Nat.Prime 1390159425963191104167151806275968530980662522789685127431952600518699592764900905195781005700863365926053367613213203856555698301734672363280952014207476780776834887798506134137382294794745702338826261408948332565688608905789915057658413277427676544255579903964085492906431086832047566437459525701353650014713684452462978253673848912292683741595755408444793427267600696447693 := by
  apply elementary_prime_step 148662898339598082905495288416465338863031239112768654344255607392933363007666671340656965127511852741582012414187933652110378983721579084761420976293007821322077908801295510597359113427333488874786898629537319096115279354200550229369588233192452218036510580720869315174503086056863746845726888288053832510200324148350532258255996092547661467524639435258462527827370981964037 (a := 303219972206277136173025107404139336445489276191557210321386870618152905182294868401990726093368546249925092651857516189839875268940284939094962878159012092265365309981743681178563759033054326662469470833679835547750827272905108686882583581904502690071562592074267068946907587439551275778301755203767821646450865755807206056396322254149236101953815377837876405667403183186422) (b := 891635290503407238422603131863307395937902404734594668262501136676961304396616264756970008603340694665903477241814941456931117702112047923131000615181238990987785269595940831969340719324950512270131460247557677134141457838800712902137897767961059647544837108937142891055791220623577459935121123144396671710167834237271099607705304712989952325414327677578705807684139729911398)
    (x := 578469167956078843084093434346334768404716726794848660577749402410675963147179371035691923765226692795037499760120684935758181763398136932714664207734923438009069870744642987661019210389415303715974426996017338338389543189604137744089648032822864800785370032818559890928175849960318494491944762765398995836684578977047548217433832035713193487122253608960589749661847006379921) (y := 770888867997715882029352444803891849723667460359935808744072163701004630434166654115923289641009713760238384973351931245719128002431295558660116352011553392273304282110582485214640472002668876613578468952378577098489267592879147203865248677055568641665815193297659335694413175882163497189524336151656029270027176016641680538964190264307036368919165744947159871152500276859061) (dinv := 1073954124249145794883457838521641348362672549844136595205760117443047581025410198150172695190636570444092342446852378851809003532190763809837285427404346760380964754198157462822196834691867892990556020769564361290446275462265168099016588211583025934369053118702721822142198907503788556109920923202814754614297172274536919804501150466752732425018531685427245139313494392062419) p1280r_4
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_2 : Nat.Prime 1292848266145767726875451179836650733812016146194407168511715918482390621271357841832076335301802930311229631880288279586596799420613245297851285373212953406122456445652610704747765534159114397379693991605501293680489805127208156861564994171494123816610782899900388969411001467516477183839251195816065522803168930129804513235471164362431830234530006197800181856384802500865746743 := by
  apply elementary_prime_step 825157785501374179156153695748091670102146438816005869943088128126141999089443426455840731822562423819580048997047529200636041589306453714360719655173289189827751920939135908326982225379858869193606943314770510317859306319178143671571857908840661148151470357515462950903274742668861446690841702710356234045343187068391240830717864348439022879447459713095222059041360099364546483 (a := 350213642208946164841363464324735769928896914444951803268918916949275599152235110225925303960895524855569895009622098706692363613379139025788962046689950954071958285095956946223655866291815331868816117153822796632904386031083614998221444521794736484129605440356417076611546727384777132778792523950980905932445385681109124748349558801128750051987332796180564028456483682911579567) (b := 60687889259220943074623215995600553455964552143771378249077431912142131294260674861752628569387556666866265730395855143647570436213753750051743890999810136486771435492130010638924332111654150113951568729894025155634039608303497373463964232603413163959563376920274275305879306278874967492057648869425789394275752191214582919943098502411901431961627868150204961417590571303852161)
    (x := 114642405698686336488150702254814685953628013832252721494054752524667002944620390391290057318474365465797842630368084323452902684304791947065384558443796660192646509592055226012129883261081606013147865430008504866604030910027669773201555990763786982237212401583544950805044612861505046164034382665731954701028979229330792741282056162282231055412394399127271850771679317306883389) (y := 690288030355660445391748550629468909311732722909992158488062849118581461833822960651425811343396214845895334131467724290901267087565017191099102898653816411359932993567644722472286905992262663191971730576306003701838906856926531660924714385993286944408362901147986573107914292812030120623590338643490674564753964109317360781477825548034736822164176926417612621409892866156081836) (dinv := 412486255405805528903591536112529467378982064650664858344844805693826408733447389405642592130244342456384367035427034132027428259768010427222978781792686854359833356118891595223013352269050906528135226115163427064006315141647782350339347992113517913057872897308277852953661275534940555539261417346949861357115528312441694627533591782114320327967297133961285032491977798287173248) p1280r_3
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_1 : Nat.Prime 1847566793156133848142720391215622954216536477993602869083532332477874517968395536953439832260741608211077996342267930843979128357617508618064442834441315685227200465419439422001775048604163137205722999363376854404537040311397730361215014486750216094161366490270352160445685831688428006562126200562738287277784047749150893456605100850289386685770417402834935589644279437642856585383369 := by
  apply elementary_prime_step 755285251607074503167338517558276074414947298452785310208701124354488011692494040244388827283473680000605461825197328477976949307284677954655340415032136175704015298513038920278134371308158772840107695651986262791927525191651317629077887293734719886155975667168984034638784830215728129580847799712068755323013885182282851781619176421532920742727347110355129156563395289395572821170115 (a := 1608233827476330576815664029277626127951349215113859917106180048529270445928091800204982089640253095933596078978630675799994886132444869515563418164446261471702117155627007401738420877426929489058777075348886871365579717847273215370629634425361742134811862084677973442416167906993164680133652972481904887346703359730039154999776585035097115235932403917452082261499937097799049029233581) (b := 990614479747179525585956722962845456436943313875169082079636863897205713641277735587699537308291849038133179358467695582571700965730807630849817939603215374107096247890012045105247715051999009963339760658320452294640445720152989942756462670237627277020408440818391627790575033448353642705701759757753725465319232414405589316218888109001694896141141261302827284526828027929842984165389)
    (x := 807321026887881053353060332348605080480430754441791332242220522086167917756120477994901485712582317832369652181159458653083541910597183181483891051901626999145939221702333372047903939687715727078325843303691502004243392076149298554050212449314396378486873946847549631868034996554537406852556108677923922645672943746887112666166261340953333806827361434343484747131107387158387886643767) (y := 496116632264532658395511701327582983694275423461130099696757959438922359232126071229351976923676642863511919232688056351796401987847546013593263875160529654529989559274291821481426807330940765930759965604047821920373738530231917780963741970630106016567372445445394674948826426153718601910764284529993766830476102685997674402903655532295675696003604405228852190499300667961659076713176) (dinv := 1582512863968349318510342283065614211680862552924515814169114821449230376933254009938320690241639069099050360456600127510165431879639562056080909643188306536473778103672780844490309618486692430626107045457519412730912786603818738556094274473046896926522102381008314255355036592309499712192370809795551602645570733374473135590219442927132625184861866676070684506077084643982850749007660) p1280r_2
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280r_0 : Nat.Prime 4252574048876163776411669807987258803687469475981523621415471706181643424000143501734323716951865131485169601428939572710480263406781941466336817103118927373738410946463370428652237657772979959515505013407266598871085887964056999162768486982296582967007258567336795932337754851338580417960864614423186428319672620803195063217855975803510082253944686462686755001738520457679782247804182412289 := by
  apply elementary_prime_step 2202834023130848993943762881267261099464799559650309304520307864556777255077403107219865396792829913136790703664662819949767096791151415907134133654580024397032030940326582970343801739091009379848958770861579853911711091591998349517132354493087466070485787480048202003609269449393988800509805417545566570700811251055289437058123144146339710502539477969788566434774903073835235715323252017869 (a := 1097584441019839953440741392768127152240315193057597710568573609662295775956606558129121300601244250451062112965071134377080684906931244745899070578383803311334919888126971280309151493811905024504744383271869574629205345799119661291257168903399207332474262158416552619111884476773345384612609750426869142835810014759468742925630573962573042436064063070885878553677180402644158024801926447013) (b := 1182731043609060626954727494925820939224617201731126741027669416092007920071074864771044679844959632816438279311878549554189900927658880751139439162401190533978871237042327437545074124860658708006992994839857652370261782832779128487256990353471302404789758329199204760489184763259400458297293205144013088394164580955927321781795918283804438680796596395636407676779646431394422474675339429340)
    (x := 2323901909664977766206293469832437718567277574824848603790626908138027124953007978401233712147532146980506755658084553146922603023807992967008785226800633179703726189059645546224846636732244388391620410272573210287256397495800764134158508560728656783674031474731110994374807725401787506477906154346499852685385441304456121220992430029379008630976260938777311978936419538799172092527035416681) (y := 2463922672085398839778842302335419838698355612531510580414665724512444825503311201555076938041108218325025851019218441338886533282739386868836861740744115839674088062021173055776844010556825953264288189994837388596850860588909305484880140080548596965633201671364303900740881558816706499434972931238255211796770465058939590924136020864545228556555470150790150152319925932537299850627412978352) (dinv := 3667093972606646964150361621967909463989841199398704931604935948590526143703803082131425787119720888048569205761254032425445365841657508866484066375240583054415013922703771844309898279994287934050838087096992601461686427838382227181597708326173591893377509282309680232559850530229317121986119068549006964830927444816227108640343390366808291138146839960638718570088401544072391896660704535649) p1280r_1
    <;> decide +kernel

end OMA.ConsecPowerCurve

theorem OMA.solution : OMA.R_oeis_a215199_R1_H3_R1_H2_R1.H2 := OMA.ConsecPowerCurve.p1280r_0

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
