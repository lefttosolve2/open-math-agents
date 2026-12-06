import OMAReductions.R_oeis_a215199_R1_H3_R1_H2_R1_H1_R1

/-!
Certificate steps 65 down to 21 for the 617-digit prime cofactor. PARI supplied the curve parameters. Lean checks every modular identity.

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
private theorem p1280p_65 : Nat.Prime 1145873088560874009619 := by
  apply elementary_prime_step 553760097073329170505 (a := 0) (b := 765132034640751035267)
    (x := 886640834448714650017) (y := 686738789751550997265) (dinv := 574295352240707171752) leaf866488577124151
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_64 : Nat.Prime 2474791968269321152219853544874963 := by
  apply elementary_prime_step 1206458844206345036603384090777786 (a := 0) (b := 2474791968269321152219853544874962)
    (x := 824445304185585109461117104267025) (y := 1599213037270965041757933707204879) (dinv := 1833179235755052705348039662870343) p1280p_65
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_63 : Nat.Prime 2340023753138074773179032420443726563813870715337 := by
  apply elementary_prime_step 1009320343477374820388061369854852474512754578026 (a := 0) (b := 1358488453379483563711210491102131196619881608979)
    (x := 1657829689913347543562157504392245801929361849396) (y := 1892566494424863216952032110184103843725073964030) (dinv := 870885346190307774971892743047447682884382482087) p1280p_64
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_62 : Nat.Prime 57129153620376555819753928451170763995286370398456362336237207 := by
  apply elementary_prime_step 32616709852817927901848017799052589111788269147448228007785971 (a := 0) (b := 28598647299280717193157680934822221962305149112413275735793458)
    (x := 37492174411885604713672260161983443249377137158642969114034153) (y := 40405874736842860064295109940230246409337754740682751283035369) (dinv := 40829864404275825558119174205129399424752265913024192006318633) p1280p_63
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_61 : Nat.Prime 17398626605932059698350239155875602638358723108030431257297388208979 := by
  apply elementary_prime_step 15874289236206874551952116752644858537650431499887554542272932699058 (a := 0) (b := 15370573164273235509940971622462068547979800725653578338998976721773)
    (x := 9603048288094229932216656207645699424077038738108184331348544731337) (y := 9730088865591538494175214529319031208446592443476655504522401506908) (dinv := 3997333564439767181224717111264363682605235285926578057846163848480) p1280p_62
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_60 : Nat.Prime 4512542593767750867483514727946208055734807886108126530851480681601250339 := by
  apply elementary_prime_step 2409672438793611041210080677824380707506008322458478807721778551294197030 (a := 4512542593767750867483514727946208055734807886108126530851480681450722339) (b := 4512542593767750867483514727946208055734807886108126530851480052193506339)
    (x := 3806934908008883873558304462324625539709088266419738898431267895094956526) (y := 4259762893741280405567136518946757256525630362115348174676190281265014221) (dinv := 3827120467987384907098407088422382411892323199955256022385103145359508661) p1280p_61
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_59 : Nat.Prime 4045553080316337258389244769361179910886084421547078371478327511290055390111785777 := by
  apply elementary_prime_step 2806013146409416294558342908428644648058037878194639860496593104483974165112717156 (a := 2529592786699780074414201383307071487330411206680894853437228660449183727863242593) (b := 3032947823893257415816889713922808927530110753341926249712505137690436069559581685)
    (x := 988210700000741509721820324388101119045802968832181779264551391265981779222289921) (y := 2517444551386094583295922719890595062721440954143103692310746727460629788453495554) (dinv := 1261124255349921637295227343490928687786978484818573875389253346796886919633207885) p1280p_60
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_58 : Nat.Prime 40463621909324005258409226183150521468682606869707620385786753743981749482865619846683 := by
  apply elementary_prime_step 35980598488996054178414415067487618868871595108130472413510708588008263466824516941201 (a := 40463621909324005258409226183150521468682606869707620385786753743981749482865469318683) (b := 629407744000)
    (x := 25421835854443087892909983963011830001182229945110958109774999770148053554618691644947) (y := 27639704224939523244281886237234995995177578707643714274814690246794122824415772449114) (dinv := 6637321984125479663333832268693902007984052891842855077921834682622658458905282554284) p1280p_59
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_57 : Nat.Prime 12300941060434497598556404759677758526479512414790337169176327161088287871736655211628573 := by
  apply elementary_prime_step 2721224588885107936785914040430393391335303195298655221779592898408182867105955883828826 (a := 65001711982057095168000) (b := 503572607744717682440839131688817023847244630883376327658035818205476999129333165035124)
    (x := 12123608749744840599088612265898344486318908412953829062074139922839843287827452824142714) (y := 2387544637807752729722162158195667054372102214633536431967322685693427074298533631831469) (dinv := 10966207357952783680157609229994918743436966054926723045772630176879112702194235559786959) p1280p_58
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_56 : Nat.Prime 25325019128750423450191294594368240140392546757931976875992350172962100585131894604240210985388615880189701061 := by
  apply elementary_prime_step 10369403753917261581301686018555904391902506356433157874565125688383144135683255907811276536881399957976909209 (a := 51667875) (b := 124705763055569415406111285329561004499632249090243401283571091203538532101883208786429620334185976869194664)
    (x := 3683920004259228753192900535403276092905524974163061752813088097139096082762780407071321615978338085504835138) (y := 23562388579493514226968159601879898165503939662976250081472210708006840752273693151952983957414369730288324162) (dinv := 23714943529194509963178046388263044252553939067185577942321442668539159902352180086911988729875190275258885031) p1280p_57
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_55 : Nat.Prime 14908247489257215033540078074749872879951836622434938636692537153297525064497022336831437516883624569175543944817143784830628873877 := by
  apply elementary_prime_step 10248333925008862378576634572158860834239413709594554132818613058948307851285607679410607053268236587816377611714509826731151168106 (a := 4431199384831072986975652685743785019997841284626210251423455127315801992267969484001221588364214060976632025382568912234762337194) (b := 5461203113272837933118700654652852734472783489354913578081946673327027756756768129977609900942073431110513189390784512157142012285)
    (x := 9141274425000872345512951978156730957535666334402498479816114626946149353846660402873163529011315756019683728141687459732977797747) (y := 7375768035809348349107900712698079561864413874793855037786839756562269431328668101640267784811837109852895178531007694711597673954) (dinv := 7923273878596764350560294857857537666837025928097639681255867626606321446053227270274598849411378226360715513465846813539981177269) p1280p_56
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_54 : Nat.Prime 8623362761504799080921628988399884593827025305437602232858120756507414977643665553515220911407935103273944780418771962670571204088366081739 := by
  apply elementary_prime_step 3106041359910350342002161670152418438668820698962909171988958344456285001396007225141990190950281577702852569134972703445469383387773787898 (a := 8623362761504799080921628988399884593827025305437602232858120756507414977643665553515220911407935103273944780418771962670571201735506241227) (b := 1390483697106419712)
    (x := 5184408172914029383929478753092690885874761898910151124961371266925228857573755560225825268673317276384452133529644736350518060999788742910) (y := 5639497116747998692891765944168568873195114524484677027739990122052057470940162378835476723647109443827291285988377786923206486109191541850) (dinv := 1260965578283845995197593599104425520558291473064948883677581744188927812625511957486233363328099449107138977188087398771484235047037550132) p1280p_55
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_53 : Nat.Prime 1019162096575796978926460267397150950988037449764396105758518185595423361767606032458301432981809384325687460443085646653656428166463668270579221903 := by
  apply elementary_prime_step 743184333380925840239836736122185228563161665594887870491817156706695237358321650777857873444501790859239088781213676833056000708906733365454115660 (a := 197944646678614856776746758158320294914632989436449581564562636796561227555305374320573382126418142654132864137380680782243497784029897455119730334) (b := 712547762363833691115888119877911450418458257146722474967176042496292726128515426902376221686267212717593179990527683388293209320690032039473093475)
    (x := 836303177983744457667732240677872887969763053474338992445426662434642384178112459258150775724187042515109532431981916545271236162053907088487166314) (y := 511555802176546252564484057417975604032739099237714030639752978772692154848215851928658124721796684737040037051620361524920825175565692212969470341) (dinv := 45552007495570274137563108828661192500532285675297744367987959650666893491317361668915292245168507411265687237898253136000503912967916870664879091) p1280p_54
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_52 : Nat.Prime 47455113230948376451942487917439045498383310316548556265336239427033756184371794760095968486813897549301658155861901785976035305258725282607363168446779577 := by
  apply elementary_prime_step 29940672845120678136002598696513532027245230633825559120975153184467921125333581895062873207474157914015774438125345764591056867784475034949045536501662339 (a := 0) (b := 21839305496341158050347964529070643738366137736024482209889418633942172637966043756361049142057142918931732720180183138304008358390240950428492295752022518)
    (x := 31461821788408191382850845582281757893698342192184430002816997700854971905001186447753017504093456583764215005777386936923527015420195205698605284194214003) (y := 10312581646285436561189870669565029809763966180104413655536098236134789351133154295509277541349108014344703054380969438747846674404132747457902110482806989) (dinv := 45209093289508008323413646385693268969712208788991833597205183218342309317022193123243629270601914168017977767500077729131340661998625693001407625151390602) p1280p_53
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_51 : Nat.Prime 347186733549847264547068051392679140283086123673383424881276583962037079890531962515226152870400950507389684001079728257826740139958391603768622644585551001064551 := by
  apply elementary_prime_step 148306077690966298611163292176154472281409563051720825342419672033018861086336611652044085575065593245921554407447216943417011928760319649428269239948792961443905 (a := 347186733549847264547068051392679140283086123673383424881276583962037079890531962515226152870400950507389684001079728257826739933180712495440593944391531787752551) (b := 347186733549847264547068051392679140283086123673383424881276583962037079890531962515226152870400950507389683964888477014517549806141528145674806866529081521640551)
    (x := 284771414403332139722467008177860021297914116213039304606341987719645701626430207982374112463228449418955257124748189872838041579137384187962173088319996897211933) (y := 75067156142270954665466430445586346913644816170670567138871892189285107118026140305036244058059489707769293374835754291656601845872809452939746142202655073729139) (dinv := 343906543043134519825189020939265003237115734573412244864484821468507867163290621894343400469954204171341299162797374155789148734833967677029244111114414238288655) p1280p_52
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_50 : Nat.Prime 6570161745697309634288715804555060050717121804395107932453278074897589699848426858663471727892494986389665762012303705862887259857099410972579411780717004951467790641 := by
  apply elementary_prime_step 3477656612614996014683419880786341337831592486380425246171612136925284737005918869630379830318369320875204650056124639942100456985059424620367784160354477404141994633 (a := 1796355707489035193597114147648590381904398369136884619554487301172560109608333040459763793581598614587773900254992469129178396527218902748916536368080692173295811471) (b := 1011940514030259914001713016111968325041252407962921854907502339440565824357909972084471931434659908533161110933379686032058700223748126596527717874813532836244620999)
    (x := 1434136099987596554691172626005005679887216998945015299454126977429709292242444372335067512849530702910644323121987143892041337998974202170036710380039420715674940544) (y := 4850184618163311502860125595028549346979602135052502099505109650807866495290532258132629075666058514407929193156020422834288978123818099024703591727033405512579892852) (dinv := 5200152523599659222307378305360769094507263151384141756907004107855399941488034498294699663859706417272876913747384296377915548490702419044023237315425848496707062629) p1280p_51
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_49 : Nat.Prime 56432801195201090960172157956569376870982342761131507179471913424482571714961299486336603757622873992145101012955625047364636661213060623732303872484483999191937241017679519 := by
  apply elementary_prime_step 32633416111667873588984906152682774441301767234472131462015026328499626949715957487870758393680804955269200599636994256548150358344561762056339878528051377844043501419218600 (a := 56432801195201090960172157956569376870982342761131507179471913424482571714961299486336603757622873992145101012955625047364636661213060623732303872484483999191937240966011644) (b := 56432801195201090960172157956569376870982342761131507179471913424482571714961299486336603757622873992145101012955625047364636661213060623732303872484483999191937065243568769)
    (x := 31101001275021522438297717634472356254896754491087634292200344038113021503490796662356400370345636182259927189181972327192235280434287945631454024327251448330207889382536566) (y := 15576553258514595600651552817929152093144004706877005320366410525575964718443792565003654057293773229667968209162396125370237618225066093326163760567884299442362678315989539) (dinv := 33567185192779893201678544838911229404439172030977940952865879801862451080277214978334399043503052211730712710798178879300324175643923449398522100971872998996026002874749064) p1280p_50
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_48 : Nat.Prime 8348137293994796578376479027227712513609887489324699118990980143953060156098678285373973299306078355810455590204064517049059611503040868934385630502813017178320348720321584826350203 := by
  apply elementary_prime_step 1367219103707187181299148068286652318224930971175989023024793854769061490358033365130714895358155445538500514134656202392963259565921164934201130405752396167592261383625341241005876 (a := 8348137293994796578376479027227712513609887489324699118990980143953060156098678285373973299306078355810455590204064517049059611503040868934385630502813017178320348720321581435255419) (b := 8348137293994796578376479027227712513609887489324699118990980143953060156098678285373973299306078355810455590204064517049059611503040868934385630502813017178320348720243598689237627)
    (x := 7183344541488653006129293139900991998943036968496384014397598695976612352386031483582134238174724737735349673094508985474074550229953238803459251767361405354505654642809483194479597) (y := 5240964782169382428478563749822608015186861338771427177997031673898245769243524545991560501802315372081339338381861901576932803385769380599322532800429608663279439336362574040047933) (dinv := 6394447313105696110295589329656004348200173013673463150915773633605018212045378194082383617349246589183901037942839075316455263304959449693926913609739917212201488117681521468936247) p1280p_49
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_47 : Nat.Prime 550977061403656574172847615797029025898252574295430141853404689500901970302512766834682237769634868440227139881660305714095432759606208333062159513010151266735669675960519305779359811 := by
  apply elementary_prime_step 192541582244983594817091754944613112271256851814165936398866851670067044045349189423797508968740617488207881878068947463463199049805508183832006923050645186589170001027180370963856284 (a := 550977061403656574172847615797029025898252574295430141853404689500901970302512766834682237769634868440227139881660305714095432759606208333062159513010151266735669675960519305628831811) (b := 550977061403656574172847615797029025898252574295430141853404689500901970302512766834682237769634868440227139881660305714095432759606208333062159513010151266735669675960518676371615811)
    (x := 417766847416659295316862460043171969303823853901138198158631600173409900655821096382108976231622641181625466360504046052289804061016311148481799206433453288707497826008610939733601142) (y := 52265583073113890359193325257759659323062668848292063730220290752738015323152603772536516959354621288505666379860125071787337638542608974630578420981877361168871406330001762872611460) (dinv := 403602383111246104222814312464946638986721612715209678125537320220441922962438897816195621094548359086573230981653615199643791176252103885506166755414258833786955594925353777014673781) p1280p_48
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_46 : Nat.Prime 9262772906870028642969794606876385350049509082870595646974187073731993509819505480151933827553557282894608773623048177119996239844006192412863510763758377008036206991302554795735942162674983 := by
  apply elementary_prime_step 6397503516466068659848570047440378109728618810717630077045060002006995850621891439122914554992215565075128124848719855391469128785961666774340378541894376929379454038407791657825365699000374 (a := 6477564282902741814389715243402730610987315750292436853765428306254072348645131225877502982546264374655167274131450654891438596230994916797403408477039371274480859349591911282736569269972276) (b := 5478776648670627231906266564313445698824454668622964518771724046717234546893489182184821030612565921662730779640225761261344203970012634994672205746302155227407615970341894439217793497724788)
    (x := 7495844852771797171330841309308548612180655055401731283583763730103036631764025730078701202101477935474858566928849307786995377593170815994381545265626793323249885478516148236706625899347242) (y := 6395515445278829884127758293035810609409032224100762152671964053998198001645115169729230554437112513808684810970069409455597791137126602630614857209909026673640454664797325293627235962916691) (dinv := 8518210030773534241291114099863674990491411164271547520462452036319640174824659681092761920054613637840215824100618784557779193468472636844004781068198077639540600039410415676497488395866924) p1280p_47
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_45 : Nat.Prime 4825472758062564872892171054476891652265175468249321824530859817454361523362545795103235077586632211846785628505725856743500388728129231536319432834165213172222416150758209422880870210942214126003780493 := by
  apply elementary_prime_step 3094629894750059218064043561917454666822830835738982931016426247520502839009186956531280626294688554838411132288776993170676761212004414463563215114185064260478880739949195044998954879644160676862406595 (a := 56378044442972575331229184200997857171357911723328388526120816505575791109806016995970720600424431498110595170980972911766853999898176121421165379979738726319812422103321729200285314067541722139021595) (b := 1948285712062874431316132017624027701200349085030183705426345232859519890637965068973657776633163179388164953747459735217633454275390768300007759536895314936113373236134042069112069561513224689007723046)
    (x := 1129956935755317295725837428994891024318867421454108430341125795385901828676550294591696511105097391737652371063169471519602866659362024984970028902441950154822673521811836551894938280572976695188739107) (y := 4685881927205827833147645551729979283030851364082228584215753640012309032726316622171965984063258468902394677102368744938221480518307499992573099371194887369164480614987253197498861429812619444282647933) (dinv := 1916957688057235295448852009520167129331852126139140823679249897358386137595215108640151860279142942412435082149721855057049798782685522948290755245585344523597287303025582610132709400614421680419461297) p1280p_46
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_44 : Nat.Prime 220978760314648228263485737883599392523692279369184383563476099344727300767701718163025142638201692154537173907187350296078461967634908629965002880692339446708670210649373787538164377194504542428020658778241594737 := by
  apply elementary_prime_step 183123223051239519585330275192276817190849446811089840044334904160947209752712469037723924092780529676892324258182880128985474343863805858227134671792995786810221479836586748068998202933618649081560176765947234115 (a := 1) (b := 0)
    (x := 54757291467596355823636812104549674116343018901283304521030423061351206836434698027222812176448449594717837144180938948316880137062757358393599220845813229155980458736521804490071868229781459654201251642782176757) (y := 162023523993796044734184716550443705559542781776268204016338238608794221164225270458291497687146002476531321566175401355674776220022412022710799855997168750471396842143832327507839255553234442711156654835412430701) (dinv := 165734070235986171197614303412699544392769209526888287672607074508545475575776288622268856978651269115902880430390512722058846475726181472473752160519254585031502657987030340653623282895878406821015494083681196053) p1280p_45
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_43 : Nat.Prime 86443797332445981821479931859733711963773087997313762268661961398266493878114164321321153448067567147164778895448903650705215725825299281780111763717324629672508103298647393602205550362152908490969646366211404659466163 := by
  apply elementary_prime_step 36100380192046165123697429234531584098491483838090237176807769066872516168657404757056795906181869535575434487196371887108572580789294765225214350651058020054951039460335415804555209271864256469378778315117508443625204 (a := 86443797332445981821479931859733711963773087997313762268661961398266493878114164321321153448067567147164778895448903650705215725825299281780111763717324629672508103298647393602205550362152908490969646366211404508938163) (b := 629407744000)
    (x := 64381381781179677897756448045235771731963960889267372163706593990665946852570601195164371467259137362860742367682722949974288509197467158145651080474835460745365139948950579332175170779177518465364000340535794274525121) (y := 23171229514183289255808568809399128439066169259630046990208461549248562077831383256208018330714625165905018251128683287757768612796056171211253650634194394249537141470094142222047256239512408399379279999381485297188284) (dinv := 7687501328163498572161457221396036774028715037293038986803457364909050914968406272432903727727854424202352742628939147624642470604664135596174455108609226546698254057517320490430627289547128366760149806757914160499786) p1280p_44
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_42 : Nat.Prime 1441288522117195180032871106859072161959615677218248281005137941072462794335762313754354416385431747001751036472204139643039386450095189216302886671476394759751874067717965680638407468930857958909159233240906084684008508948046819121 := by
  apply elementary_prime_step 1077866416116215058325629723861303093681176818069504002034856872540717294040856210205865588469568857970470313698963399241632570274430048057082435869044704902012167878463319293761677230399410625480662943101950185742175598590952335890 (a := 0) (b := 106359353639256106440384816536325049460478194168559902223940363278152172752501670019867776897760854284781130688600551451555687313034381890811745954115227875866281351098286122352004955228548615181839246833173084742429134546350523787)
    (x := 1288068634040073198697930014060413648103134170656517215958856421827499592592048090307618692395755819612523745944709779229300913994272068738583457982713504479115658362470193669633505532680265141573583392778950669338727743333871853655) (y := 618097441082022119951139188497172683179688927602599414405199145949068796138784648412340858372809555822963535964801126909199741770040920988281235259683152319351513412089545756858484906184492566533901022189885639425028339350225351265) (dinv := 1287501023884067673658008964880204978762015108651006973769759152219170216199828360278784966482187607684012021137014951982094872963560902088693694519541776807082038672040655249763682895072389085539256882617583786499151061698599353320) p1280p_43
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_41 : Nat.Prime 838654412727580861804863201444426662184262339780389956233564005051951011436484606492326088844683606345754953001360552502416409651402290296247826692143738293547434500471209691234555441819889097634438392190964736030051951636119451987008694261 := by
  apply elementary_prime_step 479136076682457719175313460322350653148860461662951381310817128095380476533854614659467653843518937507042763094966522111305272546528860459553351051916842654221923375868487437539124027590515299812709564160360150483244267648495868946306109671 (a := 6548875447877819825733783724414182526203161152147741714217593157544975566895296427348313927227358024360266295994524973755966702664283589032392685525237775809092067895834636053156562303848514489389136086065980426395917190188323376114830282) (b := 221798557622496191364965241605832023404132261368157132941308642918290485931702762158357896162581199497480078361448897131142429110040098844981825917286274876502271480635975698582801137362262859126847718901013920835536503650833719157194402856)
    (x := 830165795581830174492391271572658838735761479382168150660395611975595415827702629622370851936302321286716116017977461701162994097331353812237271180255365311412806556700681632146231123788362695896260817999027735509851759959701221801426765833) (y := 205645256559389833917912805102511305612871079365349787598926562064322649121513824760345486345924429248879096161579455328749489917270915696657789325263979272133866154605261341296760657475564604606240056305459390229873125929459364871031810086) (dinv := 301406867607113521869307914237425385467092820220659654046937644836194676490001115298332179334252827198885327559046154470157206663232268513242936201324680560113850232769745868886008307869334815711782636335673937910626603306363498350722944706) p1280p_42
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_40 : Nat.Prime 1220902716832638171984589176917243781977880577954591074662640529115379171375601629073777196369381161098844400428606487048017339625182678642440344349129478503615335136425759634813752596561506995385551438497397824929643859747002851978885235149522258100531 := by
  apply elementary_prime_step 599360448083209869338243302411017423257513540661238633425816964162338617394430222760927913198618878959132723173561388397949766029442248303680528592862533579095856629047743597544625896486426488675032204821264788057343655886035675023306896401662310843561 (a := 13815745612701338213550132211983326513267775258094757191830741630266771816051573077853289707650005024467198498449246604434773418809213560328320325089163396536520474618033166278642288040102891023207332143535314250433398597163554299770033961537238418688) (b := 994081640530395499525602668151520605359395631138964648125497349965190576108454483318854709300091154385450296512007994449297979997767354455654114295439216725420960900159404367271602386698549809673503461471362483585059397308990622908505928074733384180282)
    (x := 1120868622685695219560475263692953185162081471261454805023187125499221519333221215405358210230415373457252794892528902172839080079861275065077206356037692487253651905939589805018472095611456440006623074161698673295205382064994837051139115390022225600436) (y := 757888081894663301536110729399579692318052666247838970988390717729146163788540139803843184018930312468555300674957116848333651178890463828441268508230566971456829074740191043685986896782935202034338319592329715443923952598649480987896716559059342457599) (dinv := 587195852869984134348072712618462885104224575151322335046624513421268392691373031673290186330422317691065558785953728952644454476254813736126478516347435662828453922541012888935335248097964520425621846246126188460784325288278535421522317570723238080261) p1280p_41
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_39 : Nat.Prime 167868019050903585457021088880236433803048690065866499810739759550719059168288345989498995614808062745285610836931248936667144112333189447042362636381776435882065475354081975862532136690113330236554562575644134172947000464675854033816977690333086368140067199 := by
  apply elementary_prime_step 56762813360134790201886457354646550894062538092167814894692940232850894774547316026295474111357645353416331138239713123809967772722860672447984573243699658625894771682843916105667137032708056716867469713960336840240339438642164817097692575409588959051244583 (a := 74257717893324163955936236481010740652743805909866612853841105598773788686566971684704405008330931091577352467485148147167890518044298688742540494758623048131328156814836434793881759796395936661159824549034160004039534043957993364477822356310844161955854942) (b := 103071812814822012491555047707141876931938039799023860142400035281059595331502389693618887303793500803329295445144944331078922009480487845014138019805502440938179049438897998736564226927837392014103536199770971523183379373696785257162187586668746225615947039)
    (x := 135885351122226519088197032940839670314351735809451663775302297726820974184667082520728487505261501007347409910211868636822033672006766558113824155112791982823696845267744475886030737180959617341655083814838596018225741273360493829801852846644137924839026864) (y := 68785382387094908322210615824512491494055745834301230999168107490980522824795316087070289043307709196062167546168024629627923675919648249785239564467725277424314418623412398922915995095955702271693562424636165059432227621583024544260799704087949626528229214) (dinv := 7111537833251950356514816062912863084231232973729510004307370737953820181095994929692193096162699019409362491101372496332210156717242950864710646539325580643393679522772485084217106262894972085008671072215302888603912022189908981106036126419619213006322099) p1280p_40
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_38 : Nat.Prime 92405615063832181157826532025666489392788162441617183804813833466279662014325356519159169961059519096609973866845608061584767009930996085842335027041621053924461691866095588105299813287680268204456306397997582608331473607377613823978753390141606516570607908483644026466607127 := by
  apply elementary_prime_step 4029806821112041943702765551020734488343132633957584349747541181247263204071023718706530277205931343400555089408831345507870820869118188001986982384613920657152951023357114449085823450205883316316440066048921399904053974975521601914694588958710418559494210382816599979109764 (a := 15392155577334061989569246101069109486821432281707940758802189390922616995219548923480335728395365456880149385124414648995491297316059007865439529391958746859337826950227651658544422220040084151700313584505234021700177455582148623381606740243340151211238401809891455925125122) (b := 13492646704733496516028157078166523354656758100546390674236568183791356180970221511353546859960490500321915849659194104965620232877222235586572298837600489506958361012487060759341287560656984423782632883877175076387121855218176191221511861466822093384717621369378618738978124)
    (x := 70635950470723614436978404923239192457043675864351470475994867136792499176706458296506673627055848243826928597908196573072112429343246089620199886529949380320654924602766780822777185091191543769146659876951888342202927187815948342129524701209520944026037721343471657729828147) (y := 24540201272286881388551270752113372445812073611271463151221974024514752482336071753164666437061784067346982448492021985809965655714187542859029266448222878881571285835504241495493459618564816667364901602446526730772229039639756190807044839885255110081266822319754452374188070) (dinv := 15763321889924943129593909067503208415928406002249556037965227803346368307086364051330554496556016711632734178083108097718447952221295580359133099481365082523301048511346616055058274258233956581426276943748205800229610866165287387198113721131944254565726344337694392463905574) p1280p_39
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_37 : Nat.Prime 775158812635749957204659414176665097189282782958646754716702325940648200605865087700280106360681305307516219575467193870233099572503454659590207781343853371105708993557336304227253382967862991143860099529214363608055046887508626189128715219922669337345941596774889754037354070522904749 := by
  apply elementary_prime_step 69643114879259905918701328989220477512224654069425582489865039139006901531775269206175667005996550885961791444664360248749507014959771524931115911622261212700239732627354397178280717067796243971201587502472060244706255287756938660243443787568678677805319894806515456450242483082806120 (a := 775158812635749957204659414176665097189282782958646754716702325940648200605865087700280106360681305307516219575467193870233099572503454659590207781343853371105708993557336304227253382967862991143860099529214363608055046887508626189128715219922669337345941596774889751689076114963480749) (b := 775158812635749957204659414176665097189282782958646754716702325940648200605865087700280106360681305307516219575467193870233099572503454659590207781343853371105708993557336304227253382967862991143860099529214363608055046887508626189128715219922669337345941595389816351961267564690456749)
    (x := 362952462287075729074021163406695312187696667419649598308173205746001209054022678589794922741608735896695027161178239935078255945087521718504836571823451718590721861060968146120720656322606221374690113971836583475426958293759619514073170522266898402393343979552454028889933126604987320) (y := 300987888658087915726520680040552128308219051510605625278351292856203322545727262014649072311972883842977115340698108630497235618452759485389908552577205304054453579650165955622290464732267824362112747687458598919509954317029180332960868181117733763516240765989152183095267792057628351) (dinv := 666771494975279107967036991282594902394438902498642799508616310924425389822237654330761517408942212744412314302848013855866855907027257922219408016631615784621989151024722041019070493808059077466649052545418851772957432565415521398952441019404720218540692422482787812461541296798971153) p1280p_38
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_36 : Nat.Prime 1011688183692988495741232124256089334884195919146153143570796119892408950773748736971750659080024354133491991712551871347368500997504586652879000754445885827740532837870843901226601375200739862027325917067242251858682123371350383441272378999167816184577016607538275674127291046830039594363417077 := by
  apply elementary_prime_step 140650662624739854876803661861650882154551024991114248521104393105201276520116228858707943522394903047608310375997325372446245698970779952353117363707386002035330055575504680098988484404305521216059839431575770387911867113595256207445109140036761467805776629793365648603559581630410881326378789 (a := 1) (b := 0)
    (x := 725999065557880677940863292255394410581308048828924068626926245779892639582768275632876080643492146366772716495615325113360551387062682876587320297327830535076647887895953657055781440133374760336861380274148947923228080495693199780658018431961070538342682091414376819149044820293322047939177791) (y := 95154567417787931653214225360618648764695923866080077351081309748455173518289443318232883688103606411591013236056480953179455139157965830573181542364121495728324839096719190073089776014686880594268409259922501243200024947800862403483326941606168322818798434202137959928292119041911836360531467) (dinv := 758766137769741371805924093192067001163146939359614857678097089919306713080311552728812994310018265600118993784413903510526375748128439989659250565834414370805399628403132925919951031400554896520494437800431688894011592528512787580954284249375862138432762455653706755595468285122529695772562808) p1280p_37
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_35 : Nat.Prime 7711948172492432659785502842763730548337175494770196192559140268111183540220539424346066635715605397435309302925259536267981074533025386157450462829357794192942246942302325409875932588727224403705597025201684065876061289008530666703523519700068339292782862010115304804843156593698117460722106272372545964023 := by
  apply elementary_prime_step 7696463285440052571591396788028828943321221331387676169671225397183498887876771410727731054487083514849592865977088420559886560217230826547997381751900062240645702720130186898514430455576113762147749031562457099642941517337632326867735174839339045295723564378826510470716417726933256085883541571342265613712 (a := 4781448208892345636045615374623170379125056456513587543433272993162006875400726138293515282164037316139412399888807716436444618590813184430221136578269508971760244346458646901354067919200497832225126703951693340741411680891673182149988253144353264012979288086778012710717967184337122556945563024133740361838) (b := 1368814485772172133304847287942860256502018629664380913213128216932576720409463930821359022032345228372043477824694201483345419661978749653562248312561413452943297896535971666349197555399737804262309565638272654122602507443578960845613103957992140133394398689110339540817193296087889136906194599717811713671)
    (x := 6045631872262718432970356541301250293506767301639558744639923221128140914949040399083591057666354964054367366404853064293529198143491003269869949922360129407246692506331857530144196497577822288463365803789261288690904268397013057898622545835772512618933464593914335895234305773787878463093602255218315391807) (y := 4245821785917590767180352111361250760903116676635045896000525063184003218022930394211433544483628187963342265911898617119999812495350350334596737672187729810117831609881334943271197751255569154695472052719315878421908148727934544098133905525949427468343112062129754750626780715869462630358374452037763064136) (dinv := 504945757658480989801049008672084358794614468912219358030557986467847619212891674162922894567439029938886391681698815744791686375062688172333468139020450677387291275004405011715056951657819390051128705118556209156771601117787985883706952973735853073028503999312809414219390028731151947318377513776195900542) p1280p_36
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_34 : Nat.Prime 21841201218020130846595017238562230379209423148126041891851555131824385683847095217176103970676058936211475359547200664152955900711844521771169392040594942882532339195068330736060032687090852976446540083290361498019238434233917292452380085055161310282579434625468116459170053550454334707396239272882770395965751311 := by
  apply elementary_prime_step 13173011696684067507491973235155295447771434735048354503056590965626193264643316666854474057940198349264363816228885478679647161051115105919539576706901435747289636043086568439988209725322510405592616652949549322911452100811842247615811156285111724875563965990783468452236914687390292359241968621942863180442979031 (a := 13348435838977218673095046138622389625579179838839365890390398188748521505312161333716665235817602909551969760195595346766679703859023610380394664822351711299264786590330646335399094483012225921268599081781313789388799332577812316389423194010506917357551864651876614154913849942505029843220572252995362492111754179) (b := 1518254675127927776902191577588926677543168689711478154295943611637627421516766786824319009693428248058471391529667776321839247548384057886007166640527468626298457509758796191538990444547172922573155097586039623957819954429631349042545193550164523426730849552914995242075069779224288838610935893411306017185811801)
    (x := 3808448608167011082649820478202363516468552715207374685664077120026963073206507976197119383987532353466990278389446106909183112985026870044015674237237799369672341425852917324593645070528396253719120748621908598132469780390264620229374529411008493974029061325305031832630126829585440665031147676923208317772173257) (y := 13168521425129073608173764632378226593711598625310502452977129465117829585365451581977173846468690164874615903590693605177345515203939633089905414915532836394684103569189027753780835461732108589984976933752593908160478068343080234130682290694443692558809243032432801688575987405499073398998316057388608541644634531) (dinv := 12644867044770436926284684121870296109421942126233599078410175049879084169631869269920712754261202939633088495237937356530869174735102238190740300916601520952054744379727118532756704661193234139944322498358541440563275809037543023886101325903315342318413485357135494033861625132136236226649660189482336548077132717) p1280p_35
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_33 : Nat.Prime 5965945953903416760878275553730511790311433142333776468801144135812962773928517905666869975694136174485100705935677408614044057235341042966316690605280549243308866206790861316002925002168511168258338287085710360299899415972191635925342479293433678126228360040326150748294630505927851352716213503274934079347891135772241 := by
  apply elementary_prime_step 5613607619147513661147119018739891676017737093723617775500297862010931862868787372670457214455593461444249282702075356017234033647929660309008960659442921014947404996201717385824399710419397911731840806078366637853081626592410604972702084807910840466148734220336286001199873305208746954779736538514837997275684475501424 (a := 2877827509835093603865781141763530981090411308393659697852086997326886534554453430208223055929766886091137639344563691698970335967847306139473278241661442760714675432323084640105046183502855334860773408203734675978854649510422055286125886056922239222859689293396654643718494612873104344991772986394326951447568550709113) (b := 4982269381481213139083869978158611698054764630207871630370686252861909096731990231239356799527471081522900953267141060711009497708998264360371177903646911733742228467110443046179033117968764640038924800841413239388445048860412666846321015667043018762526471251762123925873240734128426563500705073428994033588005373447814)
    (x := 945786260144063119879425267017759559104250447300713919502531305893859440276161299354946482092131420017513423126694051211439383179391054554617698233972485760811107134758731402982707167094354492481070527815184389569739028581258955965082257885632952226658358754287759613404795439242932203851200220281700058560659893769197) (y := 1376998442090057950720887814550130888102270138452987196877673987897759272285707127610240275357985696358445003429979136715845463590302397605026655464178915531141798293486189419834192451138495721619989971500038778711789899503188343437035292052236233560135829368166753204404892731529646893099278750691497722196632388914198) (dinv := 1004874107854948853958130734116849575628876023473873853117871735649313934929344376313643113479610478224127572268777493602282617986146477104479129949021483856009450822120832449756734457881849131213413798130154969117607388298539913410695510088343843722880592686723431353174488971461221236827104010153482417157537155765964) p1280p_34
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_32 : Nat.Prime 447445946542756257065870666529788384273357485675033235160085810185972208044638842925015248177060213086382552945175805646053304292650578222473751795396041193248144474904505805428157399614823173704742540085019177841291508525815893806623619347230132087079079694499696337265870990851984660952593225228280112279398435949117211 := by
  apply elementary_prime_step 137335745707395509972546894559812837160428701796173329769505712391059700215704297183042388605361859195052520491089761874790405327472844261317252801279420600654699752018569519585384846392895125161819613401544488485566768965521992321946317425915978522579598975522181795043539980160261487130132943034919499290698679836300999 (a := 179107521555092434493081431063457898473798844215178512778549887567004983833255496099572605256294551982379597883346168829011697586983508970930758039749596818986211321688673728975907055081580289764512740785658622903265668249134860225184797106064415865140767621980408694687976898318367762755081259714148543237057236560431443) (b := 249790711270207542152800603366928723800772375309178426341422119296498967079897831341037043542231166717779160574380270898566587793088559108100986497946197031233062853421452810995330047786541819727984527083492324197495885609858921370503271260180915239865140423357249383867849701569611401543294535625282425265826983195667276)
    (x := 232410264685405160031144437532118856455077794682367120127040776494622384154464215556154954411246699868148606065448228154759178516483866280048253252450492285677545437592926921817287447369399925397433624531166414395248662366373793901154969780248224269601695539323525262334276283657308216371770513686888032493632445216090180) (y := 46869708663481700082163806854635448826914213074795568383912973534474623988878322059660375661082163997170997385171144385567294700085487732909821648332056502149298454326405363464148394968592888787700246934960108689725777052874120508585580861664119864505688710716877224252973923268600617327289183838676312323111117714877906) (dinv := 357082600552337818270897144470115872877732383412311620091281912789742536147735620245130574944551381145489104347602993960888526335280578990065860982328121860397893179630076425545916464884727115370653884360954916618269789461589130532365368226114281550690230316188219249823852375100147918896760053545603491789236641565971808) p1280p_33
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_31 : Nat.Prime 162423360046859001320643654827150369543530245432691650698872181349839671626299756013175522404679895867146147666725786458684224611587578786780139283485694799289400379951389276679530472317327582620708181871874551381788240814747410626393412157836841904550590067694084508810522439165407242133875295742763274307832178980700806102973657 := by
  apply elementary_prime_step 412718153002679018938795271275865525646490043925618180237523059555912331147349861846044719375663747188163942343117398330305349480770782247718496472997476645899982617676345373014099340361716878426288904820772003728340259885061116333707174483375838019521673401763544193877906202952116820206593669935427587353466874222344323004472 (a := 55280207065422126599505409278742528861154428417729375471447237479665143206354649208059646448948386500416326414242410128263116143780081137493321005856209187119066821227323943742211133086077635631953848441456390928139790532377320349952958817555604842801402354429983765293890008320462949442702186511390085571110760104522733336015190) (b := 104517683632920149921249611903765005881029257036236467269677000699132123786058665985209210230495293461281477485585128094503897307673526572575168856784493912897926838782428907675018995044152735579889756302443048886452886880747030844172975909637722253270959648254653266683796912213241247096827622793096108896224304042868948568453595)
    (x := 139365074137132232652653768571970215079738674873780432281390201666088058037552881063852803249618917828243697936039126859305678828696955602112354375877592220750441456858194019094865615197867039850658879751242563188356937101235591509576216718547618286456492313252954542373913747103835409162692897061121560284983826728707403996199935) (y := 124800751988882743295081879371449764204932190413323459428277212027582660111416130691259968974677261409926115178897753186416075477075119914742480013802003797986821086651011562288810681674839997479109208492184265646870191029315506705841885705396659237062182406298978157324075504569038921619538506033536066679107628881551611666688522) (dinv := 158854437171854686928420488253114648239418389676273512715922128307828286948351766514655539768838872241052858313583387728953800727012302673941074270478674875337461587030764714230840563098446628151247945187533802662465883995407695559489391588982324625172322380645927944766358370236088191698805400065319981703448240334958228894359159) p1280p_32
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_30 : Nat.Prime 55353561615920948598044887848458651697041012563120306490237181516853667504810150544659742071156934326930797281410518394163813224089762060874497240983713056968271888842571330150151143508227619683756941344219504677169243856556664605822298030523632364963265805193052093373940586098923712125212415071245649816221948676280112836160604686430732657 := by
  apply elementary_prime_step 47842564025768854471014165070769795317692397892238439849769021573241456951903026619716947689304277749061523781182641405738661704973403444680101626641569580292784812627029792656920608119342248448999415629928028188088212538831307470888222477058910748943913485957531443299002259612574762702310075196994914237064592440956974363982358782775704178 (a := 21305721095732790034421454754837801109876900926652309530275451891528951717330190698527224669177840325025008079305587865434988593908475488327057458925007880521976999405034743529763080988889752636652528947995822706096038346163688415509171570671213365410209810165250621735778999815014257728519953520253607355788887570875694971598261193247366299) (b := 16022822187586195950347653466669229419848062561983026014214696389491168666156773393296307238241960387913047205115561646716413586015515072805129231362156818343063919377981471990575423471876788504438812039967642961995284597551230777828038813230995229657232214637599987336530719688654533621118761553268280980038648777040863479218973574394509362)
    (x := 12467912744222341267979443625273725465717782612564432888163652306324880532519839679836576109924684591442352342141386523078520458577959991669473773666134378508833745795536516628759035213999634377691084271226337263358404673073392810802796263583432772460173159833276372045815845267494100490051918087796108517580842095737449041026418879678754444) (y := 40342232018313299571667646356821959079931916851871368889068539266419127564786136371992080397940561398219901561784855910241660527122713857171899953356380047526415259879988612209834475787462505616037061375101336861405386331035028783378299833688785796111302238003071064777721751925505443367209396974891197214911384804274356631660769205771015013) (dinv := 52882470804320263532216593641118425052978014730234225080142564780213837146206889602457832253896796614258838320929853820438916597408051797347681620439995738070557786913577215592581123109364360512647224282174493051997465204843562875909361440080986715036357469533780871837162448698735499210938446471953847463718840541704734511366006061700218603) p1280p_31
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_29 : Nat.Prime 7411122304070808044946435899366583499761730049038488475058385521746986981216516625972858886680988466229783655616210076239410461133705973044303812103586390058311018381465347581963580445578214718216105250714169989889954449301722034189104711647309809285631659069357661338637642073856434719077002971222297386613962757939170064195318026751084891339597 := by
  apply elementary_prime_step 1451807073816596753755802033169669115700096922399528097736969879179385448456020256110799642956920204100771829765612570756401422604865149382606088274610887445097198718910838281019728215900255643613190297389070629255380549271117307528541469735301052632243848101801852190040054386016185731837359526597131032643390907519881194472124853742004791070069 (a := 0) (b := 1791487553524161528400273658450692240371151174104434292536211511242143424058686651694388968940865330032523716821829690119477133347001879897663053377166927649476916331625179818359047479367460472624364133423496503921409583134002806520103027119040684183596989422905769416851144916194223081890407650122504530829803741071605922721684883554047110713695)
    (x := 2975866221244317544931855080760089556055499213906608270834515691650936495685155526344585724908259071643837688032068404145720833960392272982050500993173038148512775784174693914408463904246084915045077687387585801344606718291986624172998934391874548023128259704570223207838500478040771966006723113687788660283816713081864429802050488567426375565519) (y := 4644469469052781135707137115836433972946207216740797509572190923290135457995191737563504392285532025317690065459139398710493189270698062023880686782626426525975620114428978944493392873212914784618003521469705916582344372803333313643749895073718969865561304749089761883589271326295182213496619992884502810132288787396152350564584974940381794778117) (dinv := 5953633690820503955372160464120502634573046029697637898506024780025216763013528979467308182564096137067473231215007094368070258827052729261580119064179408541184408987608583917285864637147798935500323226423459508392968875077200597335364994191846394601972891810726932108211781805476291239757853128630882832023646376074784011279412692260517311769554) p1280p_30
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_28 : Nat.Prime 68505442718786617173458829932949051871814028119562123029561217350434927112586011867326092432065498305453161969270343844516538299125063398726353673256899051556613671199894705443223862562230049828682008563784779006678276716759634488204304909936799229824924705724557515814447633893435992433610556856028914738861600354880709789665964659451675756850973903223 := by
  apply elementary_prime_step 21047694620328090285411652621280882537719584550321643242312282932615019015947240721506328838124789428202829822513485012478307698963894642629960148627655723682236867726227587472255484648989192411137297673108041503174107635500075499497831794231632132863248533768242221903801022239886342799192269020866409306052294926090323415109057306888877954518322934625 (a := 29547113946820107001086381548528038804018408158490371066024856708946360582723924934075217641686151396976723895404354604890347278508122165647570336827055954988079710178016264164473522202524130509744068039823945197432722284187797676754271678857438597871849115606190466546360457157500285274489853114586089448093431547292077575414217795241681046833620306713) (b := 57671420681764163636853483022380326543564012308292321305242923442204347059470076072190338651590490444702405666014855003775573253784532670480670340336641943309559572083513005477945212891680451191009189056091731662556198562040480482809989903518380913480517638843176596193428332505647160663530225179979449072333980109331394428048920034488699710593955644577)
    (x := 12607088584572087084828095545220215030056754202940657044699751366463161510070454992588214496939747436110038960556499288262511281411934348920419435756966488935302060260457288756380519736351844286118669992313136346208041315849254570334693158001196099255767515069726808904281433699275526756938783864012660656817680235019983511813617935191719776995667175828) (y := 23925440778433839402766187529416172162155497803476639635442004041512662636387859461054939836028582597701421624653519023607777001854638573881019622114661258660539245222281381230951605916665104750803903970393600228542537742722772734298941519173825786371765096522863170376720207246414202802686364060397594945287612381220986720054351748086619221331132109110) (dinv := 62362955507501846562889898187120419708214600016967024531195279045533289664226373178283103100458179647130495169231418925877719109655023108157563365954821503921223659907633853859287978518220444264829407314672706551403094568508535501602183712006748235085621273687527046584451101050716817687198532539268687070839751054439222893375517392625852727280946306744) p1280p_29
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_27 : Nat.Prime 3082744922345397772805647346982707334231631265380295536330254780769571720066370534029674159442947423745392288617165473003244223460627852942685915296560457320047615203995261744941581562601328410228019461551978827443497314556566215859296693167599977930043347905256819220301506731179694873559059532770026615540658024974663419564647675380467247818833953822653 := by
  apply elementary_prime_step 2690868898803660346881309915165563234889272022492417652570612793577091070351222398747617383103050911288934779699334110882547146970743564531818101945087115815353297098409557961800775262920991251943075966366788270600814473310495331162138466220940283507800070616546743652163687822791441969939686451182099881112889520914853868526213908960974657511274318181160 (a := 3391094784) (b := 2886016518359049130101747855688595490122015998419799672768071438193504959861266972769869727792529534068922465022112748490824966403048829832823831525221899043546513017662298114443170669627430901189711166575146435708928572789232952956678381031915631984515742202307408309100667387379323093014972845301020714832110485875091252005659376743431161963771417377143)
    (x := 2507789914345950708760725964508585963779095450532483277748254559380642470260229211129865778542182612102566658129068815242885527127721128185827020463585434660788780674598671287914967302513030427851000399834177268712870265990211169770522730265880429877463120739448357471560492274223743755996621257816937208643548595827938197902732273563773962449872025617925) (y := 2375604265036941600303021619192061628346111825684260098774730719296812259050316460037645448905835836749398730589439053251346721104084261595508352582699040784253655317352259866524093629192734746141346106696435071327324810451241809948778184532818947597373804209443384573769537109123524479494312646428686400693793315227871052509463690120474558225242275244010) (dinv := 1244284991780634014076671461143592827906041637536461524418760652829954964628558706695908375851784502217922274328301315807523274300421647213501856508163802449332539998934312599235509280805712088637604094070546798390197266703563578874501783685563815193242692241549960198521802119325566961593651350076090973691644984521717644595460603439748694671150354420345) p1280p_28
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_26 : Nat.Prime 27527901016209872820684950556225766166682839224790994402493258868704183040668507099349828510701223207291364648680621243643825851398111640842420022618067612038024228153890776936475972319552991765236152639430602578076260453522907846100445992142231059788586924001753263233670517029965769342004742155836078114504279740449844322794766825401939389833115174104769830969 := by
  apply elementary_prime_step 11389627637973866626145977019738107203151464665209264081215330934582327525841770924636192904592326558381458840825731787489504852156959392386681080715254608594608902155515829717094567471373903331083209792409228977082913359346304155277368407954268478148389368989753242270376035514105887418155271492265623474369777135897497989592383429238963414673021101933328855869 (a := 11726192842405657633624146760050524356394550941790585255998068136649821660987571836232913388590315923179950119828491174885137926583098203060523044377200160947293036776466562661748194730520413038800456583038140169442824392676252246736682999545552119764940608792558205640003476325286993024816546470491188250143664670093700117715668286628319702265666841185830518062) (b := 26841111118419684909037837185218138418799289166696545563477007451894779991121687868166241795866492399626075835333625792642702980058774445637959771884523846097570426251444003520128394896560194520607079093834544978391775999783134710154756650482197143125846153413882830075267801110073249124915338665101140890718951037761527585797123826519318502406542032846421382268)
    (x := 4464084678527886001989830782868705285377045001751782150926530797717546861797225869376207772658162117224207111273768640771990155022164555586634848661543526490423039782402278018517377973652290169574235006095801231030102684311588842340072911154768100747916859940327452132903734795358270065921102472608199737456105853365364569933964662631465990053102855266426526780) (y := 18256458184445529248599059876039238058888283611653967532152832322770924534998073998551099609853248801586004889668129737050885941563162083959939493961071566411017522625196817256915489396793048566687411778570285216224307227497767473811539816493191524208739785631261005709454610129912919339100366381473187032191064733886968927464257212534968370673513931780276871294) (dinv := 21780682110007369956139879179815655354983595901611295765737203917759717677065089096095772738071583407871885909371915979788198189784925423170094253414400125464152727861392315645397469033036662403502997985133955623804064260765684338505973443555053756062048089315499952398768630397542168822073206803925662617980295875206689010079102650070223498808641709569125675166) p1280p_27
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_25 : Nat.Prime 218076031850414612485466178306420519572461452338794257656551596757874538048175913241049341461775090248162190746847881492146388394775840418753651419180331622565227935435122734890762652859600791888575422773195778277950705914162799334469313608102777983558758030997757846675680461064026443129389315294977268824824821841106491461551173006699880877622296330137348788911251 := by
  apply elementary_prime_step 161629003352476579660341321115241996482434867743256631315959600131490182518666279144577437138124510251228503581854011285254308593863651806559639317470611756444254016685378214501585411805121698493668358552313323727357044662049312076510851639637101815758048301973040179781584565695296052331211920299298975012710775646241342475864983861447903254456985890604149065487622 (a := 218076031850414612485466178306420519572461452338794257656551596757874538048175913241049341461775090248162190746847881492146388394775840418753651419180331622565227935435122734890762652859600791888575422773195778277950705914162799334469313608102777983558758030997757846675680461064026443129389315294977268824824821841106491461551173006699880877622296330137348638383251) (b := 218076031850414612485466178306420519572461452338794257656551596757874538048175913241049341461775090248162190746847881492146388394775840418753651419180331622565227935435122734890762652859600791888575422773195778277950705914162799334469313608102777983558758030997757846675680461064026443129389315294977268824824821841106491461551173006699880877622296330136719381167251)
    (x := 81525418001892681864426999261755405961911882114508321144382672039310919068064425027410532675798527413252468700593096888380950923519500093960300564549932682497903788401647682259952050593085728509098055718234709200066154736237339482838100415287921134715473153427678849807082872967891456539103527082720059354638957016059129716359430948789636185474335923614935525076424) (y := 59270931422727600079365484612112510873373443183453719131679858104934789039165185597066903528153993014204664026631392779443768569032325488635176502720371427723137152924575969279095830696049576863112205392173120975400714120987849597815111203541558360799047201883735834510950902625417922384975455419843428845305758422903312173766458728727438139324393771021313435163137) (dinv := 113560100855967297566609979877986505652410269224766420339949747578768697680200522530170502928967932632744534466930189266408888198794863299333192284544863156107805000034349591767608609758868809001748426897448738316625316817214197967550978091848094710989452726865520867304721147011600681728867246913758423791708981651531777482763128848758691874144666860132416679204357) p1280p_26
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_24 : Nat.Prime 10663567509302090934257031975035424989318412073813130757033319003044075006173158738794734431189072840565102330880331220420400513258388191701500617280087593550522183721485257493923324269248374473934506329104854283432800907861898210830650366379758919791211671498362900696378269559142771713734137937394798743043996409668680176848508225504878593694358749278595060697806218417619 := by
  apply elementary_prime_step 623942509020144040608011233038491429056122531714052945076902650504280740774310566173431237823879324503836315351533732731008895703005091757359531601058423961019568017234654523816295959756384077637725071130976061037471111785812602456786464488120175086216730003023644861889191236816134462601355458395103006974877764843893768681530476368538034010921204008569459072278862351954 (a := 0) (b := 8554261955419384021857712854578825953617028552534800416861411946639387118307266981141064302264452292221720632370358129324749041733905075280719552223652540766753231094040427492707108557722981921318099039878618623502902494196164431985829626451818268701531749930065057568290399178875678719547852728803655540175921932936650092356778859737370052329415819754504708002857870443104)
    (x := 8728008990330724612665285014746385096607656785027562937322292407472759282522331077629524874088039858650393862797775916378722891280423295685264847062375241491103814378431537041834201422595552896090663651195469963772062640307043129630269021091146721147009117731074699816977868849166502288537330141053548575808090729319963527790361961027635043484430786142331128505100139020133) (y := 3895884975387126966496133450473382862702854216564397747916001948068786853364572233550209379093401718192644788917940938460837535490022277455374294167385538856151139372174930333514125680073367203488287731252362276354089959465999083926026849724010868529027511860708876946473643191012233701603876449033914183707752949269515018603327431525498659784158448934451712493204826439433) (dinv := 9906215764742311058308997819535141637532106038327543373447041490213028322912234562993541425643828490913843803600607039233336339469808806609399468123111829496342998600744281199730827729911699225355117069966908713648806625298044264625863265627724278426583851288405044014526083438909489838825213439860920378536116510430933761983240495736805672568364817536568251793395357020865) p1280p_25
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_23 : Nat.Prime 240425687642211711863497866886825233069243015767332726275090688536054112319607870404727189268692752047814616533997821767628522935759205770282023905980186444395512843866934777191184979780313466255347575071601976855024134209148063913274167776526503028925169846944801109550706502221235579870679161007112002245015210993995622902105992009350290965743570100773174222101473140556957843229 := by
  apply elementary_prime_step 58158480374617108646546350657378525336529178910812048463994148578767889648240874120260602951469660535381677328614879910357673423569416957416093157466744110357753518488242168849413681107952516455011599708619821962533949370498945770871335041993243862632275622689871878343079594322181331941577712457408178004442202493431949376561391902548940416042750043684342708832759562636970993086 (a := 200553497248061271339742736844799290379708406228078568525984568333913655309491442500385042395995530134584168348708582197321068055209066295360707863904987570342409517241774698494083052970946810544001961725503541419466272209828566011089309187894181900526118790704493640802445599019254606695192855480472334617072795057741235165235452159915990396468011725808261937328153528047373912519) (b := 2940508207432007454920037729012387513387184567176476589707322714046320482126538934195835889996298858170018635961065445097855198842353511067986419738644123831799712735257305153336112749902894559028933783871490568102593311022859902930782759282170992809394372797411683061114323682640114249284928834733836459640700047964218994585683627265417408676459874840238636505412613286694157933)
    (x := 219315943899585321119344779844404699117394233281197514616403712957920440482849482162553262983684891070147169307546408874811359109799200048915900924079989657986338113465829244141971907365366787751197490192809936803437728048194724440597626170429824660465700113573312109773012172971396578785333625070751707226030227683796760322229128587243191180005418016258094445124951785554402341694) (y := 104019112250767344388402104774695682821905552094174546754653525360438633314015457832513933620748786554688926408069929799717308341181767473171712335227256647227315186896424719649279236819706751288334519599188367998085090468244817800810623339713738597140345430731858188249741646784102414289976780665121909738623056487026352497832802744553206548500342809917674426820675480577692935398) (dinv := 151739059017679647134783833882514935880972655002295870092891372611398968718291855682314689192328648196332938715509259859397759894313983558754623506980191206599132372720137580114924528400033793461736169066211153338107187188953979880961264514965189513501726153080283927427350242496059328495592087212292081060364364963349208207134277740417192994085794314515398280115266920704139745360) p1280p_24
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_22 : Nat.Prime 110619858884181608628395368554628289735158711554549787359169225795438497078251581173214979782525535217199505067292397795285883402742810574906759199141483783066375459463176690985664209196922225804494192770731430999725772828046107284835253899715935022270354728862433979840178401966078186068369678612864388416455837698328253972145156768328400550292566594372983147291701684666428306377814361 := by
  apply elementary_prime_step 93551526938475851329486950461625682781486409840299839999275141405290975943202918938015759599209357965481484313393606102082341443120048338274875555576209492884980057439941904841262619110241492825949990461795524729617325807866127575807308854324520412734933208387274551188568056100013377230756844808106095983401430849124478334652642189535096182685844092460800383088658832976572727786433545 (a := 110619858884181608628395368554628289735158711554549787359169225795438497078251581173214979782525535217199505067292397795285883402742810574906759199141483783066375459463176690985664209196922225804494192770731430999725772828046107284835253899715935022270354728862433979840178401966078186068369678612864388416455837698328253972145156768328400550292566594372983147291701684666428306326146486) (b := 110619858884181608628395368554628289735158711554549787359169225795438497078251581173214979782525535217199505067292397795285883402742810574906759199141483783066375459463176690985664209196922225804494192770731430999725772828046107284835253899715935022270354728862433979840178401966078186068369678612864388416455837698328253972145156768328400550292566594372983147291701684666428130603703611)
    (x := 106863529182498516851597770094419176642418334293382248753491944949455888954942511600447728257623312392253822163870683461071122047145430887087623741039691529386838205723787060707294300053394951787574565605377501571022810105754732544628967407319016243033351592252248213765870600747268150164040875843144178489631863974858012933294257324276280638755528331430164337357883914620740425304243577) (y := 84731558554549535855805435346812490845071784783350150292977551275718843679110737763273348927655666987498555054240690134634224162494116646472050033603501349711731630626229461726528277532500547799263064596254663966756324480364629006846489376021570206275962840353050839716696412437182883838976090658572497989920937072500991143872151239311205732685426088210430566898962630548677132892341589) (dinv := 24484587599313854059793464277293705791923970678544602156008993499760199438119978643033321025050190041880850906086121131704281808540144967043245777386775176633954706155938712279696632493028241728149278975685846974042736052567612035258959627415995716718842665430226554439070347084698922797814709368052251674629537223954432771649821991720803334201626057250988603104139303460046786977852553) p1280p_23
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_21 : Nat.Prime 2890445807944956843423430383865572794233028616013625694380039282765913157065937706973691735623978008278835419330960212866734532859929352230420395305423919901243939698456677188123311627428848102388432884504396382481101048117740348432617092245773250310867811846893101154894764072653089101275720748470955676918508854303337967417667141599147849139567559972512029022607368073408467672364195923423610829025122603 := by
  apply elementary_prime_step 1104457208142708659428151168253544237882012927736935119541355851946025638485414995151470075555903477354880225206689852475316483828292711964757778011533392928070542566581601555434449478578107886605128800746056955106405285277553680221717691986332299400422070369984127253347736654088454475746745534010336338956101167368901616121646730243708815591919263407617430689194241756637536930841740254078536692662434984 (a := 2581355744090260651908317052922116955671195809078955581236091031234501353624827036025267386621634787812165913504612640447355568831167328179219915526434001711991488137836938966126356490584029622267420437357523115793463642232950911191505005603647469425388110527221527407548409192210783928703517531652305132910829603770811798468432206888649718077507308581559763501494211792419619829411732087337416776647357578) (b := 839020788390959491877623647957811901149957069467007031993153313280158652121589643059307989086644238351480459385532545752193949812836391880345954948853586807803442242021027781479859548192435025875358291032720330672042641735573417304936180285795030595924632940011211963652822017377872397990741518676014117944629774926664459096125166584699655726385073480065773777135476813925723339706584941943508812884648100)
    (x := 1883104790132938671100345004853757335622528726001082200210989597392925417800270124498504974168228770701622664350279729268034519383261485078475646115505690405292492530686300690571261961389122726240673716900966385430511231278266958512979202154462896716049595085028083946650340709235687753841313156483555126842538564395733209122784995917658430400468804570422283876952285866489375229718741377405028494880623032) (y := 2220116698013292016094440798967591067424171147836051123159911619308306085692525120098310032431155974313278986691263264840452558806220952526451016443552051158908475563337199293957141998695483195260530065258055258170657167447806275746537836027844294293016169676968366298611508558039473455168715138802384802969700541165751899413424789930311612626986184679466185432945668323429521598385277609477399724531210601) (dinv := 2396819844380140171983502373231030186894044587604554442145798410209935875327543554062289747655870939188635017698095090140302199518734102389766708714757436369933153250202718760331095687135586124407701382145439980474073971235359668058344511850760130120500426238329381492735543671537279217014144530633017421357078623059530643369375757769870236093750785477325674777081471367916358883282321941784214900477130325) p1280p_22
    <;> decide +kernel

end OMA.ConsecPowerCurve

theorem OMA.solution : OMA.R_oeis_a215199_R1_H3_R1_H2_R1_H1_R1.H3 := OMA.ConsecPowerCurve.p1280p_21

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
