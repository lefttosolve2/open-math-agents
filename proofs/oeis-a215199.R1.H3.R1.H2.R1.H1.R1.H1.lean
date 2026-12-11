import OMAReductions.R_oeis_a215199_R1_H3_R1_H2_R1_H1_R1

/-!
Certificate steps 9 down to 0 for the 617-digit prime cofactor. PARI supplied the curve parameters. Lean checks every modular identity.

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

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_9 (h : Nat.Prime 191724779482087571919697551670211235580279233130183782204838222566224773149485115166848147628611042339608068584578990491612056468644620976885511694721628042919911296995354774539268386758757368742112345018752495647090354466133290654953115792921641921692012262453133650247867150810510476101796235679572432083833665461891872617674097788531706349291202232157784795366724764510667908033677955000933344635804376096418549716630390524001561265383533172425905273031727182121281762624759487261706795971268155511419954898081) : Nat.Prime 1770703462019354238462428151458450794508527614022484342453697019801832238673437764801496877855067619196176605332149872564643573544870464161537483914150648883147402437430710970101245278867398155270898931103630373562089625860708768893092576112041385985945324653474278069453339662532623239541645119317402852567481784912174505648322530358752777482723533155690976234414190958679371597156633216235272633935365218520315114162293690388818649589615375450232677132633808274230833672190471537639222883455843366083656893695959859013623933 := by
  apply elementary_prime_step 1199539517169617557275280285389636321644464756026171156688929925043240120972073994155601957280972668425913285223017125583284104497334406306648278176736714841590415883483565704379526476363428034116271776763971649290754924275863596859829961624416587199182998461989232077001080434862479042515265581405656479233588641624420187284605512521053347015189225224668358439095334996358973125105672707278267290466254122289295718774697834807204571938668517236671788919468426215765751887158998325354249716289430181356821234387803163989541573 (a := 1064709356334197566205711094265734869260908798373077203968024713753255095742977224537341735437219187276495161013476837942759650824648954443159288946935874113219143616388046076280084051638150056713506754943209737051612971363640898552225204945818103877929919113445655705867378203672137614131825407685958433181756808556975305681714680329587744429079473640843045678469562473061652983456690656264678179962604558001692846117719344472931444460669629449996252374262655547904103068463100552915467166860454385816137071958153544986928527) (b := 992255385067959333974870176209281946697663595847292738512828462932852494937005018647811063550087570787256370398772591312478755342116094679178122893826777387473030062516614269899075812163099359413653611950204867167377973371674170333646943851102158336267048729077560108148826306119972500527249720545467437921367796863874117325579292353171298925276196901359298542010091604323006734789221095297753145455797046035316738417728088215783652668865809038740596480587227338777827922569718994551039643828731552770738830559096208027883194)
    (x := 584851430881958847905859230857712752116255195268853577544035495510460182588815662209099170100098228136269679618855676797710420351302382990759271611967442576237216097419056465750145502969418409492453022435063863372264193867964785302055917311070739082625476663235421180786163521442974262169444294493705590641727476731059173455720715433868056341922057529657930685248956255733394138002258546204123394597442201265127184738106166760975263989594479067831590737129408451192652071197674596516319782401479237516776295417712931443429518) (y := 866710699375749724280145946700360821401751479677944066731915893484115685470156241676918150609481551965140521965242223293608093534798502788083184887466947275142129953364415936310974399777851738544715914844823941178112651914682220563032118590691467559865252969943638748774181587791922430835759648271907686367261710083018125419717206832284267049462376136447630461281030073959087356101093139044063372825779451874930758682069875627358280566480532693286153463608434264563462785288019770744138051855357068624694313522467363973529161) (dinv := 185392057278792645050806578981237912553729913818289160905748182713994072210628410219604851822304715317161776184919777865971682007199363883995052974049684096308072607789833010622037949716482542331815390525489345779383338207791943941728668266788657472856345186195314461881594015761556224076634147981013016815893311645719503578839900625128650332447517987416505778725529573644364496584358629404777869791265927042724707140093556502628494236477461471131320932948247575718461236511536549864817225097576588625720566119473602710729156) h
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_8 (h : Nat.Prime 191724779482087571919697551670211235580279233130183782204838222566224773149485115166848147628611042339608068584578990491612056468644620976885511694721628042919911296995354774539268386758757368742112345018752495647090354466133290654953115792921641921692012262453133650247867150810510476101796235679572432083833665461891872617674097788531706349291202232157784795366724764510667908033677955000933344635804376096418549716630390524001561265383533172425905273031727182121281762624759487261706795971268155511419954898081) : Nat.Prime 913330542043499530740280887528438017003359682482251657377616993455530038863043848237990769431652863136167082967510812468421072162987641400425700955828494450249060232438295776999331671832781123456162418184428543961223701500815157554057750341278862227198372991883050658295439912430099885935042044514929605844145259094527011259502831262373757638559867522788399359957688054055959300944267818721718999551421576633008995241005205326772926805032454472024820048289457501772829860247694344078446421809797390489756274133837375555596888353501763 := by
  apply elementary_prime_step 702911759902750855290891892456750964587179893651256697767633342033884158097915254264296881653542189335851479417380716264688473516378460561940917274292079244485752907214513672418480863718360296411246664087287769161452134423001854876341993107386189308961513438911947185007749334914730666963815747868407924023929729560769459345273150245584319944892271567219814934512942515029270269211164557761354586170779493163296413321361562891712517309204342426480353573353877076832240542649538387589613810825294244458646462145003648229989083979064382 (a := 69035283299026985561100441822836425151620729234163760523613291820400288393096180819557307845423322484162746690749775338458363692627619742104862472964336276882851661147499119492938422620716816927256187703579542566648905269959337865751932000684736614160997950321343697590927408780478042147015895083121422653550068839745037959911396826810754419006620381182091111525627950116497391026212038820843339396413980624430854428990622029311437585842287617827472839658399774402747837408656164561776023189012683565652929140475421063387569222252634) (b := 292172775034918700530790560095668256601873257190190560056663911235425718608023746867537813619766847340347174637341753519437850678359450996898422024918567389893525768856773019692142795996951392707063155152947272226759973976773173016126426161403274479102967305684652396598964850702192137977319414809167911838791907037979445086235482749579048810656035852058006290804326816658113209551725935135985614989022969867252785435398288919942741066660947767346054300248412335224589269671722426180962582356116960650334116624640227899431129776532224)
    (x := 404127172928695063732673190677821753273460286402730813638010089335973329865808252048181494659225941616698712201551793246331243961296656811382128603577755822069640005940091961727907085470610324959162037042248171366033972225198991758387460034251299036197624071415218710861971660393687189024996897676071607067181653105000276772136693550190299984451181694029765011008564126992719398633047915751974145470658638779332222443791229915632344246231708062156313650755155802748003456091157156026269646050871911035963795287148710273454223674597289) (y := 116428177629059735661796783620117415475981134814529349461779478867793182505976179854860857204656495939920950514405030993773720695566813190712296270843402265819302404642332424677363334603770644169516705066831511639254739108510325617469534476336503272308988487864833793167310394929449063875570899345105331604146718564627217396025296428667321633487764399089614913329957985410888811574214918236326266125511716492083216932230379597175887012825953722991492507953050169957849950891890485384610358353043127215362516367380804619403309010344449) (dinv := 233583169535222670759735769019067211740271082846697421692725719756610454821479581820078423224452061509130066836054562134778418988569781326051780554328571560496458283862852240632412590885210365639672254517116531548118708328589621702817198123878082465550478663061588982851418334578702539899189058759071306316300768918899231175486695885118141187870344046450238813963475029014354623839825006510208972502003307556424104958246602933415307602276627501241410310085053197285485691877875727326638283682757820904669534222820802713963470643055059) (p1280p_9 h)
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_7 (h : Nat.Prime 191724779482087571919697551670211235580279233130183782204838222566224773149485115166848147628611042339608068584578990491612056468644620976885511694721628042919911296995354774539268386758757368742112345018752495647090354466133290654953115792921641921692012262453133650247867150810510476101796235679572432083833665461891872617674097788531706349291202232157784795366724764510667908033677955000933344635804376096418549716630390524001561265383533172425905273031727182121281762624759487261706795971268155511419954898081) : Nat.Prime 21746096066985223341582351418516562214990331921128145372359153867717349533826132632945096969241433930868713901817804263772553743983705466859549597999858161971778191197298420497860346328891798233377116274885988217011597245241809129914649534394986063768471603878529139118145594543436837507338912588970308542738665260728284519172702373957739382925033770213768505480303071010875898650316119539563749384320203659366542265721800062951804155713006010837588539013069825331211693921665697777248952034905386080423901225187248371698365889776536793049367 := by
  apply elementary_prime_step 15080027683005876998928112508471253772038376083742941726009299240497488361081605177970621336817143708898425447695387743183577201379688682422466722171877206910737648405559088233872506921288914699398221839539844635503816540161088597068971018367455887603370633168241851828015802117407840375816185292617165030901701020627988167850802628247547589037457408006147908660354094726696936940609560622253251710165492825554748161562524014623928453167792515316395680872635012852769280244495694153379078066043820793083529281762736166741094039168494625603591 (a := 8499550001637216949194145719943011678177912824721293534288127480343307026768054600733210014765679241830574016471163930899494923900594097844958324888902945257796161890389013816031263528867482878787291322505944991686774588289144953126066689081161420767644594017475253763204130226227338334517049508673953979240345791450427916285662409937904599311724113110645804802007585160628813083161645181574204882804217729423006174631820486096667003505344077493954784448404614624924577074502459648897965332167408542759142549626630058034414556175062628055726) (b := 19425868676385342682314906112777947615572981204826698761951657348432602531374062867524940584496030010790849821576111131633306388861368807325921644061179669840843774483592382802579674643901340352660182112770314231749245603125277966769963084517587163838237117186553900527274199404531620921671878137534997637872475494579082886218636558927232297351563904539632029876970107041438225424797980182917009000081252261277690563561413749548154263686150991896324761883405556591355184809410974388120612988669897285854994008990884199961807540448731997728471)
    (x := 18288006749794218142354323593836846155204013910337625289653295835494076479883820555582236640938017222963437404058340848546005070813356573387040133651427731223821741787724784058125289910197847479841506528481475833754351349972324450493164207889386876112627750933534397118471458593364784429717573770152491588345929663217484480393311245266543384552097198904455107489636452298612216609822542063238373694964831003515953502777719606517156721602702949860661540960067517512725910045003353852080802452026156557823866294716982682793751232350865474169565) (y := 8551174954526545623425319755844536428503452812504776887655407633151043045834479686325479092268269053707264990968442830291359668782839088888280741078766376192696787731867995337279415926507850969568028672586123898920673369221951293981723399094418487030360370335314493510178472944017689812673405326576658894754496302335953550475077267146675099738904230350342200726209801000597684181222268246793391546266733855842770540759136255183483847388492081326250923019480383539594152648560401854098363177778270580410432838188085114537393799689932051613397) (dinv := 11314092944798261568154283059328081820306358899966128440083349009711882985319538583637859078732868287629076687527378019035156290566688737223341042858326949726520221156613589233481239685032196014526768689528340671337033282965753166678201753885987227227998783189134942002990537764310998976867499491363894209723778104996947462112357634103676488206204915512974005230894668798777433054211552961239445254484984708457611547348609203212032766799726076162556668658034494070015726896673360431172683172021756723495763388828106317188784217457117109042044) (p1280p_8 h)
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_6 (h : Nat.Prime 191724779482087571919697551670211235580279233130183782204838222566224773149485115166848147628611042339608068584578990491612056468644620976885511694721628042919911296995354774539268386758757368742112345018752495647090354466133290654953115792921641921692012262453133650247867150810510476101796235679572432083833665461891872617674097788531706349291202232157784795366724764510667908033677955000933344635804376096418549716630390524001561265383533172425905273031727182121281762624759487261706795971268155511419954898081) : Nat.Prime 1889658147907837657556583378553940471267375955181294912783965423262476187291482603729586108403953682643510517057601256840035971643552657792663830302374150123492415221751512726572171675772772659636337746816101817381049053020079888105715408879585636931166220435411418170611254095012019477708881716419917155338650984439642366748826025531372231050755606146685932060144140094567188638679638680382747799778530256239548681174133691186035828313549180481654271926942423908862593244152544775935121292312572288697785758948315398661766093156170419552892651037132013 := by
  apply elementary_prime_step 1220272767806154756570124324994427229527902026167205938819760423319930201728079026444525748610003386264233854352904919719185044267396806849523149580030302328429412543205260818058296060023769800373069659420283538182114558438068294718679270461364318419083873065949421327820211941688482211617901678013106040265968463054847598282041102573468715241916908242950764509958837298328116287377645606070303513928880827063509927010040448967509154628111093527702670188309051497628156732998578204937549484500883006145509386830580617277002829157214285858000808195178445 (a := 946879524397053876413644879617015787677711028972442434676944027466033251622949086066736258103486855595910999704041055247047394374719517712933301981816605044442114757916493947031279328498314150641950265786979517697082745516345049158626532879049830368393783696366215206338669097065142200627704853354288363331800533470562151388272446752856722082391856517091674334198979769943447810210615791927649390640720104886731149474406108258889369020675909723687622459230442811176783185683985904730999014757520494471161134542220742491372106067650658563503389430773172) (b := 1007877632953572270249346084492333406004636695051504781056408369454110337512509601590270979409830236615444754154165937943199093550072732606765381256392838830675197373376959392658881258250796133689269482745087540026159205082926940482953206611104583537338979939712855455158631790706328299820739452594568867051710548577392689089720252296004795249007093628616193623621102998791490497453019982926392307513266540196680394326067556359277585621613874714916620113812601367127687526211515933051780831995198089394742364385303054912801272712707133525538414832743484)
    (x := 1006105846601664104502572894191376991843134159704139324847055105837228140587836101635837744010385291238436746428384013587725031026822083223069252896743795664060346967745934338360715771800842491878835181963215598055841532748527741217582548408690733754209873304663799947859351324779416057420664162477107600595431960198663805974905933103650823150357313757470250498403569607597142704346837799050968990526624563685178775213741542684227037366616423993513142181717725060890122163543598535925021900163628351795656772566390062366052853711104307522716602072770704) (y := 387960685626024263705211702641616229440338702207628245873136921073906684990976919342247948049147759082551215536278794251010714265552521722025873710446055981170644361298237365525463188768889248311836997223343646757726951018668219670002050218295068762239013221170205277128746135531186997524186487916506081358436356622162446415356341958104042915862222577289021896376891299287100686954139908197480417483266230283173728267390575970365474050310247461383074390737718744324589719155066070700766746131573689262224283594717270922187460615972736637427280763088585) (dinv := 299006331619654260675255718359855970131107269423424959468816022035473838414488345537925621629143911447161863211551416312694312428070037900682706352226518690895664365052953315611413342777044206656218512592709661554671278211122857035363424175905990618878872322624693802675536038389440494400336995188712241278682573614617309641025085118818981061266858230474171529121446001559237974735874471926236936327787756558938297415196369115893094717592007548973430081749926547158638960854269768111333361077100581999459919969949657973708358655446093108241953234186919) (p1280p_7 h)
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_5 (h : Nat.Prime 191724779482087571919697551670211235580279233130183782204838222566224773149485115166848147628611042339608068584578990491612056468644620976885511694721628042919911296995354774539268386758757368742112345018752495647090354466133290654953115792921641921692012262453133650247867150810510476101796235679572432083833665461891872617674097788531706349291202232157784795366724764510667908033677955000933344635804376096418549716630390524001561265383533172425905273031727182121281762624759487261706795971268155511419954898081) : Nat.Prime 124627105001111970921049381201424856143411941448508958775604362145949421379099807136302784122894638686383394948773806508899897204174732160802435484037566147452540303103503714303248354336679899448788019432207657745367793636608571546865544288229701274528837216077684537195678067167959392263384811453907502976392744730552836022162438110355679740960179921297132779953853055560171626876716744664779578504899569187174990501070081026193694092763875222812236687962725279011013827373509521145704071004916236690500976409761277135941135729433468385942830224109239365645140491 := by
  apply elementary_prime_step 94496900252150620983126681096701245939654047498514294176185512153254846421623762925063719445818268549095056595502757433467037945594244887410833935260889083172790946927643341516374175308428811973130840382074004291215308375414068505124124785068534458862449203537876978766880457904124307511853742622682113457212519448440597434335260083502774976868223127089048828843415114600858316003219834804101272838205453129490562465013908990416290802051457816967545352053878199299302655598035883013062791538891264763488706964110528614190311154795228361812304097142643133569002692 (a := 112321268592011343848932468118199316822827191411257102241903245978799288370709432170609964173723875555601660185250404564272577937263207124822609101436018061232229911597786645174444809577343891704240993089299716388752214493511710753943146668743878816151428346687867658179374137539301224419332483310506093935124638478692731912706774584958549635071785134169869246577889738697124595651726627990753829928690825667370913266969131296508979534244347976781674715089503806036863442682323662357841013671118021779106540827868605417427869214047024722546577445667081448518472004) (b := 74574968960565863302661354064470835657895777613374523521527899180622450481860534463389330743717767051866989201893872571785760720893864587094887267607171127713776650966191076850302871340765296165664074914549993606284460264790760176590983725564490609790249816678658333346155085292811616963795994265429064234747641786742149866180995139303958655229352125503480183986571965301699098477131644414324619600768984937464635141322762216011140809900878545433655220572766415438658225072511275596086355937913026531209390924948596276538052576742816002259973612917929115358452216)
    (x := 115751091731594509699369712256461239252396728132814228696103681097622638765359133433351915291995572647209063036973876084859686211559846971087958258414859128102144199703687927497978754332639167246985057057177254548521179577323518443989484154768269078404855574318444846684675363144751770981740667907856779890736015648832822432617890726446636812027850191076417452831870216768147934869171652513567591795550861245259846670380441137135303943498554564255224347246222967462411398890464459071034389615185848736838431062727257129796803860172025290254843180436388488831379099) (y := 13391137320835016843951834298714145236622146496520262219296597682223253309895948425304224777187316997797758985534643435576763446485084481981420558719245478581706016203497394602533016588139486315254248935737488885008684788286308544964168442422072765416101592854706367247298033874412830778081646686300159344299323424687658255754304500670559407563758410465248570267048655818297166636010255083239494736366481814168801458070790314623102131296215234111120448799676898605392338680039342747017727028715787124149881206129011740248288124648030710353142462989283402762475077) (dinv := 7451131237954104812709221925007124092450217065673790851318714591971694604087479711043033999796940553848964941061917013221169674351572751088011664090708361356517128036555197747492679739740097595396144145235951516930823311662122758016463252989722218617193486355432178627660884949683648803939936703268027126783471283250042376043267708440524164264676490893715650998308094880986193835721868664160692961309370870201119994396130277150178400813484756836787497732075478297249739391949931056672834998370352545706205626900325436656370376475910922482651020932446118488088509) (p1280p_6 h)
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_4 (h : Nat.Prime 191724779482087571919697551670211235580279233130183782204838222566224773149485115166848147628611042339608068584578990491612056468644620976885511694721628042919911296995354774539268386758757368742112345018752495647090354466133290654953115792921641921692012262453133650247867150810510476101796235679572432083833665461891872617674097788531706349291202232157784795366724764510667908033677955000933344635804376096418549716630390524001561265383533172425905273031727182121281762624759487261706795971268155511419954898081) : Nat.Prime 23554522845210162504078333047069297811104856933768193208589224445584440640649863548761226199227086711726461645318249430182080571589024378391660306483100001868530117286562202003313938969632500995820935672687247313874512997319020022357587870475413540885950233838682377529983154694744333721240698147985318636563253249651047395646556872194789291105501294691466454861697789370784644620440374977994407345965216340314163120027664482509627279836941272283252394659777869142789679998734098718216542469355340744954290699024683195545873193676694297936821829874230721291202061417 := by
  apply elementary_prime_step 19521774284105955658659680505456402324615963873031042694158949402721530311883946458933068944591304190201459310690163435250044409313148504078337004322335906873410114267233337107628265613218250801860390393818767819440875362920358026148509167388405046601974311631341061404727468793464367646963270376802540445594601771313509884517773859427645831988500807620201709751500581903263145336228749723355128938523652978509163720716172024829636417839471227631372207634400161933812707467412905180196430213681237895963182174881366908217102650295486051574821854063533692749667646139 (a := 7877812325135041016472912158977732338221658328123951626850521582408149065125747267267054074949161352767266800836815887558237461793880582557657235732623397785910346891146002034556206586691879170772329042384854470598349339791472929395161521508901970054649661640309395817345421155648057512809259964184846001849849384379276190489964902417716147840962445863702984751748071199477851489643500920709883285989904506648462071960039713921898165963230453000403903830316239152923691545768066586067557971530396381424156373276739692503590475102685794937756884392022115984678392092) (b := 20026190263906996307828326543208455986374119065085397821134802680955546161637831486429154467385789280302220106859042904010944306112025878667251308271256938509233515034953587752412905314790590513376321895123139317671304118543089920868910148065654778275161343683086199046022134159630770491971309742252010673535032135129503562292004229966853675935307467749256527773662897354342274270166370948732753844664973849665522106630688118113381893673829020676880773590139724146789997654374533891801173578263642512387663264178821080944211698390551165407830553591220750269755273822)
    (x := 20768619297882193453793345607007933433600353133362660531054190236400705946797698971065733872240632025030222335633616069165939092517996369411539656218738604414029569349743336788323806984024883599705014592413571125253589513721180767323779145709461927758969117999092082466779852945544597509160996986606630762219101495480823146491904386749510060456242472919334724527430726815494222276318451120787997120199046586599539686048521912732862693698761016718985343725068968611371756800267184246052429820136296576469578876658615544030646969042425773854376299073737661778325242157) (y := 11721797484663251238438537795496739215671008422361138258630908228589913714914242912592934247782776545307940996442381170460185495536344104502656155514368134784161682815741179987318204430934572649633089745622883762365430633132394158828759151885665921646969741728434283543105843537799636502596052389025020792209168399323280091528698442811205307108966538870135457976502842717535440034347896293971344301162846407650593613670976516224253353666015975119212109065815115827140397770155045174814320726919150718687467496529674908590959897392951970831889469017627885533799324805) (dinv := 13932814880113827160825079458173454639389440161862474518968081817786200451545980783793037872098689554095004853996926619300308527429461184331591135313483769108008585974417118192233904684945652847216316515018692635711411250194363664566503880170518266840655430480301229504576257189889264727057260026303681895068876228691352272740380934295769705557266853739554221745297916158197665857874943818470331616719614551173210778090919029205063611551485649421072685717604795053981964624891641730720615570152252624783447284233227311846719416956133140967607761301126391421857265513) (p1280p_5 h)
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_3 (h : Nat.Prime 191724779482087571919697551670211235580279233130183782204838222566224773149485115166848147628611042339608068584578990491612056468644620976885511694721628042919911296995354774539268386758757368742112345018752495647090354466133290654953115792921641921692012262453133650247867150810510476101796235679572432083833665461891872617674097788531706349291202232157784795366724764510667908033677955000933344635804376096418549716630390524001561265383533172425905273031727182121281762624759487261706795971268155511419954898081) : Nat.Prime 1348185630959339255264243253340161220301135530870987989882345764693149739982951313217054295526051912837178698533059805576692860170329528486249674588413430602448693959758089876434289278586756381160108710015143800491009294897514271810776897212766502134048660773929064699620027478547915954083313201444924685710316328255300889297942614936807506162160121771699974811176244455077247946639035081606793825772903156855410349752923426569713039237700503006939755792063992450541988029143860291720324609446196613073048990887350209448299281421148399169324958525772664310771315361317365907 := by
  apply elementary_prime_step 73298762373932000846091756684713970184682937663435419774257813454879438703157460749176972770268543982654135907603605982501075937597589321518839057238086365362644211659872297942968662879591006409140342312264767322240149524891803909152127687943537975648210139330226496494771332070754391386264838354930932165249513621320922684270251714643642753230716770109704690547244907705800425426553160535459602284537665207263733470970725661865717178063445772285166903515654281826078275461221227190033187367155065686830243121572068109460094803291455791219803491050879898680881333456562563 (a := 305568276867277062875889838416812904510414095185715645267193799185845564494110744931983938692232209813658860800810411036727655170687066721480295606042892847332205410162553301959537449035807639547644115222360688908495767250230229313107136170675432549979223449309796114795986592725505324894483936508548924950280589354698993854048536944207062040097388808395690616235468695643743676526291833565652804388126161379785062912718781453610068853408901035502876154335096674384717917470730996364909553395644266059666746175379216537527317285064312761249802073402082348327335881929001917) (b := 963583206821994512467451395690324620574179827124818089950817758252874898322727112311272121686691085568234848077077547310364722404541522236952198266976559428250855807988584607905021998896632852565596958575892637652627211491920399544100337974421623052389431942254014773007734768179158104915615141865057514836784492743511264967781115004757436798271516599446090633993730258953611586197164932523842118427622654944456833914501402177066317133428754556605441111611529188216723215329802866876653938901546578258881403746525376254907006712691433317973844725154302343621639640988418823)
    (x := 1043637703348682307178422525980303053892121408274470445545965223521468472500428800623093868428813118263995819594434361545094699910893802476283593888605315501587691617875347415335997418786336318466986182671963936305167638918419906367552414702206115569777235074458759693945712775722382043028697073024390504714799760168662703562130534774215131737023913918033829835499925298262491679402164713216902954254646845364664068592665473456711655515223790606599953666700459949305995231220219029676503446301176436999798494232653917895922924553213181111956620184098637348095032497660869250) (y := 408255287769830671595221917353622438509101448438904263470104724854713805533346886762991384369303826328973526346018896534319036713913014141405507045892609149038998351778136834738699414886498232698222020290321234493458078185280597075727756724170310327200487737861486285588941009536182440580794784910183909875736047206513118631426016511152308709597797037299093791961044483264286738533144680167128965244185893585395133191507880854016887152486577793917995652082625490836432220287403822870712073173417154424337594041290785360735541151431386201010335293952115197101710390306567678) (dinv := 1018378825130271471101394069889877073101997651367651021431781592149165631751791691803060925104395218501084564771936130123722023144578021610686705093004966944700238554885975911407435895160439120225523582509239936152989209648533817439817487716502192850907649085917795053491975211840679445500078727442065173063374216477157389503190701501141247041928553248990308632381911233215934409515382687780202462861146808991277298431014138109044235056569483489063995843772943178316436202952710328413278069702597333631886453139223714990556752898755620939945717394773966837483783272321474539) (p1280p_4 h)
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_2 (h : Nat.Prime 191724779482087571919697551670211235580279233130183782204838222566224773149485115166848147628611042339608068584578990491612056468644620976885511694721628042919911296995354774539268386758757368742112345018752495647090354466133290654953115792921641921692012262453133650247867150810510476101796235679572432083833665461891872617674097788531706349291202232157784795366724764510667908033677955000933344635804376096418549716630390524001561265383533172425905273031727182121281762624759487261706795971268155511419954898081) : Nat.Prime 10352316930025502236502673033884832415232328414904445339018297263516729026307387099995079883515261410196536040821022374614158388359793859119602072629619858988758322974824581150356561617892226127927738402251401487518127448813915673538321547415493312291956358849103261924092800359777212008204978034813820617777385796949631573286846584883215662908085059066890619486702744771738405377685336699106926249776865465082591217707852456870916074680025128380196440234189937258913005678266476962666296270385265194197444185134059568967611058307897026648645697136386219741242679268234329167206720636058077 := by
  apply elementary_prime_step 472093370547276730830233803168432164576243123153972409768117435559413113433910907763566624045737131472693062869377456735782575936641283267085704421576575402530589115072225559207944617105547519137868084471236521418741103215175820853642059397168372738865946861889873210678347025121550588267504899958984627224688684884410053398567102923363590002545184600092206327515255689070484647556638925261728303993389891387144125668383553488925494874132039718210650342200450489297916714333759276194234265020583517611347510627387536579772897043627544228902064038861443073686203319140653842010203417733081 (a := 0) (b := 3451219991705012437030414118593724085258700921521492242736737083084393378273587888082101437079509937658178337622001734669570738908886001391644251208384512927798464386977909200363411170359720468823137320894350594299432139979074269902346548379168090375628126805658305120564141915496352217160785330409617596278767915418208341643336985568015807434523152832185495415870725432915743313573170126747693569623641529223408890684732273983387683097149884368823849729543135138904889300022591158782441162655756492584713366989839896999568407332189592713129391569407731887005143163741715810203142235486903)
    (x := 1810885722459753810853952995651255655340652099140145889021883992108663915579493696119789719512345267598713182477737118990722076589993646932202403264495542478391396574195025315586918122061643032880181896337751811660622618896875157096689508883565271032151077312608845690394108620773515167560208449409228701093289648054740533653142605180517930216650588893032975393174766383238976994110775501005087317579145237797060592097528542976362069955931337354224384238566871099512711164518126802427891416137347824525984072509659615192340769884444429720267750236856471212851335728269777255659454707073769) (y := 9227151561988587441945434995926488977956026430811031150922047078623197466215141820059989389319101554392088918235023991508709420864389644593925945281679929448272139324538608952388014840844068310521750725743552207807578544914297500914981056400307774927720985023040133920935968643741115054647302514059848998468697147166612011729177719686186132069903246492428655654904165582467055205873983290162840328076039612759129474274411386863917135046402257776671618191601546962376584406489069086036175480660572983952162507717205964524546189829003412731707344903424790015344851576646325039620739283416626) (dinv := 2936204897927778202860955134681864204724772748574474656843786389485342947990947819276324083375889365452322417225705911381568576204998771414505923913926447085229250597847513642611555707514153266596560310679264839868074598047265243514356015476344526808747526090836658759375045725354549464535984380102909453698525706081188964345725605118976484814085678866349353561591807461069247701123944188938570410201757645157120249265653150878985476351229075255766516031613908122927592546149226073643763479490240613914735874550041418221158488243289002280589345612775475134168456857325008959880922986738025) (p1280p_3 h)
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_1 (h : Nat.Prime 191724779482087571919697551670211235580279233130183782204838222566224773149485115166848147628611042339608068584578990491612056468644620976885511694721628042919911296995354774539268386758757368742112345018752495647090354466133290654953115792921641921692012262453133650247867150810510476101796235679572432083833665461891872617674097788531706349291202232157784795366724764510667908033677955000933344635804376096418549716630390524001561265383533172425905273031727182121281762624759487261706795971268155511419954898081) : Nat.Prime 82105167632872890558406221574986689404957382800492912288279966262002157929985281062287078108428938133057055224531243166100980066494865837918743921814124397047010236520724462140362572638610473613172534692450470075041632946141007273158720179813092269678924450060893238716815092098225808163366427447107297435035998850775955353900073358696297624850483628466625130904320138072350469520738779891124569958045143703135112306699677783328704689816984012836519563328323350908715931348549094387126831898781410081294540165637090742596158730449001351982073541639562161619346211591132888775569377679180824628613 := by
  apply elementary_prime_step 27087051873157261939977327499128467458431442860011212643013353360989825309456103664052742739772192730165374777582902579803477008726846627332611497049829896874455059240808564571788858588675578203993236264929315203468460951790529388412456388476618397494051327136207214287680206389817929847574294647518450480550839918250105129789202269924039599679357924742976200094684451194083573919630551201275698906911018161562837413574623346952894877332582968575965831734466403664271661345947607233539456749042729036352262830936606780401409027246282684142497199083690670803508269437820258503344880174625977422490 (a := 0) (b := 39237592915620138894127188970176606120285340300513895483828797094244053032421737639956886912493998684675048756431375222165705336557896065585321478642879090702921221134416722496430914830657287726852652711409587152638716825113928950741387657196691896055869615159836707581090854087982280076745171197235709333025709190577961271169459763149713406974406562712536002612446368903346830375243602811731063192948648142640838611550168667821396271656358343943925324062743481288729509932563616448460299035958675826085870913627846651059757387256248819465585612294733912361950660704187376473503631674929621574945)
    (x := 77383155512328104625389887806144689821186333751649104888000110456944660412138836880202234528053100311782606800300205038886402732263854213550651428699135427619269682078720583563725485838276462922327809514309387733427489930766752650484079620370307791823871968865395206692450981989523672240307547987722788519730440396703003473011246663860773630707717265623247615429889068234706236392888494844872249798752765002740080509398838804935403412388595743752245837447096425351966363420284844194161258930333033713880543281958945046444934307671195804839631574686862108207044499399062539851228198257029911204162) (y := 34556102410940931939240460069239431062758906211681207102294482178630048698564610696766353290452235037074479225419080747065490727990318814832121304384721849063065151113810965081397962629092034860140426525182719390410753440550158512297538418919575237804478029781604143868867661548250566621010400261660417574038778128614186174988221272134067999029672887838282693780006022576152684213059566408996967461713006831553556762465832923025363915556561621587183749555613593506449586470762804807160405454998663905660306754492069062906445370781901450437740489627823065224916592747547265605979153960312967190512) (dinv := 64890927838687500100088059064842783318953274361839928092122689906283786399679302844044094191948704369298528968755876984591080848814382452571123399101975961728543156949877378625079108573023461169434909899363397641803411373692737530469324783029799599781207960214317130749132116285346450413264808192395188550820787710182019569128847873535595659270611317849563128718628345371777287240378650650115086332272016414926146382731339396904708192091820945056642413468465986354972147308448083152320125826309037163056145350485040507145605319488448832784540645517695060823075558717929125031503158725788102832017) (p1280p_2 h)
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_0 (h : Nat.Prime 191724779482087571919697551670211235580279233130183782204838222566224773149485115166848147628611042339608068584578990491612056468644620976885511694721628042919911296995354774539268386758757368742112345018752495647090354466133290654953115792921641921692012262453133650247867150810510476101796235679572432083833665461891872617674097788531706349291202232157784795366724764510667908033677955000933344635804376096418549716630390524001561265383533172425905273031727182121281762624759487261706795971268155511419954898081) : Nat.Prime 10603847563523267366953981749914640244784473032621286572445999856702807545586476719316759479178385824522062265075005621902388109585972688157339784434045599317748740529555589256333413734622294345036152285879539656691890477004799117617417093492003086846836320794521060957590777038376490541035934194392235871297035203230814640615531475987401759257008028077198497588845152156314165618050741853197165743644428866010359790638831592348014450578960171355645226510744254260566938715319379829943340135858443096663488280582214382526377564017443735918736923154407045368947856150264021600110503443645433407231153020998121464857163 := by
  apply elementary_prime_step 10278413429598265081277851773176995045370817784662221142514390034404101323081692651810935805291963459814122991786554885377421991505789466794881883416536126865231713492001085585025583291209788729970383739554281620077912760709513487070237366481464377712731309537768721370100944676974667206501839789584834882406005744845616922041326760927012056408763356957212513223702985416474871030339981079599470766667024556196849434641115870597487810587022741030776831832175558672581304111749563432939245409306927164056179860400744276462647175812570012997163185701976999033445775416607965971198307197122425091485443742180049861982997 (a := 9421121400820354973539820419641741021306434383588029162248478902660595685334383865586414920194196116837454958466156758274425782809767641535391911173535498279421531123633217443559372220591429891455923670386467755395734229230402217373828368000916877037124103754044886640084125582738556218937423137730859769135261734255644562827722404499103754058634380935181107717308452295977727289110955892627808412159525945009817036715390122957014959540211245476179752815720046021033567692871911895450218558112201477045597165281065619045120704525977685035966408153108448282766365141970270849234640921527862649893827988479716161841518) (b := 5551013286926567806393481681891414229054740937022595410589867640313003728113208382279356888882534680847061433354840136891586823965975892544275667865653042332816356730051165448001629067832863947691888638591860379290523496279278456106793634317973844279378940081764592959141772196828068295512441349466577478973929283057541663504328840290140576103188702360570353459026914844646323863759948139737116059527602548988133611593689497031629780857624026019481092971588855594360824339588136710626606405585757212919237351598270784535962531892605700559129938978171318491919049258596082507282105833662941234559433108419187115375457)
    (x := 5162029873172050897876037125253544394000720207402448745516714438358015199662603937255477821466686359455702213563518732071649660480179239152642778763629246362148003278557645964127547676931431495156379220318975387369117364697163821599886692194816695220843268064743569343705461770465932891744090743219666187360291505004101652468081153559751645486042956887633033308814322989033737733864172609646626163047942058979952639535620315868476640324136902106631384411543517924078183751567878775497542233537738293040946502132846829322166165557250722150703723764060955687599445709153931576101731211965325542028071703268532059924277) (y := 3138972114824299429346052833335712232779853957747947898799288010614838380501365556799259678152730442974636467022470420749772583436999922648713712974822226047464767086449103763707897331795710698302620221253118999829393531723755838826640120128368934336112122297282603709540296250735571644499221865971448214124958057714542470534480902884567459910111117672176896923797197772126485844261910928226989149293942021634142150271689415672022182827135172483936279981017904429176310160322744156557027830657897567814214205940476503415178561770909430288740826612745509792567983312728712364141154054805885074307790474217144570475352) (dinv := 3393485296981694659969677626270343669832256503129510846623327113530964148222582392730814399533727401411774861115402826675302637764682906352074645455626179921458021360613221105140912712182069952806305609532913821915186085633779630532171228423082514452349773481208307382967134391352383533260393661057662135429981701724858921249068389174946739908946376203986258219091300929270333077433151402555697826514327784948599647726305293733172327758877873808049562502287801219591048530606978371246575894770323579656994227675553590404013302646607053674096018788189681678226946931492455300784576489115361410599424878266845784153078) (p1280p_1 h)
    <;> decide +kernel

end OMA.ConsecPowerCurve

theorem OMA.solution : OMA.R_oeis_a215199_R1_H3_R1_H2_R1_H1_R1.H1 := OMA.ConsecPowerCurve.p1280p_0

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
