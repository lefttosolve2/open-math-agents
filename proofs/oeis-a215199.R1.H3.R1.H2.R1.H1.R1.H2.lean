import OMAReductions.R_oeis_a215199_R1_H3_R1_H2_R1_H1_R1

/-!
Certificate steps 20 down to 10 for the 617-digit prime cofactor. PARI supplied the curve parameters. Lean checks every modular identity.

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
private theorem p1280p_20 (h : Nat.Prime 2890445807944956843423430383865572794233028616013625694380039282765913157065937706973691735623978008278835419330960212866734532859929352230420395305423919901243939698456677188123311627428848102388432884504396382481101048117740348432617092245773250310867811846893101154894764072653089101275720748470955676918508854303337967417667141599147849139567559972512029022607368073408467672364195923423610829025122603) : Nat.Prime 76736979258545540282744573949607534077079794657147127886963362261421724293244211208289531716842005960312521197879310935425335046465672558609283448871937489578124259929080913687747634153221195969937276855398925700591653703725473491166321927553416154122630337221576889516215553112633260532148823725899694867177331603839435687868845693110725472311492863232276548364499892675329750406740164810849929145653650198578196481 := by
  apply elementary_prime_step 26819841487398375865484671903934911320979483852416407879328539427823757161889687435979143332880936601952291112626933639308524885647855117042807528000716071453666147599634502965302754354611305941634052095670752344179572565233298504830489574840832049456275661500984124015835138168040011937331499256717023683010636284482456811573209670186374753949848343575431012635614327569319026063311182943065693153279516304742971198 (a := 44495955410558403420480776888657525717837043945923055220224651155845889799112265217019730280866014260268089025310768303845658822160859870585807499265423177739069753284718790584667255719582400251402865033086178147696931532443985953859191872181537188631664379119781437466475870446266485412343267857979551596664210902910437040476260302548455808571057137627602299451044856121803575518559997063586921592267641543497503515) (b := 61781015424666383013820190033869366574405230624346155820705414159832773728920155286358383700649287539213428939601295720100479894532267820458858450705179386694456953496586199710094110180521541556439590598581106249697216654288848037706082682646382970197172187443919205942787314461241180866959195407685538001358947859286322301821029393452694845026058866182159554889487125842301619032923334767044368629935555143559392869)
    (x := 63946512857692222784966537930613984319247996027545307471030825778217957646090935270253333805196907071855616836469684416362591206164448786558002540760702497351055395328613278287116740285126665369970406686656027481903884720984902130466656218202204302001650982940851263615926792300714449796632037475404279817079020500192888155109726073378273376914768625402150670387108263647311143104588458306376257995952458446313847359) (y := 65089245981008517714197688262790069779582164672245051897159673521704657514287391136308250682728169091409459473380530662080890513270767482848695667128457964585535257943597474564151821535358024593941592625047764225294811513777904409466987406058510730300173150092482552789590173679468777528629663823262212491053401688725517507046026593017139022169906604386168223045662175036114684549869679113644640842862836380207205718) (dinv := 51765431826135842456165778607661211011265007332501106255677943305120641708441776485501076230206511097590503201635872024455204342275920121566040868621200708692706399273495419788975691068467156587988872921427773450491170949730989296692066188003366809174736764382915686694721747603543469460712138878245859281122056881135259049696027542988410098543510431655629126385548343909118180377517615346702872859664041089024433992) h
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_19 (h : Nat.Prime 2890445807944956843423430383865572794233028616013625694380039282765913157065937706973691735623978008278835419330960212866734532859929352230420395305423919901243939698456677188123311627428848102388432884504396382481101048117740348432617092245773250310867811846893101154894764072653089101275720748470955676918508854303337967417667141599147849139567559972512029022607368073408467672364195923423610829025122603) : Nat.Prime 592141752229036431447295643346917377349414491057596506672872330183581837289958610799510583506813395939017729292420999293560981107271378067473936296266588116835730168922038083269646552942070459457296263158458905095612863807664408738698795538833904753003512642835488947431094099961867352794773942513347329702553397328937007520976536282368796221649187581581173123110873406712012433913972351675939226718002761896299071750302587281 := by
  apply elementary_prime_step 193664341871320400593101361290626750124151674966123323406995089645448401956991738222141186590041105645006822993634348186242349475748633314852541944902427742362650678309323085160758256322767126894616280711854609912531866432255979651819855757546186098457141408447006423804963769334269550854035361655659667276511996311077906644807877383817895242665614665381260820396123445993431833808692526265391110764336179086923422560087040597 (a := 365147240689631304139996445914819889483511148066179671116663140702730353686576303679226234596846391874466868546900815926654564591560469982801922190283356773959357226990105639547060479794558212532249741175288495587393714353982441334897594143922523061752925931653355363416069068979442643770822431417719818280402748833874631746811460213139905591948122176860487648168685592455966643770761912234723885269599754634939068579348583761) (b := 340621262926240333984146074679403860191602393982589673167973280240835408283799704136079063822133892232913512204350936595187500448645197422087648241480651335150919104911455328725367848922337376793216900821136058459535682316283581081874967750720802890942034759633295361626160959435570993604656461021471423274457710390109675637617355887538909321144662418075222701080692203579330027389249331439663969506251726807358086246393610495)
    (x := 278811652479464149857559672721874955080928955982684162475054412365609618741492122509360921859274654518197186784282443578726098218999400881110428412693721169625320086792521544311543151425977409149717122068549849069692745485463151265027840889446675271331959727610822381426800536613895847394916763251025158102255914088955510115508395389780911219525946199872976716250875123450376969752619278674661281211853640768856906349903020854) (y := 436545702381128316347980666854810970598306250645042110256000073825251190717241852277678536964800156127323157207173485120841652449460610890848258931763594851970297980376763929904114931663553600772444231501524109298432256800142206993042474721098109747852853312018991093863242464021012737993627988672327782423864156990075457195126079873363983802723558081205803871658449355980495045103789918597979676205567742856373704303713030301) (dinv := 528498951019136998129036365382565340675472015980368230060446514024895585792318471011920139296664967382619776631777493829329236925047694427437012917210615783359979938183102917222185998320069073443242943673446073125238756637513506922988791688731268307014504660197904131382195670625849717453245191231383066363597930119917554312008203227057859040841817583497212987837117143202766933104033940597841146554811340784545095063614497748) (p1280p_20 h)
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_18 (h : Nat.Prime 2890445807944956843423430383865572794233028616013625694380039282765913157065937706973691735623978008278835419330960212866734532859929352230420395305423919901243939698456677188123311627428848102388432884504396382481101048117740348432617092245773250310867811846893101154894764072653089101275720748470955676918508854303337967417667141599147849139567559972512029022607368073408467672364195923423610829025122603) : Nat.Prime 20315583273015397552509781680002278235184076049250383045116177348956739038757139878582372958042574471461376383623923252982979723020677840706261424812430123597551939411039394462047214253260701419722276165998317939862794226071622962776543753695100350803853778909426897521063754106853383473516559596554935307172788511672633650180547945879838354859156155059894234083995280859272517967352564984271220099208687630883984305179256917275307643904377 := by
  apply elementary_prime_step 4213032495421498618670341960421915702929859367112222247201959528138069843592406173125330294449963872526221850389660413510512311703230747941931514990973739327731689023857836122116589126321505222952583854150010674431749270769528409664318612315283893198850088652376854334079905114734622507105452569303024933917608548763343448648753241820393731745364877349664309751210830688005798363205255297268186769117716457954211590926269804055274947112583 (a := 20315583273015397552509781680002278235184076049250383045116177348956739038757139878582372958042574471461376383623923252982979723020677840706261424812430123597551939411039394462047214253260701419722276165998317939862794226071622962776543753695100350803853778909426897521063754106853383473516559596554935307172788511672633650180547945879838354859156155059894234083995280859272517967352564984271220099208687630883984305179254568997352084480377) (b := 20315583273015397552509781680002278235184076049250383045116177348956739038757139878582372958042574471461376383623923252982979723020677840706261424812430123597551939411039394462047214253260701419722276165998317939862794226071622962776543753695100350803853778909426897521063754106853383473516559596554935307172788511672633650180547945879838354859156155059894234083995280859272517967352564984271220099208687630883982920105854841188801811456377)
    (x := 1838279364622654036320028504614027202598236220940428875906887526123959258810660736800791390541435960508928054819741487229427302177628673395345338297416855704012532912390938756441688751870371789403036835001551532763953072666248356452206558895339277386672461698416485055065739864224388170107752061387164649820697013865188343208321994608042883746372321730074529062160253504763770400960222447928440927130175963221020556847373205442885771434513) (y := 19392127636693140220251260391869406976924630091778925442266316977788777273546223853650133867721650547558308381972526466692993734982494371262773927531017722968565421677722242285857693101769871773789869022895180021047391805444243578608601142509655655874620356540517520574681381156718785795239620758819520910365846829152568799281304246230372629856761007815955948850397583429171947401479206769024579928524063000555423394833091169082444901934839) (dinv := 199573313757890622104823741106671130840076202690930383784071434244527777083942648960264419507029002251364708722451988501074436738367111944229836160696690078859732999462776092292734068319959640413465542680794033417821462767484638983771412347444905227476165980398244687756241086617448578550089132491654571202672018746185681633493757384948425337100795083109724901222475149166084527366021767403856785064067675447536014447966673978477168820171) (p1280p_19 h)
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_17 (h : Nat.Prime 2890445807944956843423430383865572794233028616013625694380039282765913157065937706973691735623978008278835419330960212866734532859929352230420395305423919901243939698456677188123311627428848102388432884504396382481101048117740348432617092245773250310867811846893101154894764072653089101275720748470955676918508854303337967417667141599147849139567559972512029022607368073408467672364195923423610829025122603) : Nat.Prime 1011329496786130150793505799555388309083557346926874999015480486019562055944355159155961780011512596194557494172680283730615065227937438476189616884600960798965681848994252720204649025941755005436302705474757561594189631670494175875312800763016744292025629129032452671905142956231934581252336155904001836159220851254807177586453667501568347619874354024023803970955817135343580906635437310546072726208488449944529369688425345735629396393830734513309163 := by
  apply elementary_prime_step 919936623613287514732530732653137864015936095799671245702637057194341900514685616333191956448724650288210645689130212414951336195495367257522631197833925677087792412618130376140046291219019239185810251803934948486638932741674015497540244692173277329691431054837416750308140598694846108426997586164250049838683561189793595488500533495124319295039334842019947203832483140004399946222941800642764704524966802606581433896603110360403374416073996016748077 (a := 1011329496786130150793505799555388309083557346926874999015480486019562055944355159155961780011512596194557494172680283730615065227937438476189616884600960798965681848994252720204649025941755005436302705474757561594189631670494175875312800763016744292025629129032452671905142956231934581252336155904001836159220851254807177586453667501568347619874354024023803970955817135343580906635437310546072726208488449944529369688425345735629396393828381653468651) (b := 1011329496786130150793505799555388309083557346926874999015480486019562055944355159155961780011512596194557494172680283730615065227937438476189616884600960798965681848994252720204649025941755005436302705474757561594189631670494175875312800763016744292025629129032452671905142956231934581252336155904001836159220851254807177586453667501568347619874354024023803970955817135343580906635437310546072726208488449944529369688425345735629395003347037406889451)
    (x := 123546715706732127321901906443258755231275951742218882498800135298407371276778424222511969022773931604877248833932200744987232939737038236052719980109022759859997724287608822265078091122612904840685408505889929912094150441622908012111970575342794273102618161652551189665523904445144028197829517229509163038672291102142230575090526774108943679907029351921770169160032711321370585774621725849304098020883050211642970156921148920819036832192422420517919) (y := 189932800698592056164719004861507704061586440434748541696711675456077505869166033115611844680216081287837573084453594279370766934756110287252086845745812038732402028860840440803861186878351893550468960373323534997482340276313288892044895370038850012049460776347074195103205664986699764882832645407739492676495173080622684635032511493672210373728356244950258434617796520154238278943729496613408669699758946684651975390734273885850991907373825878422580) (dinv := 719084042343437575879396264879847801314050119285223680929110449428610641151254029862337719023491135402315267757217265832945266201503931499622072062059121304574314143874480884013263112977562418439042441713239295515389749168548034103804704479062911155016210247519181639515564787538336088588251194390229759064759777993688924464876553464917366313177950023987630134220401568196819964654496886607613694341053992615182108833278702138977836445052402201224373) (p1280p_18 h)
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_16 (h : Nat.Prime 2890445807944956843423430383865572794233028616013625694380039282765913157065937706973691735623978008278835419330960212866734532859929352230420395305423919901243939698456677188123311627428848102388432884504396382481101048117740348432617092245773250310867811846893101154894764072653089101275720748470955676918508854303337967417667141599147849139567559972512029022607368073408467672364195923423610829025122603) : Nat.Prime 4338650062369350508891076381359395393830678861954252382026365997126278119855857073116397210491269567254076599645530360497390238120852096185023361157314813471759527553550397905303073735145322294051988676411161778086906852589476861101404362221870823891502406609030258981168161049910138827087734719052747764984280616254771952038375246339601962352066335776436052868970987338229017909127075444396382678085490938463337910153483810599853650791463859996992988752963 := by
  apply elementary_prime_step 3372961664182789811859355440599116497983642798532480927339897449030378336416612162056341987296302497163540075625921652451478278104297735974254414442852248833296842974604625048673208360433131787517062663165647374313938967022206827610235500821843858519580893447819636098419746270295407454176708134554413441151751956693660920440041747375674735569895941684689190127104861787221514936696189276416341964271897488563253063813028261526516275377281023258383398951378 (a := 3522082403939786850599990251553373728983646460450411915936478180252979499207360503355646507807084496679838119307909875035920531794603368721018041675311080495053156083667813409478309580678327178699049153999604243551584502000705426162901606240908415250484973641775390914536861571749343248227036614651912946412206385309565221397862817096820462364992981381408219042289229066947888472933800839977695370562157199510428775865823055129095805650144051621496418008321) (b := 2640514634545548380235528883601379358847489254239367366777960979338800073191244298646085680197090198183029759145384570670571734196265089281988826710164144922012847497196869343892934397668647369227084371215636367988897415309941535412430615381888889842218281835845392165314166865043711289498067332050226801985546922741457512258488911933941146428547856732913747601584641826075525037819842750158849655175024930699843693744210762222453394213154965726647936830198)
    (x := 1485951942776381566501868935499811418406319375737223237382000105298603707963482164840183818732683535231116061206106597087070600789096164084127226913017631734981861246093353238056074964712345073584670149258205350411389836960460082426091844950710914866628690136348476610123497938201360143017020982820505990626745468544511342304806137375029568133289270503918427391054121228442999868027039844239165192739306916392947518450448587690113870429735355213136261468367) (y := 1356836989900656761927957936010603639333167981237736075602308576465697305838213994894077070684534777097865934014847775053529595908932825041460611892542607437056319158334557381650694535738346650640826644414038112967655626042556360054246541395307401852690226623245044430232941474345912975355670080163710366183593437549764643220189926421045938621515019219416651336036035162158016853069537545192676631622307543935592096379344510601306361196609549506455568102399) (dinv := 1881906375175418402084272582925125083240611813502235907642416131579966360889881143717430741353809293930407231070992269828517981635892522479729255816505897171645639561214017772272668067917005567029908578040511143296941832400103436239016687158406735252837203035926580167998134472695973557867783181174370081138580314834909703629244788097264843163900255178365612665976401519252740659163806807172161694094179388407971064512966843440101926122594914835044226111087) (p1280p_17 h)
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_15 (h : Nat.Prime 2890445807944956843423430383865572794233028616013625694380039282765913157065937706973691735623978008278835419330960212866734532859929352230420395305423919901243939698456677188123311627428848102388432884504396382481101048117740348432617092245773250310867811846893101154894764072653089101275720748470955676918508854303337967417667141599147849139567559972512029022607368073408467672364195923423610829025122603) : Nat.Prime 124082553583018238947029322519562689259468527009441448769304055747710086275269335452923443584848805170225176887563850767888396462925397609586929669986625584226190051666995593222748927570581491947834568620480130512952694635865032927907449003566592683131612504806413109246318321135461077210335006038663335720242161978718196410909605172970714197007732781906385339136519433020970324612458449463327566056849394982565767208330541909382391465839286097006499488594311264364292827 := by
  apply elementary_prime_step 27361575611606745873118271200151261992246646534161008711641743650642100273011304235356852809267772847593895526495762196307919031635736411264746688477650669850285846715307036609311384250863683658718648611452833779938884246247456420495815210072956170037418845390155457358940580286411803971565121274936502270440561084552268932542171076223182730605032214155904197305512375594302979172364028877113083996425070407308336350985126718912885394824344804631249673092341718154134645 (a := 94044999950177630141678626301212219441507081324064873103056833171002240426518724718247726824597535672323853264243698429277076927225805207643762359363751018226661689878177561513139477140758211194778958855881693888174168021326017753949080610497495516016376261632803584835175700456050436521212536458590710813725287620228886944105040390844137049742482552946411111491924614563151492291029417658732653599941339532866447473571402986096832435455980466554291988673986605178476444) (b := 19156774270270140704635404259952421911372366509322465195507664332838151939111750249840403237903443287657634057785728775133036605864698517599740431162547633430492148270488018346410664272664182090694868342029382847427321801637739888416906568734178390139076900547482437383470164902476007515485410014705032744936363343195131594308939633899978325877154071279618125946432713747602991788213820535023868976944377642971259114903064928274891112694180967713941450827873693341541922)
    (x := 26178192594487113450015579791647305374442882920063305891605399048053453230403827994421095014664087722947229871697619945096903232067305155327390186440987145277967744049321990892154091790849596233442158486875300427085435562305080112056273785827266670619032822043764778695582458840031342391530922707354330652239141799382869205145388227983652811030809273854324336260553205273411435445321026034411573591922271260433539155711105685627871986164883414033577314475297421078634658) (y := 123625738025812386056005217438416524112548610852400659855411769344836647945272647327172736324515108670599114821358396257193725717715201951846781846746092540162490581501948333391250911788375654932629586087278459476277555182701970909405313769032039728056451969264065546987463115678984635114379196066645208366976330971113131858576282725819147950425671124045326854396890158915929262882948194872140366283038293584485083055212059372399855576807600222285673175838705031410936443) (dinv := 76731416768602875631849462319400015017727185370889201729176275368798436364327335856907772400357319489804355614941326428107576547195070129648393621895528111708455290248081957194736356922080549393891332080535317564242819615340473910588284059413780944440528916669172546983021534998463149283731707169677052680074920174241512520255331853025127668643201674024381631030700081572127211028091729529364654140668907470658477384793209763805296199973672796259179026662026828455295494) (p1280p_16 h)
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_14 (h : Nat.Prime 2890445807944956843423430383865572794233028616013625694380039282765913157065937706973691735623978008278835419330960212866734532859929352230420395305423919901243939698456677188123311627428848102388432884504396382481101048117740348432617092245773250310867811846893101154894764072653089101275720748470955676918508854303337967417667141599147849139567559972512029022607368073408467672364195923423610829025122603) : Nat.Prime 2964952617866220819639265661604950459855000452890603418342520412091532511547560770647605684459962199542530601728338214098693233481602375881079684464330418335084811284582859700057585624299044750093507017186372718607004638323994961812348493086985307209677945455328031598720939883598246526436235774481546718965281718059147936663235850417274870733685873604992647832132032089058355545740214849370009393016986910126367571271355206038553198642672813890600079033200318415631429298731 := by
  apply elementary_prime_step 2049547438672560058063013006720101990442433191572052150769939315688597645969450357728612958764855248386204927368989720345507394883849350891155220522301300574849633649300935167332637689828048570437637112227593843243507838815481587739187553214643574633301850453336517800618612653614660328323899236722035756406009207211908177904316889502018493145495129435833139671744747879984424508677692018631574618794459552712192389785554641675787840014427552427892072550558719680707791343616 (a := 2264273974281470936268415855372680485454984108949413146745881910555288830953328940437296842952076985613874482567963093396909450807114138442554905548952022271218269118414725987753954190821329058027823501620467331653898779825379923159788826499256875073988653282516895068463410590727759192456845522947141159354718051681105049016879817027625937296572915682153334218155366961506788397993562115085842375828314425182010514316912985112419179129530215198256874037615036802104252738908) (b := 1095328007665377515147973453664117402975513525866127985275685555144138701445120330313755191537197353411854401997882639486459435495352858298833281643223317284606757199805727097562252480640513194151749388381134813219669202446044467443950328753358264597025990648828691332257477739921935459605189233140612788222635733892357100818042888034027990203730198711364750881526331370981789086277095144856339586887618531716713197174882408996529415661929224776183084545858936386655136463009)
    (x := 59139135468182468594227104136308468397337136225301798388136498292732007014578372275564444832853802280888119624580504677474058802160197760566652931897355002779067839475440468389544379350856941223206528277181101315040054505199974971900633506685856296131928498493545815479329245514618625213614206977328958846132197041900055598322184837705409343803978237591398789004969903937851424536289584327541080847330501274681050893683331326816485431685407366551939896759456334862956349912) (y := 823296100347997454863477806620297431592338445640208920194590656570088304627649637613819653404456173590951140959841305660661479588781599278271307683158825181377500139433619336637356783354553273385696075690339677601227690349528679776812623231653114829562709160100533853740354458391630323290445924017746266025889231086980489322841718408535663227796271486538965319572139320976764845059311506674323503311580795326409006911263118904692050051234513478896484656034021109042562011460) (dinv := 1171448448601464108349002678269534876145714207068147453990814332366857034380015169492786827387325096697461199853559618666239249383300892910794514406416113308889926821596176357549155954918867975742121395727434363138259715951556623187201171505488131648044179113549859693049283802784594628497840902874596484897734961360111869199272578764685724147810661234726424221765846074094676407371707201457522090813460313401379134773208382618773209382641446077401643749265006921538379137074) (p1280p_15 h)
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_13 (h : Nat.Prime 2890445807944956843423430383865572794233028616013625694380039282765913157065937706973691735623978008278835419330960212866734532859929352230420395305423919901243939698456677188123311627428848102388432884504396382481101048117740348432617092245773250310867811846893101154894764072653089101275720748470955676918508854303337967417667141599147849139567559972512029022607368073408467672364195923423610829025122603) : Nat.Prime 590025570955377943108213866659385141511145090125230080250161562006214969797964593358873531207532477708963589743939304605639953462838872800334857208401753248681877445631989080311459539235509905268607896420088171002793923026474997400657350161657353153826525611322710298106071937660010288375063140342791391796602156138112743456496419404752974219722122037247672998718722140929655110500353812690000709054254075832514493524414142857415794520641502181195824066165364429411007606195479 := by
  apply elementary_prime_step 229598201546542070984999732742152524789850833367650392303485667687978290077867502555291190422963825118445572436261030686843459653737661012864832821360141382039326743016906076712944284716436091255248026777465376399352825810006224369175704170427642881284795772372774740963191960037235618651570203597405987129715608541131753737475810335490606900058719897186797526527578070820939072556980813770373918087721413530719334271453568476035231039281331868335100977267348012806004326222140 (a := 452506971332330054618965155392392462949437548271313776041546890543971463972507116414856397016844202207670800772519635102416053066661147156080333736158012159045960213536073928421144564265657339495681373094964536361877675623785058135769712565032592606214568538785387840141569449893783862738250277006741763619421819704567026698267388026697562873578518750404505369820518298909397693989254150422149824598292285988721175418748380196802098884182077360585337982712413950723209984214686) (b := 304079968755554799071594940891217361600131841830685454350833615296456781440246430638060849569545248986776461195067603571138091926831749479798427849134089506389486248726269576613539148762936365359127514904853161011558647733669205884120493051821237339382746784901873110584633721473947255437230234185965406072625965725212438230499842639532759975371915399325296723366181746495736179164019036162425481579628774247128282344779437014782478033796940885508119480945689398251060080736079)
    (x := 309086070988285675084071189247745438602695598033052875990455163839243088815895460892056700975728768838324912334943615965976885242772261022619113312261712484511064396674839766429367586724049964178830204280733067731975233472016572016708683872258633646530038009793211134500249238541770345550980213118817943450833111980405693535305295608179359651859800337565210112861819435745835252006789294329052730161693768600903940846771135246026656038257587800701478849066197857769192915703581) (y := 157163756183997191124558592904418549970229043239846217971919252659191465875596051994266498423619805929062181489239899556979534063852260021559831221096371872970206551396536768576572962818615244480249448137170433935100232201235675101888854186441217699783141013065490037597765098722575612893314668180902453628951480760632697731265572949750485777892527776701933111518700643651252290193935120378631902725836881797811100520396788170656144881459553911277992270332520952564167403950890) (dinv := 27251605663767233632620272612145463270729180916285343904461844835245351983603112305219199833101919071952813755681233374413278453720139653762069845789591349234602275635897666577336457082067030868129073971524365036459673318203856846005093477263820457157571254312677250999086331581100007267931160521975257796521686596828584271695603654471530966760284078566257133142064695629840838210867680093967616314948461629988147850467626484085090706696857152190893328429187827249334197888539) (p1280p_14 h)
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_12 (h : Nat.Prime 2890445807944956843423430383865572794233028616013625694380039282765913157065937706973691735623978008278835419330960212866734532859929352230420395305423919901243939698456677188123311627428848102388432884504396382481101048117740348432617092245773250310867811846893101154894764072653089101275720748470955676918508854303337967417667141599147849139567559972512029022607368073408467672364195923423610829025122603) : Nat.Prime 45013614872631616621039247339901018818080543580359962542241544719907417987397845681499712778918487125465522030756924754339475041475488079899943376552460987418046170202102471118522026003596559820411533207037504170094627058680190861793664272260017383465183352278219844682036563401747352118684737868709047937700785117161806036631811493026199228791470811286821895644491729015902335873928158270084865904759275809533323658881021295401798757000684840222875267758949278588906486120685414830031 := by
  apply elementary_prime_step 40378240270078963544823886499130322040158472408480391034727881823863472137487292318966119101318412049975093182201522182200612337177183599826470306335550160741793526525497194385590184024586846760040780197952923442818122390010126489203432495376822335795886906595776797476452750001144951284319435296209745063414714358258376768648121244599982168213844814279296994896547056181310371151063102866451615515815613803065149303272601428122651101507062947642430536333363789441230536614302476562695 (a := 31924259456905318656586350292251341030989290899200377446176462511330006997767992549577305838413449141816057336755071214344123498157602541163146422558223427350609999132722201738309635967733868248654005881199646106597573530394550843890109918170850577723278861802903697947231376293223959444858272839113920082491408541672696880466031368615612054452278214374971463906160435775384957873368351497029456886252782773839698709619530861378512423104798951453681380147490856499181399194777413430377) (b := 35839521347624270658874186733145775786419735207185078963458308683974399352921481997683678577284613311214597127959028736674262073061102941372689519868467078105038985007880134392238787698507216528889050683200108786336757611367605806508374180098199494288244303271236728766613708041285194132617257679116095717223947017438335716047185358729461697400774605542525973663236815314176195799179698849675746292417763921432229023167725283996903573115378616881093035362901165472125726498356701853109)
    (x := 41730972780405074866421893919575831051393209604170203682556774051712901923860841318030963776434257709344196779355732867902663681150403357392551763216646287778730608268596344869449319928370884003659743670009352126819357434919427335268187649998416268128289283689952872091258674129310380754295039463310066860465007038347110740856834385128266819658998220885318085822576075521534908220325952713142002754560901640500179938808442162566182035744705308581158520865163164150128502305358803556856) (y := 35754519379760988947635618568387893281167751145097435873999490747923717496232096830214044047699234030260226468661121755906633827785102512967536112379718843476807714903709970308992025956655263177583832767254281841595989357340904479405707628112178679702607733526977208814138179946769132770464477369993717676445967416014947354422423465904698258386076984951800259541733572048193672282591585282545027795055056306237902734768391171585945751253316684284056549354480233007996693910309471621790) (dinv := 25829786271290943607657467881254871043126559484429031723735344690450655512799029994594580515079267782355925986417992930244517214564401071222609428560105502573436567489990019423254783190858781798499725278341968217215549765400838256914762398302091767402529833823173950518661556500957596057250997123412108080377160597959098947709318433432909197034892638606005831544886569111573859977596502930948241676468062645806422430631166836839446162038917354311480082553781249870862631983789999598907) (p1280p_13 h)
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_11 (h : Nat.Prime 2890445807944956843423430383865572794233028616013625694380039282765913157065937706973691735623978008278835419330960212866734532859929352230420395305423919901243939698456677188123311627428848102388432884504396382481101048117740348432617092245773250310867811846893101154894764072653089101275720748470955676918508854303337967417667141599147849139567559972512029022607368073408467672364195923423610829025122603) : Nat.Prime 178002378815712936345637052151872667626443518500698400196590471338938532578381889737070642209508612510786365904689552331657072177711167769013294887559570358177770792001236437020736921892934279312553211852307590940272234376369650906167207522196279281169092829931603183229106135713110306158291251948952421180017568279766072913397746143022061732811464154833761698481732027381486376666098386658940121251779668955765703935512467644833286543179364463033898967883440700402958797179798956705773676123 := by
  apply elementary_prime_step 115097481601338500513168382809407784888337838721936780819622227068344895362159771559761546915937515871298827053990746379575437859837871179225112358350664993286580807541465913145169411904103211961193754713789546604077329027766106625258931909298948022942365493264613821779748081991622251927753416556904442955422179102345662870330825389623495053125705576431379592398452538218194462113167968164045128655188530638860457374783027150295410338698871550838329802860003456838847279875243251548274478135 (a := 127524360999641200893222710537522309164313835557456661937610342031236526295634723690535955024516477565268539014881230502661556146756549454750672061862348865868900578322540818702276831754423273702810690836892613640014075444541408982931684738089384095652902723888446844708991772326016047218243729208515926850299821856767395701434473617771469578512187796012790898498746345680658535747178077772098877349107146821675912216365040877515979755987039393756879193908568962119974599530153916234121215249) (b := 117681646713823054795090943657538713895516976006686008311840904124668948826264744498318844301759166637418087105478070219982484824140164912124092443551503396132950463945292519297936577647530092953660083981177787379220507855573710594757032401991166420554257695886748898754816511769560845971180248776836522476996770956024663933286952756791523250103616137117457357037872803210869282159882760097488471979809265775939441394552978028983341317480329086342223948727437868374971520605253771346158901626)
    (x := 126309278133422854564514043025725429206623600639165022537497173787017226062521342718299121369390440350699637236086529243447585756883023754602833225217851486257222298341185699406079952788864594200330730343209463962493644965096862693253658135833531091417738263209800195471384961484361012719989016853431562469714887559838972502398846574913768181065059881110682588866350975753638319791659531750298451287992672081277048122570536105551592081764067969304252719257378079776128333938054000773210442961) (y := 37935277715758872426057392537940885525914962772389840589692788543956522683909667927794107070148280745996443615816431200296515775453318117291533721975347642358240116585621769016363110176585908199589496296526685540259001777451883533932786600824323871638997012081137479978744631656481071960813189612687171096996351965763733746043692084715409114610545468555162162204900608398998732942928341637241311681660194355792120783096444783649565133116349719029813199048803664468928996098959355245900243817) (dinv := 122920555548054906905027852952659236931836681587966257087533718565543133198778310463137216068107117141088890784441646476830176202575988321584307941083823185186081567841099009670440688565015731690493712477176726477408433195995010386058824734373018156662124051387368665963534491526271204051021730510175330582108464441602604852554677011639818647318696517712213388537779539847490072498945513880128650872401045065294836576425907003414802349879228182631882303963593972805513139960310698554061162594) (p1280p_12 h)
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem p1280p_10 (h : Nat.Prime 2890445807944956843423430383865572794233028616013625694380039282765913157065937706973691735623978008278835419330960212866734532859929352230420395305423919901243939698456677188123311627428848102388432884504396382481101048117740348432617092245773250310867811846893101154894764072653089101275720748470955676918508854303337967417667141599147849139567559972512029022607368073408467672364195923423610829025122603) : Nat.Prime 191724779482087571919697551670211235580279233130183782204838222566224773149485115166848147628611042339608068584578990491612056468644620976885511694721628042919911296995354774539268386758757368742112345018752495647090354466133290654953115792921641921692012262453133650247867150810510476101796235679572432083833665461891872617674097788531706349291202232157784795366724764510667908033677955000933344635804376096418549716630390524001561265383533172425905273031727182121281762624759487261706795971268155511419954898081 := by
  apply elementary_prime_step 111624432675095809554913730307509753176889483236551992735770349321565933914359397860728793860996072585427938043537571744236342151420378370248304899480268938578323995625476762369340717630789578161618158067922998117849809843034578098453237231557900581861183917487523684979810050562092418505214028387814014920179639031319073767354778379237269955161179258075726526005828538662173589970778185339795404012116070016555695555083978007625219095674152189497109593078889461868803370108476346681418094212641874776825748275732 (a := 60137849536971422892989846261619386710906208119533508206329302726321013131147480864059346869458074837642165125017603084495146808407032897217310936643079007895620669977863049380132394118471455046139466520616625600112738211389847111298221903367567855912414768945769143607218623353240113591482397926780782467811907878621146508833874248651176499269644049038605935860096294708771264654636328236964436283921887635823741259803946644033658797098024616260815585695524825155199611200638969760168167434182921163250425035997) (b := 136073648095891673780044843427591623456482726626633832068210976560419262532009162721513042026870769236498786405634384972466390508739553929642599655516793599841208514095325228280751694220212063293988663859109433898315729831659819216071598687555769783745204612232000909263685965877644124137571720889519235086027008926543017018764507936439758357126608897060354451645525523951152523310634383365111957200918244750955892550519725842779855196231438770849652721041936685418334649377196799484852044507389932284774458860420)
    (x := 171128066768754672254459383334657916309671911401455406609711941521866532830284018555931727082949958750529339595690611541063980602868010424262719793202699755744447075006827726487658886157110029670110495511173405228538917097364514583907321046644372326934568926194108419695789030652315584056289490041964324347605936624965090829817408248789189654172622544406636301111013218937997162908958128586860149300836673167595390717621917762721102502051950616038482200472344068448533996285715670420567112151287033354542080451412) (y := 153612080386608084927036971575895948751474339858794172952016044407981384431017936287044082650760651249309452297866307295817798476868059839447614927823330466547982505987267717481075929829046779394446171594364985249553460862575865587223701972888979811320432339542420061442124419438996632407104841306240784940061287930274862022846881447016347484374525415933563450217813074341654798649700571129905479087192957843329687730528392407353625885165925664417437756765594167263961575605494822668181583649506479978423531237490) (dinv := 55081921825084235866828179010021364427385170234007425478086095480567968077009258377902755928957003631852802975589791513589256608814740246318130515275299744256173689681549483358566170558183765200398903643339782524022149347581345989722051730734436481667835500702241265929962752075558948380266555233241943696489843692322610875979748965589380023171470913853122748749874431050596745651342010728227203976278519557678755125729676956386736367291390190564555929480021043262634274728287038985698001604731335987432741244551) (p1280p_11 h)
    <;> decide +kernel

end OMA.ConsecPowerCurve

theorem OMA.solution : OMA.R_oeis_a215199_R1_H3_R1_H2_R1_H1_R1.H2 := OMA.ConsecPowerCurve.p1280p_10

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
