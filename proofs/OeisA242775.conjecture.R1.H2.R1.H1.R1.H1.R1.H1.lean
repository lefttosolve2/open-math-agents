import OMAReductions.R_OeisA242775_conjecture_R1_H2_R1_H1_R1_H1_R1

/-!
Prime witnesses from the OEIS A242775 b-file. The modular and elliptic certificates are
checked in Lean. The elliptic replay follows Kim Morrison's Hex ECPP and the adaptation
by @Mapika. The license for these portions appears at the end of this file.
-/
-- Credit: @rongou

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

namespace ThreesValues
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

private theorem leaf37 : Nat.Prime 37 := by norm_num1

private theorem leaf311 : Nat.Prime 311 := by norm_num1

private theorem leaf313 : Nat.Prime 313 := by norm_num1

private theorem leaf317 : Nat.Prime 317 := by norm_num1

private theorem leaf3319 : Nat.Prime 3319 := by norm_num1

private theorem leaf3323 : Nat.Prime 3323 := by norm_num1

private theorem leaf3329 : Nat.Prime 3329 := by norm_num1

private theorem leaf331 : Nat.Prime 331 := by norm_num1

private theorem leaf337 : Nat.Prime 337 := by norm_num1

private theorem leaf2 : Nat.Prime 2 := by norm_num1

private theorem leaf2381 : Nat.Prime 2381 := by norm_num1

private theorem leaf5 : Nat.Prime 5 := by norm_num1

private theorem leaf7 : Nat.Prime 7 := by norm_num1

private theorem leaf333341 : Nat.Prime 333341 :=
  certify _ 2 [2, 2, 5, 7, 2381] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf2381 primes_nil))))) (by decide +kernel)

private theorem leaf3343 : Nat.Prime 3343 := by norm_num1

private theorem leaf347 : Nat.Prime 347 := by norm_num1

private theorem leaf353 : Nat.Prime 353 := by norm_num1

private theorem leaf359 : Nat.Prime 359 := by norm_num1

private theorem leaf3361 : Nat.Prime 3361 := by norm_num1

private theorem leaf367 : Nat.Prime 367 := by norm_num1

private theorem leaf3371 : Nat.Prime 3371 := by norm_num1

private theorem leaf373 : Nat.Prime 373 := by norm_num1

private theorem leaf379 : Nat.Prime 379 := by norm_num1

private theorem leaf383 : Nat.Prime 383 := by norm_num1

private theorem leaf389 : Nat.Prime 389 := by norm_num1

private theorem leaf397 : Nat.Prime 397 := by norm_num1

private theorem leaf3331 : Nat.Prime 3331 := by norm_num1

private theorem leaf333101 : Nat.Prime 333101 :=
  certify _ 2 [2, 2, 5, 5, 3331] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf3331 primes_nil))))) (by decide +kernel)

private theorem leaf3 : Nat.Prime 3 := by norm_num1

private theorem leaf103 : Nat.Prime 103 := by norm_num1

private theorem leaf11 : Nat.Prime 11 := by norm_num1

private theorem leaf333103 : Nat.Prime 333103 :=
  certify _ 3 [2, 3, 7, 7, 11, 103] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf7 (primes_cons leaf11 (primes_cons leaf103 primes_nil)))))) (by decide +kernel)

private theorem leaf16553 : Nat.Prime 16553 := by norm_num1

private theorem leaf33107 : Nat.Prime 33107 :=
  certify _ 2 [2, 16553] (primes_cons leaf2 (primes_cons leaf16553 primes_nil)) (by decide +kernel)

private theorem leaf3109 : Nat.Prime 3109 := by norm_num1

private theorem leaf4139 : Nat.Prime 4139 := by norm_num1

private theorem leaf33113 : Nat.Prime 33113 :=
  certify _ 3 [2, 2, 2, 4139] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf4139 primes_nil)))) (by decide +kernel)

private theorem leaf1609 : Nat.Prime 1609 := by norm_num1

private theorem leaf13 : Nat.Prime 13 := by norm_num1

private theorem leaf83 : Nat.Prime 83 := by norm_num1

private theorem leaf555555521 : Nat.Prime 555555521 :=
  certify _ 3 [2, 2, 2, 2, 2, 2, 5, 13, 83, 1609] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf13 (primes_cons leaf83 (primes_cons leaf1609 primes_nil)))))))))) (by decide +kernel)

private theorem leaf3333333127 : Nat.Prime 3333333127 :=
  certify _ 3 [2, 3, 555555521] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf555555521 primes_nil))) (by decide +kernel)

private theorem leaf4759 : Nat.Prime 4759 := by norm_num1

private theorem leaf333131 : Nat.Prime 333131 :=
  certify _ 2 [2, 5, 7, 4759] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf4759 primes_nil)))) (by decide +kernel)

private theorem leaf3137 : Nat.Prime 3137 := by norm_num1

private theorem leaf4271 : Nat.Prime 4271 := by norm_num1

private theorem leaf333139 : Nat.Prime 333139 :=
  certify _ 3 [2, 3, 13, 4271] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf13 (primes_cons leaf4271 primes_nil)))) (by decide +kernel)

private theorem leaf8287 : Nat.Prime 8287 := by norm_num1

private theorem leaf33149 : Nat.Prime 33149 :=
  certify _ 2 [2, 2, 8287] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf8287 primes_nil))) (by decide +kernel)

private theorem leaf17 : Nat.Prime 17 := by norm_num1

private theorem leaf33151 : Nat.Prime 33151 :=
  certify _ 3 [2, 3, 5, 5, 13, 17] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf13 (primes_cons leaf17 primes_nil)))))) (by decide +kernel)

private theorem leaf2819 : Nat.Prime 2819 := by norm_num1

private theorem leaf653 : Nat.Prime 653 := by norm_num1

private theorem leaf503 : Nat.Prime 503 := by norm_num1

private theorem leaf33333333157 : Nat.Prime 33333333157 :=
  certify _ 5 [2, 2, 3, 3, 503, 653, 2819] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf503 (primes_cons leaf653 (primes_cons leaf2819 primes_nil))))))) (by decide +kernel)

private theorem leaf3163 : Nat.Prime 3163 := by norm_num1

private theorem leaf3167 : Nat.Prime 3167 := by norm_num1

private theorem leaf3847 : Nat.Prime 3847 := by norm_num1

private theorem leaf877 : Nat.Prime 877 := by norm_num1

private theorem leaf19 : Nat.Prime 19 := by norm_num1

private theorem leaf3333333173 : Nat.Prime 3333333173 :=
  certify _ 2 [2, 2, 13, 19, 877, 3847] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf13 (primes_cons leaf19 (primes_cons leaf877 (primes_cons leaf3847 primes_nil)))))) (by decide +kernel)

private theorem leaf53 : Nat.Prime 53 := by norm_num1

private theorem leaf33179 : Nat.Prime 33179 :=
  certify _ 2 [2, 53, 313] (primes_cons leaf2 (primes_cons leaf53 (primes_cons leaf313 primes_nil))) (by decide +kernel)

private theorem leaf3181 : Nat.Prime 3181 := by norm_num1

private theorem leaf3191 : Nat.Prime 3191 := by norm_num1

private theorem leaf241 : Nat.Prime 241 := by norm_num1

private theorem leaf113 : Nat.Prime 113 := by norm_num1

private theorem leaf33333193 : Nat.Prime 33333193 :=
  certify _ 5 [2, 2, 2, 3, 3, 17, 113, 241] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf17 (primes_cons leaf113 (primes_cons leaf241 primes_nil)))))))) (by decide +kernel)

private theorem leaf13883 : Nat.Prime 13883 := by norm_num1

private theorem leaf83299 : Nat.Prime 83299 :=
  certify _ 2 [2, 3, 13883] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf13883 primes_nil))) (by decide +kernel)

private theorem leaf333197 : Nat.Prime 333197 :=
  certify _ 2 [2, 2, 83299] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf83299 primes_nil))) (by decide +kernel)

private theorem leaf33199 : Nat.Prime 33199 :=
  certify _ 3 [2, 3, 11, 503] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf11 (primes_cons leaf503 primes_nil)))) (by decide +kernel)

private theorem leaf41 : Nat.Prime 41 := by norm_num1

private theorem leaf33211 : Nat.Prime 33211 :=
  certify _ 2 [2, 3, 3, 3, 3, 5, 41] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf41 primes_nil))))))) (by decide +kernel)

private theorem leaf33223 : Nat.Prime 33223 :=
  certify _ 10 [2, 3, 7, 7, 113] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf7 (primes_cons leaf113 primes_nil))))) (by decide +kernel)

private theorem leaf1811 : Nat.Prime 1811 := by norm_num1

private theorem leaf23 : Nat.Prime 23 := by norm_num1

private theorem leaf166613 : Nat.Prime 166613 :=
  certify _ 2 [2, 2, 23, 1811] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf23 (primes_cons leaf1811 primes_nil)))) (by decide +kernel)

private theorem leaf333227 : Nat.Prime 333227 :=
  certify _ 2 [2, 166613] (primes_cons leaf2 (primes_cons leaf166613 primes_nil)) (by decide +kernel)

private theorem leaf3229 : Nat.Prime 3229 := by norm_num1

private theorem leaf59 : Nat.Prime 59 := by norm_num1

private theorem leaf333233 : Nat.Prime 333233 :=
  certify _ 3 [2, 2, 2, 2, 59, 353] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf59 (primes_cons leaf353 primes_nil)))))) (by decide +kernel)

private theorem leaf4229 : Nat.Prime 4229 := by norm_num1

private theorem leaf571 : Nat.Prime 571 := by norm_num1

private theorem leaf29 : Nat.Prime 29 := by norm_num1

private theorem leaf16666666619 : Nat.Prime 16666666619 :=
  certify _ 6 [2, 7, 17, 29, 571, 4229] (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf17 (primes_cons leaf29 (primes_cons leaf571 (primes_cons leaf4229 primes_nil)))))) (by decide +kernel)

private theorem leaf33333333239 : Nat.Prime 33333333239 :=
  certify _ 13 [2, 16666666619] (primes_cons leaf2 (primes_cons leaf16666666619 primes_nil)) (by decide +kernel)

private theorem leaf229 : Nat.Prime 229 := by norm_num1

private theorem leaf1213 : Nat.Prime 1213 := by norm_num1

private theorem leaf33333241 : Nat.Prime 33333241 :=
  certify _ 11 [2, 2, 2, 3, 5, 229, 1213] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf229 (primes_cons leaf1213 primes_nil))))))) (by decide +kernel)

private theorem leaf3251 : Nat.Prime 3251 := by norm_num1

private theorem leaf3257 : Nat.Prime 3257 := by norm_num1

private theorem leaf6337 : Nat.Prime 6337 := by norm_num1

private theorem leaf263 : Nat.Prime 263 := by norm_num1

private theorem leaf3333263 : Nat.Prime 3333263 :=
  certify _ 5 [2, 263, 6337] (primes_cons leaf2 (primes_cons leaf263 (primes_cons leaf6337 primes_nil))) (by decide +kernel)

private theorem leaf333269 : Nat.Prime 333269 :=
  certify _ 2 [2, 2, 13, 13, 17, 29] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf13 (primes_cons leaf13 (primes_cons leaf17 (primes_cons leaf29 primes_nil)))))) (by decide +kernel)

private theorem leaf3271 : Nat.Prime 3271 := by norm_num1

private theorem leaf1747 : Nat.Prime 1747 := by norm_num1

private theorem leaf3333277 : Nat.Prime 3333277 :=
  certify _ 2 [2, 2, 3, 3, 53, 1747] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf53 (primes_cons leaf1747 primes_nil)))))) (by decide +kernel)

private theorem leaf643 : Nat.Prime 643 := by norm_num1

private theorem leaf208333 : Nat.Prime 208333 :=
  certify _ 2 [2, 2, 3, 3, 3, 3, 643] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf643 primes_nil))))))) (by decide +kernel)

private theorem leaf33333281 : Nat.Prime 33333281 :=
  certify _ 3 [2, 2, 2, 2, 2, 5, 208333] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf208333 primes_nil))))))) (by decide +kernel)

private theorem leaf131 : Nat.Prime 131 := by norm_num1

private theorem leaf27773 : Nat.Prime 27773 :=
  certify _ 2 [2, 2, 53, 131] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf53 (primes_cons leaf131 primes_nil)))) (by decide +kernel)

private theorem leaf55547 : Nat.Prime 55547 :=
  certify _ 2 [2, 27773] (primes_cons leaf2 (primes_cons leaf27773 primes_nil)) (by decide +kernel)

private theorem leaf333283 : Nat.Prime 333283 :=
  certify _ 11 [2, 3, 55547] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf55547 primes_nil))) (by decide +kernel)

private theorem leaf2053 : Nat.Prime 2053 := by norm_num1

private theorem leaf40591 : Nat.Prime 40591 :=
  certify _ 13 [2, 3, 3, 5, 11, 41] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf11 (primes_cons leaf41 primes_nil)))))) (by decide +kernel)

private theorem leaf333333293 : Nat.Prime 333333293 :=
  certify _ 2 [2, 2, 2053, 40591] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2053 (primes_cons leaf40591 primes_nil)))) (by decide +kernel)

private theorem leaf3307 : Nat.Prime 3307 := by norm_num1

private theorem leaf33311 : Nat.Prime 33311 :=
  certify _ 11 [2, 5, 3331] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf3331 primes_nil))) (by decide +kernel)

private theorem leaf3313 : Nat.Prime 3313 := by norm_num1

private theorem leaf8329 : Nat.Prime 8329 := by norm_num1

private theorem leaf33317 : Nat.Prime 33317 :=
  certify _ 2 [2, 2, 8329] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf8329 primes_nil))) (by decide +kernel)

private theorem leaf43 : Nat.Prime 43 := by norm_num1

private theorem leaf333337 : Nat.Prime 333337 :=
  certify _ 5 [2, 2, 2, 3, 17, 19, 43] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf17 (primes_cons leaf19 (primes_cons leaf43 primes_nil))))))) (by decide +kernel)

private theorem leaf3347 : Nat.Prime 3347 := by norm_num1

private theorem leaf33349 : Nat.Prime 33349 :=
  certify _ 2 [2, 2, 3, 7, 397] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf397 primes_nil))))) (by decide +kernel)

private theorem leaf33353 : Nat.Prime 33353 :=
  certify _ 3 [2, 2, 2, 11, 379] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf11 (primes_cons leaf379 primes_nil))))) (by decide +kernel)

private theorem leaf3359 : Nat.Prime 3359 := by norm_num1

private theorem leaf5051 : Nat.Prime 5051 := by norm_num1

private theorem leaf333367 : Nat.Prime 333367 :=
  certify _ 3 [2, 3, 11, 5051] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf11 (primes_cons leaf5051 primes_nil)))) (by decide +kernel)

private theorem leaf3373 : Nat.Prime 3373 := by norm_num1

private theorem leaf19891 : Nat.Prime 19891 := by norm_num1

private theorem leaf333333379 : Nat.Prime 333333379 :=
  certify _ 3 [2, 3, 3, 7, 7, 19, 19891] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf7 (primes_cons leaf19 (primes_cons leaf19891 primes_nil))))))) (by decide +kernel)

private theorem leaf5953 : Nat.Prime 5953 := by norm_num1

private theorem leaf23813 : Nat.Prime 23813 :=
  certify _ 2 [2, 2, 5953] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5953 primes_nil))) (by decide +kernel)

private theorem leaf333383 : Nat.Prime 333383 :=
  certify _ 5 [2, 7, 23813] (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf23813 primes_nil))) (by decide +kernel)

private theorem leaf3389 : Nat.Prime 3389 := by norm_num1

private theorem leaf333397 : Nat.Prime 333397 :=
  certify _ 2 [2, 2, 3, 3, 3, 3, 3, 7, 7, 7] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf7 (primes_cons leaf7 primes_nil)))))))))) (by decide +kernel)

private theorem leaf3333401 : Nat.Prime 3333401 :=
  certify _ 6 [2, 2, 2, 5, 5, 7, 2381] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf2381 primes_nil))))))) (by decide +kernel)

private theorem leaf33409 : Nat.Prime 33409 :=
  certify _ 7 [2, 2, 2, 2, 2, 2, 2, 3, 3, 29] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf29 primes_nil)))))))))) (by decide +kernel)

private theorem leaf3547 : Nat.Prime 3547 := by norm_num1

private theorem leaf47 : Nat.Prime 47 := by norm_num1

private theorem leaf333419 : Nat.Prime 333419 :=
  certify _ 2 [2, 47, 3547] (primes_cons leaf2 (primes_cons leaf47 (primes_cons leaf3547 primes_nil))) (by decide +kernel)

private theorem leaf31 : Nat.Prime 31 := by norm_num1

private theorem leaf381301 : Nat.Prime 381301 :=
  certify _ 6 [2, 2, 3, 5, 5, 31, 41] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf31 (primes_cons leaf41 primes_nil))))))) (by decide +kernel)

private theorem leaf33333333421 : Nat.Prime 33333333421 :=
  certify _ 2 [2, 2, 3, 5, 31, 47, 381301] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf31 (primes_cons leaf47 (primes_cons leaf381301 primes_nil))))))) (by decide +kernel)

private theorem leaf10753 : Nat.Prime 10753 := by norm_num1

private theorem leaf3333431 : Nat.Prime 3333431 :=
  certify _ 17 [2, 5, 31, 10753] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf31 (primes_cons leaf10753 primes_nil)))) (by decide +kernel)

private theorem leaf3433 : Nat.Prime 3433 := by norm_num1

private theorem leaf467 : Nat.Prime 467 := by norm_num1

private theorem leaf333439 : Nat.Prime 333439 :=
  certify _ 6 [2, 3, 7, 17, 467] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf17 (primes_cons leaf467 primes_nil))))) (by decide +kernel)

private theorem leaf15013 : Nat.Prime 15013 := by norm_num1

private theorem leaf4942579861 : Nat.Prime 4942579861 :=
  certify _ 6 [2, 2, 3, 3, 5, 31, 59, 15013] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf31 (primes_cons leaf59 (primes_cons leaf15013 primes_nil)))))))) (by decide +kernel)

private theorem leaf237243833329 : Nat.Prime 237243833329 :=
  certify _ 7 [2, 2, 2, 2, 3, 4942579861] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf4942579861 primes_nil)))))) (by decide +kernel)

private theorem leaf3449 : Nat.Prime 3449 := by norm_num1

private theorem leaf3457 : Nat.Prime 3457 := by norm_num1

private theorem leaf3461 : Nat.Prime 3461 := by norm_num1

private theorem leaf3463 : Nat.Prime 3463 := by norm_num1

private theorem leaf3467 : Nat.Prime 3467 := by norm_num1

private theorem leaf881 : Nat.Prime 881 := by norm_num1

private theorem leaf33479 : Nat.Prime 33479 :=
  certify _ 17 [2, 19, 881] (primes_cons leaf2 (primes_cons leaf19 (primes_cons leaf881 primes_nil))) (by decide +kernel)

private theorem leaf5581 : Nat.Prime 5581 := by norm_num1

private theorem leaf33487 : Nat.Prime 33487 :=
  certify _ 6 [2, 3, 5581] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5581 primes_nil))) (by decide +kernel)

private theorem leaf3491 : Nat.Prime 3491 := by norm_num1

private theorem leaf3499 : Nat.Prime 3499 := by norm_num1

private theorem leaf2393 : Nat.Prime 2393 := by norm_num1

private theorem leaf33503 : Nat.Prime 33503 :=
  certify _ 5 [2, 7, 2393] (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf2393 primes_nil))) (by decide +kernel)

private theorem leaf8681 : Nat.Prime 8681 := by norm_num1

private theorem leaf833377 : Nat.Prime 833377 :=
  certify _ 5 [2, 2, 2, 2, 2, 3, 8681] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf8681 primes_nil))))))) (by decide +kernel)

private theorem leaf3333509 : Nat.Prime 3333509 :=
  certify _ 2 [2, 2, 833377] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf833377 primes_nil))) (by decide +kernel)

private theorem leaf419 : Nat.Prime 419 := by norm_num1

private theorem leaf33521 : Nat.Prime 33521 :=
  certify _ 6 [2, 2, 2, 2, 5, 419] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf419 primes_nil)))))) (by decide +kernel)

private theorem leaf150151 : Nat.Prime 150151 :=
  certify _ 6 [2, 3, 5, 5, 7, 11, 13] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf11 (primes_cons leaf13 primes_nil))))))) (by decide +kernel)

private theorem leaf33333523 : Nat.Prime 33333523 :=
  certify _ 3 [2, 3, 37, 150151] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf37 (primes_cons leaf150151 primes_nil)))) (by decide +kernel)

private theorem leaf3541 : Nat.Prime 3541 := by norm_num1

private theorem leaf3557 : Nat.Prime 3557 := by norm_num1

private theorem leaf97 : Nat.Prime 97 := by norm_num1

private theorem leaf173 : Nat.Prime 173 := by norm_num1

private theorem leaf33563 : Nat.Prime 33563 :=
  certify _ 2 [2, 97, 173] (primes_cons leaf2 (primes_cons leaf97 (primes_cons leaf173 primes_nil))) (by decide +kernel)

private theorem leaf1049 : Nat.Prime 1049 := by norm_num1

private theorem leaf33569 : Nat.Prime 33569 :=
  certify _ 3 [2, 2, 2, 2, 2, 1049] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf1049 primes_nil)))))) (by decide +kernel)

private theorem leaf3571 : Nat.Prime 3571 := by norm_num1

private theorem leaf1399 : Nat.Prime 1399 := by norm_num1

private theorem leaf33577 : Nat.Prime 33577 :=
  certify _ 5 [2, 2, 2, 3, 1399] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf1399 primes_nil))))) (by decide +kernel)

private theorem leaf2399 : Nat.Prime 2399 := by norm_num1

private theorem leaf33587 : Nat.Prime 33587 :=
  certify _ 6 [2, 7, 2399] (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf2399 primes_nil))) (by decide +kernel)

private theorem leaf3593 : Nat.Prime 3593 := by norm_num1

private theorem leaf107 : Nat.Prime 107 := by norm_num1

private theorem leaf157 : Nat.Prime 157 := by norm_num1

private theorem leaf33599 : Nat.Prime 33599 :=
  certify _ 11 [2, 107, 157] (primes_cons leaf2 (primes_cons leaf107 (primes_cons leaf157 primes_nil))) (by decide +kernel)

private theorem leaf33601 : Nat.Prime 33601 :=
  certify _ 29 [2, 2, 2, 2, 2, 2, 3, 5, 5, 7] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf7 primes_nil)))))))))) (by decide +kernel)

private theorem leaf3607 : Nat.Prime 3607 := by norm_num1

private theorem leaf3613 : Nat.Prime 3613 := by norm_num1

private theorem leaf3617 : Nat.Prime 3617 := by norm_num1

private theorem leaf431 : Nat.Prime 431 := by norm_num1

private theorem leaf33619 : Nat.Prime 33619 :=
  certify _ 2 [2, 3, 13, 431] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf13 (primes_cons leaf431 primes_nil)))) (by decide +kernel)

private theorem leaf3631 : Nat.Prime 3631 := by norm_num1

private theorem leaf33641 : Nat.Prime 33641 :=
  certify _ 3 [2, 2, 2, 5, 29, 29] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf29 (primes_cons leaf29 primes_nil)))))) (by decide +kernel)

private theorem leaf3643 : Nat.Prime 3643 := by norm_num1

private theorem leaf16823 : Nat.Prime 16823 := by norm_num1

private theorem leaf33647 : Nat.Prime 33647 :=
  certify _ 5 [2, 16823] (primes_cons leaf2 (primes_cons leaf16823 primes_nil)) (by decide +kernel)

private theorem leaf1777 : Nat.Prime 1777 := by norm_num1

private theorem leaf67 : Nat.Prime 67 := by norm_num1

private theorem leaf3333653 : Nat.Prime 3333653 :=
  certify _ 2 [2, 2, 7, 67, 1777] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf67 (primes_cons leaf1777 primes_nil))))) (by decide +kernel)

private theorem leaf3659 : Nat.Prime 3659 := by norm_num1

private theorem leaf505051 : Nat.Prime 505051 :=
  certify _ 2 [2, 3, 5, 5, 7, 13, 37] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf13 (primes_cons leaf37 primes_nil))))))) (by decide +kernel)

private theorem leaf333333661 : Nat.Prime 333333661 :=
  certify _ 2 [2, 2, 3, 5, 11, 505051] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf11 (primes_cons leaf505051 primes_nil)))))) (by decide +kernel)

private theorem leaf3673 : Nat.Prime 3673 := by norm_num1

private theorem leaf3677 : Nat.Prime 3677 := by norm_num1

private theorem leaf13441 : Nat.Prime 13441 := by norm_num1

private theorem leaf16666841 : Nat.Prime 16666841 :=
  certify _ 3 [2, 2, 2, 5, 31, 13441] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf31 (primes_cons leaf13441 primes_nil)))))) (by decide +kernel)

private theorem leaf33333683 : Nat.Prime 33333683 :=
  certify _ 2 [2, 16666841] (primes_cons leaf2 (primes_cons leaf16666841 primes_nil)) (by decide +kernel)

private theorem leaf3691 : Nat.Prime 3691 := by norm_num1

private theorem leaf3701 : Nat.Prime 3701 := by norm_num1

private theorem leaf3709 : Nat.Prime 3709 := by norm_num1

private theorem leaf3719 : Nat.Prime 3719 := by norm_num1

private theorem leaf3727 : Nat.Prime 3727 := by norm_num1

private theorem leaf3733 : Nat.Prime 3733 := by norm_num1

private theorem leaf3739 : Nat.Prime 3739 := by norm_num1

private theorem leaf739 : Nat.Prime 739 := by norm_num1

private theorem leaf31039 : Nat.Prime 31039 :=
  certify _ 7 [2, 3, 7, 739] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf739 primes_nil)))) (by decide +kernel)

private theorem leaf101 : Nat.Prime 101 := by norm_num1

private theorem leaf1999 : Nat.Prime 1999 := by norm_num1

private theorem leaf56935519 : Nat.Prime 56935519 :=
  certify _ 3 [2, 3, 47, 101, 1999] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf47 (primes_cons leaf101 (primes_cons leaf1999 primes_nil))))) (by decide +kernel)

private theorem leaf9431 : Nat.Prime 9431 := by norm_num1

private theorem leaf33333333333333743 : Nat.Prime 33333333333333743 :=
  certify _ 5 [2, 9431, 31039, 56935519] (primes_cons leaf2 (primes_cons leaf9431 (primes_cons leaf31039 (primes_cons leaf56935519 primes_nil)))) (by decide +kernel)

private theorem leaf33751 : Nat.Prime 33751 :=
  certify _ 6 [2, 3, 3, 3, 5, 5, 5, 5] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf5 primes_nil)))))))) (by decide +kernel)

private theorem leaf33757 : Nat.Prime 33757 :=
  certify _ 2 [2, 2, 3, 29, 97] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf29 (primes_cons leaf97 primes_nil))))) (by decide +kernel)

private theorem leaf3761 : Nat.Prime 3761 := by norm_num1

private theorem leaf3769 : Nat.Prime 3769 := by norm_num1

private theorem leaf8443 : Nat.Prime 8443 := by norm_num1

private theorem leaf33773 : Nat.Prime 33773 :=
  certify _ 2 [2, 2, 8443] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf8443 primes_nil))) (by decide +kernel)

private theorem leaf5563 : Nat.Prime 5563 := by norm_num1

private theorem leaf55631 : Nat.Prime 55631 :=
  certify _ 7 [2, 5, 5563] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf5563 primes_nil))) (by decide +kernel)

private theorem leaf333787 : Nat.Prime 333787 :=
  certify _ 2 [2, 3, 55631] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf55631 primes_nil))) (by decide +kernel)

private theorem leaf3797 : Nat.Prime 3797 := by norm_num1

private theorem leaf2113 : Nat.Prime 2113 := by norm_num1

private theorem leaf33809 : Nat.Prime 33809 :=
  certify _ 3 [2, 2, 2, 2, 2113] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2113 primes_nil))))) (by decide +kernel)

private theorem leaf33811 : Nat.Prime 33811 :=
  certify _ 15 [2, 3, 5, 7, 7, 23] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf7 (primes_cons leaf23 primes_nil)))))) (by decide +kernel)

private theorem leaf3821 : Nat.Prime 3821 := by norm_num1

private theorem leaf3823 : Nat.Prime 3823 := by norm_num1

private theorem leaf1301 : Nat.Prime 1301 := by norm_num1

private theorem leaf33827 : Nat.Prime 33827 :=
  certify _ 2 [2, 13, 1301] (primes_cons leaf2 (primes_cons leaf13 (primes_cons leaf1301 primes_nil))) (by decide +kernel)

private theorem leaf33829 : Nat.Prime 33829 :=
  certify _ 2 [2, 2, 3, 2819] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf2819 primes_nil)))) (by decide +kernel)

private theorem leaf89 : Nat.Prime 89 := by norm_num1

private theorem leaf85121 : Nat.Prime 85121 :=
  certify _ 6 [2, 2, 2, 2, 2, 2, 2, 5, 7, 19] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf19 primes_nil)))))))))) (by decide +kernel)

private theorem leaf166666919 : Nat.Prime 166666919 :=
  certify _ 17 [2, 11, 89, 85121] (primes_cons leaf2 (primes_cons leaf11 (primes_cons leaf89 (primes_cons leaf85121 primes_nil)))) (by decide +kernel)

private theorem leaf333333839 : Nat.Prime 333333839 :=
  certify _ 11 [2, 166666919] (primes_cons leaf2 (primes_cons leaf166666919 primes_nil)) (by decide +kernel)

private theorem leaf3853 : Nat.Prime 3853 := by norm_num1

private theorem leaf33857 : Nat.Prime 33857 :=
  certify _ 3 [2, 2, 2, 2, 2, 2, 23, 23] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf23 (primes_cons leaf23 primes_nil)))))))) (by decide +kernel)

private theorem leaf54121 : Nat.Prime 54121 :=
  certify _ 13 [2, 2, 2, 3, 5, 11, 41] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf11 (primes_cons leaf41 primes_nil))))))) (by decide +kernel)

private theorem leaf24697 : Nat.Prime 24697 :=
  certify _ 5 [2, 2, 2, 3, 3, 7, 7, 7] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf7 (primes_cons leaf7 primes_nil)))))))) (by decide +kernel)

private theorem leaf500855161 : Nat.Prime 500855161 :=
  certify _ 19 [2, 2, 2, 3, 5, 13, 13, 24697] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf13 (primes_cons leaf13 (primes_cons leaf24697 primes_nil)))))))) (by decide +kernel)

private theorem leaf5692424255381011 : Nat.Prime 5692424255381011 :=
  certify _ 7 [2, 3, 5, 7, 54121, 500855161] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf54121 (primes_cons leaf500855161 primes_nil)))))) (by decide +kernel)

private theorem leaf3863 : Nat.Prime 3863 := by norm_num1

private theorem leaf3877 : Nat.Prime 3877 := by norm_num1

private theorem leaf3881 : Nat.Prime 3881 := by norm_num1

private theorem leaf10247 : Nat.Prime 10247 := by norm_num1

private theorem leaf4877573 : Nat.Prime 4877573 :=
  certify _ 3 [2, 2, 7, 17, 10247] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf17 (primes_cons leaf10247 primes_nil))))) (by decide +kernel)

private theorem leaf33333333883 : Nat.Prime 33333333883 :=
  certify _ 3 [2, 3, 17, 67, 4877573] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf17 (primes_cons leaf67 (primes_cons leaf4877573 primes_nil))))) (by decide +kernel)

private theorem leaf73 : Nat.Prime 73 := by norm_num1

private theorem leaf22193 : Nat.Prime 22193 :=
  certify _ 3 [2, 2, 2, 2, 19, 73] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf19 (primes_cons leaf73 primes_nil)))))) (by decide +kernel)

private theorem leaf751 : Nat.Prime 751 := by norm_num1

private theorem leaf33333887 : Nat.Prime 33333887 :=
  certify _ 5 [2, 751, 22193] (primes_cons leaf2 (primes_cons leaf751 (primes_cons leaf22193 primes_nil))) (by decide +kernel)

private theorem leaf3907 : Nat.Prime 3907 := by norm_num1

private theorem leaf3911 : Nat.Prime 3911 := by norm_num1

private theorem leaf3919 : Nat.Prime 3919 := by norm_num1

private theorem leaf3929 : Nat.Prime 3929 := by norm_num1

private theorem leaf33937 : Nat.Prime 33937 :=
  certify _ 5 [2, 2, 2, 2, 3, 7, 101] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf101 primes_nil))))))) (by decide +kernel)

private theorem leaf1697 : Nat.Prime 1697 := by norm_num1

private theorem leaf33941 : Nat.Prime 33941 :=
  certify _ 2 [2, 2, 5, 1697] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf1697 primes_nil)))) (by decide +kernel)

private theorem leaf3947 : Nat.Prime 3947 := by norm_num1

private theorem leaf601 : Nat.Prime 601 := by norm_num1

private theorem leaf168010753 : Nat.Prime 168010753 :=
  certify _ 15 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 13, 601] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf13 (primes_cons leaf601 primes_nil)))))))))))))) (by decide +kernel)

private theorem leaf333333333953 : Nat.Prime 333333333953 :=
  certify _ 3 [2, 2, 2, 2, 2, 2, 31, 168010753] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf31 (primes_cons leaf168010753 primes_nil)))))))) (by decide +kernel)

private theorem leaf3967 : Nat.Prime 3967 := by norm_num1

private theorem leaf3333971 : Nat.Prime 3333971 :=
  certify _ 2 [2, 5, 333397] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf333397 primes_nil))) (by decide +kernel)

private theorem leaf1201 : Nat.Prime 1201 := by norm_num1

private theorem leaf3333977 : Nat.Prime 3333977 :=
  certify _ 3 [2, 2, 2, 347, 1201] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf347 (primes_cons leaf1201 primes_nil))))) (by decide +kernel)

private theorem leaf227 : Nat.Prime 227 := by norm_num1

private theorem leaf421 : Nat.Prime 421 := by norm_num1

private theorem leaf90788651 : Nat.Prime 90788651 :=
  certify _ 2 [2, 5, 5, 19, 227, 421] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf19 (primes_cons leaf227 (primes_cons leaf421 primes_nil)))))) (by decide +kernel)

private theorem leaf4591 : Nat.Prime 4591 := by norm_num1

private theorem leaf2500864180447 : Nat.Prime 2500864180447 :=
  certify _ 3 [2, 3, 4591, 90788651] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf4591 (primes_cons leaf90788651 primes_nil)))) (by decide +kernel)

private theorem leaf10003456721789 : Nat.Prime 10003456721789 :=
  certify _ 2 [2, 2, 2500864180447] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2500864180447 primes_nil))) (by decide +kernel)

private theorem leaf109 : Nat.Prime 109 := by norm_num1

private theorem leaf3089 : Nat.Prime 3089 := by norm_num1

private theorem leaf333333991 : Nat.Prime 333333991 :=
  certify _ 3 [2, 3, 3, 5, 11, 109, 3089] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf11 (primes_cons leaf109 (primes_cons leaf3089 primes_nil))))))) (by decide +kernel)

private theorem leaf2833 : Nat.Prime 2833 := by norm_num1

private theorem leaf33997 : Nat.Prime 33997 :=
  certify _ 2 [2, 2, 3, 2833] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf2833 primes_nil)))) (by decide +kernel)

private theorem leaf2411 : Nat.Prime 2411 := by norm_num1

private theorem leaf28933 : Nat.Prime 28933 :=
  certify _ 2 [2, 2, 3, 2411] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf2411 primes_nil)))) (by decide +kernel)

private theorem leaf173599 : Nat.Prime 173599 :=
  certify _ 6 [2, 3, 28933] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf28933 primes_nil))) (by decide +kernel)

private theorem leaf33331009 : Nat.Prime 33331009 :=
  certify _ 7 [2, 2, 2, 2, 2, 2, 3, 173599] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf173599 primes_nil)))))))) (by decide +kernel)

private theorem leaf7753 : Nat.Prime 7753 := by norm_num1

private theorem leaf31013 : Nat.Prime 31013 :=
  certify _ 2 [2, 2, 7753] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf7753 primes_nil))) (by decide +kernel)

private theorem leaf1193 : Nat.Prime 1193 := by norm_num1

private theorem leaf31019 : Nat.Prime 31019 :=
  certify _ 2 [2, 13, 1193] (primes_cons leaf2 (primes_cons leaf13 (primes_cons leaf1193 primes_nil))) (by decide +kernel)

private theorem leaf4003 : Nat.Prime 4003 := by norm_num1

private theorem leaf721500721 : Nat.Prime 721500721 :=
  certify _ 11 [2, 2, 2, 2, 3, 5, 751, 4003] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf751 (primes_cons leaf4003 primes_nil)))))))) (by decide +kernel)

private theorem leaf3333333331021 : Nat.Prime 3333333331021 :=
  certify _ 10 [2, 2, 3, 5, 7, 11, 721500721] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf11 (primes_cons leaf721500721 primes_nil))))))) (by decide +kernel)

private theorem leaf4729 : Nat.Prime 4729 := by norm_num1

private theorem leaf331031 : Nat.Prime 331031 :=
  certify _ 7 [2, 5, 7, 4729] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf4729 primes_nil)))) (by decide +kernel)

private theorem leaf31033 : Nat.Prime 31033 :=
  certify _ 10 [2, 2, 2, 3, 3, 431] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf431 primes_nil)))))) (by decide +kernel)

private theorem leaf2293 : Nat.Prime 2293 := by norm_num1

private theorem leaf79 : Nat.Prime 79 := by norm_num1

private theorem leaf33331049 : Nat.Prime 33331049 :=
  certify _ 3 [2, 2, 2, 23, 79, 2293] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf23 (primes_cons leaf79 (primes_cons leaf2293 primes_nil)))))) (by decide +kernel)

private theorem leaf31051 : Nat.Prime 31051 :=
  certify _ 11 [2, 3, 3, 3, 5, 5, 23] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf23 primes_nil))))))) (by decide +kernel)

private theorem leaf1123 : Nat.Prime 1123 := by norm_num1

private theorem leaf119039 : Nat.Prime 119039 :=
  certify _ 7 [2, 53, 1123] (primes_cons leaf2 (primes_cons leaf53 (primes_cons leaf1123 primes_nil))) (by decide +kernel)

private theorem leaf238079 : Nat.Prime 238079 :=
  certify _ 7 [2, 119039] (primes_cons leaf2 (primes_cons leaf119039 primes_nil)) (by decide +kernel)

private theorem leaf33331061 : Nat.Prime 33331061 :=
  certify _ 2 [2, 2, 5, 7, 238079] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf238079 primes_nil))))) (by decide +kernel)

private theorem leaf167 : Nat.Prime 167 := by norm_num1

private theorem leaf31063 : Nat.Prime 31063 :=
  certify _ 3 [2, 3, 31, 167] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf31 (primes_cons leaf167 primes_nil)))) (by decide +kernel)

private theorem leaf863 : Nat.Prime 863 := by norm_num1

private theorem leaf31069 : Nat.Prime 31069 :=
  certify _ 2 [2, 2, 3, 3, 863] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf863 primes_nil))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_443_2 : Nat.Prime 526070841734522834677 := by
  apply elementary_prime_step 399082134461206147167 (a := 0) (b := 79175835829080733056)
    (x := 138357213902863895416) (y := 419194653935388895574) (dinv := 194841052494267716547) leaf237243833329
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_443_1 : Nat.Prime 19749107340348216248871749526353 := by
  apply elementary_prime_step 4725854898947734893432620199486 (a := 12329748502968904859103142756738) (b := 0)
    (x := 12407500471829456658759043521406) (y := 6557704465303104391594079287244) (dinv := 8558237732757918269313491892736) point_443_2
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_443_0 : Nat.Prime 3333333333333333333333333333333333443 := by
  apply elementary_prime_step 2126250243312129939486926736413599770 (a := 3333333333333333333333333333281665568) (b := 175774110750)
    (x := 269727442577747902213697782909901861) (y := 1119753281571703751751308165495683731) (dinv := 31311688375277380943185597402735879) point_443_1
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_859_0 : Nat.Prime 333333333333333333333333333859 := by
  apply elementary_prime_step 294321516415029814917949077363 (a := 0) (b := 78870008074248255018132546910)
    (x := 94021638425577297654265812052) (y := 192499559817274294717284806312) (dinv := 22176909146785729879664631273) leaf5692424255381011
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_983_1 : Nat.Prime 6551746413868820554217 := by
  apply elementary_prime_step 147974671035733753000 (a := 3303388917945256640243) (b := 0)
    (x := 6491041782112200670954) (y := 4636288065940092497871) (dinv := 2463783832953519298615) leaf10003456721789
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_983_0 : Nat.Prime 33333333333333333333333333983 := by
  apply elementary_prime_step 3494581787921770318605166642 (a := 8631268281827734527677778110) (b := 31529047638370070607903072875)
    (x := 3664343699193676546727503512) (y := 12589676986995800858356245953) (dinv := 15267512488144855612707733024) point_983_1
    <;> decide +kernel


def wheel : ℕ := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910
set_option maxRecDepth 4096 in
theorem wheel_factorial : wheel∣Nat.factorial 1000 := by decide +kernel

def flag (n : ℕ) : Bool :=
  if n>1000 then Nat.gcd n wheel == 1
  else (List.range 32).all fun z => (z+2)*(z+2)>n || n%(z+2)!=0

set_option maxRecDepth 4096 in
theorem flag_prime {p : ℕ} (hp : p.Prime) : flag p=true := by
  unfold flag
  split_ifs with h
  · exact beq_iff_eq.mpr ((hp.coprime_factorial_of_lt h).coprime_dvd_right wheel_factorial)
  · apply List.all_eq_true.mpr
    intro z _
    by_cases less : p<(z+2)*(z+2)
    · simp [less]
    · have lt : z+2<p := by
        have : (z+2)*(z+2) ≤ p := by omega
        nlinarith
      have bad : p%(z+2)≠0 := by
        intro e
        rcases hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero e) with a|a <;> omega
      simp [bad]


private def Val (row : ℕ × ℕ) : Prop := 0<row.2 ∧ (concatThrees row.2 row.1).Prime
private theorem entry (p k x : ℕ) (pr : x.Prime) (h : 0<k ∧ concatThrees k p=x) : Val (p,k) :=
  ⟨h.1,h.2.symm ▸ pr⟩
private theorem addEntry {r : ℕ × ℕ} {xs : List (ℕ × ℕ)} (hr : Val r)
    (hx : ∀ z∈xs,Val z) : ∀z∈r::xs,Val z := by
  intro z hz
  rcases List.mem_cons.mp hz with eq | mem
  · exact eq ▸ hr
  · exact hx z mem

private def covers (xs : List (ℕ × ℕ)) (a n : ℕ) : Bool :=
  (List.range n).all fun j => !(flag (a+j)) || xs.any fun z => z.1==a+j

private theorem prime_in {xs : List (ℕ × ℕ)} {a n p : ℕ} (cert : covers xs a n=true)
    (hp : p.Prime) (lo : a≤p) (hi : p<a+n) : ∃z∈xs,z.1=p := by
  have h := List.all_eq_true.mp cert (p-a) (List.mem_range.mpr (by omega))
  have e : a+(p-a)=p := by omega
  simp only [e,flag_prime hp,Bool.not_true,Bool.false_or,List.any_eq_true,beq_iff_eq] at h
  exact h

private def group0 : List (ℕ × ℕ) := [(7,1), (11,1), (13,1), (17,1), (19,2), (23,2), (29,2), (31,1), (37,1), (41,4), (43,2), (47,1), (53,1), (59,1), (61,2), (67,1), (71,2), (73,1), (79,1), (83,1)]
private theorem group0_ok : ∀z∈group0,Val z := by
  unfold group0
  apply addEntry (entry 7 1 37 leaf37 (by decide +kernel))
  apply addEntry (entry 11 1 311 leaf311 (by decide +kernel))
  apply addEntry (entry 13 1 313 leaf313 (by decide +kernel))
  apply addEntry (entry 17 1 317 leaf317 (by decide +kernel))
  apply addEntry (entry 19 2 3319 leaf3319 (by decide +kernel))
  apply addEntry (entry 23 2 3323 leaf3323 (by decide +kernel))
  apply addEntry (entry 29 2 3329 leaf3329 (by decide +kernel))
  apply addEntry (entry 31 1 331 leaf331 (by decide +kernel))
  apply addEntry (entry 37 1 337 leaf337 (by decide +kernel))
  apply addEntry (entry 41 4 333341 leaf333341 (by decide +kernel))
  apply addEntry (entry 43 2 3343 leaf3343 (by decide +kernel))
  apply addEntry (entry 47 1 347 leaf347 (by decide +kernel))
  apply addEntry (entry 53 1 353 leaf353 (by decide +kernel))
  apply addEntry (entry 59 1 359 leaf359 (by decide +kernel))
  apply addEntry (entry 61 2 3361 leaf3361 (by decide +kernel))
  apply addEntry (entry 67 1 367 leaf367 (by decide +kernel))
  apply addEntry (entry 71 2 3371 leaf3371 (by decide +kernel))
  apply addEntry (entry 73 1 373 leaf373 (by decide +kernel))
  apply addEntry (entry 79 1 379 leaf379 (by decide +kernel))
  apply addEntry (entry 83 1 383 leaf383 (by decide +kernel))
  simp

private def group1 : List (ℕ × ℕ) := [(89,1), (97,1), (101,3), (103,3), (107,2), (109,1), (113,2), (127,7), (131,3), (137,1), (139,3), (149,2), (151,2), (157,8), (163,1), (167,1), (173,7), (179,2), (181,1), (191,1)]
private theorem group1_ok : ∀z∈group1,Val z := by
  unfold group1
  apply addEntry (entry 89 1 389 leaf389 (by decide +kernel))
  apply addEntry (entry 97 1 397 leaf397 (by decide +kernel))
  apply addEntry (entry 101 3 333101 leaf333101 (by decide +kernel))
  apply addEntry (entry 103 3 333103 leaf333103 (by decide +kernel))
  apply addEntry (entry 107 2 33107 leaf33107 (by decide +kernel))
  apply addEntry (entry 109 1 3109 leaf3109 (by decide +kernel))
  apply addEntry (entry 113 2 33113 leaf33113 (by decide +kernel))
  apply addEntry (entry 127 7 3333333127 leaf3333333127 (by decide +kernel))
  apply addEntry (entry 131 3 333131 leaf333131 (by decide +kernel))
  apply addEntry (entry 137 1 3137 leaf3137 (by decide +kernel))
  apply addEntry (entry 139 3 333139 leaf333139 (by decide +kernel))
  apply addEntry (entry 149 2 33149 leaf33149 (by decide +kernel))
  apply addEntry (entry 151 2 33151 leaf33151 (by decide +kernel))
  apply addEntry (entry 157 8 33333333157 leaf33333333157 (by decide +kernel))
  apply addEntry (entry 163 1 3163 leaf3163 (by decide +kernel))
  apply addEntry (entry 167 1 3167 leaf3167 (by decide +kernel))
  apply addEntry (entry 173 7 3333333173 leaf3333333173 (by decide +kernel))
  apply addEntry (entry 179 2 33179 leaf33179 (by decide +kernel))
  apply addEntry (entry 181 1 3181 leaf3181 (by decide +kernel))
  apply addEntry (entry 191 1 3191 leaf3191 (by decide +kernel))
  simp

private def group2 : List (ℕ × ℕ) := [(193,5), (197,3), (199,2), (211,2), (223,2), (227,3), (229,1), (233,3), (239,8), (241,5), (251,1), (257,1), (263,4), (269,3), (271,1), (277,4), (281,5), (283,3), (293,6), (307,1)]
private theorem group2_ok : ∀z∈group2,Val z := by
  unfold group2
  apply addEntry (entry 193 5 33333193 leaf33333193 (by decide +kernel))
  apply addEntry (entry 197 3 333197 leaf333197 (by decide +kernel))
  apply addEntry (entry 199 2 33199 leaf33199 (by decide +kernel))
  apply addEntry (entry 211 2 33211 leaf33211 (by decide +kernel))
  apply addEntry (entry 223 2 33223 leaf33223 (by decide +kernel))
  apply addEntry (entry 227 3 333227 leaf333227 (by decide +kernel))
  apply addEntry (entry 229 1 3229 leaf3229 (by decide +kernel))
  apply addEntry (entry 233 3 333233 leaf333233 (by decide +kernel))
  apply addEntry (entry 239 8 33333333239 leaf33333333239 (by decide +kernel))
  apply addEntry (entry 241 5 33333241 leaf33333241 (by decide +kernel))
  apply addEntry (entry 251 1 3251 leaf3251 (by decide +kernel))
  apply addEntry (entry 257 1 3257 leaf3257 (by decide +kernel))
  apply addEntry (entry 263 4 3333263 leaf3333263 (by decide +kernel))
  apply addEntry (entry 269 3 333269 leaf333269 (by decide +kernel))
  apply addEntry (entry 271 1 3271 leaf3271 (by decide +kernel))
  apply addEntry (entry 277 4 3333277 leaf3333277 (by decide +kernel))
  apply addEntry (entry 281 5 33333281 leaf33333281 (by decide +kernel))
  apply addEntry (entry 283 3 333283 leaf333283 (by decide +kernel))
  apply addEntry (entry 293 6 333333293 leaf333333293 (by decide +kernel))
  apply addEntry (entry 307 1 3307 leaf3307 (by decide +kernel))
  simp

private def group3 : List (ℕ × ℕ) := [(311,2), (313,1), (317,2), (331,1), (337,3), (347,1), (349,2), (353,2), (359,1), (367,3), (373,1), (379,6), (383,3), (389,1), (397,3), (401,4), (409,2), (419,3), (421,8), (431,4)]
private theorem group3_ok : ∀z∈group3,Val z := by
  unfold group3
  apply addEntry (entry 311 2 33311 leaf33311 (by decide +kernel))
  apply addEntry (entry 313 1 3313 leaf3313 (by decide +kernel))
  apply addEntry (entry 317 2 33317 leaf33317 (by decide +kernel))
  apply addEntry (entry 331 1 3331 leaf3331 (by decide +kernel))
  apply addEntry (entry 337 3 333337 leaf333337 (by decide +kernel))
  apply addEntry (entry 347 1 3347 leaf3347 (by decide +kernel))
  apply addEntry (entry 349 2 33349 leaf33349 (by decide +kernel))
  apply addEntry (entry 353 2 33353 leaf33353 (by decide +kernel))
  apply addEntry (entry 359 1 3359 leaf3359 (by decide +kernel))
  apply addEntry (entry 367 3 333367 leaf333367 (by decide +kernel))
  apply addEntry (entry 373 1 3373 leaf3373 (by decide +kernel))
  apply addEntry (entry 379 6 333333379 leaf333333379 (by decide +kernel))
  apply addEntry (entry 383 3 333383 leaf333383 (by decide +kernel))
  apply addEntry (entry 389 1 3389 leaf3389 (by decide +kernel))
  apply addEntry (entry 397 3 333397 leaf333397 (by decide +kernel))
  apply addEntry (entry 401 4 3333401 leaf3333401 (by decide +kernel))
  apply addEntry (entry 409 2 33409 leaf33409 (by decide +kernel))
  apply addEntry (entry 419 3 333419 leaf333419 (by decide +kernel))
  apply addEntry (entry 421 8 33333333421 leaf33333333421 (by decide +kernel))
  apply addEntry (entry 431 4 3333431 leaf3333431 (by decide +kernel))
  simp

private def group4 : List (ℕ × ℕ) := [(433,1), (439,3), (443,34), (449,1), (457,1), (461,1), (463,1), (467,1), (479,2), (487,2), (491,1), (499,1), (503,2), (509,4), (521,2), (523,5), (541,1), (547,1), (557,1), (563,2)]
private theorem group4_ok : ∀z∈group4,Val z := by
  unfold group4
  apply addEntry (entry 433 1 3433 leaf3433 (by decide +kernel))
  apply addEntry (entry 439 3 333439 leaf333439 (by decide +kernel))
  apply addEntry (entry 443 34 3333333333333333333333333333333333443 point_443_0 (by decide +kernel))
  apply addEntry (entry 449 1 3449 leaf3449 (by decide +kernel))
  apply addEntry (entry 457 1 3457 leaf3457 (by decide +kernel))
  apply addEntry (entry 461 1 3461 leaf3461 (by decide +kernel))
  apply addEntry (entry 463 1 3463 leaf3463 (by decide +kernel))
  apply addEntry (entry 467 1 3467 leaf3467 (by decide +kernel))
  apply addEntry (entry 479 2 33479 leaf33479 (by decide +kernel))
  apply addEntry (entry 487 2 33487 leaf33487 (by decide +kernel))
  apply addEntry (entry 491 1 3491 leaf3491 (by decide +kernel))
  apply addEntry (entry 499 1 3499 leaf3499 (by decide +kernel))
  apply addEntry (entry 503 2 33503 leaf33503 (by decide +kernel))
  apply addEntry (entry 509 4 3333509 leaf3333509 (by decide +kernel))
  apply addEntry (entry 521 2 33521 leaf33521 (by decide +kernel))
  apply addEntry (entry 523 5 33333523 leaf33333523 (by decide +kernel))
  apply addEntry (entry 541 1 3541 leaf3541 (by decide +kernel))
  apply addEntry (entry 547 1 3547 leaf3547 (by decide +kernel))
  apply addEntry (entry 557 1 3557 leaf3557 (by decide +kernel))
  apply addEntry (entry 563 2 33563 leaf33563 (by decide +kernel))
  simp

private def group5 : List (ℕ × ℕ) := [(569,2), (571,1), (577,2), (587,2), (593,1), (599,2), (601,2), (607,1), (613,1), (617,1), (619,2), (631,1), (641,2), (643,1), (647,2), (653,4), (659,1), (661,6), (673,1), (677,1)]
private theorem group5_ok : ∀z∈group5,Val z := by
  unfold group5
  apply addEntry (entry 569 2 33569 leaf33569 (by decide +kernel))
  apply addEntry (entry 571 1 3571 leaf3571 (by decide +kernel))
  apply addEntry (entry 577 2 33577 leaf33577 (by decide +kernel))
  apply addEntry (entry 587 2 33587 leaf33587 (by decide +kernel))
  apply addEntry (entry 593 1 3593 leaf3593 (by decide +kernel))
  apply addEntry (entry 599 2 33599 leaf33599 (by decide +kernel))
  apply addEntry (entry 601 2 33601 leaf33601 (by decide +kernel))
  apply addEntry (entry 607 1 3607 leaf3607 (by decide +kernel))
  apply addEntry (entry 613 1 3613 leaf3613 (by decide +kernel))
  apply addEntry (entry 617 1 3617 leaf3617 (by decide +kernel))
  apply addEntry (entry 619 2 33619 leaf33619 (by decide +kernel))
  apply addEntry (entry 631 1 3631 leaf3631 (by decide +kernel))
  apply addEntry (entry 641 2 33641 leaf33641 (by decide +kernel))
  apply addEntry (entry 643 1 3643 leaf3643 (by decide +kernel))
  apply addEntry (entry 647 2 33647 leaf33647 (by decide +kernel))
  apply addEntry (entry 653 4 3333653 leaf3333653 (by decide +kernel))
  apply addEntry (entry 659 1 3659 leaf3659 (by decide +kernel))
  apply addEntry (entry 661 6 333333661 leaf333333661 (by decide +kernel))
  apply addEntry (entry 673 1 3673 leaf3673 (by decide +kernel))
  apply addEntry (entry 677 1 3677 leaf3677 (by decide +kernel))
  simp

private def group6 : List (ℕ × ℕ) := [(683,5), (691,1), (701,1), (709,1), (719,1), (727,1), (733,1), (739,1), (743,14), (751,2), (757,2), (761,1), (769,1), (773,2), (787,3), (797,1), (809,2), (811,2), (821,1), (823,1)]
private theorem group6_ok : ∀z∈group6,Val z := by
  unfold group6
  apply addEntry (entry 683 5 33333683 leaf33333683 (by decide +kernel))
  apply addEntry (entry 691 1 3691 leaf3691 (by decide +kernel))
  apply addEntry (entry 701 1 3701 leaf3701 (by decide +kernel))
  apply addEntry (entry 709 1 3709 leaf3709 (by decide +kernel))
  apply addEntry (entry 719 1 3719 leaf3719 (by decide +kernel))
  apply addEntry (entry 727 1 3727 leaf3727 (by decide +kernel))
  apply addEntry (entry 733 1 3733 leaf3733 (by decide +kernel))
  apply addEntry (entry 739 1 3739 leaf3739 (by decide +kernel))
  apply addEntry (entry 743 14 33333333333333743 leaf33333333333333743 (by decide +kernel))
  apply addEntry (entry 751 2 33751 leaf33751 (by decide +kernel))
  apply addEntry (entry 757 2 33757 leaf33757 (by decide +kernel))
  apply addEntry (entry 761 1 3761 leaf3761 (by decide +kernel))
  apply addEntry (entry 769 1 3769 leaf3769 (by decide +kernel))
  apply addEntry (entry 773 2 33773 leaf33773 (by decide +kernel))
  apply addEntry (entry 787 3 333787 leaf333787 (by decide +kernel))
  apply addEntry (entry 797 1 3797 leaf3797 (by decide +kernel))
  apply addEntry (entry 809 2 33809 leaf33809 (by decide +kernel))
  apply addEntry (entry 811 2 33811 leaf33811 (by decide +kernel))
  apply addEntry (entry 821 1 3821 leaf3821 (by decide +kernel))
  apply addEntry (entry 823 1 3823 leaf3823 (by decide +kernel))
  simp

private def group7 : List (ℕ × ℕ) := [(827,2), (829,2), (839,6), (853,1), (857,2), (859,27), (863,1), (877,1), (881,1), (883,8), (887,5), (907,1), (911,1), (919,1), (929,1), (937,2), (941,2), (947,1), (953,9), (967,1)]
private theorem group7_ok : ∀z∈group7,Val z := by
  unfold group7
  apply addEntry (entry 827 2 33827 leaf33827 (by decide +kernel))
  apply addEntry (entry 829 2 33829 leaf33829 (by decide +kernel))
  apply addEntry (entry 839 6 333333839 leaf333333839 (by decide +kernel))
  apply addEntry (entry 853 1 3853 leaf3853 (by decide +kernel))
  apply addEntry (entry 857 2 33857 leaf33857 (by decide +kernel))
  apply addEntry (entry 859 27 333333333333333333333333333859 point_859_0 (by decide +kernel))
  apply addEntry (entry 863 1 3863 leaf3863 (by decide +kernel))
  apply addEntry (entry 877 1 3877 leaf3877 (by decide +kernel))
  apply addEntry (entry 881 1 3881 leaf3881 (by decide +kernel))
  apply addEntry (entry 883 8 33333333883 leaf33333333883 (by decide +kernel))
  apply addEntry (entry 887 5 33333887 leaf33333887 (by decide +kernel))
  apply addEntry (entry 907 1 3907 leaf3907 (by decide +kernel))
  apply addEntry (entry 911 1 3911 leaf3911 (by decide +kernel))
  apply addEntry (entry 919 1 3919 leaf3919 (by decide +kernel))
  apply addEntry (entry 929 1 3929 leaf3929 (by decide +kernel))
  apply addEntry (entry 937 2 33937 leaf33937 (by decide +kernel))
  apply addEntry (entry 941 2 33941 leaf33941 (by decide +kernel))
  apply addEntry (entry 947 1 3947 leaf3947 (by decide +kernel))
  apply addEntry (entry 953 9 333333333953 leaf333333333953 (by decide +kernel))
  apply addEntry (entry 967 1 3967 leaf3967 (by decide +kernel))
  simp

private def group8 : List (ℕ × ℕ) := [(971,4), (977,4), (983,26), (991,6), (997,2), (1009,4), (1013,1), (1019,1), (1021,9), (1031,2), (1033,1), (1039,1), (1049,4), (1051,1), (1061,4), (1063,1), (1069,1)]
private theorem group8_ok : ∀z∈group8,Val z := by
  unfold group8
  apply addEntry (entry 971 4 3333971 leaf3333971 (by decide +kernel))
  apply addEntry (entry 977 4 3333977 leaf3333977 (by decide +kernel))
  apply addEntry (entry 983 26 33333333333333333333333333983 point_983_0 (by decide +kernel))
  apply addEntry (entry 991 6 333333991 leaf333333991 (by decide +kernel))
  apply addEntry (entry 997 2 33997 leaf33997 (by decide +kernel))
  apply addEntry (entry 1009 4 33331009 leaf33331009 (by decide +kernel))
  apply addEntry (entry 1013 1 31013 leaf31013 (by decide +kernel))
  apply addEntry (entry 1019 1 31019 leaf31019 (by decide +kernel))
  apply addEntry (entry 1021 9 3333333331021 leaf3333333331021 (by decide +kernel))
  apply addEntry (entry 1031 2 331031 leaf331031 (by decide +kernel))
  apply addEntry (entry 1033 1 31033 leaf31033 (by decide +kernel))
  apply addEntry (entry 1039 1 31039 leaf31039 (by decide +kernel))
  apply addEntry (entry 1049 4 33331049 leaf33331049 (by decide +kernel))
  apply addEntry (entry 1051 1 31051 leaf31051 (by decide +kernel))
  apply addEntry (entry 1061 4 33331061 leaf33331061 (by decide +kernel))
  apply addEntry (entry 1063 1 31063 leaf31063 (by decide +kernel))
  apply addEntry (entry 1069 1 31069 leaf31069 (by decide +kernel))
  simp

private def rows := (group0 ++ (group1 ++ (group2 ++ (group3 ++ (group4 ++ (group5 ++ (group6 ++ (group7 ++ group8))))))))
private theorem appendOk {xs ys : List (ℕ × ℕ)} (a : ∀z∈xs,Val z) (b : ∀z∈ys,Val z) : ∀z∈xs++ys,Val z := fun z h => (List.mem_append.mp h).elim (a z) (b z)
set_option maxRecDepth 8192 in
private theorem checked {p : ℕ} (hp : p.Prime) (lo : 7≤p) (hi : p<1080) : ∃ k : ℕ,0<k ∧ (concatThrees k p).Prime := by
  have allRows : ∀z∈rows,Val z := (appendOk group0_ok (appendOk group1_ok (appendOk group2_ok (appendOk group3_ok (appendOk group4_ok (appendOk group5_ok (appendOk group6_ok (appendOk group7_ok group8_ok))))))))
  have cert : covers rows 7 1073=true := by decide +kernel
  obtain ⟨⟨a,k⟩,mem,eq⟩ := prime_in cert hp lo hi
  change a=p at eq
  subst a
  exact ⟨k,allRows _ mem⟩

end ThreesValues

theorem OMA.solution : OMA.R_OeisA242775_conjecture_R1_H2_R1_H1_R1_H1_R1.H1 := fun _ hp lo hi => ThreesValues.checked hp lo hi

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

