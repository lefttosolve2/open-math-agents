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

private theorem leaf2 : Nat.Prime 2 := by norm_num1

private theorem leaf5 : Nat.Prime 5 := by norm_num1

private theorem leaf7 : Nat.Prime 7 := by norm_num1

private theorem leaf347 : Nat.Prime 347 := by norm_num1

private theorem leaf367 : Nat.Prime 367 := by norm_num1

private theorem leaf3 : Nat.Prime 3 := by norm_num1

private theorem leaf11 : Nat.Prime 11 := by norm_num1

private theorem leaf3109 : Nat.Prime 3109 := by norm_num1

private theorem leaf13 : Nat.Prime 13 := by norm_num1

private theorem leaf83 : Nat.Prime 83 := by norm_num1

private theorem leaf4271 : Nat.Prime 4271 := by norm_num1

private theorem leaf17 : Nat.Prime 17 := by norm_num1

private theorem leaf19 : Nat.Prime 19 := by norm_num1

private theorem leaf53 : Nat.Prime 53 := by norm_num1

private theorem leaf113 : Nat.Prime 113 := by norm_num1

private theorem leaf41 : Nat.Prime 41 := by norm_num1

private theorem leaf23 : Nat.Prime 23 := by norm_num1

private theorem leaf59 : Nat.Prime 59 := by norm_num1

private theorem leaf29 : Nat.Prime 29 := by norm_num1

private theorem leaf229 : Nat.Prime 229 := by norm_num1

private theorem leaf3313 : Nat.Prime 3313 := by norm_num1

private theorem leaf43 : Nat.Prime 43 := by norm_num1

private theorem leaf31 : Nat.Prime 31 := by norm_num1

private theorem leaf3457 : Nat.Prime 3457 := by norm_num1

private theorem leaf97 : Nat.Prime 97 := by norm_num1

private theorem leaf107 : Nat.Prime 107 := by norm_num1

private theorem leaf157 : Nat.Prime 157 := by norm_num1

private theorem leaf3613 : Nat.Prime 3613 := by norm_num1

private theorem leaf67 : Nat.Prime 67 := by norm_num1

private theorem leaf3727 : Nat.Prime 3727 := by norm_num1

private theorem leaf89 : Nat.Prime 89 := by norm_num1

private theorem leaf227 : Nat.Prime 227 := by norm_num1

private theorem leaf2833 : Nat.Prime 2833 := by norm_num1

private theorem leaf167 : Nat.Prime 167 := by norm_num1

private theorem leaf863 : Nat.Prime 863 := by norm_num1

private theorem leaf1231 : Nat.Prime 1231 := by norm_num1

private theorem leaf3331087 : Nat.Prime 3331087 :=
  certify _ 3 [2, 3, 11, 41, 1231] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf11 (primes_cons leaf41 (primes_cons leaf1231 primes_nil))))) (by decide +kernel)

private theorem leaf31091 : Nat.Prime 31091 :=
  certify _ 2 [2, 5, 3109] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf3109 primes_nil))) (by decide +kernel)

private theorem leaf3119 : Nat.Prime 3119 := by norm_num1

private theorem leaf3331093 : Nat.Prime 3331093 :=
  certify _ 2 [2, 2, 3, 89, 3119] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf89 (primes_cons leaf3119 primes_nil))))) (by decide +kernel)

private theorem leaf281 : Nat.Prime 281 := by norm_num1

private theorem leaf14827 : Nat.Prime 14827 := by norm_num1

private theorem leaf33331097 : Nat.Prime 33331097 :=
  certify _ 3 [2, 2, 2, 281, 14827] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf281 (primes_cons leaf14827 primes_nil))))) (by decide +kernel)

private theorem leaf103561 : Nat.Prime 103561 :=
  certify _ 21 [2, 2, 2, 3, 5, 863] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf863 primes_nil)))))) (by decide +kernel)

private theorem leaf25741 : Nat.Prime 25741 :=
  certify _ 6 [2, 2, 3, 3, 5, 11, 13] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf11 (primes_cons leaf13 primes_nil))))))) (by decide +kernel)

private theorem leaf4478483017681 : Nat.Prime 4478483017681 :=
  certify _ 17 [2, 2, 2, 2, 3, 5, 7, 25741, 103561] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf25741 (primes_cons leaf103561 primes_nil))))))))) (by decide +kernel)

private theorem leaf9463 : Nat.Prime 9463 := by norm_num1

private theorem leaf37853 : Nat.Prime 37853 :=
  certify _ 2 [2, 2, 9463] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf9463 primes_nil))) (by decide +kernel)

private theorem leaf75707 : Nat.Prime 75707 :=
  certify _ 2 [2, 37853] (primes_cons leaf2 (primes_cons leaf37853 primes_nil)) (by decide +kernel)

private theorem leaf3331109 : Nat.Prime 3331109 :=
  certify _ 2 [2, 2, 11, 75707] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf11 (primes_cons leaf75707 primes_nil)))) (by decide +kernel)

private theorem leaf13997 : Nat.Prime 13997 := by norm_num1

private theorem leaf9489967 : Nat.Prime 9489967 :=
  certify _ 3 [2, 3, 113, 13997] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf113 (primes_cons leaf13997 primes_nil)))) (by decide +kernel)

private theorem leaf237973 : Nat.Prime 237973 :=
  certify _ 6 [2, 2, 3, 7, 2833] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf2833 primes_nil))))) (by decide +kernel)

private theorem leaf3333333333331117 : Nat.Prime 3333333333331117 :=
  certify _ 5 [2, 2, 3, 3, 41, 237973, 9489967] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf41 (primes_cons leaf237973 (primes_cons leaf9489967 primes_nil))))))) (by decide +kernel)

private theorem leaf31123 : Nat.Prime 31123 :=
  certify _ 3 [2, 3, 3, 7, 13, 19] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf13 (primes_cons leaf19 primes_nil)))))) (by decide +kernel)

private theorem leaf4957 : Nat.Prime 4957 := by norm_num1

private theorem leaf138797 : Nat.Prime 138797 :=
  certify _ 2 [2, 2, 7, 4957] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf4957 primes_nil)))) (by decide +kernel)

private theorem leaf3331129 : Nat.Prime 3331129 :=
  certify _ 22 [2, 2, 2, 3, 138797] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf138797 primes_nil))))) (by decide +kernel)

private theorem leaf31151 : Nat.Prime 31151 :=
  certify _ 7 [2, 5, 5, 7, 89] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf89 primes_nil))))) (by decide +kernel)

private theorem leaf31153 : Nat.Prime 31153 :=
  certify _ 10 [2, 2, 2, 2, 3, 11, 59] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf11 (primes_cons leaf59 primes_nil))))))) (by decide +kernel)

private theorem leaf719 : Nat.Prime 719 := by norm_num1

private theorem leaf60397 : Nat.Prime 60397 :=
  certify _ 5 [2, 2, 3, 7, 719] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf719 primes_nil))))) (by decide +kernel)

private theorem leaf1093 : Nat.Prime 1093 := by norm_num1

private theorem leaf5809225049 : Nat.Prime 5809225049 :=
  certify _ 3 [2, 2, 2, 11, 1093, 60397] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf11 (primes_cons leaf1093 (primes_cons leaf60397 primes_nil)))))) (by decide +kernel)

private theorem leaf151 : Nat.Prime 151 := by norm_num1

private theorem leaf33333333331163 : Nat.Prime 33333333331163 :=
  certify _ 2 [2, 19, 151, 5809225049] (primes_cons leaf2 (primes_cons leaf19 (primes_cons leaf151 (primes_cons leaf5809225049 primes_nil)))) (by decide +kernel)

private theorem leaf331171 : Nat.Prime 331171 :=
  certify _ 10 [2, 3, 5, 7, 19, 83] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf19 (primes_cons leaf83 primes_nil)))))) (by decide +kernel)

private theorem leaf1559 : Nat.Prime 1559 := by norm_num1

private theorem leaf31181 : Nat.Prime 31181 :=
  certify _ 2 [2, 2, 5, 1559] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf1559 primes_nil)))) (by decide +kernel)

private theorem leaf461 : Nat.Prime 461 := by norm_num1

private theorem leaf3331187 : Nat.Prime 3331187 :=
  certify _ 2 [2, 461, 3613] (primes_cons leaf2 (primes_cons leaf461 (primes_cons leaf3613 primes_nil))) (by decide +kernel)

private theorem leaf557 : Nat.Prime 557 := by norm_num1

private theorem leaf31193 : Nat.Prime 31193 :=
  certify _ 5 [2, 2, 2, 7, 557] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf557 primes_nil))))) (by decide +kernel)

private theorem leaf33331201 : Nat.Prime 33331201 :=
  certify _ 22 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 7, 31] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf31 primes_nil)))))))))))))))) (by decide +kernel)

private theorem leaf3943 : Nat.Prime 3943 := by norm_num1

private theorem leaf331213 : Nat.Prime 331213 :=
  certify _ 2 [2, 2, 3, 7, 3943] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf3943 primes_nil))))) (by decide +kernel)

private theorem leaf163 : Nat.Prime 163 := by norm_num1

private theorem leaf127 : Nat.Prime 127 := by norm_num1

private theorem leaf331217 : Nat.Prime 331217 :=
  certify _ 3 [2, 2, 2, 2, 127, 163] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf127 (primes_cons leaf163 primes_nil)))))) (by decide +kernel)

private theorem leaf233 : Nat.Prime 233 := by norm_num1

private theorem leaf31223 : Nat.Prime 31223 :=
  certify _ 5 [2, 67, 233] (primes_cons leaf2 (primes_cons leaf67 (primes_cons leaf233 primes_nil))) (by decide +kernel)

private theorem leaf191 : Nat.Prime 191 := by norm_num1

private theorem leaf92456989 : Nat.Prime 92456989 :=
  certify _ 2 [2, 2, 3, 13, 29, 107, 191] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf13 (primes_cons leaf29 (primes_cons leaf107 (primes_cons leaf191 primes_nil))))))) (by decide +kernel)

private theorem leaf32175032173 : Nat.Prime 32175032173 :=
  certify _ 2 [2, 2, 3, 29, 92456989] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf29 (primes_cons leaf92456989 primes_nil))))) (by decide +kernel)

private theorem leaf33333333331229 : Nat.Prime 33333333331229 :=
  certify _ 3 [2, 2, 7, 37, 32175032173] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf37 (primes_cons leaf32175032173 primes_nil))))) (by decide +kernel)

private theorem leaf31231 : Nat.Prime 31231 :=
  certify _ 6 [2, 3, 3, 5, 347] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf347 primes_nil))))) (by decide +kernel)

private theorem leaf137 : Nat.Prime 137 := by norm_num1

private theorem leaf31237 : Nat.Prime 31237 :=
  certify _ 6 [2, 2, 3, 19, 137] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf19 (primes_cons leaf137 primes_nil))))) (by decide +kernel)

private theorem leaf31249 : Nat.Prime 31249 :=
  certify _ 23 [2, 2, 2, 2, 3, 3, 7, 31] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf31 primes_nil)))))))) (by decide +kernel)

private theorem leaf15629 : Nat.Prime 15629 := by norm_num1

private theorem leaf31259 : Nat.Prime 31259 :=
  certify _ 2 [2, 15629] (primes_cons leaf2 (primes_cons leaf15629 primes_nil)) (by decide +kernel)

private theorem leaf1117 : Nat.Prime 1117 := by norm_num1

private theorem leaf31277 : Nat.Prime 31277 :=
  certify _ 2 [2, 2, 7, 1117] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf1117 primes_nil)))) (by decide +kernel)

private theorem leaf33331279 : Nat.Prime 33331279 :=
  certify _ 3 [2, 3, 23, 41, 43, 137] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf23 (primes_cons leaf41 (primes_cons leaf43 (primes_cons leaf137 primes_nil)))))) (by decide +kernel)

private theorem leaf11831 : Nat.Prime 11831 := by norm_num1

private theorem leaf23663 : Nat.Prime 23663 :=
  certify _ 5 [2, 11831] (primes_cons leaf2 (primes_cons leaf11831 primes_nil)) (by decide +kernel)

private theorem leaf331283 : Nat.Prime 331283 :=
  certify _ 2 [2, 7, 23663] (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf23663 primes_nil))) (by decide +kernel)

private theorem leaf1229 : Nat.Prime 1229 := by norm_num1

private theorem leaf8269 : Nat.Prime 8269 := by norm_num1

private theorem leaf4166666411 : Nat.Prime 4166666411 :=
  certify _ 2 [2, 5, 41, 1229, 8269] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf41 (primes_cons leaf1229 (primes_cons leaf8269 primes_nil))))) (by decide +kernel)

private theorem leaf33333331289 : Nat.Prime 33333331289 :=
  certify _ 3 [2, 2, 2, 4166666411] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf4166666411 primes_nil)))) (by decide +kernel)

private theorem leaf5569 : Nat.Prime 5569 := by norm_num1

private theorem leaf879623551 : Nat.Prime 879623551 :=
  certify _ 6 [2, 3, 3, 3, 3, 3, 5, 5, 13, 5569] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf13 (primes_cons leaf5569 primes_nil)))))))))) (by decide +kernel)

private theorem leaf409904574767 : Nat.Prime 409904574767 :=
  certify _ 5 [2, 233, 879623551] (primes_cons leaf2 (primes_cons leaf233 (primes_cons leaf879623551 primes_nil))) (by decide +kernel)

private theorem leaf3279236598137 : Nat.Prime 3279236598137 :=
  certify _ 3 [2, 2, 2, 409904574767] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf409904574767 primes_nil)))) (by decide +kernel)

private theorem leaf216429615477043 : Nat.Prime 216429615477043 :=
  certify _ 2 [2, 3, 11, 3279236598137] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf11 (primes_cons leaf3279236598137 primes_nil)))) (by decide +kernel)

private theorem leaf373357 : Nat.Prime 373357 :=
  certify _ 2 [2, 2, 3, 3, 3, 3457] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3457 primes_nil)))))) (by decide +kernel)

private theorem leaf3333331297 : Nat.Prime 3333331297 :=
  certify _ 10 [2, 2, 2, 2, 2, 3, 3, 31, 373357] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf31 (primes_cons leaf373357 primes_nil))))))))) (by decide +kernel)

private theorem leaf331301 : Nat.Prime 331301 :=
  certify _ 2 [2, 2, 5, 5, 3313] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf3313 primes_nil))))) (by decide +kernel)

private theorem leaf439 : Nat.Prime 439 := by norm_num1

private theorem leaf50047 : Nat.Prime 50047 :=
  certify _ 6 [2, 3, 19, 439] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf19 (primes_cons leaf439 primes_nil)))) (by decide +kernel)

private theorem leaf33331303 : Nat.Prime 33331303 :=
  certify _ 3 [2, 3, 3, 37, 50047] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf37 (primes_cons leaf50047 primes_nil))))) (by decide +kernel)

private theorem leaf1423 : Nat.Prime 1423 := by norm_num1

private theorem leaf31307 : Nat.Prime 31307 :=
  certify _ 2 [2, 11, 1423] (primes_cons leaf2 (primes_cons leaf11 (primes_cons leaf1423 primes_nil))) (by decide +kernel)

private theorem leaf2237 : Nat.Prime 2237 := by norm_num1

private theorem leaf31319 : Nat.Prime 31319 :=
  certify _ 7 [2, 7, 2237] (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf2237 primes_nil))) (by decide +kernel)

private theorem leaf31321 : Nat.Prime 31321 :=
  certify _ 7 [2, 2, 2, 3, 3, 3, 5, 29] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf29 primes_nil)))))))) (by decide +kernel)

private theorem leaf31327 : Nat.Prime 31327 :=
  certify _ 6 [2, 3, 23, 227] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf23 (primes_cons leaf227 primes_nil)))) (by decide +kernel)

private theorem leaf30773 : Nat.Prime 30773 :=
  certify _ 3 [2, 2, 7, 7, 157] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf7 (primes_cons leaf157 primes_nil))))) (by decide +kernel)

private theorem leaf677 : Nat.Prime 677 := by norm_num1

private theorem leaf3333331361 : Nat.Prime 3333331361 :=
  certify _ 3 [2, 2, 2, 2, 2, 5, 677, 30773] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf677 (primes_cons leaf30773 primes_nil)))))))) (by decide +kernel)

private theorem leaf61 : Nat.Prime 61 := by norm_num1

private theorem leaf23669 : Nat.Prime 23669 :=
  certify _ 2 [2, 2, 61, 97] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf61 (primes_cons leaf97 primes_nil)))) (by decide +kernel)

private theorem leaf331367 : Nat.Prime 331367 :=
  certify _ 5 [2, 7, 23669] (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf23669 primes_nil))) (by decide +kernel)

private theorem leaf1931 : Nat.Prime 1931 := by norm_num1

private theorem leaf1069 : Nat.Prime 1069 := by norm_num1

private theorem leaf33333331373 : Nat.Prime 33333331373 :=
  certify _ 2 [2, 2, 11, 367, 1069, 1931] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf11 (primes_cons leaf367 (primes_cons leaf1069 (primes_cons leaf1931 primes_nil)))))) (by decide +kernel)

private theorem leaf3331381 : Nat.Prime 3331381 :=
  certify _ 2 [2, 2, 3, 5, 13, 4271] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf13 (primes_cons leaf4271 primes_nil)))))) (by decide +kernel)

private theorem leaf331399 : Nat.Prime 331399 :=
  certify _ 19 [2, 3, 3, 3, 17, 19, 19] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf17 (primes_cons leaf19 (primes_cons leaf19 primes_nil))))))) (by decide +kernel)

private theorem leaf17351 : Nat.Prime 17351 := by norm_num1

private theorem leaf208213 : Nat.Prime 208213 :=
  certify _ 5 [2, 2, 3, 17351] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf17351 primes_nil)))) (by decide +kernel)

private theorem leaf3331409 : Nat.Prime 3331409 :=
  certify _ 3 [2, 2, 2, 2, 208213] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf208213 primes_nil))))) (by decide +kernel)

private theorem leaf607 : Nat.Prime 607 := by norm_num1

private theorem leaf331423 : Nat.Prime 331423 :=
  certify _ 3 [2, 3, 7, 13, 607] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf13 (primes_cons leaf607 primes_nil))))) (by decide +kernel)

private theorem leaf8753 : Nat.Prime 8753 := by norm_num1

private theorem leaf16665713 : Nat.Prime 16665713 :=
  certify _ 3 [2, 2, 2, 2, 7, 17, 8753] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf17 (primes_cons leaf8753 primes_nil))))))) (by decide +kernel)

private theorem leaf33331427 : Nat.Prime 33331427 :=
  certify _ 2 [2, 16665713] (primes_cons leaf2 (primes_cons leaf16665713 primes_nil)) (by decide +kernel)

private theorem leaf1063 : Nat.Prime 1063 := by norm_num1

private theorem leaf33331429 : Nat.Prime 33331429 :=
  certify _ 2 [2, 2, 3, 3, 13, 67, 1063] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf13 (primes_cons leaf67 (primes_cons leaf1063 primes_nil))))))) (by decide +kernel)

private theorem leaf276931009 : Nat.Prime 276931009 :=
  certify _ 7 [2, 2, 2, 2, 2, 2, 3, 3, 3, 43, 3727] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf43 (primes_cons leaf3727 primes_nil))))))))))) (by decide +kernel)

private theorem leaf71 : Nat.Prime 71 := by norm_num1

private theorem leaf1567 : Nat.Prime 1567 := by norm_num1

private theorem leaf1273670137 : Nat.Prime 1273670137 :=
  certify _ 5 [2, 2, 2, 3, 3, 3, 53, 71, 1567] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf53 (primes_cons leaf71 (primes_cons leaf1567 primes_nil))))))))) (by decide +kernel)

private theorem leaf11813 : Nat.Prime 11813 := by norm_num1

private theorem leaf33333333333333333331433 : Nat.Prime 33333333333333333331433 :=
  certify _ 3 [2, 2, 2, 11813, 276931009, 1273670137] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf11813 (primes_cons leaf276931009 (primes_cons leaf1273670137 primes_nil)))))) (by decide +kernel)

private theorem leaf1055233 : Nat.Prime 1055233 :=
  certify _ 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 229] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf229 primes_nil)))))))))))) (by decide +kernel)

private theorem leaf2677 : Nat.Prime 2677 := by norm_num1

private theorem leaf333333331439 : Nat.Prime 333333331439 :=
  certify _ 11 [2, 59, 2677, 1055233] (primes_cons leaf2 (primes_cons leaf59 (primes_cons leaf2677 (primes_cons leaf1055233 primes_nil)))) (by decide +kernel)

private theorem leaf1493 : Nat.Prime 1493 := by norm_num1

private theorem leaf331447 : Nat.Prime 331447 :=
  certify _ 3 [2, 3, 37, 1493] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf37 (primes_cons leaf1493 primes_nil)))) (by decide +kernel)

private theorem leaf947 : Nat.Prime 947 := by norm_num1

private theorem leaf331451 : Nat.Prime 331451 :=
  certify _ 2 [2, 5, 5, 7, 947] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf947 primes_nil))))) (by decide +kernel)

private theorem leaf1223 : Nat.Prime 1223 := by norm_num1

private theorem leaf3331453 : Nat.Prime 3331453 :=
  certify _ 2 [2, 2, 3, 227, 1223] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf227 (primes_cons leaf1223 primes_nil))))) (by decide +kernel)

private theorem leaf411617 : Nat.Prime 411617 :=
  certify _ 3 [2, 2, 2, 2, 2, 19, 677] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf19 (primes_cons leaf677 primes_nil))))))) (by decide +kernel)

private theorem leaf55156679 : Nat.Prime 55156679 :=
  certify _ 7 [2, 67, 411617] (primes_cons leaf2 (primes_cons leaf67 (primes_cons leaf411617 primes_nil))) (by decide +kernel)

private theorem leaf4441 : Nat.Prime 4441 := by norm_num1

private theorem leaf79939 : Nat.Prime 79939 :=
  certify _ 3 [2, 3, 3, 4441] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf4441 primes_nil)))) (by decide +kernel)

private theorem leaf3357439 : Nat.Prime 3357439 :=
  certify _ 7 [2, 3, 7, 79939] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf79939 primes_nil)))) (by decide +kernel)

private theorem leaf3333333333331459 : Nat.Prime 3333333333331459 :=
  certify _ 2 [2, 3, 3, 3357439, 55156679] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3357439 (primes_cons leaf55156679 primes_nil))))) (by decide +kernel)

private theorem leaf4789 : Nat.Prime 4789 := by norm_num1

private theorem leaf1111049 : Nat.Prime 1111049 :=
  certify _ 3 [2, 2, 2, 29, 4789] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf29 (primes_cons leaf4789 primes_nil))))) (by decide +kernel)

private theorem leaf33331471 : Nat.Prime 33331471 :=
  certify _ 3 [2, 3, 5, 1111049] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf1111049 primes_nil)))) (by decide +kernel)

private theorem leaf787 : Nat.Prime 787 := by norm_num1

private theorem leaf31481 : Nat.Prime 31481 :=
  certify _ 6 [2, 2, 2, 5, 787] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf787 primes_nil))))) (by decide +kernel)

private theorem leaf63127 : Nat.Prime 63127 :=
  certify _ 3 [2, 3, 3, 3, 7, 167] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf167 primes_nil)))))) (by decide +kernel)

private theorem leaf35569 : Nat.Prime 35569 :=
  certify _ 11 [2, 2, 2, 2, 3, 3, 13, 19] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf13 (primes_cons leaf19 primes_nil)))))))) (by decide +kernel)

private theorem leaf240090751 : Nat.Prime 240090751 :=
  certify _ 6 [2, 3, 3, 3, 5, 5, 5, 35569] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf35569 primes_nil)))))))) (by decide +kernel)

private theorem leaf223 : Nat.Prime 223 := by norm_num1

private theorem leaf321241424839 : Nat.Prime 321241424839 :=
  certify _ 6 [2, 3, 223, 240090751] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf223 (primes_cons leaf240090751 primes_nil)))) (by decide +kernel)

private theorem leaf499 : Nat.Prime 499 := by norm_num1

private theorem leaf3333333333333333333331483 : Nat.Prime 3333333333333333333331483 :=
  certify _ 3 [2, 3, 7, 11, 23, 31, 499, 63127, 321241424839] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf11 (primes_cons leaf23 (primes_cons leaf31 (primes_cons leaf499 (primes_cons leaf63127 (primes_cons leaf321241424839 primes_nil))))))))) (by decide +kernel)

private theorem leaf9203 : Nat.Prime 9203 := by norm_num1

private theorem leaf181 : Nat.Prime 181 := by norm_num1

private theorem leaf3331487 : Nat.Prime 3331487 :=
  certify _ 5 [2, 181, 9203] (primes_cons leaf2 (primes_cons leaf181 (primes_cons leaf9203 primes_nil))) (by decide +kernel)

private theorem leaf31489 : Nat.Prime 31489 :=
  certify _ 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 41] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf41 primes_nil)))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1103_17 : Nat.Prime 106387654232320828525663 := by
  apply elementary_prime_step 29801832998701149030243 (a := 0) (b := 102525195130580854120802)
    (x := 555220433109550064247) (y := 55069200027680041472215) (dinv := 27255360215982856683705) leaf4478483017681
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1103_16 : Nat.Prime 636413607309098150092802852461 := by
  apply elementary_prime_step 3510684249601844974749429554 (a := 0) (b := 172370750745731346915966009078)
    (x := 553633910758548079235494916764) (y := 554877818484513423015727429911) (dinv := 446185286687874683243137086879) point_1103_17
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1103_15 : Nat.Prime 83743352585928049684345161749459595757 := by
  apply elementary_prime_step 36624392135285574478015313268370395153 (a := 0) (b := 39299967563245055839274002384168120739)
    (x := 47864134573610417803314172508387981339) (y := 55188841730915006351074340246530454321) (dinv := 58930507375282701629724373082953048866) point_1103_16
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1103_14 : Nat.Prime 3468408148280282001430296145388919054032978539 := by
  apply elementary_prime_step 1549533470663371317384046169436229394185488065 (a := 0) (b := 3468408148280282001430296145388919054032978538)
    (x := 319572242741504340815947276383991633743124661) (y := 596171819553852560286736680579686060871090278) (dinv := 1798433854663849926667560964275735805794877761) point_1103_15
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1103_13 : Nat.Prime 40659857376005290359079241381438112306826294201618061 := by
  apply elementary_prime_step 38424847109198423593343531362708244539044787647687184 (a := 2352859840512) (b := 39435444167284305379663075936868322767554923223630861)
    (x := 19285420362051663414494546390311349903131845191792338) (y := 33987170649112389477980670450046936610806146575208603) (dinv := 8930148727403556965031640327312059566447355569873057) point_1103_14
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1103_12 : Nat.Prime 23039298284252757702616865939957168431425596278309319473939 := by
  apply elementary_prime_step 17590230114991397950746403296718294890366630220091311204244 (a := 23039298284252757702616865939957168431425596275956459633427) (b := 1390483697106419712)
    (x := 12497963516906178173564896600190350973639388056736531769329) (y := 19855491801529053534492217438453707149374443398968468511410) (dinv := 17345544801217060565865653538569427281793428324698830457591) point_1103_13
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1103_11 : Nat.Prime 92157193137011030810467463759669649696774844459785100241731 := by
  apply elementary_prime_step 37071462015180078790479376660346883983298299228395214364567 (a := 0) (b := 92157193137011030810467463759669649696774844459785100241730)
    (x := 31848370726126453957503360147923450549452392916860825150295) (y := 28437056088314184819243604869507791755718855908360873318886) (dinv := 37545523129893382922783040790976523950537899594727263061446) point_1103_12
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1103_10 : Nat.Prime 2299598440347836251813594623195024518639411656340565179860148323 := by
  apply elementary_prime_step 2186957878895794054699388015250305108412528160214577049636610434 (a := 2299598440347836251813594623195024518639411656340562827000307811) (b := 2299598440347836251813594623195024518639411654950081482753728611)
    (x := 729448469648559965373690321076014701860913678921614621057928213) (y := 640556980062921010405622861020302957317205438026598434201265335) (dinv := 1416098545587584932742013584257551116948403854308206720671318404) point_1103_11
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1103_9 : Nat.Prime 994448044163527945858167219584905732998923360397598004359177342147819445257 := by
  apply elementary_prime_step 758508830125229653239900582848419720748887944533456177015769367438688511096 (a := 0) (b := 556117569128637208194784800187308813600418498730943307165021126612038351534)
    (x := 701648231826419009836714446454027933870233794644583276068111928579404024530) (y := 739088905243480016061777278654266206238263050751700509595042226855584480356) (dinv := 111597782179249749256315578658854470679951189733761148269172030303056226125) point_1103_10
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1103_8 : Nat.Prime 1282712676517386445635857584194860697446184690641659206905759303800896465329663411 := by
  apply elementary_prime_step 931392607470633047875737421609343872071556933856830273295597213921134894613236502 (a := 1282712676517386445635857584194860697446184690641659206905759303800896465179135411) (b := 629407744000)
    (x := 997559487125429138310099175700291004858760822947908146643947018350127283469121514) (y := 633354344386642669800465122079123755830640944442150502099029863064051290032018403) (dinv := 127458489114545702832423179573532543459975847930813371202550183024454127389880842) point_1103_9
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1103_7 : Nat.Prime 4397139055101600735639719798619982470845516948278475831034548391363237719093624812921 := by
  apply elementary_prime_step 608419642833412191993147749384479279471941749515967379750972634496730579643072083629 (a := 4397139055101600735639719798619982470845516948278475831034548391363237719093474284921) (b := 629407744000)
    (x := 2728759976279784115134073808341995859468979553798015196231784051780875561481906195935) (y := 993349058690362323585624819246185751428719351819672367591602925494342104291062407852) (dinv := 3191243064303077743966673618976017529655771819738995643611354207444066359559093747614) point_1103_8
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1103_6 : Nat.Prime 5311225116154231699765976029796701666849824705372368625971092453302501459574836091349960321 := by
  apply elementary_prime_step 4183619923166350350660126312548582588082659153411875634383095279845999782700196063481862502 (a := 948236520724455862288385258952496708132126518625081013699888875829054347987943709749082630) (b := 0)
    (x := 147068681109797291443554155571692732161270446143817011407831234797347478591606063463946654) (y := 11937440988138854743384632475895476074858038308519251908445846942151124909330626877958453) (dinv := 2244107884217996778568706754213024391598079256079164467304592226937222925962473634309463201) point_1103_7
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1103_5 : Nat.Prime 2776277994684867567541459436956596489572183510277107566427828455681015412920504871076430993449539777 := by
  apply elementary_prime_step 840643015822952883003371356109963624315224939908264366909413930654803314437053299757032182252250912 (a := 130870811327217284156712487768463441311297866922312087602453717883949086863745013852802328875051437) (b := 0)
    (x := 1530064246647223522522877132074764548740587928446203019393486682546758599827504782542412489619719147) (y := 2228902894781512804075442754864103798704410643491299494203643481741861871571960918856263434307838963) (dinv := 1929498323472840265408604383186909043963434300463931703451474748982010603349350040391015935101965693) point_1103_6
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1103_4 : Nat.Prime 1643556572853441599984543986678305121826732638084049092248213483220065352851292418633755512845154799279 := by
  apply elementary_prime_step 299228747968943348319064465767986898909779963399060547356516804023280246927275828730168985186600772810 (a := 1643556572853441599984543986678305121826732638084049092248213483220065352851292418633755512845103131404) (b := 175774110750)
    (x := 534616526512406040923906803265353214486072053634046792301214624254664211568385571842726561910508732838) (y := 634101380817813937943324644694358346695536541950487720192187370851640764891640901126597281303432112867) (dinv := 589017225519757504567997164505586468178265323288988869747736007240784698748038042033516455436386638459) point_1103_5
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1103_3 : Nat.Prime 46624128947680447153060747341590710894385646380287372372871258454913117159534897516925765333413475220041188857465271 := by
  apply elementary_prime_step 25706839509827256922135996820474036062800643376468568865049017577289222818404569137605339770259105650468491924606425 (a := 46624128947680447153060747341590710894385646380287372372871258454913117159534897516925765333413475220041188805797396) (b := 46624128947680447153060747341590710894385646380287372372871258454913117159534897516925765333413475220041013083354521)
    (x := 9324900376410889271521415499736725409219628966278442356342627743715867949255215472693290787188706832927580111591470) (y := 45996276777525900781291867126406107098359582057758967234088028030405244558095885770812917299911304495331795531693192) (dinv := 20532734862610122290280885757360407453401456276557165000964248685027675356070035006627739151045677886920137103670782) point_1103_4
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1103_2 : Nat.Prime 244051203113859062577852333793321040962334894480069412066984831339153232295173614864116564072124699306713314668775578951434251331201 := by
  apply elementary_prime_step 29688630655159276956000059892267381315336096700515382965441552153497643810171204956610772263673042319615858923084348003996939894655 (a := 224311012099960667604934431978714126896254120917405092502751316901711672854837405115095246619944597060910152423097024173629345400362) (b := 54076755276125202828014891227215631200343546280319870605483754779263235567635865555116123798718479044168484900135213566218868643972)
    (x := 194891295787908226596138653988131755295227708803225214640931740512834612159738892217758186170896426852001342374956993853367420318011) (y := 62627197404663741530459489058701729655937568015590034955882421650055436883779456778603681423252966204493848689085644811259883094816) (dinv := 104898802365291538771405016933897176073432531881798701569316272644644345194877359661378987797400874485374672665436231931200309070202) point_1103_3
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1103_1 : Nat.Prime 208907829865463357566641597727082811063758669674939416729339015626305775793893921100087027704315857463671321005579052236842703414605839 := by
  apply elementary_prime_step 51281569483245474126602723072522711007131680136110541021880691672380216137204301326612199892820487185991859550046993760323561935271815 (a := 208907829865463357566641597727082811063758669674939416729339015626305775793893921100087027704315857463671321005579052236842703362937964) (b := 208907829865463357566641597727082811063758669674939416729339015626305775793893921100087027704315857463671321005579052236842527640495089)
    (x := 112686654504962909274212011930118947362683047792317625710321194419687473924660074668799890052501653985350618765517249764778431209515314) (y := 151535782743483240618614546850241721180298895156233743097265030730079333560479178032205724720421002637283939610690285089962060719788521) (dinv := 178434289781278752725037341984112929754427877030333809505413633628390851191325430037229713994694243975527466255560172121424981034530381) point_1103_2
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1103_0 : Nat.Prime 3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333331103 := by
  apply elementary_prime_step 1732328392646865303679898809911052832611454112781429383636440237154729289322505233267212996644927002508944284820288748858546353416125222284 (a := 3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333268331621351276238163103) (b := 3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333326954587338282917692804429075795103)
    (x := 1114120987691247714907867568347845151105148056433731149661176141934318265384351021193979758160819653632444855575855936728097189332705337068) (y := 2425971915041330692217223121615830978159457721761828845906475517781528422827700867903142949557286812392993227733699092577568562295478503671) (dinv := 1800179972665804764138286160835839815417619637915559142470314119457478771794536696796038579309399308275374445886674285578470578484010614174) point_1103_1
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1291_4 : Nat.Prime 1249217069226241191665381839 := by
  apply elementary_prime_step 543243448098151503733602278 (a := 0) (b := 183397361544918170987084057)
    (x := 399711552228468273795227692) (y := 988199010330580376977158275) (dinv := 1032036814753712089774665249) leaf216429615477043
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1291_3 : Nat.Prime 19624539321714628318247304195186733 := by
  apply elementary_prime_step 4503647966751197371262949064977328 (a := 0) (b := 12754288979716294178715807723241041)
    (x := 8958365998409476988895952575765929) (y := 18343070800956942667306007604414351) (dinv := 16951755986905331004380253761308691) point_1291_4
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1291_2 : Nat.Prime 18823948375276403328363209112482679030796707247 := by
  apply elementary_prime_step 15014523984559735963507337643306809720072245123 (a := 0) (b := 1)
    (x := 8604572624086269674374925140359250200954055520) (y := 6791362314236404140989437946288192351238319606) (dinv := 11852115643692550243784242774526131241612741600) point_1291_3
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1291_1 : Nat.Prime 953470633104500381388253242571719811682919337635619 := by
  apply elementary_prime_step 418215927402120417491690154428622650355734570056760 (a := 0) (b := 1)
    (x := 170609794576693572030240509451538699663796305532466) (y := 543170517378402379567259754736810132592032541386075) (dinv := 282509817216148261152075034836065129387531655595739) point_1291_2
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1291_0 : Nat.Prime 3333333333333333333333333333333333333333333333333331291 := by
  apply elementary_prime_step 2015092421922388237553744329029515695826861485108538054 (a := 2300313572458032733607463238421456555203624323342742386) (b := 2568601872229285836151489920977201543754865765661764986)
    (x := 1364578347912512619314489885704583066487713631568094468) (y := 991224215767163498086747685606163502857840462246014047) (dinv := 1006448813848711588470615865549465225410928222186260843) point_1291_1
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

private def group0 : List (ℕ × ℕ) := [(1087,3), (1091,1), (1093,3), (1097,4), (1103,135), (1109,3), (1117,12), (1123,1), (1129,3), (1151,1), (1153,1), (1163,10), (1171,2), (1181,1), (1187,3), (1193,1), (1201,4), (1213,2), (1217,2), (1223,1)]
private theorem group0_ok : ∀z∈group0,Val z := by
  unfold group0
  apply addEntry (entry 1087 3 3331087 leaf3331087 (by decide +kernel))
  apply addEntry (entry 1091 1 31091 leaf31091 (by decide +kernel))
  apply addEntry (entry 1093 3 3331093 leaf3331093 (by decide +kernel))
  apply addEntry (entry 1097 4 33331097 leaf33331097 (by decide +kernel))
  apply addEntry (entry 1103 135 3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333331103 point_1103_0 (by decide +kernel))
  apply addEntry (entry 1109 3 3331109 leaf3331109 (by decide +kernel))
  apply addEntry (entry 1117 12 3333333333331117 leaf3333333333331117 (by decide +kernel))
  apply addEntry (entry 1123 1 31123 leaf31123 (by decide +kernel))
  apply addEntry (entry 1129 3 3331129 leaf3331129 (by decide +kernel))
  apply addEntry (entry 1151 1 31151 leaf31151 (by decide +kernel))
  apply addEntry (entry 1153 1 31153 leaf31153 (by decide +kernel))
  apply addEntry (entry 1163 10 33333333331163 leaf33333333331163 (by decide +kernel))
  apply addEntry (entry 1171 2 331171 leaf331171 (by decide +kernel))
  apply addEntry (entry 1181 1 31181 leaf31181 (by decide +kernel))
  apply addEntry (entry 1187 3 3331187 leaf3331187 (by decide +kernel))
  apply addEntry (entry 1193 1 31193 leaf31193 (by decide +kernel))
  apply addEntry (entry 1201 4 33331201 leaf33331201 (by decide +kernel))
  apply addEntry (entry 1213 2 331213 leaf331213 (by decide +kernel))
  apply addEntry (entry 1217 2 331217 leaf331217 (by decide +kernel))
  apply addEntry (entry 1223 1 31223 leaf31223 (by decide +kernel))
  simp

private def group1 : List (ℕ × ℕ) := [(1229,10), (1231,1), (1237,1), (1249,1), (1259,1), (1277,1), (1279,4), (1283,2), (1289,7), (1291,51), (1297,6), (1301,2), (1303,4), (1307,1), (1319,1), (1321,1), (1327,1), (1361,6), (1367,2), (1373,7)]
private theorem group1_ok : ∀z∈group1,Val z := by
  unfold group1
  apply addEntry (entry 1229 10 33333333331229 leaf33333333331229 (by decide +kernel))
  apply addEntry (entry 1231 1 31231 leaf31231 (by decide +kernel))
  apply addEntry (entry 1237 1 31237 leaf31237 (by decide +kernel))
  apply addEntry (entry 1249 1 31249 leaf31249 (by decide +kernel))
  apply addEntry (entry 1259 1 31259 leaf31259 (by decide +kernel))
  apply addEntry (entry 1277 1 31277 leaf31277 (by decide +kernel))
  apply addEntry (entry 1279 4 33331279 leaf33331279 (by decide +kernel))
  apply addEntry (entry 1283 2 331283 leaf331283 (by decide +kernel))
  apply addEntry (entry 1289 7 33333331289 leaf33333331289 (by decide +kernel))
  apply addEntry (entry 1291 51 3333333333333333333333333333333333333333333333333331291 point_1291_0 (by decide +kernel))
  apply addEntry (entry 1297 6 3333331297 leaf3333331297 (by decide +kernel))
  apply addEntry (entry 1301 2 331301 leaf331301 (by decide +kernel))
  apply addEntry (entry 1303 4 33331303 leaf33331303 (by decide +kernel))
  apply addEntry (entry 1307 1 31307 leaf31307 (by decide +kernel))
  apply addEntry (entry 1319 1 31319 leaf31319 (by decide +kernel))
  apply addEntry (entry 1321 1 31321 leaf31321 (by decide +kernel))
  apply addEntry (entry 1327 1 31327 leaf31327 (by decide +kernel))
  apply addEntry (entry 1361 6 3333331361 leaf3333331361 (by decide +kernel))
  apply addEntry (entry 1367 2 331367 leaf331367 (by decide +kernel))
  apply addEntry (entry 1373 7 33333331373 leaf33333331373 (by decide +kernel))
  simp

private def group2 : List (ℕ × ℕ) := [(1381,3), (1399,2), (1409,3), (1423,2), (1427,4), (1429,4), (1433,19), (1439,8), (1447,2), (1451,2), (1453,3), (1459,12), (1471,4), (1481,1), (1483,21), (1487,3), (1489,1)]
private theorem group2_ok : ∀z∈group2,Val z := by
  unfold group2
  apply addEntry (entry 1381 3 3331381 leaf3331381 (by decide +kernel))
  apply addEntry (entry 1399 2 331399 leaf331399 (by decide +kernel))
  apply addEntry (entry 1409 3 3331409 leaf3331409 (by decide +kernel))
  apply addEntry (entry 1423 2 331423 leaf331423 (by decide +kernel))
  apply addEntry (entry 1427 4 33331427 leaf33331427 (by decide +kernel))
  apply addEntry (entry 1429 4 33331429 leaf33331429 (by decide +kernel))
  apply addEntry (entry 1433 19 33333333333333333331433 leaf33333333333333333331433 (by decide +kernel))
  apply addEntry (entry 1439 8 333333331439 leaf333333331439 (by decide +kernel))
  apply addEntry (entry 1447 2 331447 leaf331447 (by decide +kernel))
  apply addEntry (entry 1451 2 331451 leaf331451 (by decide +kernel))
  apply addEntry (entry 1453 3 3331453 leaf3331453 (by decide +kernel))
  apply addEntry (entry 1459 12 3333333333331459 leaf3333333333331459 (by decide +kernel))
  apply addEntry (entry 1471 4 33331471 leaf33331471 (by decide +kernel))
  apply addEntry (entry 1481 1 31481 leaf31481 (by decide +kernel))
  apply addEntry (entry 1483 21 3333333333333333333331483 leaf3333333333333333333331483 (by decide +kernel))
  apply addEntry (entry 1487 3 3331487 leaf3331487 (by decide +kernel))
  apply addEntry (entry 1489 1 31489 leaf31489 (by decide +kernel))
  simp

private def rows := (group0 ++ (group1 ++ group2))
private theorem appendOk {xs ys : List (ℕ × ℕ)} (a : ∀z∈xs,Val z) (b : ∀z∈ys,Val z) : ∀z∈xs++ys,Val z := fun z h => (List.mem_append.mp h).elim (a z) (b z)
set_option maxRecDepth 8192 in
private theorem checked {p : ℕ} (hp : p.Prime) (lo : 1080≤p) (hi : p<1493) : ∃ k : ℕ,0<k ∧ (concatThrees k p).Prime := by
  have allRows : ∀z∈rows,Val z := (appendOk group0_ok (appendOk group1_ok group2_ok))
  have cert : covers rows 1080 413=true := by decide +kernel
  obtain ⟨⟨a,k⟩,mem,eq⟩ := prime_in cert hp lo hi
  change a=p at eq
  subst a
  exact ⟨k,allRows _ mem⟩

end ThreesValues

theorem OMA.solution : OMA.R_OeisA242775_conjecture_R1_H2_R1_H1_R1_H1_R1.H2 := fun _ hp lo hi => ThreesValues.checked hp lo hi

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

