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

private theorem leaf337 : Nat.Prime 337 := by norm_num1

private theorem leaf2 : Nat.Prime 2 := by norm_num1

private theorem leaf5 : Nat.Prime 5 := by norm_num1

private theorem leaf7 : Nat.Prime 7 := by norm_num1

private theorem leaf389 : Nat.Prime 389 := by norm_num1

private theorem leaf3 : Nat.Prime 3 := by norm_num1

private theorem leaf11 : Nat.Prime 11 := by norm_num1

private theorem leaf13 : Nat.Prime 13 := by norm_num1

private theorem leaf83 : Nat.Prime 83 := by norm_num1

private theorem leaf17 : Nat.Prime 17 := by norm_num1

private theorem leaf19 : Nat.Prime 19 := by norm_num1

private theorem leaf53 : Nat.Prime 53 := by norm_num1

private theorem leaf41 : Nat.Prime 41 := by norm_num1

private theorem leaf23 : Nat.Prime 23 := by norm_num1

private theorem leaf59 : Nat.Prime 59 := by norm_num1

private theorem leaf29 : Nat.Prime 29 := by norm_num1

private theorem leaf229 : Nat.Prime 229 := by norm_num1

private theorem leaf263 : Nat.Prime 263 := by norm_num1

private theorem leaf131 : Nat.Prime 131 := by norm_num1

private theorem leaf43 : Nat.Prime 43 := by norm_num1

private theorem leaf47 : Nat.Prime 47 := by norm_num1

private theorem leaf31 : Nat.Prime 31 := by norm_num1

private theorem leaf3457 : Nat.Prime 3457 := by norm_num1

private theorem leaf97 : Nat.Prime 97 := by norm_num1

private theorem leaf157 : Nat.Prime 157 := by norm_num1

private theorem leaf431 : Nat.Prime 431 := by norm_num1

private theorem leaf67 : Nat.Prime 67 := by norm_num1

private theorem leaf89 : Nat.Prime 89 := by norm_num1

private theorem leaf73 : Nat.Prime 73 := by norm_num1

private theorem leaf751 : Nat.Prime 751 := by norm_num1

private theorem leaf3919 : Nat.Prime 3919 := by norm_num1

private theorem leaf3947 : Nat.Prime 3947 := by norm_num1

private theorem leaf601 : Nat.Prime 601 := by norm_num1

private theorem leaf109 : Nat.Prime 109 := by norm_num1

private theorem leaf79 : Nat.Prime 79 := by norm_num1

private theorem leaf167 : Nat.Prime 167 := by norm_num1

private theorem leaf151 : Nat.Prime 151 := by norm_num1

private theorem leaf163 : Nat.Prime 163 := by norm_num1

private theorem leaf191 : Nat.Prime 191 := by norm_num1

private theorem leaf137 : Nat.Prime 137 := by norm_num1

private theorem leaf677 : Nat.Prime 677 := by norm_num1

private theorem leaf61 : Nat.Prime 61 := by norm_num1

private theorem leaf1063 : Nat.Prime 1063 := by norm_num1

private theorem leaf71 : Nat.Prime 71 := by norm_num1

private theorem leaf787 : Nat.Prime 787 := by norm_num1

private theorem leaf223 : Nat.Prime 223 := by norm_num1

private theorem leaf181 : Nat.Prime 181 := by norm_num1

private theorem leaf462221 : Nat.Prime 462221 :=
  certify _ 3 [2, 2, 5, 11, 11, 191] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf11 (primes_cons leaf11 (primes_cons leaf191 primes_nil)))))) (by decide +kernel)

private theorem leaf101363216417 : Nat.Prime 101363216417 :=
  certify _ 5 [2, 2, 2, 2, 2, 7, 11, 89, 462221] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf11 (primes_cons leaf89 (primes_cons leaf462221 primes_nil))))))))) (by decide +kernel)

private theorem leaf248137153788817 : Nat.Prime 248137153788817 :=
  certify _ 5 [2, 2, 2, 2, 3, 3, 17, 101363216417] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf17 (primes_cons leaf101363216417 primes_nil)))))))) (by decide +kernel)

private theorem leaf797 : Nat.Prime 797 := by norm_num1

private theorem leaf87671 : Nat.Prime 87671 :=
  certify _ 11 [2, 5, 11, 797] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf11 (primes_cons leaf797 primes_nil)))) (by decide +kernel)

private theorem leaf3331499 : Nat.Prime 3331499 :=
  certify _ 2 [2, 19, 87671] (primes_cons leaf2 (primes_cons leaf19 (primes_cons leaf87671 primes_nil))) (by decide +kernel)

private theorem leaf31511 : Nat.Prime 31511 :=
  certify _ 7 [2, 5, 23, 137] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf23 (primes_cons leaf137 primes_nil)))) (by decide +kernel)

private theorem leaf7207 : Nat.Prime 7207 := by norm_num1

private theorem leaf331523 : Nat.Prime 331523 :=
  certify _ 2 [2, 23, 7207] (primes_cons leaf2 (primes_cons leaf23 (primes_cons leaf7207 primes_nil))) (by decide +kernel)

private theorem leaf1051 : Nat.Prime 1051 := by norm_num1

private theorem leaf31531 : Nat.Prime 31531 :=
  certify _ 2 [2, 3, 5, 1051] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf1051 primes_nil)))) (by decide +kernel)

private theorem leaf31543 : Nat.Prime 31543 :=
  certify _ 3 [2, 3, 7, 751] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf751 primes_nil)))) (by decide +kernel)

private theorem leaf331549 : Nat.Prime 331549 :=
  certify _ 14 [2, 2, 3, 7, 3947] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf3947 primes_nil))))) (by decide +kernel)

private theorem leaf331553 : Nat.Prime 331553 :=
  certify _ 3 [2, 2, 2, 2, 2, 13, 797] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf13 (primes_cons leaf797 primes_nil))))))) (by decide +kernel)

private theorem leaf1241243 : Nat.Prime 1241243 :=
  certify _ 2 [2, 59, 67, 157] (primes_cons leaf2 (primes_cons leaf59 (primes_cons leaf67 (primes_cons leaf157 primes_nil)))) (by decide +kernel)

private theorem leaf52132207 : Nat.Prime 52132207 :=
  certify _ 3 [2, 3, 7, 1241243] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf1241243 primes_nil)))) (by decide +kernel)

private theorem leaf139 : Nat.Prime 139 := by norm_num1

private theorem leaf333333331559 : Nat.Prime 333333331559 :=
  certify _ 7 [2, 23, 139, 52132207] (primes_cons leaf2 (primes_cons leaf23 (primes_cons leaf139 (primes_cons leaf52132207 primes_nil)))) (by decide +kernel)

private theorem leaf5261 : Nat.Prime 5261 := by norm_num1

private theorem leaf31567 : Nat.Prime 31567 :=
  certify _ 6 [2, 3, 5261] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5261 primes_nil))) (by decide +kernel)

private theorem leaf17971 : Nat.Prime 17971 := by norm_num1

private theorem leaf8841733 : Nat.Prime 8841733 :=
  certify _ 2 [2, 2, 3, 41, 17971] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf41 (primes_cons leaf17971 primes_nil))))) (by decide +kernel)

private theorem leaf683 : Nat.Prime 683 := by norm_num1

private theorem leaf315547 : Nat.Prime 315547 :=
  certify _ 3 [2, 3, 7, 11, 683] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf11 (primes_cons leaf683 primes_nil))))) (by decide +kernel)

private theorem leaf333333333333333331571 : Nat.Prime 333333333333333331571 :=
  certify _ 6 [2, 5, 11, 13, 29, 43, 67, 315547, 8841733] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf11 (primes_cons leaf13 (primes_cons leaf29 (primes_cons leaf43 (primes_cons leaf67 (primes_cons leaf315547 (primes_cons leaf8841733 primes_nil))))))))) (by decide +kernel)

private theorem leaf331579 : Nat.Prime 331579 :=
  certify _ 2 [2, 3, 3, 13, 13, 109] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf13 (primes_cons leaf13 (primes_cons leaf109 primes_nil)))))) (by decide +kernel)

private theorem leaf15791 : Nat.Prime 15791 := by norm_num1

private theorem leaf31583 : Nat.Prime 31583 :=
  certify _ 5 [2, 15791] (primes_cons leaf2 (primes_cons leaf15791 primes_nil)) (by decide +kernel)

private theorem leaf46819 : Nat.Prime 46819 :=
  certify _ 2 [2, 3, 3, 3, 3, 17, 17] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf17 (primes_cons leaf17 primes_nil))))))) (by decide +kernel)

private theorem leaf12079303 : Nat.Prime 12079303 :=
  certify _ 5 [2, 3, 43, 46819] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf43 (primes_cons leaf46819 primes_nil)))) (by decide +kernel)

private theorem leaf8600463737 : Nat.Prime 8600463737 :=
  certify _ 3 [2, 2, 2, 89, 12079303] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf89 (primes_cons leaf12079303 primes_nil))))) (by decide +kernel)

private theorem leaf769 : Nat.Prime 769 := by norm_num1

private theorem leaf39682539682519 : Nat.Prime 39682539682519 :=
  certify _ 3 [2, 3, 769, 8600463737] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf769 (primes_cons leaf8600463737 primes_nil)))) (by decide +kernel)

private theorem leaf3333333333331597 : Nat.Prime 3333333333331597 :=
  certify _ 2 [2, 2, 3, 7, 39682539682519] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf39682539682519 primes_nil))))) (by decide +kernel)

private theorem leaf31601 : Nat.Prime 31601 :=
  certify _ 3 [2, 2, 2, 2, 5, 5, 79] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf79 primes_nil))))))) (by decide +kernel)

private theorem leaf15803 : Nat.Prime 15803 := by norm_num1

private theorem leaf31607 : Nat.Prime 31607 :=
  certify _ 5 [2, 15803] (primes_cons leaf2 (primes_cons leaf15803 primes_nil)) (by decide +kernel)

private theorem leaf331609 : Nat.Prime 331609 :=
  certify _ 7 [2, 2, 2, 3, 41, 337] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf41 (primes_cons leaf337 primes_nil)))))) (by decide +kernel)

private theorem leaf82903 : Nat.Prime 82903 :=
  certify _ 3 [2, 3, 41, 337] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf41 (primes_cons leaf337 primes_nil)))) (by decide +kernel)

private theorem leaf331613 : Nat.Prime 331613 :=
  certify _ 2 [2, 2, 82903] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf82903 primes_nil))) (by decide +kernel)

private theorem leaf43189 : Nat.Prime 43189 :=
  certify _ 2 [2, 2, 3, 59, 61] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf59 (primes_cons leaf61 primes_nil))))) (by decide +kernel)

private theorem leaf1468427 : Nat.Prime 1468427 :=
  certify _ 2 [2, 17, 43189] (primes_cons leaf2 (primes_cons leaf17 (primes_cons leaf43189 primes_nil))) (by decide +kernel)

private theorem leaf7243 : Nat.Prime 7243 := by norm_num1

private theorem leaf3998551 : Nat.Prime 3998551 :=
  certify _ 13 [2, 3, 5, 5, 19, 23, 61] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf19 (primes_cons leaf23 (primes_cons leaf61 primes_nil))))))) (by decide +kernel)

private theorem leaf333333333333333331619 : Nat.Prime 333333333333333331619 :=
  certify _ 2 [2, 3919, 7243, 1468427, 3998551] (primes_cons leaf2 (primes_cons leaf3919 (primes_cons leaf7243 (primes_cons leaf1468427 (primes_cons leaf3998551 primes_nil))))) (by decide +kernel)

private theorem leaf3331621 : Nat.Prime 3331621 :=
  certify _ 2 [2, 2, 3, 3, 5, 83, 223] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf83 (primes_cons leaf223 primes_nil))))))) (by decide +kernel)

private theorem leaf251 : Nat.Prime 251 := by norm_num1

private theorem leaf31627 : Nat.Prime 31627 :=
  certify _ 3 [2, 3, 3, 7, 251] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf251 primes_nil))))) (by decide +kernel)

private theorem leaf1166849 : Nat.Prime 1166849 :=
  certify _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 43, 53] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf43 (primes_cons leaf53 primes_nil))))))))))) (by decide +kernel)

private theorem leaf617944560817 : Nat.Prime 617944560817 :=
  certify _ 5 [2, 2, 2, 2, 3, 11, 17, 59, 1166849] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf11 (primes_cons leaf17 (primes_cons leaf59 (primes_cons leaf1166849 primes_nil))))))))) (by decide +kernel)

private theorem leaf23488072756654171 : Nat.Prime 23488072756654171 :=
  certify _ 3 [2, 3, 5, 7, 181, 617944560817] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf181 (primes_cons leaf617944560817 primes_nil)))))) (by decide +kernel)

private theorem leaf2087 : Nat.Prime 2087 := by norm_num1

private theorem leaf3333333333333333331637 : Nat.Prime 3333333333333333331637 :=
  certify _ 2 [2, 2, 17, 2087, 23488072756654171] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf17 (primes_cons leaf2087 (primes_cons leaf23488072756654171 primes_nil))))) (by decide +kernel)

private theorem leaf1319 : Nat.Prime 1319 := by norm_num1

private theorem leaf31657 : Nat.Prime 31657 :=
  certify _ 5 [2, 2, 2, 3, 1319] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf1319 primes_nil))))) (by decide +kernel)

private theorem leaf1759 : Nat.Prime 1759 := by norm_num1

private theorem leaf31663 : Nat.Prime 31663 :=
  certify _ 3 [2, 3, 3, 1759] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf1759 primes_nil)))) (by decide +kernel)

private theorem leaf31667 : Nat.Prime 31667 :=
  certify _ 2 [2, 71, 223] (primes_cons leaf2 (primes_cons leaf71 (primes_cons leaf223 primes_nil))) (by decide +kernel)

private theorem leaf1283 : Nat.Prime 1283 := by norm_num1

private theorem leaf92377 : Nat.Prime 92377 :=
  certify _ 7 [2, 2, 2, 3, 3, 1283] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf1283 primes_nil)))))) (by decide +kernel)

private theorem leaf3333331669 : Nat.Prime 3333331669 :=
  certify _ 2 [2, 2, 3, 31, 97, 92377] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf31 (primes_cons leaf97 (primes_cons leaf92377 primes_nil)))))) (by decide +kernel)

private theorem leaf211 : Nat.Prime 211 := by norm_num1

private theorem leaf331693 : Nat.Prime 331693 :=
  certify _ 2 [2, 2, 3, 131, 211] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf131 (primes_cons leaf211 primes_nil))))) (by decide +kernel)

private theorem leaf691 : Nat.Prime 691 := by norm_num1

private theorem leaf20731 : Nat.Prime 20731 :=
  certify _ 2 [2, 3, 5, 691] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf691 primes_nil)))) (by decide +kernel)

private theorem leaf331697 : Nat.Prime 331697 :=
  certify _ 3 [2, 2, 2, 2, 20731] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf20731 primes_nil))))) (by decide +kernel)

private theorem leaf587 : Nat.Prime 587 := by norm_num1

private theorem leaf31699 : Nat.Prime 31699 :=
  certify _ 2 [2, 3, 3, 3, 587] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf587 primes_nil))))) (by decide +kernel)

private theorem leaf4983809 : Nat.Prime 4983809 :=
  certify _ 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 31, 157] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf31 (primes_cons leaf157 primes_nil)))))))))))) (by decide +kernel)

private theorem leaf199 : Nat.Prime 199 := by norm_num1

private theorem leaf464467 : Nat.Prime 464467 :=
  certify _ 5 [2, 3, 199, 389] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf199 (primes_cons leaf389 primes_nil)))) (by decide +kernel)

private theorem leaf4629629629607 : Nat.Prime 4629629629607 :=
  certify _ 5 [2, 464467, 4983809] (primes_cons leaf2 (primes_cons leaf464467 (primes_cons leaf4983809 primes_nil))) (by decide +kernel)

private theorem leaf83333333332927 : Nat.Prime 83333333332927 :=
  certify _ 3 [2, 3, 3, 4629629629607] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf4629629629607 primes_nil)))) (by decide +kernel)

private theorem leaf333333333331709 : Nat.Prime 333333333331709 :=
  certify _ 2 [2, 2, 83333333332927] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf83333333332927 primes_nil))) (by decide +kernel)

private theorem leaf31721 : Nat.Prime 31721 :=
  certify _ 11 [2, 2, 2, 5, 13, 61] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf13 (primes_cons leaf61 primes_nil)))))) (by decide +kernel)

private theorem leaf31723 : Nat.Prime 31723 :=
  certify _ 3 [2, 3, 17, 311] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf17 (primes_cons leaf311 primes_nil)))) (by decide +kernel)

private theorem leaf1361 : Nat.Prime 1361 := by norm_num1

private theorem leaf832933 : Nat.Prime 832933 :=
  certify _ 2 [2, 2, 3, 3, 17, 1361] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf17 (primes_cons leaf1361 primes_nil)))))) (by decide +kernel)

private theorem leaf3331733 : Nat.Prime 3331733 :=
  certify _ 2 [2, 2, 832933] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf832933 primes_nil))) (by decide +kernel)

private theorem leaf31741 : Nat.Prime 31741 :=
  certify _ 6 [2, 2, 3, 5, 23, 23] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf23 (primes_cons leaf23 primes_nil)))))) (by decide +kernel)

private theorem leaf3331747 : Nat.Prime 3331747 :=
  certify _ 2 [2, 3, 3, 3, 11, 71, 79] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf11 (primes_cons leaf71 (primes_cons leaf79 primes_nil))))))) (by decide +kernel)

private theorem leaf331753 : Nat.Prime 331753 :=
  certify _ 5 [2, 2, 2, 3, 23, 601] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf23 (primes_cons leaf601 primes_nil)))))) (by decide +kernel)

private theorem leaf541 : Nat.Prime 541 := by norm_num1

private theorem leaf18518431 : Nat.Prime 18518431 :=
  certify _ 3 [2, 3, 5, 7, 163, 541] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf163 (primes_cons leaf541 primes_nil)))))) (by decide +kernel)

private theorem leaf333331759 : Nat.Prime 333331759 :=
  certify _ 3 [2, 3, 3, 18518431] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf18518431 primes_nil)))) (by decide +kernel)

private theorem leaf331777 : Nat.Prime 331777 :=
  certify _ 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 primes_nil)))))))))))))))) (by decide +kernel)

private theorem leaf617 : Nat.Prime 617 := by norm_num1

private theorem leaf333331783 : Nat.Prime 333331783 :=
  certify _ 3 [2, 3, 7, 19, 617, 677] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf19 (primes_cons leaf617 (primes_cons leaf677 primes_nil)))))) (by decide +kernel)

private theorem leaf3121 : Nat.Prime 3121 := by norm_num1

private theorem leaf2111 : Nat.Prime 2111 := by norm_num1

private theorem leaf295541 : Nat.Prime 295541 :=
  certify _ 2 [2, 2, 5, 7, 2111] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf2111 primes_nil))))) (by decide +kernel)

private theorem leaf3333333333331787 : Nat.Prime 3333333333331787 :=
  certify _ 2 [2, 17, 157, 677, 3121, 295541] (primes_cons leaf2 (primes_cons leaf17 (primes_cons leaf157 (primes_cons leaf677 (primes_cons leaf3121 (primes_cons leaf295541 primes_nil)))))) (by decide +kernel)

private theorem leaf67031317 : Nat.Prime 67031317 :=
  certify _ 5 [2, 2, 3, 3, 11, 19, 59, 151] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf11 (primes_cons leaf19 (primes_cons leaf59 (primes_cons leaf151 primes_nil)))))))) (by decide +kernel)

private theorem leaf277777777649 : Nat.Prime 277777777649 :=
  certify _ 6 [2, 2, 2, 2, 7, 37, 67031317] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf37 (primes_cons leaf67031317 primes_nil))))))) (by decide +kernel)

private theorem leaf3333333331789 : Nat.Prime 3333333331789 :=
  certify _ 2 [2, 2, 3, 277777777649] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf277777777649 primes_nil)))) (by decide +kernel)

private theorem leaf331801 : Nat.Prime 331801 :=
  certify _ 11 [2, 2, 2, 3, 5, 5, 7, 79] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf79 primes_nil)))))))) (by decide +kernel)

private theorem leaf3221 : Nat.Prime 3221 := by norm_num1

private theorem leaf38653 : Nat.Prime 38653 :=
  certify _ 2 [2, 2, 3, 3221] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3221 primes_nil)))) (by decide +kernel)

private theorem leaf449153 : Nat.Prime 449153 :=
  certify _ 3 [2, 2, 2, 2, 2, 2, 2, 11, 11, 29] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf11 (primes_cons leaf11 (primes_cons leaf29 primes_nil)))))))))) (by decide +kernel)

private theorem leaf86237377 : Nat.Prime 86237377 :=
  certify _ 11 [2, 2, 2, 2, 2, 2, 3, 449153] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf449153 primes_nil)))))))) (by decide +kernel)

private theorem leaf33333333331811 : Nat.Prime 33333333331811 :=
  certify _ 2 [2, 5, 38653, 86237377] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf38653 (primes_cons leaf86237377 primes_nil)))) (by decide +kernel)

private theorem leaf2927 : Nat.Prime 2927 := by norm_num1

private theorem leaf3494839 : Nat.Prime 3494839 :=
  certify _ 6 [2, 3, 199, 2927] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf199 (primes_cons leaf2927 primes_nil)))) (by decide +kernel)

private theorem leaf1666666666665911 : Nat.Prime 1666666666665911 :=
  certify _ 7 [2, 5, 7, 13, 17, 29, 1063, 3494839] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf13 (primes_cons leaf17 (primes_cons leaf29 (primes_cons leaf1063 (primes_cons leaf3494839 primes_nil)))))))) (by decide +kernel)

private theorem leaf3333333333331823 : Nat.Prime 3333333333331823 :=
  certify _ 5 [2, 1666666666665911] (primes_cons leaf2 (primes_cons leaf1666666666665911 primes_nil)) (by decide +kernel)

private theorem leaf3331831 : Nat.Prime 3331831 :=
  certify _ 3 [2, 3, 5, 17, 47, 139] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf17 (primes_cons leaf47 (primes_cons leaf139 primes_nil)))))) (by decide +kernel)

private theorem leaf15923 : Nat.Prime 15923 := by norm_num1

private theorem leaf31847 : Nat.Prime 31847 :=
  certify _ 5 [2, 15923] (primes_cons leaf2 (primes_cons leaf15923 primes_nil)) (by decide +kernel)

private theorem leaf293 : Nat.Prime 293 := by norm_num1

private theorem leaf185177 : Nat.Prime 185177 :=
  certify _ 3 [2, 2, 2, 79, 293] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf79 (primes_cons leaf293 primes_nil))))) (by decide +kernel)

private theorem leaf33331861 : Nat.Prime 33331861 :=
  certify _ 2 [2, 2, 3, 3, 5, 185177] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf185177 primes_nil)))))) (by decide +kernel)

private theorem leaf1427 : Nat.Prime 1427 := by norm_num1

private theorem leaf33331867 : Nat.Prime 33331867 :=
  certify _ 2 [2, 3, 17, 229, 1427] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf17 (primes_cons leaf229 (primes_cons leaf1427 primes_nil))))) (by decide +kernel)

private theorem leaf331871 : Nat.Prime 331871 :=
  certify _ 13 [2, 5, 7, 11, 431] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf11 (primes_cons leaf431 primes_nil))))) (by decide +kernel)

private theorem leaf31873 : Nat.Prime 31873 :=
  certify _ 11 [2, 2, 2, 2, 2, 2, 2, 3, 83] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf83 primes_nil))))))))) (by decide +kernel)

private theorem leaf2459 : Nat.Prime 2459 := by norm_num1

private theorem leaf48413 : Nat.Prime 48413 :=
  certify _ 2 [2, 2, 7, 7, 13, 19] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf7 (primes_cons leaf13 (primes_cons leaf19 primes_nil)))))) (by decide +kernel)

private theorem leaf3333331877 : Nat.Prime 3333331877 :=
  certify _ 2 [2, 2, 7, 2459, 48413] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf2459 (primes_cons leaf48413 primes_nil))))) (by decide +kernel)

private theorem leaf1669 : Nat.Prime 1669 := by norm_num1

private theorem leaf56747 : Nat.Prime 56747 :=
  certify _ 2 [2, 17, 1669] (primes_cons leaf2 (primes_cons leaf17 (primes_cons leaf1669 primes_nil))) (by decide +kernel)

private theorem leaf333331879 : Nat.Prime 333331879 :=
  certify _ 6 [2, 3, 11, 89, 56747] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf11 (primes_cons leaf89 (primes_cons leaf56747 primes_nil))))) (by decide +kernel)

private theorem leaf20743 : Nat.Prime 20743 :=
  certify _ 5 [2, 3, 3457] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3457 primes_nil))) (by decide +kernel)

private theorem leaf331889 : Nat.Prime 331889 :=
  certify _ 3 [2, 2, 2, 2, 20743] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf20743 primes_nil))))) (by decide +kernel)

private theorem leaf457 : Nat.Prime 457 := by norm_num1

private theorem leaf20674681 : Nat.Prime 20674681 :=
  certify _ 17 [2, 2, 2, 3, 5, 13, 29, 457] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf13 (primes_cons leaf29 (primes_cons leaf457 primes_nil)))))))) (by decide +kernel)

private theorem leaf409 : Nat.Prime 409 := by norm_num1

private theorem leaf33333333333319 : Nat.Prime 33333333333319 :=
  certify _ 6 [2, 3, 3, 3, 73, 409, 20674681] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf73 (primes_cons leaf409 (primes_cons leaf20674681 primes_nil))))))) (by decide +kernel)

private theorem leaf3333333333331901 : Nat.Prime 3333333333331901 :=
  certify _ 2 [2, 2, 5, 5, 33333333333319] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf33333333333319 primes_nil))))) (by decide +kernel)

private theorem leaf31907 : Nat.Prime 31907 :=
  certify _ 2 [2, 7, 43, 53] (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf43 (primes_cons leaf53 primes_nil)))) (by decide +kernel)

private theorem leaf2857 : Nat.Prime 2857 := by norm_num1

private theorem leaf1823 : Nat.Prime 1823 := by norm_num1

private theorem leaf41666489 : Nat.Prime 41666489 :=
  certify _ 3 [2, 2, 2, 1823, 2857] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf1823 (primes_cons leaf2857 primes_nil))))) (by decide +kernel)

private theorem leaf333331913 : Nat.Prime 333331913 :=
  certify _ 3 [2, 2, 2, 41666489] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf41666489 primes_nil)))) (by decide +kernel)

private theorem leaf7933 : Nat.Prime 7933 := by norm_num1

private theorem leaf47599 : Nat.Prime 47599 :=
  certify _ 3 [2, 3, 7933] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7933 primes_nil))) (by decide +kernel)

private theorem leaf3331931 : Nat.Prime 3331931 :=
  certify _ 6 [2, 5, 7, 47599] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf47599 primes_nil)))) (by decide +kernel)

private theorem leaf2440650697 : Nat.Prime 2440650697 :=
  certify _ 10 [2, 2, 2, 3, 11, 17, 691, 787] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf11 (primes_cons leaf17 (primes_cons leaf691 (primes_cons leaf787 primes_nil)))))))) (by decide +kernel)

private theorem leaf3333333333331933 : Nat.Prime 3333333333331933 :=
  certify _ 2 [2, 2, 3, 7, 71, 229, 2440650697] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf71 (primes_cons leaf229 (primes_cons leaf2440650697 primes_nil))))))) (by decide +kernel)

private theorem leaf13417 : Nat.Prime 13417 := by norm_num1

private theorem leaf6211 : Nat.Prime 6211 := by norm_num1

private theorem leaf333331949 : Nat.Prime 333331949 :=
  certify _ 2 [2, 2, 6211, 13417] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf6211 (primes_cons leaf13417 primes_nil)))) (by decide +kernel)

private theorem leaf9337 : Nat.Prime 9337 := by norm_num1

private theorem leaf317459 : Nat.Prime 317459 :=
  certify _ 2 [2, 17, 9337] (primes_cons leaf2 (primes_cons leaf17 (primes_cons leaf9337 primes_nil))) (by decide +kernel)

private theorem leaf333331951 : Nat.Prime 333331951 :=
  certify _ 6 [2, 3, 5, 5, 7, 317459] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf317459 primes_nil)))))) (by decide +kernel)

private theorem leaf7993 : Nat.Prime 7993 := by norm_num1

private theorem leaf31973 : Nat.Prime 31973 :=
  certify _ 2 [2, 2, 7993] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf7993 primes_nil))) (by decide +kernel)

private theorem leaf4153 : Nat.Prime 4153 := by norm_num1

private theorem leaf4013 : Nat.Prime 4013 := by norm_num1

private theorem leaf33331979 : Nat.Prime 33331979 :=
  certify _ 2 [2, 4013, 4153] (primes_cons leaf2 (primes_cons leaf4013 (primes_cons leaf4153 primes_nil))) (by decide +kernel)

private theorem leaf16249 : Nat.Prime 16249 := by norm_num1

private theorem leaf333331987 : Nat.Prime 333331987 :=
  certify _ 2 [2, 3, 13, 263, 16249] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf13 (primes_cons leaf263 (primes_cons leaf16249 primes_nil))))) (by decide +kernel)

private theorem leaf1621 : Nat.Prime 1621 := by norm_num1

private theorem leaf165343 : Nat.Prime 165343 :=
  certify _ 3 [2, 3, 17, 1621] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf17 (primes_cons leaf1621 primes_nil)))) (by decide +kernel)

private theorem leaf661373 : Nat.Prime 661373 :=
  certify _ 2 [2, 2, 165343] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf165343 primes_nil))) (by decide +kernel)

private theorem leaf333331993 : Nat.Prime 333331993 :=
  certify _ 15 [2, 2, 2, 3, 3, 7, 661373] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf661373 primes_nil))))))) (by decide +kernel)

private theorem leaf331997 : Nat.Prime 331997 :=
  certify _ 2 [2, 2, 7, 71, 167] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf71 (primes_cons leaf167 primes_nil))))) (by decide +kernel)

private theorem leaf55333 : Nat.Prime 55333 :=
  certify _ 6 [2, 2, 3, 3, 29, 53] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf29 (primes_cons leaf53 primes_nil)))))) (by decide +kernel)

private theorem leaf331999 : Nat.Prime 331999 :=
  certify _ 6 [2, 3, 55333] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf55333 primes_nil))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_40 : Nat.Prime 160590395759943080149 := by
  apply elementary_prime_step 57160002682646223424 (a := 0) (b := 1)
    (x := 87290197297616801844) (y := 148886283123751281799) (dinv := 83269094097748263781) leaf248137153788817
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_39 : Nat.Prime 49421379114148726738652778806563 := by
  apply elementary_prime_step 33461801677372268203501816070022 (a := 0) (b := 46735950373565349542539964275086)
    (x := 14781779621320451535449889785756) (y := 43923682030728741900186987207454) (dinv := 42001399287585086285038127484157) point_1493_40
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_38 : Nat.Prime 29460303718552839285560721434269388942737 := by
  apply elementary_prime_step 11065388774260218918857314876530821928969 (a := 0) (b := 18421958110937575049583107368498848043984)
    (x := 7032178087952773480649480879906042305620) (y := 19940921865150058951534572110668726381815) (dinv := 2430377192320046868757885056758132357596) point_1493_39
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_37 : Nat.Prime 840339962055000967355550057685198329456190529573 := by
  apply elementary_prime_step 397122416464996978294539452657483665278501098684 (a := 1) (b := 0)
    (x := 535433868843850228502138615926114343955944726804) (y := 765337402000750420627878542597540990382228881398) (dinv := 630254971541250725516662543263898747092142897180) point_1493_38
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_36 : Nat.Prime 168135664988144482699011153959317032756306105251806650637 := by
  apply elementary_prime_step 26922787191796129649138637089949833102552524797650563837 (a := 103206872868933085144740952187355902583472952310345776849) (b := 0)
    (x := 159635385215516924627647490508117394051046124069334688053) (y := 51916069966020680099920729667410854517866974856239019266) (dinv := 151903466958341633310443603516326750213097817016441432190) point_1493_37
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_35 : Nat.Prime 2079634651716135061805928406251149361186608576918179736770163305831 := by
  apply elementary_prime_step 423348001993091465855110902053144620007821227359129847087593102045 (a := 0) (b := 2079634651716135061805928406251149361186608576918179736770163305830)
    (x := 1378592522580259588911575622095075233603632057221919478456074502528) (y := 2045850149463442193477957642517789021552807598020075180919261973634) (dinv := 2002611146097018948405708835649254940401919370365654561334231331541) point_1493_36
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_34 : Nat.Prime 33274154427458160988894854500018380583081438500367911149478667186981 := by
  apply elementary_prime_step 14760440581447970977707788384719335509384334968547986683718748224744 (a := 206777679108328028700194019213312000) (b := 15795133763114009233995649270475151995515882502720621299118596053707)
    (x := 21840371279748771422280387504217862418193975480642228112688459937624) (y := 17933132443281083692936258264753155260589948170326180421269627757375) (dinv := 19569755032967464116865230665598686026529004428237095788358305099923) point_1493_35
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_33 : Nat.Prime 389741834516538812570974875501440292693346997750563785465114540790091607829 := by
  apply elementary_prime_step 112454680005632107245254372153661134636930693502848459940842019016225268016 (a := 123092448927321926008704204444469695291339327301008071955470503808122988416) (b := 0)
    (x := 304238323483025097934528199567054787625194627950945187125265328430571506141) (y := 80459919335969042636059561021288490078405374387738459168149696579665386177) (dinv := 30773112231830481502176051111117423822834831825252017988867625952030747104) point_1493_34
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_32 : Nat.Prime 131732740066590118648989507919486818929997207216725982548786188691244107453321 := by
  apply elementary_prime_step 83366638167838485105156820767038184686297861399904770730076507888468035524636 (a := 1398653825322574312091535892280666998202078008430082327439570887258163499719) (b := 0)
    (x := 102565446081222976687014815417900064412741805193280991190666126086146484666056) (y := 38707660278937949845933735160573068583537821879662801183109965826955445634570) (dinv := 98449891593611945408719246966544947447947385910436966329729748796618539715061) point_1493_33
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_31 : Nat.Prime 224226248849545038656004511114996099105316264024159592119214615376757782739640056657 := by
  apply elementary_prime_step 36358817840791914528906308495387631366261895744462374922828930875692499793207365974 (a := 170126441343844733807610937328353337557357897726405482551180174581211218339816601261) (b := 0)
    (x := 207349935893881177265328209157135755006584393864244581606215417885189991958627561739) (y := 218494240446701228047701214430879363877811207334964038648812912448329140997543421854) (dinv := 171614298350265277125862076923408609229403452020951641204358361624102327526894067880) point_1493_32
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_30 : Nat.Prime 244359972186243386767004468177033828836180822991724368101512356052406585198815226700449837 := by
  apply elementary_prime_step 106337360507221817340137346800261679290568745768226098403532413867776874313192196852547552 (a := 244359972186243386767004468177033828836180822991724368101512356052406585198815226648781962) (b := 244359972186243386767004468177033828836180822991724368101512356052406585198815050926339087)
    (x := 112881969890742181941297474306748497567889742138304992926875409777663106129513113145749626) (y := 236590779757126711326817951301318647760202935703518165961902140938367760629937835390926141) (dinv := 179675292121668287771463858946840173907208888574257880076677482924463097112833147885492312) point_1493_31
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_29 : Nat.Prime 6643878625003051094964065508518630641846615618248943761515984084878063798587622423627096401606071939507 := by
  apply elementary_prime_step 5634634631882210803489815863516445868193697707246771579309541196726869592251970313413470172293547954557 (a := 2676389058128600370283207553050724240499235172930115718982514360588132588219168349219083940926084550938) (b := 3501690847150247534427614934229608952848790034355486769007806306665075056944319434702863949038150491365)
    (x := 3880946111318330323977002387184332261167210266410735918521053036062442718260419568036583918700582051661) (y := 6117907770656026727334649857767148692284057039098578156443465586016911243092475548877858632241367753958) (dinv := 5030123714218026135008532041067599749585148322531368005957446286568967400024886641140879143236329452696) point_1493_30
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_28 : Nat.Prime 686890679403190443555049840729215666168596048923903547599023709413874861788624632928503269620376471562779841 := by
  apply elementary_prime_step 114549843134341931855817824337937751966615483322409515143944716123027405525009763336830073234600461305316672 (a := 686890679403190443555049840729215666168596048923903547599023709413874861788624632928503267272098516003355841) (b := 686890679403190443555049840729215666168596048923903547599023709413874861788624631543429867544289965730331841)
    (x := 63004456599760603314489009963088485923613566356349050674475915139302948970553780029016806446512433583827772) (y := 654427938923747156490550246685910599000297278296181076466384519690991970767762747599919917852305370701939193) (dinv := 88935512616752632318887438469904710989754431790310355121427295916703221480748679121689165411763082437409898) point_1493_29
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_27 : Nat.Prime 7694754770987680902646291275751051927904797350264195787367724388640947419315650341043590562639128129573979057646913 := by
  apply elementary_prime_step 1867717782557030643006826064466448598792095475924819521021844185704086344408401417229648243233547642986372993560742 (a := 7694754770987680902646291275751051927904797350264195787367724388640947419315650341043590562639125781296023498222913) (b := 7694754770987680902646291275751051927904797350264195787367724388640947419315650341043589177565726053487473225198913)
    (x := 2223443298945885521996425410998544317381459317088446428815425508388580220895006910275494078881097943762473729759424) (y := 5001107090885996171442377271487872796958312071372437830622754903729575867106705601375251793347224889536982267034659) (dinv := 1667803309799295048974390984621031982109547881349364804619268283095300927211205163968657424060595242872109413143497) point_1493_28
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_26 : Nat.Prime 6422804719528834040583033613488793561034328499669357989559258173681949945463479735846337671786249852451575594715958576532021779491 := by
  apply elementary_prime_step 3120914380002078094488405310766485487189646087348780404818427000982974831485343413191515869745995088076014508116203648500813749348 (a := 1899366288111142045844259328416875701395253906183702250500478873112654642256816311295109964237591211127145152520108074018295714276) (b := 964990032504849873794201221820902360754134413052609405233819514854178984025520931811582019352043363979716983028397737160995749114)
    (x := 1671891595731248529872054665300946939161067619828518179450472112631815175519183325404980782052255666079126962833385686775980668657) (y := 2951438674280084428068667185297195156658789278960096120366706112345630415276477927407550273760760722208519989834628599366586543894) (dinv := 3438292477225109820435541006779649131509282895005014425853005983896664444909999893323067312633699331662629592801177247095033150138) point_1493_27
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_25 : Nat.Prime 3991738995980086060469429691959629505245058265088530247873364447486138761851233293175445129168855628588246424316453187700258369192628738919 := by
  apply elementary_prime_step 1527883172405496709694977841335032088297769737792753335516561747403195978866526371749372501140619359348116851704939865715512128281068227433 (a := 2564417305411692929939560008571013881350194633211212018967662822417365052518446945208809652313538312681025542038060539425221430282702775540) (b := 1036396570220236204892430663438621956640432301108481159543700253973899727037902612545753472323082230717318293931737744358280784888730140474)
    (x := 1506520698648837766587069696142186984565887653995041976083583581763070567034115213996582857461322722378327428706613991089688455374878929479) (y := 689352578088139368999379088944031150511003863819670064014668499279103053229389024251767522500397365447284376647237618312770529083698659403) (dinv := 3230988367383238195881280721492394946952710020467455887596255473039400048094170579230945076402312521235509441949359477528101439518964818276) point_1493_26
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_24 : Nat.Prime 3679061812043292901401106457283538750267628260152916838042978432914274904171258451870155619930789749192148841352639534472983852165803030422880558307942521 := by
  apply elementary_prime_step 2080855088448476976365036210376961525284820814618289169124896443298896021363879737632165400277209038604054212909430728751100342506088091988145209711137117 (a := 93181418633737842946908263477830450492577146263479322520476442545819555285881616716020542214418346129998632279724625988509549805569312415598313121177999) (b := 1306081501369523944741475702476402914049094855086536751780833169326660134010783806165721684245455534074962698717697482633112006380395254371385909755798119)
    (x := 515748266771519657798787521546428929740429818941161639549262872969474984780893867779770821387080131553898253596753428368975217812819254140955850668607397) (y := 2522476833607471795473403051880771877649868223597324599534811787073699814125578200101601605612272387708832804991516586404544969663072151886160464476344791) (dinv := 2626443727869522477482940707893164654524921835922359063404729304418605519938562449332569286198897520446043513416291445810814591921446090126203542843946344) point_1493_25
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_23 : Nat.Prime 328856191947763939059790254408854332576301747793403333207716773426929920875166721477703121322438536851908084262492616712389948969539947283314012820720594692796291283289 := by
  apply elementary_prime_step 293003247975127935285493059270990969157295908930774150477111329059404866160902099511333365656652706597076868957639621919543922813487197766985391565730188218390372847800 (a := 32304158369402158421123502360058782622126498943089496020663477452504993058577012705036661719094470263829303467733118037591279950634906041098609506320159596465809584281) (b := 119601788521011153273265030120216486656520594430871456814352055775436973060427060741074448225082943841084287308395338266737757215379660523529404085384101582020246191156)
    (x := 153646462134622589073864102076963222833668175356629485850151977333647150141610424359664092846483154082512501857331643510535849065956603333264710570745508021503223008643) (y := 165660772777758239763135250051182537515962518921803132792123255183315930209996763769230795305718505597118734618611945544999710050388643288520216691732825893873042109214) (dinv := 295111597013401589567395321404558463024401468685973067465672766235017543336854364650453708245230541009850980339825302541279936733804430592692149403095772946585441228192) point_1493_24
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_22 : Nat.Prime 1582127139460692310816650913960998194024587708634063436062325396956959849330427097029219027135204528913109994889512417450138191241013018445133805575157780924403607827295513 := by
  apply elementary_prime_step 618796781089982353450684955868053645289047715294879878168626825857272168975041767646491402713232290279899828148624666852907259871411062055895131362017690619095250583940825 (a := 1582127139460692310816650913960998194024587708634063436062325396956959849330427097029219027135204528913109994889512417450138191241013018445133805575157778576125652267871513) (b := 1582127139460692310816650913960998194024587708634063436062325396956959849330427097029219027135204528913109994889512417450138191241013018445133804190084378848317101994847513)
    (x := 1573864351283446980138821340243127474453133234223653981202053223521308080186296321920210466202105425966580158833665516881669348600425290236986565125619765206390126692618940) (y := 1190098486314522481361436145914671106338980205596186111036457389129476319237722695903055194249585058415074471132641021805074368160720374735183861205286074124183873036624079) (dinv := 374784628189477387346997821061792553455007024828718827101313852741088177598207660169780301620071166740960354430685133366229121149760638379367570505677242626352746670257546) point_1493_23
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_21 : Nat.Prime 13462132967798843449291436693887987527380516956762154425490020353578787565338719450538048769290784616908811515211038907086411194981710525221064502584464172384209824306685950589248773 := by
  apply elementary_prime_step 7027969912560590736563269178497664884536213087029203318238864091468122322085734132534519512416238510374234280410116004536375962522523017435502458133645683869979823689938512015203318 (a := 8077705787984704044938432386528836451605876031634410183974472866286476866039323870719814096731172760446607337684085656992355548903506589595758507464130383407540422601728383843117996) (b := 5963573102185056509332383651894259577449868095494594886706537338124686738224669861809259840540378704787407075905452558508798273541704202755402018630715819727519038656678811275567198)
    (x := 5873505754096762496334470464191320331752001410435283038284111920458189474417137519136618014971369267208610262489940625444024792934904299910366270551349066680820135746328775526384019) (y := 9408586608620911446224386410654349328390833554121719971607149889125669792371989491101787556719427551399849643959413001331274125286974014470167187797173209368339695766151827168975110) (dinv := 4099008201786998663604276789569567134322747788445726064468823002296558817535546137807986034490524805252306202771687307176590017153545821449515026331701271213431973940771904463890939) point_1493_22
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_20 : Nat.Prime 15252734545144078791600648866361145363178368670646709078827973354883248019049800901962941116839766521704914818570693508534330714918873287139324997801657765654018790715205176673049478130349149 := by
  apply elementary_prime_step 2710183377361604397436919434232073209968696645501354760983914801571497978634748354033559151791823559582942708855448400756024658459557362352856521644314757924782169970512844063444468016368390 (a := 3405118257114954997750015833071995363978104715232430932404194341090001796751246951712914320258414910367615847935442797424560464843263967264092507413552311004861413587778658566247624020415734) (b := 8923488258131958722541715157742699081866332866307673409209864160724845842042384836665750559538443222636170228388386343892683842246450701397985566851450227014843717364943777574228719982834777)
    (x := 1789486962980082495987897835492286744660955311614787487052705502745013193755428685088793488275383521147963621735781825626051571996003172228620251322285273698345787544041258625514940831499297) (y := 11761044213414297597440792474927244930060327884822207126231832097405289350500406264983387026854892924578737595409821380537525955452932972137197287006713892327078642870438867108356580028020925) (dinv := 4952100461885765468045724758740399010283436987523367391955739941765734991889092746571470304391944154881215014254477264752564653920625803606903070149972439169677107170489921612472957477156702) point_1493_21
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_19 : Nat.Prime 106784394550553695619996142713394378687611759063197610260874641457537619381367656114642550758995217857169335028279425895478856069900408565679766322496787934373537929842608859172542013201579619649 := by
  apply elementary_prime_step 35471774354716589553603398460166271100436913855222855230940093330970860313670722998424512147564061178860777681866407955304828301232762498916149952102423753540212351925628240485825815236501371011 (a := 44065676289124575610520063221353083469617607091173973340456030794996134181731784992886679153345017293758234182726761008471837116184025543400189756867112238225104183686341934496922712683242147421) (b := 104215241594755821314119103439153981663126053034912989263410511360961513140135744736813181655715020918947771592027948405756972206028130071214373581118890712818236456987932605549126172876546501600)
    (x := 47363524443530107696006660515557911740952482390935153555643530054943845001754810605934825660321019691491654840333952670185076342628832241447360214821646831559448718641095090730755905978745627993) (y := 101634223099013094402667824528826460961039637843343536712658218509803853157417208839837330932820534802096404310967718744624675265826263920087509823645589717267416130679177514123302069980246399533) (dinv := 77450013154678638943110431506116888337269496526589188798702474961120851469366551771669473373218536167521205203670233866203222638446996358445936485897057086812732326441344786656273985329007988619) point_1493_20
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_18 : Nat.Prime 24987548324829564775079097394934284612901151620788240801044666101063802935240031530826356877604881257933054677002118298254362582616545564466536203453378461795239369982133813859281938434303103795897 := by
  apply elementary_prime_step 22788318200364598357328317885433253535181667337971642243268031651522526647196266548174862318727162166163435176771315492326144219201953209207172740213553234433862131039337502191494063353392669181099 (a := 23261024999836057985876091247956842668263777220425220126385254662553587080391851421657241106600264868364773902248359340661552407078510778626349369694527554291516906372397573746662979520084996506059) (b := 0)
    (x := 7664511013359716600988750529872802956367825404691327912415493107348932944302940087899602491968278663216980696091311217847924472589604699494748890497744082159583965871770378368881813894150069616148) (y := 6672540046458354944299010795335093761519523627473216638374092432755389873795562879745825620813340408472396212061862702640458284071757646106992442553699359667660496145288665349869203829571955413062) (dinv := 12925404993663159084840300234211502792609919410484875569187185910159455431332060792705457381553594726358597532189498888525383835192781478693314810166401957773550300893500966957795708945706078720408) point_1493_19
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_17 : Nat.Prime 56721734697363112039429551086500826071285614179189306618371392049414832662994871574975830112163080466429502342887095574643784442297934860761559071520304202970996057009194309179963849692265276783338503 := by
  apply elementary_prime_step 19961234296119022879914527370661670129799343889699391478080230814196839715729267684338089939174662905625231900619968008686209493946221707387609161531184510505117905994164865052867726256043699759631123 (a := 52506206090247090078041162620515448295829645118375591907390604049342192145854907881398836799185664499479959940797133581500804340990434372246273627572835525269521286254659554544307815631031198554676875) (b := 20870245313247240165366838960696191600683081716083274233654614000473271276896088733358484196917118208844744828357787265102873023432717959639845908570098546433270555148242022704591980227541479249835562)
    (x := 47209666859065467025248454272950847288238221972698442615267047813350520658451667330585183068431605390785874480137401240446828125339476049611428832847768982338771208572206985869248193069810209971093486) (y := 15994417158748723527251570318207321758538072434952212300123274565323056371167765193476075618010890851994834616092891960546750895740552355727524260518908394375453692673311327934639285472805867280318860) (dinv := 34765703022871057538139205342303490542785951037983201180422141059898479733256794169852417723257431440906878024732407698882794359739668749861877748545878568251804860167799377445240412651034152603725242) point_1493_18
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_16 : Nat.Prime 40045544696338357099837263067069583206327643610507650472570202786886871860074379331932936059187134809696172389603862194506772861315004813622355712254174716110372062100660945020659205692183454599966068627 := by
  apply elementary_prime_step 18885656596271556081076830025489638910644830006609383890816998821892066584634074255022211710883957827615802916980789286366713508609184593194258250845395371931913446598295174086638228518822443907497235845 (a := 3504010509618588740279718470054697086939444529670470409559045412094365906785380690566338794849119645020744104847144309188347942856366309759733615049887772756162101715182521289028405438238300681595553712) (b := 15054190553686801497233144156781319346590736929293438188908727606819100131892894900193134151235362024222232168274231206425750620722235118880852483670556748732814270062954433133438670208692061146681396506)
    (x := 5496108124342766714272994269119670900891454019479191610362761031827352265096493462073485283649767780393761062901373248863038031552903561450245011857761939084260450642687844057405850301306359292686515227) (y := 29196640113152359711390584261170665844839255624167345161122956651020525408369047511101660590107378186703844258387353815558652263126189043756448459141214442210087906491770148632966334435633177179477711291) (dinv := 14022549950641577260165922954963554845079991408815781440419157623107012869475750656705167396913910509901376834941861030893674698982257602411626751892054755135346168294077678359480491349430831387816884718) point_1493_17
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_15 : Nat.Prime 96750035986353470753206827570040113026487586962986483541729609933118682413939700465949973518996117700207664453849552942368079975811706193330991377519981152400322226982229460190159648220289201942015883770979 := by
  apply elementary_prime_step 53202046033663756628504925681449180063605275507314009662426137779844134048788601072771026985618375647320071163119490892900959905334851598601592130217261438692055273187717596439324216496485936397921687323640 (a := 96750035986353470753206827570040113026487586962986483541729609933118682413939700465949973518996117700207664453849552942368079975811706193330991377519981152400322226982229460190159648220289201942015832103104) (b := 175774110750)
    (x := 8266357473770924125292617534153612682774694728828996502258907323691343262645914281751060949777293009886539074508102224668820120295945256028349224265747302639924477341151400724212483763219276160417932595240) (y := 32181524741002683563142177248653496911469258564560113214027033864794434324311201398941950219788743436629186245572045517572292248676249279971696701650436182414598311599286572000639481498621008330467145194102) (dinv := 12081951447067191704935092804605572062427982458759846277467013294929570907831992329194059398976353424600592418740222421912132255993940688163551332643519092556927443820521712426046599474477337798425653172966) point_1493_16
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_14 : Nat.Prime 25155009356451902395833775168210429386886772610376485720849698582610857427624322121146993114938990602054197957072971447768174571089405913982236674522486592063283689202011397862765619327897839911327468663620811 := by
  apply elementary_prime_step 6778477582227959441124882880698066550491385849266563500168471333415458556149767198682929288611984881227233228742592864788819063886856085679162596313038425871540203401160553254697352642601081466089564310138818 (a := 2851118684420187794505115560424547000549152020172070028178656481357193407356338649815738218688428243969484993542717533382657542408195825250893009913481465959058785201094904170603447716306422775260601279621143) (b := 2557771760712182926727104123748932316071317094170417157513231665710475651404728581817138382324228586742343650413539571922261242130821882914077519073120905319208097386918306151634438464550989821681416875070560)
    (x := 12572590069270714804223615984355962388702490458746249767008363225563565015233623483111777511343608794385055550931375980321809277080895431171451624932076738105010691963444468006773061800080583232608675122820008) (y := 19899629678977482636289664983940735912802294935174243497104243924222459017174870970989902817396750170056795995852518296571470016919180627081493479785414723451383854452681204042652663358698018842973666492608975) (dinv := 984855576515283733148873013382200999333691405639172969361164345621994832785766589671765136104761887390133142354450241443252933988035417800019102524472207012942928370457789616058865126873631769347247404556771) point_1493_15
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_13 : Nat.Prime 6037202245548456575000106040370503052852825426490356573003927659826605782629837309075278347585357744493010866115735079129183462928812065978837889498906851829686662870576498844366734835125096489030094474122760123 := by
  apply elementary_prime_step 5590836706100635984082507151544667329484544860273647612631965850108630909981772376190285980916603645147224493022544125903726677946778134538336597082648646404827464987317910291158980401175826032790149316803284651 (a := 1330927283364702382503397293469063966125726157343028141724614908023986203085093219747757516016874094006319703566961574047763299978486513825337561708581143459860905783364876144060531032036734495479143442154346550) (b := 3707222114103129606373518688123772635623775044792801463150826490973757679081364688871712641462677868729780978230431794986771362351545907438813500807461864076939116887200363834932684128487761071188798065741109824)
    (x := 1426708602195603111223130154195132937062266791321736439912963594973106358216589992916970637784004938243219178402208641300386958645132245566670608839029129531321159682031804080922258353889618203645997892693724269) (y := 4496312200609584855690411467464041650850870697820225097596280115760183435584748741312021190913114304780992992596827146937316265618411077107524908867828603973151131949692691597241302874903339549077939341231362684) (dinv := 3058908660387391090777703218447195635325380609037247486285300990847337383601336174252192922224538248585913201727857005063214885110413683843350807686017252746817532069773063899613769169946507539870527980696622813) point_1493_14
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_12 : Nat.Prime 9344677458569932961157339134481442779855192983567671931167556424334951934037811049014860515031648399455762380336091191285220998040904923983241393083317529912901175835821987572549954398467720832977425357323001067047549 := by
  apply elementary_prime_step 7252478398880264555293968829947116155348401544232044516367421504776056739899182801411052264546425286835268153798128338386503700662845914720658386834613434636288091998278263767792391756160059687208628291543165109039032 (a := 9344677458569932961157339134481442779855192983567671931167556424334951934037811049014860515031648399455762380336091191285220998040904923983241393083317529912901175835821987572549954191690041724649396657128981853735549) (b := 9344677458569932961157339134481442779855192983567671931167556424334951934037811049014860515031648399455762380336091191285220998040904923983241393083317529912901175799630736329240764064650857374883609579266531587623549)
    (x := 8285719131157209431428721295967025924098763950071616350254172418587853707034777113684373679948964382480762454038298981141295080382838584538566376864601461868784338573783250508914144196195076518931344752421466243451980) (y := 6513918181587343504623861863288843085303117559932220897720151054828361695493940012952448187947113188600151916683912357894589678775000137741445359381763365676100536487004369651863065017749911803269349244294739650621092) (dinv := 5573234433469593256901567755052269915170855251123336452885660126209005140039372697374842733980814341538694363376943219272051881335250946849688981830423191266427374816528805786744201709761137379337437386480753544406660) point_1493_13
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_11 : Nat.Prime 74757419668559463689258713075851542238841543868541375449340451394679615472302488392118884120253187195646099059298351594869603403838571461340836916383856508183308136374703954767206981385189252644885963391330371208826177 := by
  apply elementary_prime_step 5269934944885551604218405598500921763913671180763347836930719773645635128887502473307976850665592436677747743414611988395404383589640686288358727161517009918334578116922525608030405399577839298193505951324538552924964 (a := 21500300298715146365608479387732407769761160239380362863460759982728081843212637574341347758755697869584683815038045127319651349347219208029205484361027455153051598500007111945927573970607212618135171019023906740744794) (b := 9042368624562647130384507155534985471404926700040653660632137172564001759779481505021662698682644931527990207526027684485999790342138222794553576853765728056218825950575305953164683462664457963770691599960297550707643)
    (x := 3909191106782320265495494342261801024124562542352550196926846005099528686920261430457555830934066232890778539974289648341971681791231416503442240088683695666740289527044214510291271342325665865079811520259708029751285) (y := 61976333694195302161317607199001883796896095180650775977415994879683624602989432848893450503311515813400399479470858673216680473612397797744620664223075415452123827770841948985204938788746255858981787095154786449420577) (dinv := 10877443567557905803798126973265065624059152607667468178173839853629905667370002884148297482344051751689315615829504445619221324089309119337777075608537418473663025396902019860272493865000881456759208851853336470533674) point_1493_12
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_10 : Nat.Prime 41720385282757709533390881428425039760294636451292384905435253691920906561993834969035271675345919912606508677801565193496803234759204966088504051685522692511100448754893561817603343732402952782982707107859641371435494000596809 := by
  apply elementary_prime_step 29280935883240270267726698098407831429549422303585147877798952835739070954272158575199089135956446931581131367204480413948678412962448318858555754952342036618461954579710496637324967000440167986965251372559949405789014775265759 (a := 35126349601313766956780053290746971599774594551778508018628242288748443666105977224217597457035304319481781207877906118748307058206582512203446749675453024452757483322886623355264068055933837271947240615378202121217038256975926) (b := 0)
    (x := 37268313302963025604556085507441138511747961538337185262758445733614223421330623743779003879184200389862516240378491173871649284028957201910414198942998138945619598282508665285798979547677179723283020087918622124001929313180824) (y := 30014321714278847965913154248025079168508599338488493763563355642814449738269820310421875762533890725037246590573858950136573324298023377728112703296764455901019984289171260729824373533311329134519856051466854438167304667286379) (dinv := 12078605241050413027500427391525776980203669587701565448060566273773342364470423178463236473414133876432809036931306067061324852827956854993390338423898090142360853546725125069985654852218017073504543400085270155413487436054423) point_1493_11
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_9 : Nat.Prime 124660511224880036085771953708134018803760373716461646097440538031459668807237578887477391765933608698868247929271096164104177369050765654116249740483854247681421265842597423367597285300752753289876748442668394416681961253269369709 := by
  apply elementary_prime_step 77881824246935809078254682053490060908738572675594975849543262888159958415796220023191247011134997902869160025437924395368522543170530944813296860511047912426067910453039761914879843364442198181685327360458094488687160090064495693 (a := 124660511224880036085771953708134018803760373716461646097440538031459668807237578887477391765933608698868247929271096164104177369050765654116249740483854247681421265842597423367597285300752753289669970763560066387981767234056057709) (b := 124660511224880036085771953708134018803760373716461646097440538031459668807237578887477391765933608698868247929271096164104177369050765654116249740483854247681421265842597423367561094049509444099542931579210300600903904783789945709)
    (x := 84285428686312585821641190575424684580893969231981041229067888895091696814838990934416759776410661998781197396024352919735474734879190237718240444370025384112833366862368771562150978075525726237898382504580048791660632303933907757) (y := 63117448345715871422640723293912268364334757439559340740114308036442369784623024720928664041235775269927108891145681511863025318924495681732700692126110775809711151666235573986740588191867569449058369443970316224130244824777919005) (dinv := 6728712252044609442811226651707478334017767784576651786966899723040124366962950695914411192882042240331874518300269422892574784415698721989835845026037437229265129337706071961381662808434285005857868927561787234079147188283129574) point_1493_10
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_8 : Nat.Prime 498642044899520144343087814832536075215041494865846584389762152125838675228950315549909567063734434795472991717084346316916087252302111993302281631168115478911257042200344353199461481428116724587992670277029421770086903500707391149 := by
  apply elementary_prime_step 366416830054897441496611100314573588596318580104574665727819734252170454739336542079802710841510595216306817287414266725083945243816916932801605791201607209837533640441727888089656933326598553193310112685586863359967342315890065550 (a := 245029682438498398892336360504319434134285069522580961785828430291796461113253132090702261491952091446712576768409119063827571935334846168225748776574761615817316002193999513198263619783862057514426568435506984262669669207684980777) (b := 393890447376560841511383824152126419077980403108185104391204035544332124293256483955991431123770568947097871121411826247528800990327995842208949771574967317502434407710760247943312910471795004398537568967775942275688196790095840153)
    (x := 468345749247915738521034607746178026594295407645037024086384451258253553135111146052134531098496443520130377890463600129697531666561839021092344753159176121347089362056291460481121375767035113913971170508853241170229529041310522456) (y := 440259926945530342024404599226919166831183742575797155228217050982467722346103571791151784095543109592886352095029527113209878559055284301011466246774102644820239536221354218850972421375453069899947983444373991291132217504879020094) (dinv := 207746049801310062803058170756625827484704907049537786042900532938221197907007402041572772365296522122475451632786874501243952942473563025170311320938856675069723395784322153432486421742411148059357060841490221841095289529872694288) point_1493_9
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_7 : Nat.Prime 997284089799040288686175629665072150430082989731693168779524304251677350457900631099819134127468869590945983434168637879271876752498728360425943529210768662797066841887167886782977606673050930157170691813235675551600223506088607171 := by
  apply elementary_prime_step 372685621988343559155880828848743882854205383929871971297238583739564065147552913459909755697868843542744470755069475394982061502720011544353325375175266086942801363682303844915774508235714970071785229945357955322373749068679152988 (a := 395641881029592925768616785200925122027616414937835449285864505384024558001570546452928917096918090967472515201140249564239788876139474121693457669465757924541980758368497880136535733484698145690311489426120041597025454695031920378) (b := 933150726286079131014999793151571030728274982986411048515084280614086031925871374576446973811792548908001275598525588657659252443939478594866143730650751266594039917192638392938320109289115286274507800105818253916237924409726769166)
    (x := 195924972356718011333409983504327184178626569615351214917305417537221838336348009320472390592562369167989891353056450676717067687900569192018081812794604518847282343693823827672168235237545737390430334198030645042320338487626396843) (y := 956483609571216224785116040811604486828313138122996903448695409085749482300969266558247163122415593188144849000068807278972503836974181873037122790359476647226938886770779190545063102833068414488005189188536478973158899363403169247) (dinv := 371792553472477525426472490356150653252143935507387690899545339022201818142245153861340190459546374504224481434957129733866624561455722566695771317152862477384700029608740108843610882405956299389590320031621186685301715267355801669) point_1493_8
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_6 : Nat.Prime 62476784122402739204452009935575757032846254699068941862824167349478036548615414862525447375986913006399328899345754818585337200501422011838541055526699561895662925718280211102726116986686942591615800999023398477892673333060760177311165671537 := by
  apply elementary_prime_step 30725318194068486986308154479163842443342213426702385540397158198863627893841595306533361738740701655616386985056149880469168225147452431659238996803533695587150907428656410555572372317891182006709255608740944229991810382659026015477025489323 (a := 62476784122402739204452009935575757032846254699068941862824167349478036548615414862525447375986913006399328899345754818585337200501422011838541055526699561895662925718280211102726116986686942591615800999023398477892673333060760177311015143537) (b := 629407744000)
    (x := 2193914901185902877939902702747906868838756050478883174016501456407974891079720567913515799181767630477334697992745499000517358985827009605833535228524645430909558900120851341548223665068495755015554447523727934061135682203921894813537032397) (y := 26066278260602125883203126113794777610708764190929011760568217903658436290287397048814748908714874035167040586920762844593037868624155507975626579472969836783458556175938466067878662259177455160413898335013138586203052788682446566756189594509) (dinv := 14390365798139479922862074887951644486090471434522628831936788367824477888434610812800555163600778772711240618263188856039217548160675740352518280200726019074390336595955022149129561288521020546387531867687035628477267365513390140504406643196) point_1493_7
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_5 : Nat.Prime 543390781294253113823146548892135388089674260953613252678792969881260429242217138805692025925537417308810263695723455915497096067911003872793561453403038348302052275421861967522203616797845823733587843910913090930250790041818149699037564507921855620057 := by
  apply elementary_prime_step 55969490186209549963173844791268611619092089094306035698163613318524697933621491274580144642302820818113375208684428808103193585341296364618549886643286014238054422953761049240288951161441543926275531312126494390442544646341267958012959445639246573067 (a := 0) (b := 1)
    (x := 161441701713290561986274741608270925926562659632954467847357953624431470584492302270294075481371739531924706518106457185673407402516130040703147077752771405211788799148445841963121294864717087895774357369976068026567995077371863762342812156031849370813) (y := 38865989577099053038565368946352301897374510347138259353809240345284523841751326741231444080814382342051699961459395218185547923405744799581021094933241715190202148584788296666494594918714488443382628844435330665255015407940930475817576954669959052672) (dinv := 523265196801873368866733713747982225567834473510886835912911748774547080011023911442518247187554550001076550225511476066774981398729114840467873992165888779846420709665496709465825705064592274706417923766064457932834094114343403413888025081702527634129) point_1493_6
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_4 : Nat.Prime 2795202178977638017506265847501144436333284398345386571779711037069203648021964962016479781360964474636519996450801457229317062278094786410985282900642065240365432799578409899458782988392105309719990785562088125208957286542210932551198737172145863978617397 := by
  apply elementary_prime_step 2673259560310539184193037511780169916394014302177921669348033894323486951726419566085636461925946236604794861203908372409646303827738765980720572025478007993134651336932739680779769384948487923889219162513436705071810709398951119047767989270005541861611452 (a := 992033151841462262032771440084440999969701845210985987337303425595924943812356164588599411635801307102963459374157359393639635273074872023478095389282754171952904838793516041094635222017380533339197882060307671997073593939538148938261800599535872920737253) (b := 1887582821835952493799223414089217394943998347883534158543626044858559306050773595244736805365816779001666607199998984998886694635057230802581022597586999935000511046394171992553937030013816071341762830275629208069584705579125381313609085521038497133904366)
    (x := 1428935990195526971583871596621161917242738030763168245645893846173496206173543590770698897091649185542371984355257803117912689532068398198410278813512727081579163057117349952967689921278444434350947538647651684163971617653506461080039853824801290982258881) (y := 703489623498314556174980824419601104877841709048346961149439791489982282633007835358896296895546046754609754549830749406839046346562588367495784505837201429500408022674106819835943497850055637285365804721720062026557254484075527644654541126668921192248149) (dinv := 2767506978789943253119103595437745264577321903334504750306466976194714970932456079052390965086725213565224686771581232284758197562729931370305444103224536457996111678844434159058180704587491419697856831256623526332943890934061750723547326123572037679036162) point_1493_5
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_3 : Nat.Prime 151943829788434098228305846434307947104475953910469561161283033395571726606015124608106793254524510509706694391170801602693742322438420068057250821238639258782417483791106595200667065208873592047149926065170460440095769776880201027135402594991853619114816791283129961433 := by
  apply elementary_prime_step 124460859729484653515270156106005369659312449153911531563574634994363396938257551023077438095703012836444520808820126343476711326443799444659317134247215964587834583798193585089441762674412373210838782204728740323130586992139609323385725489755976328362650966098037305835 (a := 3849818784093063517012925982666372167137990091614695397501144206894187840506249313761248443171441597472465023699769312702836838536582633523741021309705224304639135241034647602542319609963503179662157044181773364266068680995709884994352402337796769613550634257498608412) (b := 130132433768084276074367825807120147630939244705968547303621899337013549208427338479218873136416396806207415185092031143894014432940345429418525467627564171082735601420944199858475914224181772989529067021188976059761363607408646489181771704631030350392898145029421464783)
    (x := 23402038032364788039069605032031330319672268539825200832260455649819978554536384204706663038117177108258531746842857107091362847366746764953974449863670923350933220153561372127999913115452972878143466654880969385913023187939126723129352104814536427039334176665498549056) (y := 72025110428137432562257519489768941756842277159797317008611552623601834130679899377187721396339059769515392805992289030533363964164628815933755783437485984775248706291793208899649942252248779054071658592156007032296756997207839062317449218602965674379971458282186779309) (dinv := 81518478483249753284862998374739044707059453479964457391600653840625332372037800288354945663939244956237676840553924531189101260189832356137168042158032245502418798150589578595120116582242792634340301500926991439828191929965540322599985431227756667777905436492775019072) point_1493_4
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_2 : Nat.Prime 18860701439486834570945909268475717221472591921040719390708884487912383134435671807028643450132352174172432971080311809097865507132384260455556337335740992829513843673557380984363401851999748724980678272638040636709974360362742590298326996996241965532347305710390148859835350929 := by
  apply elementary_prime_step 5046338600935745772384559914734086305937335368052342880748410575054796046880310975305121657706174016662799206410392575959550922215719043085294273965524127001645668905700669985343708021103715649189798123485446816745691798133065892324210015183045514091733273485473929244540102894 (a := 5022777079856791590022238510313041032922758595589317081828922466673162005728635514398474831038672510221091115799274065783603044209821989826225435803390870974009231330790074523439368829644386351109695019126147216824983076485372021954497445552595516473635145051483434978201035496) (b := 6930636883174326287199010165103615127187477478912352224345125783429553980858926161886818851760416635553629268051709180585188774682558741381197534142610380419827623823897437117496445125173114144806620377608557315112291528381008276117436705005730605319903425974363754202832565823)
    (x := 6664369657863732903882489531896957979248196148154576826325136565897325893290026135866437754129796614939347252189254186923194013281872955463041640812622929232313053755943317704034541982360943193862163097432811740724694181113101658973900288390470471677630107648802898383994189451) (y := 3210124441958352230252465952078709894113036683729755531814512277917911886030368511777159274684933326512375992054197529601253215276494413861935881955662017781473226228070047915318791109594069639158114496977305095705680021674795623742582365737186294905159246604453177409283330364) (dinv := 8386595906801634621712072733601523166998140547816393089972028308224099215420040244187578846070989658322902920767686491315392137064078465039575516814647276266365888685090207992291480689849423534169056438918050552049307453551686496508453843262469949423604291632142460702969613015) point_1493_3
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_1 : Nat.Prime 56351996329782397173259366759663496134883224881484244505516565133684130091587945257385488931019922473845638607055165017579749777651127883229712563430353312997501801560261188133335913845548630504157999103072124488989938544939262051351957175054709396319244311872754958369290102412317454337 := by
  apply elementary_prime_step 21699705666606610796680021954666285404934144311404185283783438906268285359869992523400491726340412547398160972599361981940905600284834560042413939397190651578258146197882698360204844055318710470588109895262320622276799135416093576529632341333096174018939192774164601474686922173719314279 (a := 49190358015371439331926411563916070248817915542347905270688813258744708403992440873341402643419551350155925108111581180225691630763225177876814862743249633755104670105618485927646579063370306834181098344453640745560334496890961546497894240424313781049913990225116369283653624694685874690) (b := 42886638846704093990532183785367544234359290387608131272655176079465391949042474148887857249235467657190807567095809406459186759173211389910205257567736079792497015529905148944852563113638989681357608546280851351345758036998655556131639613701061556512805368832576819179120342379028555456)
    (x := 49647656127579504448308999917114172626119340660957445762160876833641428825354399915330073417253812259368338721734928708569413591715141959607784533358837030249085028300118841480487546866300858535208348609707691260433098322217301701248190406968237062224762350659688083115127107668973007369) (y := 25433632023791695961213137395884039224800127767499891651953369833606493514587151013116797413152499536327791939550569487505305783409605269786211566653330430826728771819044706654350945715395914312027568462439029811751425307844684712366745491011241584101800483968106983386695786034843773859) (dinv := 46688705276792286179785690947868906385927839622318926592875265021794296608828092385170874004087499190014572030935200637904810356267469361664408594392072088153420338531841474328220318073974088833974197184107189167855974949316904193806096227368014557357571428904903983966111202187722614230) point_1493_2
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_1493_0 : Nat.Prime 3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333331493 := by
  apply elementary_prime_step 1703799934625629448749523962895888569783402371280721413804090034387088846454181234140243965558903131173638255011202310409316754022973397305690830455598020318100774699312926047982583142597089027190622306653427592612123361489543572807408775068741854827011213377773123658266234961797417484548925124669 (a := 765932791004694332779602864218946942201028348198107966759677496750119137499032215573130374183836354371630289646695343198987917416816290682649760778434620187259212048020757622257349319891078266792519910330719345693504780686112341939647166428022551075178625524192021211025565974054858362087419553125) (b := 1974619761205112957754900199119689236027840937691255276427201562443105448110095869346078241094782096537602994231052498474079959540099460283887631981649572276129755321236887491637366275149124502605516895792401848517814715126222003800419444012587641207112780986442910591223391302800032372478883012063)
    (x := 98032469108164267792798348312284642619708676860880383142661551534304934121267767347701601038948125086167957901728820514854432346384349907036206708138734837886535410673168231697939218186417253423729978995514156825890725202589083976572845268411929941311455391294694323217001460740053623180791803199) (y := 1676447200141923750611499878895254320080861299054558732772137397568698098335357211429920016207332688374734227426447790193724008545870373356577069469527557846202195539539061872744337502168903024268171697617813703275017154000580703796454930447387093523555973085020027496643734383795393098656745587115) (dinv := 3281423735061752238424409801956031375158543517525316210270110414749303823535134500217986232923356322610782137573892402734919942170912275359981978445987181594487534950723421537822193100059123896559988195055935107821359203723822103664095705760362715465507406450193952006995321060614485088122632451451) point_1493_1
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

private def group0 : List (ℕ × ℕ) := [(1493,294), (1499,3), (1511,1), (1523,2), (1531,1), (1543,1), (1549,2), (1553,2), (1559,8), (1567,1), (1571,17), (1579,2), (1583,1), (1597,12), (1601,1), (1607,1), (1609,2), (1613,2), (1619,17), (1621,3)]
private theorem group0_ok : ∀z∈group0,Val z := by
  unfold group0
  apply addEntry (entry 1493 294 3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333331493 point_1493_0 (by decide +kernel))
  apply addEntry (entry 1499 3 3331499 leaf3331499 (by decide +kernel))
  apply addEntry (entry 1511 1 31511 leaf31511 (by decide +kernel))
  apply addEntry (entry 1523 2 331523 leaf331523 (by decide +kernel))
  apply addEntry (entry 1531 1 31531 leaf31531 (by decide +kernel))
  apply addEntry (entry 1543 1 31543 leaf31543 (by decide +kernel))
  apply addEntry (entry 1549 2 331549 leaf331549 (by decide +kernel))
  apply addEntry (entry 1553 2 331553 leaf331553 (by decide +kernel))
  apply addEntry (entry 1559 8 333333331559 leaf333333331559 (by decide +kernel))
  apply addEntry (entry 1567 1 31567 leaf31567 (by decide +kernel))
  apply addEntry (entry 1571 17 333333333333333331571 leaf333333333333333331571 (by decide +kernel))
  apply addEntry (entry 1579 2 331579 leaf331579 (by decide +kernel))
  apply addEntry (entry 1583 1 31583 leaf31583 (by decide +kernel))
  apply addEntry (entry 1597 12 3333333333331597 leaf3333333333331597 (by decide +kernel))
  apply addEntry (entry 1601 1 31601 leaf31601 (by decide +kernel))
  apply addEntry (entry 1607 1 31607 leaf31607 (by decide +kernel))
  apply addEntry (entry 1609 2 331609 leaf331609 (by decide +kernel))
  apply addEntry (entry 1613 2 331613 leaf331613 (by decide +kernel))
  apply addEntry (entry 1619 17 333333333333333331619 leaf333333333333333331619 (by decide +kernel))
  apply addEntry (entry 1621 3 3331621 leaf3331621 (by decide +kernel))
  simp

private def group1 : List (ℕ × ℕ) := [(1627,1), (1637,18), (1657,1), (1663,1), (1667,1), (1669,6), (1693,2), (1697,2), (1699,1), (1709,11), (1721,1), (1723,1), (1733,3), (1741,1), (1747,3), (1753,2), (1759,5), (1777,2), (1783,5), (1787,12)]
private theorem group1_ok : ∀z∈group1,Val z := by
  unfold group1
  apply addEntry (entry 1627 1 31627 leaf31627 (by decide +kernel))
  apply addEntry (entry 1637 18 3333333333333333331637 leaf3333333333333333331637 (by decide +kernel))
  apply addEntry (entry 1657 1 31657 leaf31657 (by decide +kernel))
  apply addEntry (entry 1663 1 31663 leaf31663 (by decide +kernel))
  apply addEntry (entry 1667 1 31667 leaf31667 (by decide +kernel))
  apply addEntry (entry 1669 6 3333331669 leaf3333331669 (by decide +kernel))
  apply addEntry (entry 1693 2 331693 leaf331693 (by decide +kernel))
  apply addEntry (entry 1697 2 331697 leaf331697 (by decide +kernel))
  apply addEntry (entry 1699 1 31699 leaf31699 (by decide +kernel))
  apply addEntry (entry 1709 11 333333333331709 leaf333333333331709 (by decide +kernel))
  apply addEntry (entry 1721 1 31721 leaf31721 (by decide +kernel))
  apply addEntry (entry 1723 1 31723 leaf31723 (by decide +kernel))
  apply addEntry (entry 1733 3 3331733 leaf3331733 (by decide +kernel))
  apply addEntry (entry 1741 1 31741 leaf31741 (by decide +kernel))
  apply addEntry (entry 1747 3 3331747 leaf3331747 (by decide +kernel))
  apply addEntry (entry 1753 2 331753 leaf331753 (by decide +kernel))
  apply addEntry (entry 1759 5 333331759 leaf333331759 (by decide +kernel))
  apply addEntry (entry 1777 2 331777 leaf331777 (by decide +kernel))
  apply addEntry (entry 1783 5 333331783 leaf333331783 (by decide +kernel))
  apply addEntry (entry 1787 12 3333333333331787 leaf3333333333331787 (by decide +kernel))
  simp

private def group2 : List (ℕ × ℕ) := [(1789,9), (1801,2), (1811,10), (1823,12), (1831,3), (1847,1), (1861,4), (1867,4), (1871,2), (1873,1), (1877,6), (1879,5), (1889,2), (1901,12), (1907,1), (1913,5), (1931,3), (1933,12), (1949,5), (1951,5)]
private theorem group2_ok : ∀z∈group2,Val z := by
  unfold group2
  apply addEntry (entry 1789 9 3333333331789 leaf3333333331789 (by decide +kernel))
  apply addEntry (entry 1801 2 331801 leaf331801 (by decide +kernel))
  apply addEntry (entry 1811 10 33333333331811 leaf33333333331811 (by decide +kernel))
  apply addEntry (entry 1823 12 3333333333331823 leaf3333333333331823 (by decide +kernel))
  apply addEntry (entry 1831 3 3331831 leaf3331831 (by decide +kernel))
  apply addEntry (entry 1847 1 31847 leaf31847 (by decide +kernel))
  apply addEntry (entry 1861 4 33331861 leaf33331861 (by decide +kernel))
  apply addEntry (entry 1867 4 33331867 leaf33331867 (by decide +kernel))
  apply addEntry (entry 1871 2 331871 leaf331871 (by decide +kernel))
  apply addEntry (entry 1873 1 31873 leaf31873 (by decide +kernel))
  apply addEntry (entry 1877 6 3333331877 leaf3333331877 (by decide +kernel))
  apply addEntry (entry 1879 5 333331879 leaf333331879 (by decide +kernel))
  apply addEntry (entry 1889 2 331889 leaf331889 (by decide +kernel))
  apply addEntry (entry 1901 12 3333333333331901 leaf3333333333331901 (by decide +kernel))
  apply addEntry (entry 1907 1 31907 leaf31907 (by decide +kernel))
  apply addEntry (entry 1913 5 333331913 leaf333331913 (by decide +kernel))
  apply addEntry (entry 1931 3 3331931 leaf3331931 (by decide +kernel))
  apply addEntry (entry 1933 12 3333333333331933 leaf3333333333331933 (by decide +kernel))
  apply addEntry (entry 1949 5 333331949 leaf333331949 (by decide +kernel))
  apply addEntry (entry 1951 5 333331951 leaf333331951 (by decide +kernel))
  simp

private def group3 : List (ℕ × ℕ) := [(1973,1), (1979,4), (1987,5), (1993,5), (1997,2), (1999,2)]
private theorem group3_ok : ∀z∈group3,Val z := by
  unfold group3
  apply addEntry (entry 1973 1 31973 leaf31973 (by decide +kernel))
  apply addEntry (entry 1979 4 33331979 leaf33331979 (by decide +kernel))
  apply addEntry (entry 1987 5 333331987 leaf333331987 (by decide +kernel))
  apply addEntry (entry 1993 5 333331993 leaf333331993 (by decide +kernel))
  apply addEntry (entry 1997 2 331997 leaf331997 (by decide +kernel))
  apply addEntry (entry 1999 2 331999 leaf331999 (by decide +kernel))
  simp

private def rows := (group0 ++ (group1 ++ (group2 ++ group3)))
private theorem appendOk {xs ys : List (ℕ × ℕ)} (a : ∀z∈xs,Val z) (b : ∀z∈ys,Val z) : ∀z∈xs++ys,Val z := fun z h => (List.mem_append.mp h).elim (a z) (b z)
set_option maxRecDepth 8192 in
private theorem checked {p : ℕ} (hp : p.Prime) (lo : 1493≤p) (hi : p<2001) : ∃ k : ℕ,0<k ∧ (concatThrees k p).Prime := by
  have allRows : ∀z∈rows,Val z := (appendOk group0_ok (appendOk group1_ok (appendOk group2_ok group3_ok)))
  have cert : covers rows 1493 508=true := by decide +kernel
  obtain ⟨⟨a,k⟩,mem,eq⟩ := prime_in cert hp lo hi
  change a=p at eq
  subst a
  exact ⟨k,allRows _ mem⟩

end ThreesValues

theorem OMA.solution : OMA.R_OeisA242775_conjecture_R1_H2_R1_H1_R1_H1_R1.H3 := fun _ hp lo hi => ThreesValues.checked hp lo hi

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

