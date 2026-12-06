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

private theorem leaf2 : Nat.Prime 2 := by norm_num1

private theorem leaf5 : Nat.Prime 5 := by norm_num1

private theorem leaf7 : Nat.Prime 7 := by norm_num1

private theorem leaf367 : Nat.Prime 367 := by norm_num1

private theorem leaf373 : Nat.Prime 373 := by norm_num1

private theorem leaf389 : Nat.Prime 389 := by norm_num1

private theorem leaf3 : Nat.Prime 3 := by norm_num1

private theorem leaf11 : Nat.Prime 11 := by norm_num1

private theorem leaf13 : Nat.Prime 13 := by norm_num1

private theorem leaf83 : Nat.Prime 83 := by norm_num1

private theorem leaf17 : Nat.Prime 17 := by norm_num1

private theorem leaf19 : Nat.Prime 19 := by norm_num1

private theorem leaf53 : Nat.Prime 53 := by norm_num1

private theorem leaf113 : Nat.Prime 113 := by norm_num1

private theorem leaf41 : Nat.Prime 41 := by norm_num1

private theorem leaf23 : Nat.Prime 23 := by norm_num1

private theorem leaf59 : Nat.Prime 59 := by norm_num1

private theorem leaf29 : Nat.Prime 29 := by norm_num1

private theorem leaf263 : Nat.Prime 263 := by norm_num1

private theorem leaf43 : Nat.Prime 43 := by norm_num1

private theorem leaf47 : Nat.Prime 47 := by norm_num1

private theorem leaf31 : Nat.Prime 31 := by norm_num1

private theorem leaf97 : Nat.Prime 97 := by norm_num1

private theorem leaf173 : Nat.Prime 173 := by norm_num1

private theorem leaf107 : Nat.Prime 107 := by norm_num1

private theorem leaf157 : Nat.Prime 157 := by norm_num1

private theorem leaf67 : Nat.Prime 67 := by norm_num1

private theorem leaf5563 : Nat.Prime 5563 := by norm_num1

private theorem leaf89 : Nat.Prime 89 := by norm_num1

private theorem leaf73 : Nat.Prime 73 := by norm_num1

private theorem leaf3967 : Nat.Prime 3967 := by norm_num1

private theorem leaf719 : Nat.Prime 719 := by norm_num1

private theorem leaf1093 : Nat.Prime 1093 := by norm_num1

private theorem leaf163 : Nat.Prime 163 := by norm_num1

private theorem leaf191 : Nat.Prime 191 := by norm_num1

private theorem leaf137 : Nat.Prime 137 := by norm_num1

private theorem leaf61 : Nat.Prime 61 := by norm_num1

private theorem leaf71 : Nat.Prime 71 := by norm_num1

private theorem leaf251 : Nat.Prime 251 := by norm_num1

private theorem leaf691 : Nat.Prime 691 := by norm_num1

private theorem leaf541 : Nat.Prime 541 := by norm_num1

private theorem leaf16001 : Nat.Prime 16001 := by norm_num1

private theorem leaf32003 : Nat.Prime 32003 :=
  certify _ 2 [2, 16001] (primes_cons leaf2 (primes_cons leaf16001 primes_nil)) (by decide +kernel)

private theorem leaf332011 : Nat.Prime 332011 :=
  certify _ 7 [2, 3, 3, 5, 7, 17, 31] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf17 (primes_cons leaf31 primes_nil))))))) (by decide +kernel)

private theorem leaf1753 : Nat.Prime 1753 := by norm_num1

private theorem leaf24759143 : Nat.Prime 24759143 :=
  certify _ 5 [2, 31, 37, 43, 251] (primes_cons leaf2 (primes_cons leaf31 (primes_cons leaf37 (primes_cons leaf43 (primes_cons leaf251 primes_nil))))) (by decide +kernel)

private theorem leaf495182861 : Nat.Prime 495182861 :=
  certify _ 7 [2, 2, 5, 24759143] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf24759143 primes_nil)))) (by decide +kernel)

private theorem leaf3961462889 : Nat.Prime 3961462889 :=
  certify _ 3 [2, 2, 2, 495182861] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf495182861 primes_nil)))) (by decide +kernel)

private theorem leaf333333333332017 : Nat.Prime 333333333332017 :=
  certify _ 15 [2, 2, 2, 2, 3, 1753, 3961462889] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf1753 (primes_cons leaf3961462889 primes_nil))))))) (by decide +kernel)

private theorem leaf239 : Nat.Prime 239 := by norm_num1

private theorem leaf32027 : Nat.Prime 32027 :=
  certify _ 2 [2, 67, 239] (primes_cons leaf2 (primes_cons leaf67 (primes_cons leaf239 primes_nil))) (by decide +kernel)

private theorem leaf32029 : Nat.Prime 32029 :=
  certify _ 2 [2, 2, 3, 17, 157] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf17 (primes_cons leaf157 primes_nil))))) (by decide +kernel)

private theorem leaf641 : Nat.Prime 641 := by norm_num1

private theorem leaf332039 : Nat.Prime 332039 :=
  certify _ 7 [2, 7, 37, 641] (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf37 (primes_cons leaf641 primes_nil)))) (by decide +kernel)

private theorem leaf332053 : Nat.Prime 332053 :=
  certify _ 2 [2, 2, 3, 7, 59, 67] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf59 (primes_cons leaf67 primes_nil)))))) (by decide +kernel)

private theorem leaf32063 : Nat.Prime 32063 :=
  certify _ 5 [2, 17, 23, 41] (primes_cons leaf2 (primes_cons leaf17 (primes_cons leaf23 (primes_cons leaf41 primes_nil)))) (by decide +kernel)

private theorem leaf8017 : Nat.Prime 8017 := by norm_num1

private theorem leaf32069 : Nat.Prime 32069 :=
  certify _ 2 [2, 2, 8017] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf8017 primes_nil))) (by decide +kernel)

private theorem leaf593 : Nat.Prime 593 := by norm_num1

private theorem leaf332081 : Nat.Prime 332081 :=
  certify _ 6 [2, 2, 2, 2, 5, 7, 593] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf593 primes_nil))))))) (by decide +kernel)

private theorem leaf5347 : Nat.Prime 5347 := by norm_num1

private theorem leaf32083 : Nat.Prime 32083 :=
  certify _ 2 [2, 3, 5347] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5347 primes_nil))) (by decide +kernel)

private theorem leaf52901 : Nat.Prime 52901 :=
  certify _ 3 [2, 2, 5, 5, 23, 23] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf23 (primes_cons leaf23 primes_nil)))))) (by decide +kernel)

private theorem leaf423209 : Nat.Prime 423209 :=
  certify _ 3 [2, 2, 2, 52901] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf52901 primes_nil)))) (by decide +kernel)

private theorem leaf4639 : Nat.Prime 4639 := by norm_num1

private theorem leaf501013 : Nat.Prime 501013 :=
  certify _ 5 [2, 2, 3, 3, 3, 4639] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf4639 primes_nil)))))) (by decide +kernel)

private theorem leaf165385904359261 : Nat.Prime 165385904359261 :=
  certify _ 2 [2, 2, 3, 5, 13, 423209, 501013] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf13 (primes_cons leaf423209 (primes_cons leaf501013 primes_nil))))))) (by decide +kernel)

private theorem leaf32089 : Nat.Prime 32089 :=
  certify _ 13 [2, 2, 2, 3, 7, 191] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf191 primes_nil)))))) (by decide +kernel)

private theorem leaf1459 : Nat.Prime 1459 := by norm_num1

private theorem leaf32099 : Nat.Prime 32099 :=
  certify _ 2 [2, 11, 1459] (primes_cons leaf2 (primes_cons leaf11 (primes_cons leaf1459 primes_nil))) (by decide +kernel)

private theorem leaf4909 : Nat.Prime 4909 := by norm_num1

private theorem leaf33332111 : Nat.Prime 33332111 :=
  certify _ 7 [2, 5, 7, 97, 4909] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf97 (primes_cons leaf4909 primes_nil))))) (by decide +kernel)

private theorem leaf332113 : Nat.Prime 332113 :=
  certify _ 5 [2, 2, 2, 2, 3, 11, 17, 37] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf11 (primes_cons leaf17 (primes_cons leaf37 primes_nil)))))))) (by decide +kernel)

private theorem leaf2593 : Nat.Prime 2593 := by norm_num1

private theorem leaf508229 : Nat.Prime 508229 :=
  certify _ 10 [2, 2, 7, 7, 2593] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf7 (primes_cons leaf2593 primes_nil))))) (by decide +kernel)

private theorem leaf1579 : Nat.Prime 1579 := by norm_num1

private theorem leaf34739 : Nat.Prime 34739 :=
  certify _ 6 [2, 11, 1579] (primes_cons leaf2 (primes_cons leaf11 (primes_cons leaf1579 primes_nil))) (by decide +kernel)

private theorem leaf33333333332129 : Nat.Prime 33333333332129 :=
  certify _ 3 [2, 2, 2, 2, 2, 59, 34739, 508229] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf59 (primes_cons leaf34739 (primes_cons leaf508229 primes_nil)))))))) (by decide +kernel)

private theorem leaf277 : Nat.Prime 277 := by norm_num1

private theorem leaf4507 : Nat.Prime 4507 := by norm_num1

private theorem leaf3333332131 : Nat.Prime 3333332131 :=
  certify _ 2 [2, 3, 5, 89, 277, 4507] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf89 (primes_cons leaf277 (primes_cons leaf4507 primes_nil)))))) (by decide +kernel)

private theorem leaf8167 : Nat.Prime 8167 := by norm_num1

private theorem leaf3332137 : Nat.Prime 3332137 :=
  certify _ 11 [2, 2, 2, 3, 17, 8167] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf17 (primes_cons leaf8167 primes_nil)))))) (by decide +kernel)

private theorem leaf1607 : Nat.Prime 1607 := by norm_num1

private theorem leaf32141 : Nat.Prime 32141 :=
  certify _ 2 [2, 2, 5, 1607] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf1607 primes_nil)))) (by decide +kernel)

private theorem leaf487 : Nat.Prime 487 := by norm_num1

private theorem leaf32143 : Nat.Prime 32143 :=
  certify _ 6 [2, 3, 11, 487] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf11 (primes_cons leaf487 primes_nil)))) (by decide +kernel)

private theorem leaf42199403 : Nat.Prime 42199403 :=
  certify _ 2 [2, 7, 73, 157, 263] (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf73 (primes_cons leaf157 (primes_cons leaf263 primes_nil))))) (by decide +kernel)

private theorem leaf1409 : Nat.Prime 1409 := by norm_num1

private theorem leaf6247 : Nat.Prime 6247 := by norm_num1

private theorem leaf176040461 : Nat.Prime 176040461 :=
  certify _ 10 [2, 2, 5, 1409, 6247] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf1409 (primes_cons leaf6247 primes_nil))))) (by decide +kernel)

private theorem leaf60205837663 : Nat.Prime 60205837663 :=
  certify _ 3 [2, 3, 3, 19, 176040461] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf19 (primes_cons leaf176040461 primes_nil))))) (by decide +kernel)

private theorem leaf240823350653 : Nat.Prime 240823350653 :=
  certify _ 2 [2, 2, 60205837663] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf60205837663 primes_nil))) (by decide +kernel)

private theorem leaf3333333333333333332153 : Nat.Prime 3333333333333333332153 :=
  certify _ 3 [2, 2, 2, 41, 42199403, 240823350653] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf41 (primes_cons leaf42199403 (primes_cons leaf240823350653 primes_nil)))))) (by decide +kernel)

private theorem leaf332161 : Nat.Prime 332161 :=
  certify _ 13 [2, 2, 2, 2, 2, 2, 2, 3, 5, 173] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf173 primes_nil)))))))))) (by decide +kernel)

private theorem leaf332179 : Nat.Prime 332179 :=
  certify _ 3 [2, 3, 7, 11, 719] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf11 (primes_cons leaf719 primes_nil))))) (by decide +kernel)

private theorem leaf1789 : Nat.Prime 1789 := by norm_num1

private theorem leaf32203 : Nat.Prime 32203 :=
  certify _ 2 [2, 3, 3, 1789] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf1789 primes_nil)))) (by decide +kernel)

private theorem leaf332207 : Nat.Prime 332207 :=
  certify _ 5 [2, 7, 61, 389] (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf61 (primes_cons leaf389 primes_nil)))) (by decide +kernel)

private theorem leaf8053 : Nat.Prime 8053 := by norm_num1

private theorem leaf32213 : Nat.Prime 32213 :=
  certify _ 2 [2, 2, 8053] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf8053 primes_nil))) (by decide +kernel)

private theorem leaf332221 : Nat.Prime 332221 :=
  certify _ 6 [2, 2, 3, 5, 7, 7, 113] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf7 (primes_cons leaf113 primes_nil))))))) (by decide +kernel)

private theorem leaf8059 : Nat.Prime 8059 := by norm_num1

private theorem leaf32237 : Nat.Prime 32237 :=
  certify _ 2 [2, 2, 8059] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf8059 primes_nil))) (by decide +kernel)

private theorem leaf1153 : Nat.Prime 1153 := by norm_num1

private theorem leaf25367 : Nat.Prime 25367 :=
  certify _ 5 [2, 11, 1153] (primes_cons leaf2 (primes_cons leaf11 (primes_cons leaf1153 primes_nil))) (by decide +kernel)

private theorem leaf33332239 : Nat.Prime 33332239 :=
  certify _ 3 [2, 3, 3, 73, 25367] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf73 (primes_cons leaf25367 primes_nil))))) (by decide +kernel)

private theorem leaf1249 : Nat.Prime 1249 := by norm_num1

private theorem leaf552059 : Nat.Prime 552059 :=
  certify _ 6 [2, 13, 17, 1249] (primes_cons leaf2 (primes_cons leaf13 (primes_cons leaf17 (primes_cons leaf1249 primes_nil)))) (by decide +kernel)

private theorem leaf3019 : Nat.Prime 3019 := by norm_num1

private theorem leaf3333332243 : Nat.Prime 3333332243 :=
  certify _ 2 [2, 3019, 552059] (primes_cons leaf2 (primes_cons leaf3019 (primes_cons leaf552059 primes_nil))) (by decide +kernel)

private theorem leaf32251 : Nat.Prime 32251 :=
  certify _ 3 [2, 3, 5, 5, 5, 43] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf43 primes_nil)))))) (by decide +kernel)

private theorem leaf349 : Nat.Prime 349 := by norm_num1

private theorem leaf238019 : Nat.Prime 238019 :=
  certify _ 2 [2, 11, 31, 349] (primes_cons leaf2 (primes_cons leaf11 (primes_cons leaf31 (primes_cons leaf349 primes_nil)))) (by decide +kernel)

private theorem leaf3332267 : Nat.Prime 3332267 :=
  certify _ 2 [2, 7, 238019] (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf238019 primes_nil))) (by decide +kernel)

private theorem leaf1933 : Nat.Prime 1933 := by norm_num1

private theorem leaf57991 : Nat.Prime 57991 :=
  certify _ 6 [2, 3, 5, 1933] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf1933 primes_nil)))) (by decide +kernel)

private theorem leaf479 : Nat.Prime 479 := by norm_num1

private theorem leaf333332269 : Nat.Prime 333332269 :=
  certify _ 2 [2, 2, 3, 479, 57991] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf479 (primes_cons leaf57991 primes_nil))))) (by decide +kernel)

private theorem leaf332273 : Nat.Prime 332273 :=
  certify _ 5 [2, 2, 2, 2, 19, 1093] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf19 (primes_cons leaf1093 primes_nil)))))) (by decide +kernel)

private theorem leaf3332281 : Nat.Prime 3332281 :=
  certify _ 22 [2, 2, 2, 3, 5, 7, 3967] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf3967 primes_nil))))))) (by decide +kernel)

private theorem leaf55381 : Nat.Prime 55381 :=
  certify _ 6 [2, 2, 3, 5, 13, 71] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf13 (primes_cons leaf71 primes_nil)))))) (by decide +kernel)

private theorem leaf332287 : Nat.Prime 332287 :=
  certify _ 6 [2, 3, 55381] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf55381 primes_nil))) (by decide +kernel)

private theorem leaf1103 : Nat.Prime 1103 := by norm_num1

private theorem leaf701509 : Nat.Prime 701509 :=
  certify _ 2 [2, 2, 3, 53, 1103] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf53 (primes_cons leaf1103 primes_nil))))) (by decide +kernel)

private theorem leaf8048311 : Nat.Prime 8048311 :=
  certify _ 3 [2, 3, 5, 17, 43, 367] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf17 (primes_cons leaf43 (primes_cons leaf367 primes_nil)))))) (by decide +kernel)

private theorem leaf67751551215589 : Nat.Prime 67751551215589 :=
  certify _ 2 [2, 2, 3, 701509, 8048311] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf701509 (primes_cons leaf8048311 primes_nil))))) (by decide +kernel)

private theorem leaf32297 : Nat.Prime 32297 :=
  certify _ 3 [2, 2, 2, 11, 367] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf11 (primes_cons leaf367 primes_nil))))) (by decide +kernel)

private theorem leaf197 : Nat.Prime 197 := by norm_num1

private theorem leaf32309 : Nat.Prime 32309 :=
  certify _ 2 [2, 2, 41, 197] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf41 (primes_cons leaf197 primes_nil)))) (by decide +kernel)

private theorem leaf19333 : Nat.Prime 19333 := by norm_num1

private theorem leaf4049 : Nat.Prime 4049 := by norm_num1

private theorem leaf252001663 : Nat.Prime 252001663 :=
  certify _ 3 [2, 3, 11, 23, 41, 4049] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf11 (primes_cons leaf23 (primes_cons leaf41 (primes_cons leaf4049 primes_nil)))))) (by decide +kernel)

private theorem leaf6911 : Nat.Prime 6911 := by norm_num1

private theorem leaf33333333333333332311 : Nat.Prime 33333333333333332311 :=
  certify _ 6 [2, 3, 3, 5, 11, 6911, 19333, 252001663] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf11 (primes_cons leaf6911 (primes_cons leaf19333 (primes_cons leaf252001663 primes_nil)))))))) (by decide +kernel)

private theorem leaf619 : Nat.Prime 619 := by norm_num1

private theorem leaf122387 : Nat.Prime 122387 :=
  certify _ 2 [2, 11, 5563] (primes_cons leaf2 (primes_cons leaf11 (primes_cons leaf5563 primes_nil))) (by decide +kernel)

private theorem leaf3333332333 : Nat.Prime 3333332333 :=
  certify _ 2 [2, 2, 11, 619, 122387] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf11 (primes_cons leaf619 (primes_cons leaf122387 primes_nil))))) (by decide +kernel)

private theorem leaf193 : Nat.Prime 193 := by norm_num1

private theorem leaf3332339 : Nat.Prime 3332339 :=
  certify _ 2 [2, 89, 97, 193] (primes_cons leaf2 (primes_cons leaf89 (primes_cons leaf97 (primes_cons leaf193 primes_nil)))) (by decide +kernel)

private theorem leaf32341 : Nat.Prime 32341 :=
  certify _ 2 [2, 2, 3, 5, 7, 7, 11] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf7 (primes_cons leaf11 primes_nil))))))) (by decide +kernel)

private theorem leaf63131 : Nat.Prime 63131 :=
  certify _ 2 [2, 5, 59, 107] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf59 (primes_cons leaf107 primes_nil)))) (by decide +kernel)

private theorem leaf505049 : Nat.Prime 505049 :=
  certify _ 3 [2, 2, 2, 63131] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf63131 primes_nil)))) (by decide +kernel)

private theorem leaf55555391 : Nat.Prime 55555391 :=
  certify _ 11 [2, 5, 11, 505049] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf11 (primes_cons leaf505049 primes_nil)))) (by decide +kernel)

private theorem leaf333332347 : Nat.Prime 333332347 :=
  certify _ 2 [2, 3, 55555391] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf55555391 primes_nil))) (by decide +kernel)

private theorem leaf1993 : Nat.Prime 1993 := by norm_num1

private theorem leaf2056777 : Nat.Prime 2056777 :=
  certify _ 11 [2, 2, 2, 3, 43, 1993] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf43 (primes_cons leaf1993 primes_nil)))))) (by decide +kernel)

private theorem leaf2801 : Nat.Prime 2801 := by norm_num1

private theorem leaf33333333333323 : Nat.Prime 33333333333323 :=
  certify _ 2 [2, 11, 263, 2801, 2056777] (primes_cons leaf2 (primes_cons leaf11 (primes_cons leaf263 (primes_cons leaf2801 (primes_cons leaf2056777 primes_nil))))) (by decide +kernel)

private theorem leaf66666666666647 : Nat.Prime 66666666666647 :=
  certify _ 5 [2, 33333333333323] (primes_cons leaf2 (primes_cons leaf33333333333323 primes_nil)) (by decide +kernel)

private theorem leaf3333333333332351 : Nat.Prime 3333333333332351 :=
  certify _ 13 [2, 5, 5, 66666666666647] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf66666666666647 primes_nil)))) (by decide +kernel)

private theorem leaf4597 : Nat.Prime 4597 := by norm_num1

private theorem leaf45971 : Nat.Prime 45971 :=
  certify _ 2 [2, 5, 4597] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf4597 primes_nil))) (by decide +kernel)

private theorem leaf91943 : Nat.Prime 91943 :=
  certify _ 5 [2, 45971] (primes_cons leaf2 (primes_cons leaf45971 primes_nil)) (by decide +kernel)

private theorem leaf17653057 : Nat.Prime 17653057 :=
  certify _ 10 [2, 2, 2, 2, 2, 2, 3, 91943] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf91943 primes_nil)))))))) (by decide +kernel)

private theorem leaf443 : Nat.Prime 443 := by norm_num1

private theorem leaf491731 : Nat.Prime 491731 :=
  certify _ 2 [2, 3, 5, 37, 443] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf37 (primes_cons leaf443 primes_nil))))) (by decide +kernel)

private theorem leaf47206177 : Nat.Prime 47206177 :=
  certify _ 10 [2, 2, 2, 2, 2, 3, 491731] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf491731 primes_nil))))))) (by decide +kernel)

private theorem leaf3333333333332357 : Nat.Prime 3333333333332357 :=
  certify _ 2 [2, 2, 17653057, 47206177] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf17653057 (primes_cons leaf47206177 primes_nil)))) (by decide +kernel)

private theorem leaf32371 : Nat.Prime 32371 :=
  certify _ 2 [2, 3, 5, 13, 83] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf13 (primes_cons leaf83 primes_nil))))) (by decide +kernel)

private theorem leaf32377 : Nat.Prime 32377 :=
  certify _ 5 [2, 2, 2, 3, 19, 71] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf19 (primes_cons leaf71 primes_nil)))))) (by decide +kernel)

private theorem leaf1619 : Nat.Prime 1619 := by norm_num1

private theorem leaf32381 : Nat.Prime 32381 :=
  certify _ 2 [2, 2, 5, 1619] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf1619 primes_nil)))) (by decide +kernel)

private theorem leaf1489 : Nat.Prime 1489 := by norm_num1

private theorem leaf3332383 : Nat.Prime 3332383 :=
  certify _ 5 [2, 3, 373, 1489] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf373 (primes_cons leaf1489 primes_nil)))) (by decide +kernel)

private theorem leaf2027 : Nat.Prime 2027 := by norm_num1

private theorem leaf3332389 : Nat.Prime 3332389 :=
  certify _ 2 [2, 2, 3, 137, 2027] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf137 (primes_cons leaf2027 primes_nil))))) (by decide +kernel)

private theorem leaf41549 : Nat.Prime 41549 :=
  certify _ 3 [2, 2, 13, 17, 47] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf13 (primes_cons leaf17 (primes_cons leaf47 primes_nil))))) (by decide +kernel)

private theorem leaf332393 : Nat.Prime 332393 :=
  certify _ 3 [2, 2, 2, 41549] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf41549 primes_nil)))) (by decide +kernel)

private theorem leaf521 : Nat.Prime 521 := by norm_num1

private theorem leaf332399 : Nat.Prime 332399 :=
  certify _ 7 [2, 11, 29, 521] (primes_cons leaf2 (primes_cons leaf11 (primes_cons leaf29 (primes_cons leaf521 primes_nil)))) (by decide +kernel)

private theorem leaf463 : Nat.Prime 463 := by norm_num1

private theorem leaf32411 : Nat.Prime 32411 :=
  certify _ 2 [2, 5, 7, 463] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf7 (primes_cons leaf463 primes_nil)))) (by decide +kernel)

private theorem leaf332417 : Nat.Prime 332417 :=
  certify _ 3 [2, 2, 2, 2, 2, 2, 2, 7, 7, 53] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf7 (primes_cons leaf53 primes_nil)))))))))) (by decide +kernel)

private theorem leaf32423 : Nat.Prime 32423 :=
  certify _ 5 [2, 13, 29, 43] (primes_cons leaf2 (primes_cons leaf13 (primes_cons leaf29 (primes_cons leaf43 primes_nil)))) (by decide +kernel)

private theorem leaf6037 : Nat.Prime 6037 := by norm_num1

private theorem leaf277703 : Nat.Prime 277703 :=
  certify _ 5 [2, 23, 6037] (primes_cons leaf2 (primes_cons leaf23 (primes_cons leaf6037 primes_nil))) (by decide +kernel)

private theorem leaf3332437 : Nat.Prime 3332437 :=
  certify _ 2 [2, 2, 3, 277703] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf277703 primes_nil)))) (by decide +kernel)

private theorem leaf811 : Nat.Prime 811 := by norm_num1

private theorem leaf32441 : Nat.Prime 32441 :=
  certify _ 3 [2, 2, 2, 5, 811] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf811 primes_nil))))) (by decide +kernel)

private theorem leaf1471 : Nat.Prime 1471 := by norm_num1

private theorem leaf332447 : Nat.Prime 332447 :=
  certify _ 5 [2, 113, 1471] (primes_cons leaf2 (primes_cons leaf113 (primes_cons leaf1471 primes_nil))) (by decide +kernel)

private theorem leaf271 : Nat.Prime 271 := by norm_num1

private theorem leaf33332459 : Nat.Prime 33332459 :=
  certify _ 2 [2, 89, 271, 691] (primes_cons leaf2 (primes_cons leaf89 (primes_cons leaf271 (primes_cons leaf691 primes_nil)))) (by decide +kernel)

private theorem leaf773 : Nat.Prime 773 := by norm_num1

private theorem leaf32467 : Nat.Prime 32467 :=
  certify _ 2 [2, 3, 7, 773] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf773 primes_nil)))) (by decide +kernel)

private theorem leaf1979 : Nat.Prime 1979 := by norm_num1

private theorem leaf332473 : Nat.Prime 332473 :=
  certify _ 20 [2, 2, 2, 3, 7, 1979] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf1979 primes_nil)))))) (by decide +kernel)

private theorem leaf332477 : Nat.Prime 332477 :=
  certify _ 2 [2, 2, 43, 1933] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf43 (primes_cons leaf1933 primes_nil)))) (by decide +kernel)

private theorem leaf5417 : Nat.Prime 5417 := by norm_num1

private theorem leaf32503 : Nat.Prime 32503 :=
  certify _ 3 [2, 3, 5417] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5417 primes_nil))) (by decide +kernel)

private theorem leaf929 : Nat.Prime 929 := by norm_num1

private theorem leaf33332521 : Nat.Prime 33332521 :=
  certify _ 7 [2, 2, 2, 3, 5, 13, 23, 929] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf13 (primes_cons leaf23 (primes_cons leaf929 primes_nil)))))))) (by decide +kernel)

private theorem leaf3253 : Nat.Prime 3253 := by norm_num1

private theorem leaf32531 : Nat.Prime 32531 :=
  certify _ 2 [2, 5, 3253] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf3253 primes_nil))) (by decide +kernel)

private theorem leaf15031 : Nat.Prime 15031 := by norm_num1

private theorem leaf90187 : Nat.Prime 90187 :=
  certify _ 2 [2, 3, 15031] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf15031 primes_nil))) (by decide +kernel)

private theorem leaf360749 : Nat.Prime 360749 :=
  certify _ 2 [2, 2, 90187] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf90187 primes_nil))) (by decide +kernel)

private theorem leaf721499 : Nat.Prime 721499 :=
  certify _ 2 [2, 360749] (primes_cons leaf2 (primes_cons leaf360749 primes_nil)) (by decide +kernel)

private theorem leaf333332539 : Nat.Prime 333332539 :=
  certify _ 10 [2, 3, 7, 11, 721499] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf7 (primes_cons leaf11 (primes_cons leaf721499 primes_nil))))) (by decide +kernel)

private theorem leaf13913 : Nat.Prime 13913 := by norm_num1

private theorem leaf918259 : Nat.Prime 918259 :=
  certify _ 14 [2, 3, 11, 13913] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf11 (primes_cons leaf13913 primes_nil)))) (by decide +kernel)

private theorem leaf11617 : Nat.Prime 11617 := by norm_num1

private theorem leaf440681 : Nat.Prime 440681 :=
  certify _ 3 [2, 2, 2, 5, 23, 479] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf23 (primes_cons leaf479 primes_nil)))))) (by decide +kernel)

private theorem leaf583610594179 : Nat.Prime 583610594179 :=
  certify _ 3 [2, 3, 19, 11617, 440681] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf19 (primes_cons leaf11617 (primes_cons leaf440681 primes_nil))))) (by decide +kernel)

private theorem leaf333333333333333332543 : Nat.Prime 333333333333333332543 :=
  certify _ 5 [2, 311, 918259, 583610594179] (primes_cons leaf2 (primes_cons leaf311 (primes_cons leaf918259 (primes_cons leaf583610594179 primes_nil)))) (by decide +kernel)

private theorem leaf16927 : Nat.Prime 16927 := by norm_num1

private theorem leaf3333332549 : Nat.Prime 3333332549 :=
  certify _ 2 [2, 2, 7, 13, 541, 16927] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf13 (primes_cons leaf541 (primes_cons leaf16927 primes_nil)))))) (by decide +kernel)

private theorem leaf1709 : Nat.Prime 1709 := by norm_num1

private theorem leaf3332551 : Nat.Prime 3332551 :=
  certify _ 15 [2, 3, 5, 5, 13, 1709] (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf5 (primes_cons leaf5 (primes_cons leaf13 (primes_cons leaf1709 primes_nil)))))) (by decide +kernel)

private theorem leaf180793 : Nat.Prime 180793 :=
  certify _ 10 [2, 2, 2, 3, 3, 3, 3, 3, 3, 31] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf31 primes_nil)))))))))) (by decide +kernel)

private theorem leaf1571 : Nat.Prime 1571 := by norm_num1

private theorem leaf512147 : Nat.Prime 512147 :=
  certify _ 2 [2, 163, 1571] (primes_cons leaf2 (primes_cons leaf163 (primes_cons leaf1571 primes_nil))) (by decide +kernel)

private theorem leaf3333333332557 : Nat.Prime 3333333332557 :=
  certify _ 2 [2, 2, 3, 3, 180793, 512147] (primes_cons leaf2 (primes_cons leaf2 (primes_cons leaf3 (primes_cons leaf3 (primes_cons leaf180793 (primes_cons leaf512147 primes_nil)))))) (by decide +kernel)

private theorem leaf179 : Nat.Prime 179 := by norm_num1

private theorem leaf32579 : Nat.Prime 32579 :=
  certify _ 6 [2, 7, 13, 179] (primes_cons leaf2 (primes_cons leaf7 (primes_cons leaf13 (primes_cons leaf179 primes_nil)))) (by decide +kernel)

private theorem leaf9007 : Nat.Prime 9007 := by norm_num1

private theorem leaf3332591 : Nat.Prime 3332591 :=
  certify _ 11 [2, 5, 37, 9007] (primes_cons leaf2 (primes_cons leaf5 (primes_cons leaf37 (primes_cons leaf9007 primes_nil)))) (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2087_24 : Nat.Prime 3112692217102310757181 := by
  apply elementary_prime_step 2349829710400887792400 (a := 0) (b := 288306413247388877569)
    (x := 2330792776705828452629) (y := 2957351160335831346356) (dinv := 1076751486965882328493) leaf165385904359261
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2087_23 : Nat.Prime 145802271830349985590538168789805371 := by
  apply elementary_prime_step 117770681731300127481467314361016020 (a := 0) (b := 73077691270653133127074527618293396)
    (x := 30369658730686103077807768726074675) (y := 28771473091242801600490283204551235) (dinv := 60739904637360812291809565845478978) point_2087_24
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2087_22 : Nat.Prime 52189511310255856603423247717122511825714971 := by
  apply elementary_prime_step 50046376192042305570374344976408476824362470 (a := 0) (b := 6630290451747410295149545418080462954579560)
    (x := 25294881293879243735794637729046587885024541) (y := 24147349100132281098954224367987957970561779) (dinv := 44690252505242256580225695535001299947516161) point_2087_23
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2087_21 : Nat.Prime 1887881467294143485577324101406088162898988050538906058717 := by
  apply elementary_prime_step 861479031549804289572724177014256077797024886208083560607 (a := 0) (b := 435558660479256881254354348236939373159262619411480751341)
    (x := 849867152738487947734558233045907907892737531295368335429) (y := 332867754515394002126676900777282238544498093391195842390) (dinv := 168787597013003939087838324414414498759493753976293572356) point_2087_22
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2087_20 : Nat.Prime 1077980317824955930264652061904890483037447519406892320831659 := by
  apply elementary_prime_step 280066123207155450164491053042027569412688994317206073774024 (a := 0) (b := 11679507358020147708292812332444061295996921397204770072575)
    (x := 577016129839170625783573890371451168219610020432822604947538) (y := 841683293968230644611872116848224168459948076916805887385060) (dinv := 226701734429523963983279245557977350984252818825039947345271) point_2087_21
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2087_19 : Nat.Prime 3233940953474867790793956185713796543655721113015007229723119 := by
  apply elementary_prime_step 286153445984501682257034812024295060905221711991658927454839 (a := 0) (b := 1546542281677579002308636661046700475015633343624357295949577)
    (x := 1357815678737565296718231263366437948004491140420590398138135) (y := 12455330877130922448889456938223547115382837658632908342075) (dinv := 1316982813310959883008594131236777930519701523281152492386311) point_2087_20
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2087_18 : Nat.Prime 271156247126007239654700844303544466659262788570679036161050600849 := by
  apply elementary_prime_step 106882550961491340882703479843310647062639453889993153787165706072 (a := 0) (b := 146796950155037808747032921462686229124887680860467410688465774929)
    (x := 251528957058173752271142909871763030872338830836668413997174092440) (y := 174901835392936132565470917953346970136295205879481500977136212858) (dinv := 18317878957882154854317539018906816872717783874611981211135761932) point_2087_19
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2087_17 : Nat.Prime 56020199240584068056467942169890552019527216125969732935668642384746354031 := by
  apply elementary_prime_step 31435639712677520839882725402307407330994018259017062278034486794732078200 (a := 0) (b := 53078777081654844095555973894248297935594735293768078004928373224241783227)
    (x := 26246530700510813410197680709762779599523566223618839158322310333934997509) (y := 18333943053542807101759201209535128171039955091036089723154016445318181082) (dinv := 6828739481700616433451148787747819338489477661210237702791813616978345308) point_2087_18
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2087_16 : Nat.Prime 99369415382607095830525853883710298286582012842791774876874690356798983734170286150420757 := by
  apply elementary_prime_step 40693752673977142149728859292778918394523558290660076813720283541461104690584561539113739 (a := 0) (b := 1)
    (x := 87725423318168251937504593739197041708196835250336468013576760255487839641639198849745645) (y := 20587214116145870352384090307375960048317945822759372665204851887382672075265190448798224) (dinv := 73606974357486737652241373247192813545616305809475388797684955819851099062348360111422783) point_2087_17
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2087_15 : Nat.Prime 15728254066968403700954388706105028285129314685761016435072438720257678243640103695032175532406493 := by
  apply elementary_prime_step 10627830424841080683104660353143253460293783915046101253415969255482952955430564711121025688225392 (a := 12440548062925766400880095725358854080055177618522654029083898296248212818803313980940932190628884) (b := 0)
    (x := 13012730876140139180264972764573313898589995490390987867391397068085546360646671142059224526867511) (y := 1923936053517798989182166985545935934893445289837697219322345026296504252808784866579581279204310) (dinv := 3110137015731441600220023931339713520013794404630663507270974574062053204700828495235233047657221) point_2087_16
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2087_14 : Nat.Prime 1830391798601645092091186370602117367071114250008193998572451807226088817486849842325063956424969910893719 := by
  apply elementary_prime_step 583163404799653995824822504631267887335501575729085078352996037414711307112462412927988385164408126196655 (a := 86151101531249191570961611971857405582160235310357882473230345466360557997304242654117171404310165776250) (b := 1152015644351760765524865660540885728543634461746503985804034710721332871804505622442817133907836734295998)
    (x := 230436759222368190151678749152792923208124999933108845690296731983439199581872862450821872669440159459915) (y := 1256649268562553863167203021577798084418373100293806602475537293889359359619882786502209482499814156640750) (dinv := 147257510357418949892629521444718512577481481768796925890974164343969337962840529062316520120396946370571) point_2087_15
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2087_13 : Nat.Prime 49420578562244417486462032006257168910920084750221237954189458170573274845301538874569195908402856814102079 := by
  apply elementary_prime_step 37160514811412601976235691842519275201363654233496616408110580551902689357870935347723874905638820633583889 (a := 0) (b := 22592759749605224873369224426486037385182466299675270527181492195680497096826972624636634451004173473205680)
    (x := 9388922455965355748504441117693505446947555124489832930753952666448056141294845556472446874993753346249805) (y := 46488027414328522271250231163757426410057329936666730791247247510337430648025470086680310829799445314022588) (dinv := 15299948831862060598064086792285568843379204349698919678363981475460087279814384469789414999188719345754596) point_2087_14
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2087_12 : Nat.Prime 1383776199742843689620936896175200729505762373006194661148252767403239549504605550222432726131858425784404699 := by
  apply elementary_prime_step 358969331051227307965348667228063736598100751466100748627497811309534466514230712112635220762200521624827884 (a := 0) (b := 1383776199742843689620936896175200729505762373006194661148252767403239549504605550222432726131858425784404698)
    (x := 1176746176394831448068326288994816289457757392450916388055511298179272606444698853217648743841320770297815174) (y := 697934493603504845917980313622159733024368074337827231880517854425645141668563275866243066496125947687702719) (dinv := 1332525229381997627042383677798341443227771174005965229253873035277193640263694233547527810349197002607204525) point_2087_13
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2087_11 : Nat.Prime 213101534760397928201624282010980912343887405442953977812870681982271495114478399906258448622453220048262284779 := by
  apply elementary_prime_step 114460658632646284764149314276919702894487458673887147497052780011999562080607418279222592584696579228344322515 (a := 30220520352487010691615130063408871603617035660620621422071926399655115151695842029131799502206199885984572016) (b := 184226279395651614492286687453831634850352324192583817300142963698733487449853262782021106821696757631623594804)
    (x := 107405256716194164574606116330519222012286740925717973404254764126487463991300602208288060956163063030113056656) (y := 34412555639653895633470117165733608889856595887145326501023107655749198034272916542560548159341972961105718527) (dinv := 106874589852819621321819564724154736642469446868450175176180668623481838986649361181140824712433240315326392368) point_2087_12
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2087_10 : Nat.Prime 15556412037509048758718572586801606601103780597335640380551213484642195377547117545379014621365432500180030704381 := by
  apply elementary_prime_step 12016613492833759445407692061287857615877639010421820598122814717255854314233031191691008679172765119481070146336 (a := 15556412037509048758718572586801606601103780597335640380551213484642195377547117545379014621365432497827170863869) (b := 15556412037509048758718572586801606601103780597335640380551213484642195377547117545379014621364042016482924284669)
    (x := 6970400201254923875595704874892301328682811339414084116956605899960294870695748543330211553420057852478515420348) (y := 6088526683360225352768478396651600257931363768952971322625844263845184998430326969734352432523428004730128427923) (dinv := 6467255303890904939786503403229434345452033188816991858719362882079197306740332347145997162161104013383274791724) point_2087_11
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2087_9 : Nat.Prime 7399548171170118498975755453994094734354753230337103234554623313763924070388160245474909587217862839259461770064514843717 := by
  apply elementary_prime_step 3558043637310096569450645358790118785217086096979652233241339875355160541007590952810282603422749643054002492412579086642 (a := 4164247033095664760913627603269321091934011830277389024972432392513579514918216288660481359031160918923826332268690820546) (b := 0)
    (x := 2907203069397891602450017035037805353706819757944781990412662392553965098096737142113123593924146286829546274576948394066) (y := 7201054691821314760095577093348620476284890173401467662526319375022654922294077481235215397325378289439036482027993499608) (dinv := 4740835843858975439716284627814377640160879572737898873520419755010356913923634194902575133366721649360687468099430126995) point_2087_10
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2087_8 : Nat.Prime 183124018140118092612651995975445856485811432944382630848757817816754536714356378967389946981187257612244319344185322176581387 := by
  apply elementary_prime_step 19656300188228329861289540989488665685574315126504043493511385923362250570656798086441722256203046215850251397672512368809095 (a := 176515350578877033981586599890984481914553528065636340655968453315732480499163912556284281371304467641739977640618030013416539) (b := 26589692213971322549017559866947607361286293132147115633038052069800939866423179521547447204957856322185724912786763165006940)
    (x := 106824996074050759789556492416229942996505497071805748762673651391874538278084526433686545817766778357643252105469318273406794) (y := 158778285282026731629658125085051180247090294449815207434123519267615654808977435686578084130066946664206174583037131976532575) (dinv := 48301795915620075508922402184926141748175585637879669880304807963002016003755169864642599794763635078987206652819786295042873) point_2087_9
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2087_7 : Nat.Prime 1300138959642720650742806099422579154839838894709838304168977838474935266899195343994614219821586917365289597017616044483182960167303 := by
  apply elementary_prime_step 143265788384721870718002811233152620595733952735533522684711108735280488071429631476906115207331919134643936180220132849297858779024 (a := 1163576510089381458972425778572282614903263427694180363065963337497757829244649947073799223575221286454477709221840113591935081287558) (b := 391970740064868580535920354590784110009071876611552626543529112069728925425049929624326023931080887410017590931445387828357535988003)
    (x := 1139664946880274136460522310229847604081737074146970212348751115090853047949133036762455681477419504690771552059450204399740917944805) (y := 1106277465897839048373832701058353598549354352042708120963775990203672939100990638339911522336498871487727190257406076061767626408368) (dinv := 35477069381540190424208466091932631179452688823678206803171805072494553259773272099450430622525471716161765041271874782565268417235) point_2087_8
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2087_6 : Nat.Prime 14107125278129349352868549011632209555110800931076732773427889811926329097555531701939349628726606403162019861841803470669069584222792365167 := by
  apply elementary_prime_step 4284770331359657060431703265048675150397790812766464059878094162266033764648133462524741978519401376478070838867766597577937293003435109333 (a := 14107125278129349352868549011632209555110800931076732773427889811926329097555531701939349628726606403162019861841803470669069584219401270383) (b := 77986137112576)
    (x := 12961258555004924882665088620497125436972925560093163583361112811343533062046112305818014892613887860705129123943740442045877367321842019184) (y := 14093851019149490467216339675452303959300721064082782424070243945733286179196084987082041981028411075658578958387357022043417831171938208191) (dinv := 6391904446278755023863882937172746668941212958735194640982283414510888082545000937386434155207651373266743896209211770996058514857465323980) point_2087_7
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2087_5 : Nat.Prime 409106633065751131233187921337334077098213227001225250429408804545863503927943305708527206193431325461730576812857558179857834643829119547317 := by
  apply elementary_prime_step 154596668800588152728108232895743117021425987745840848609468529809894062956144161889469398752218461681265539449402149072748445670701415907898 (a := 276415703367204085309486435127435023055298865935425041626281144305038448852428387437514606983488140909279594707694823614422771867803150459205) (b := 376680289167462115402308538898669948495119113183724381115395045417201364569865212686052945303329595561395939752417287851787500705715780687413)
    (x := 26997334964022140178164026353248660851151053730898723592202916126241911042392757157469827414710853076774901925534069892680235047940084170450) (y := 234015756974501984553691448962837023656630890852328540180601993315267404611986338347460603171541462971491800099737770520172833541150618980471) (dinv := 40108047847660530540213354948698253018176492268902152084308729267183316594134625520284164114873334847105652825406114177039493202792948961455) point_2087_6
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2087_4 : Nat.Prime 68139463433848016477751778886631512136380361030285010706178676747776964786092920558502442619241314158869872606184742732833706224185083425931517373863 := by
  apply elementary_prime_step 44415560788173521276165420078999483877492113541635384623063059147143513839986831328503559554233576038143582944749769051785531723714901653313872789459 (a := 18406787802772279439638368651891131704923207768782043108903320008749358264347529524505174911532565976592200876239268146579648563299019905130366228128) (b := 24864080956497501623347372301252963288312613185463783608741861751003676872909137860748954455307644725711844819974173700952804457085225207247903103893)
    (x := 35274984745659017551643549248834100519070617393138065809053275732641953841710300417168729058622159639906153215619276136440204911445023195923138576517) (y := 13712706623061486336725959016546867317177733176190959168558762777962453017674763400476524508913791529455479601792111406478403470418345496121124839525) (dinv := 53215573206250090021826422813300446282876130093482874910686813874672547924104962839586858883514585287120832896585926840478732142818534704913757979393) point_2087_5
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2087_3 : Nat.Prime 208814544063905621912350448178323341677643934843445930154266559931067220795383906322849076350142686914479827182928998709629708278422262992762819061930455181 := by
  apply elementary_prime_step 190737656846743804985052225509460685454139991796208968593268888060154679059990923463457728840738907258620760756265971488517055568838553714458510026530736102 (a := 78294948035798155135417282422565128055235790691774064098490288914712026030123622226161628458268914157447709143704935791701284383428307114381452615542873683) (b := 198746418335668875995129407682859938531638293699900374443586366327584431579933814525503048475536820393913431055989255622653675231581332287889925859854686291)
    (x := 44510956300820227330354910707835089162221169655992403174520209784227317271298698871592973859881672249137071243271942620091710431357037706302467904854275236) (y := 80558599728148319813408009963067612860087074379402108336656697702505243549699607666751347857902267494088019182988502972513196745970831979283841606542959144) (dinv := 95940528047200566008564675849112591354190293041725550668514104293341652054216054046558765315620846399919821596742958747470759025426465371479521197316296243) point_2087_4
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2087_2 : Nat.Prime 1414601391073740737402281457806712600471356500316899003628339399992859092177859756644557816691571487243015004975623786153940764397063444888488049350534458505654669 := by
  apply elementary_prime_step 365620120103787069701015202158578742602750893845711734888523465314388457607250540851080505007942602934575264662607162190716817729701024362524929895627550104326443 (a := 775166315566204807998558395099015969685917578499470862230378496199258151132718987230310380590893991209302121017389430689007214740388457359283727692814820969393847) (b := 999731022991035233519438891045509089029034697807412035834809174003983644560167599575671021712473771727506133888282239534446620718207752452617670919548846808052273)
    (x := 1267182342947389123356318583751053426870867158395148351248185833305282040598930970988625412121434456060373749502822798645921093743166472290247034504498153086180374) (y := 775933579348639362018779173969142173324144733622147515457407138611243551755141763222261180288263103142142669085709071898007046853359805942122903694573943181750770) (dinv := 923073506382920791194355182862439517296583332196199364191355801137668386705359143018694112905176338811866779035803893689268005435566353508537139693231740634233610) point_2087_3
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2087_1 : Nat.Prime 621010010681372183719601559977146831606925503639118662592840996596865141466080433216797971603157466543203237835338990458257119206513554368715061374297552331462222663 := by
  apply elementary_prime_step 92547799856117328068587303346647828094329651389865388483727203707695655308315945252972587985587597909162956999279090030251450974112776596620741626916684653714678481 (a := 621010010681372183719601559977146831606925503639118662592840996596865141466080433216797971603157466543203237835338990458257119206306776689606733345597358312248910663) (b := 36191251243309190333816863458093815778056469479424000)
    (x := 177600305361198017007475094868721418833002483413521563963195118134267951980340720850059223203789196661600172783189379215722317553123254090910176596505160189321035791) (y := 92162782557410255891472425233754995412087745335751056701881132478105640184589683803268039306015913320257364654527461579211799537108900201164981976376971938023303813) (dinv := 426685937287425254876378406455599993517472251568773598203100956473437253228423678159279998046756596286661850813678563292457003706387595765024240117360602172935709718) point_2087_2
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2087_0 : Nat.Prime 33333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333332087 := by
  apply elementary_prime_step 18851565760308720258264294941334849174449945283459117529940117121902784960206616398121659190863494601529553067564282192362194470677498606131161642874006486644195071749555 (a := 11405947342612054538948607155110081163416600880370446962525483308118180767031097622904141694919966805075393356547427056253682219381337077575744482018606811247114540266745) (b := 15621849976459605543842063748444685848783206564225125957319014883246845875267766996981252894676249445380611681767648551992255855254973515362400871548077655225958262872339)
    (x := 23094923519611871853649751468872340884483758462181575673962052370802745349053047385582780288665282287906005822828122746332770190110037131356563159893373612777567450022732) (y := 4369507292806782756714619277190818626072290094043785711100820179014045826189474992573286178134190224591511115579966250747294728549630404137503614033312355912484255437234) (dinv := 24948854279803855822502980270371744898439742538895261029929495872540378445115797381785017192975193497000273143650400467871755349191674707852205037155650840470739980328649) point_2087_1
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2293_2 : Nat.Prime 1302426551832870692413 := by
  apply elementary_prime_step 835792368774629656765 (a := 0) (b := 1)
    (x := 756788511552759369299) (y := 1017172038896810938313) (dinv := 385904163506035760715) leaf67751551215589
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2293_1 : Nat.Prime 1929451161828664316824353847 := by
  apply elementary_prime_step 810299721768614308774026904 (a := 0) (b := 1929451161828664316824353846)
    (x := 1891689747004849676220642012) (y := 191206139892186679424923889) (dinv := 1857990007686861934719748149) point_2293_2
    <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
private theorem point_2293_0 : Nat.Prime 3333333333333333333333333333332293 := by
  apply elementary_prime_step 1041325127782742150562684641142686 (a := 0) (b := 885064667954664348152731203148234)
    (x := 3158285396873523211013943122109532) (y := 851819568345395135896796651858293) (dinv := 3029651183515590709384368821462416) point_2293_1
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

private def group0 : List (ℕ × ℕ) := [(2003,1), (2011,2), (2017,11), (2027,1), (2029,1), (2039,2), (2053,2), (2063,1), (2069,1), (2081,2), (2083,1), (2087,166), (2089,1), (2099,1), (2111,4), (2113,2), (2129,10), (2131,6), (2137,3), (2141,1)]
private theorem group0_ok : ∀z∈group0,Val z := by
  unfold group0
  apply addEntry (entry 2003 1 32003 leaf32003 (by decide +kernel))
  apply addEntry (entry 2011 2 332011 leaf332011 (by decide +kernel))
  apply addEntry (entry 2017 11 333333333332017 leaf333333333332017 (by decide +kernel))
  apply addEntry (entry 2027 1 32027 leaf32027 (by decide +kernel))
  apply addEntry (entry 2029 1 32029 leaf32029 (by decide +kernel))
  apply addEntry (entry 2039 2 332039 leaf332039 (by decide +kernel))
  apply addEntry (entry 2053 2 332053 leaf332053 (by decide +kernel))
  apply addEntry (entry 2063 1 32063 leaf32063 (by decide +kernel))
  apply addEntry (entry 2069 1 32069 leaf32069 (by decide +kernel))
  apply addEntry (entry 2081 2 332081 leaf332081 (by decide +kernel))
  apply addEntry (entry 2083 1 32083 leaf32083 (by decide +kernel))
  apply addEntry (entry 2087 166 33333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333332087 point_2087_0 (by decide +kernel))
  apply addEntry (entry 2089 1 32089 leaf32089 (by decide +kernel))
  apply addEntry (entry 2099 1 32099 leaf32099 (by decide +kernel))
  apply addEntry (entry 2111 4 33332111 leaf33332111 (by decide +kernel))
  apply addEntry (entry 2113 2 332113 leaf332113 (by decide +kernel))
  apply addEntry (entry 2129 10 33333333332129 leaf33333333332129 (by decide +kernel))
  apply addEntry (entry 2131 6 3333332131 leaf3333332131 (by decide +kernel))
  apply addEntry (entry 2137 3 3332137 leaf3332137 (by decide +kernel))
  apply addEntry (entry 2141 1 32141 leaf32141 (by decide +kernel))
  simp

private def group1 : List (ℕ × ℕ) := [(2143,1), (2153,18), (2161,2), (2179,2), (2203,1), (2207,2), (2213,1), (2221,2), (2237,1), (2239,4), (2243,6), (2251,1), (2267,3), (2269,5), (2273,2), (2281,3), (2287,2), (2293,30), (2297,1), (2309,1)]
private theorem group1_ok : ∀z∈group1,Val z := by
  unfold group1
  apply addEntry (entry 2143 1 32143 leaf32143 (by decide +kernel))
  apply addEntry (entry 2153 18 3333333333333333332153 leaf3333333333333333332153 (by decide +kernel))
  apply addEntry (entry 2161 2 332161 leaf332161 (by decide +kernel))
  apply addEntry (entry 2179 2 332179 leaf332179 (by decide +kernel))
  apply addEntry (entry 2203 1 32203 leaf32203 (by decide +kernel))
  apply addEntry (entry 2207 2 332207 leaf332207 (by decide +kernel))
  apply addEntry (entry 2213 1 32213 leaf32213 (by decide +kernel))
  apply addEntry (entry 2221 2 332221 leaf332221 (by decide +kernel))
  apply addEntry (entry 2237 1 32237 leaf32237 (by decide +kernel))
  apply addEntry (entry 2239 4 33332239 leaf33332239 (by decide +kernel))
  apply addEntry (entry 2243 6 3333332243 leaf3333332243 (by decide +kernel))
  apply addEntry (entry 2251 1 32251 leaf32251 (by decide +kernel))
  apply addEntry (entry 2267 3 3332267 leaf3332267 (by decide +kernel))
  apply addEntry (entry 2269 5 333332269 leaf333332269 (by decide +kernel))
  apply addEntry (entry 2273 2 332273 leaf332273 (by decide +kernel))
  apply addEntry (entry 2281 3 3332281 leaf3332281 (by decide +kernel))
  apply addEntry (entry 2287 2 332287 leaf332287 (by decide +kernel))
  apply addEntry (entry 2293 30 3333333333333333333333333333332293 point_2293_0 (by decide +kernel))
  apply addEntry (entry 2297 1 32297 leaf32297 (by decide +kernel))
  apply addEntry (entry 2309 1 32309 leaf32309 (by decide +kernel))
  simp

private def group2 : List (ℕ × ℕ) := [(2311,16), (2333,6), (2339,3), (2341,1), (2347,5), (2351,12), (2357,12), (2371,1), (2377,1), (2381,1), (2383,3), (2389,3), (2393,2), (2399,2), (2411,1), (2417,2), (2423,1), (2437,3), (2441,1), (2447,2)]
private theorem group2_ok : ∀z∈group2,Val z := by
  unfold group2
  apply addEntry (entry 2311 16 33333333333333332311 leaf33333333333333332311 (by decide +kernel))
  apply addEntry (entry 2333 6 3333332333 leaf3333332333 (by decide +kernel))
  apply addEntry (entry 2339 3 3332339 leaf3332339 (by decide +kernel))
  apply addEntry (entry 2341 1 32341 leaf32341 (by decide +kernel))
  apply addEntry (entry 2347 5 333332347 leaf333332347 (by decide +kernel))
  apply addEntry (entry 2351 12 3333333333332351 leaf3333333333332351 (by decide +kernel))
  apply addEntry (entry 2357 12 3333333333332357 leaf3333333333332357 (by decide +kernel))
  apply addEntry (entry 2371 1 32371 leaf32371 (by decide +kernel))
  apply addEntry (entry 2377 1 32377 leaf32377 (by decide +kernel))
  apply addEntry (entry 2381 1 32381 leaf32381 (by decide +kernel))
  apply addEntry (entry 2383 3 3332383 leaf3332383 (by decide +kernel))
  apply addEntry (entry 2389 3 3332389 leaf3332389 (by decide +kernel))
  apply addEntry (entry 2393 2 332393 leaf332393 (by decide +kernel))
  apply addEntry (entry 2399 2 332399 leaf332399 (by decide +kernel))
  apply addEntry (entry 2411 1 32411 leaf32411 (by decide +kernel))
  apply addEntry (entry 2417 2 332417 leaf332417 (by decide +kernel))
  apply addEntry (entry 2423 1 32423 leaf32423 (by decide +kernel))
  apply addEntry (entry 2437 3 3332437 leaf3332437 (by decide +kernel))
  apply addEntry (entry 2441 1 32441 leaf32441 (by decide +kernel))
  apply addEntry (entry 2447 2 332447 leaf332447 (by decide +kernel))
  simp

private def group3 : List (ℕ × ℕ) := [(2459,4), (2467,1), (2473,2), (2477,2), (2503,1), (2521,4), (2531,1), (2539,5), (2543,17), (2549,6), (2551,3), (2557,9), (2579,1), (2591,3)]
private theorem group3_ok : ∀z∈group3,Val z := by
  unfold group3
  apply addEntry (entry 2459 4 33332459 leaf33332459 (by decide +kernel))
  apply addEntry (entry 2467 1 32467 leaf32467 (by decide +kernel))
  apply addEntry (entry 2473 2 332473 leaf332473 (by decide +kernel))
  apply addEntry (entry 2477 2 332477 leaf332477 (by decide +kernel))
  apply addEntry (entry 2503 1 32503 leaf32503 (by decide +kernel))
  apply addEntry (entry 2521 4 33332521 leaf33332521 (by decide +kernel))
  apply addEntry (entry 2531 1 32531 leaf32531 (by decide +kernel))
  apply addEntry (entry 2539 5 333332539 leaf333332539 (by decide +kernel))
  apply addEntry (entry 2543 17 333333333333333332543 leaf333333333333333332543 (by decide +kernel))
  apply addEntry (entry 2549 6 3333332549 leaf3333332549 (by decide +kernel))
  apply addEntry (entry 2551 3 3332551 leaf3332551 (by decide +kernel))
  apply addEntry (entry 2557 9 3333333332557 leaf3333333332557 (by decide +kernel))
  apply addEntry (entry 2579 1 32579 leaf32579 (by decide +kernel))
  apply addEntry (entry 2591 3 3332591 leaf3332591 (by decide +kernel))
  simp

private def rows := (group0 ++ (group1 ++ (group2 ++ group3)))
private theorem appendOk {xs ys : List (ℕ × ℕ)} (a : ∀z∈xs,Val z) (b : ∀z∈ys,Val z) : ∀z∈xs++ys,Val z := fun z h => (List.mem_append.mp h).elim (a z) (b z)
set_option maxRecDepth 8192 in
private theorem checked {p : ℕ} (hp : p.Prime) (lo : 2001≤p) (hi : p<2593) : ∃ k : ℕ,0<k ∧ (concatThrees k p).Prime := by
  have allRows : ∀z∈rows,Val z := (appendOk group0_ok (appendOk group1_ok (appendOk group2_ok group3_ok)))
  have cert : covers rows 2001 592=true := by decide +kernel
  obtain ⟨⟨a,k⟩,mem,eq⟩ := prime_in cert hp lo hi
  change a=p at eq
  subst a
  exact ⟨k,allRows _ mem⟩

end ThreesValues

theorem OMA.solution : OMA.R_OeisA242775_conjecture_R1_H2_R1_H1_R1_H1_R1.H4 := fun _ hp lo hi => ThreesValues.checked hp lo hi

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

