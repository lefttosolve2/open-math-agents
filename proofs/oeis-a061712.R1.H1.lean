import OMAReductions.R_oeis_a061712_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Credit: @para1lel
-- Source: https://oeis.org/A061712 (Noe's conjecture)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/185324 (Falcury; elliptic and Pocklington verifiers)
-- Source: https://github.com/kim-em/hex-dev/tree/3a1b9813b1d1876ae0c89f5cfc20da05547bd854 (Kim Morrison; Apache-2.0)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/44922 (LostBee; Pocklington verifier)

/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The elliptic curve addition, scalar replay and reduction proofs are adapted
from HexECPP and HexECPPTheory, commit 3a1b9813b1d1876ae0c89f5cfc20da05547bd854
of https://github.com/kim-em/hex-dev. This adaptation counts affine points
over a prime field, checks a stronger numerical bound and batches modular inverses.
-/
namespace Hex.ECPP



/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving BEq, DecidableEq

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
  let u :: rest := inverses | none
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- A candidate inverse produced by the Euclidean algorithm. Every use is checked. -/
def invFuel (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ u _ => u)
    (fun _ go n r s u v =>
      bif Nat.beq s 0 then u
      else go n s (r % s) v ((u + n - (r / s * v % n)) % n)) fuel

def invCandidate (n d : ℕ) : ℕ :=
  invFuel (2 * n.log2 + 3) n n d 0 1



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

/-- A successful division branch returns canonical coordinates. -/
theorem addWithInverse_canonical {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point} (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    R.canonical n = true := by
  unfold addWithInverse at h
  cases ws with
  | nil => simp at h
  | cons u tail =>
    simp only at h
    split at h
    · simp at h
    · cases h
      simp [Point.canonical, modSub_lt hn]

/-- A successful division branch used exactly the next checked witness. -/
theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, ws = u :: rest ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  cases ws with
  | nil => simp [addWithInverse] at h
  | cons u tail =>
    by_cases hu : u < n ∧ d * u % n = 1
    · have hbool : (u < n && d * u % n == 1) = true := by
        simp [hu.1, hu.2]
      simp only [addWithInverse, hbool, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨u, rfl, hu.1, hu.2, rfl⟩
    · have hbool : (u < n && d * u % n == 1) = false := by
        apply eq_false_of_ne_true
        intro htrue
        simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at htrue
        exact hu htrue
      simp [addWithInverse, hbool] at h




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
  replayBits n a b q Q ((q.log2 + 1)) .infinity inverses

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
  exact replayBits_facts Q ((q.log2 + 1)) .infinity S ws rest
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




open WeierstrassCurve

/-- Over a finite ring, the nonsingular affine points and infinity form a
finite type, via Mathlib's nonsingular-point equivalence. -/
noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm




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
  have hrep := replayBits_rep hp hn Q V hQ ((q.log2 + 1))
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ (q.log2 + 1)) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ (q.log2 + 1)) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (Nat.lt_log2_self (n := q))] using hrep

/-- Arithmetic on numerator-denominator pairs for generating candidate inverses in bulk. -/
abbrev Fr := ℕ × ℕ

def frMul (n : ℕ) (x y : Fr) : Fr := (x.1*y.1%n, x.2*y.2%n)
def frSub (n : ℕ) (x y : Fr) : Fr := (modSub n (x.1*y.2) (y.1*x.2), x.2*y.2%n)
def frAdd (n : ℕ) (x y : Fr) : Fr := ((x.1*y.2+y.1*x.2)%n, x.2*y.2%n)
def frDiv (n : ℕ) (x y : Fr) : Fr := (x.1*y.2%n, x.2*y.1%n)
abbrev RP := Option (Fr × Fr)
abbrev Batch := ℕ × List (ℕ × ℕ × ℕ)

/-- Each prospective affine denominator contributes a numerator and denominator to the batch. -/
def frPointAdd (n a : ℕ) (P Q : RP) (st : Batch) : RP × Batch :=
  match P, Q with
  | none, _ => (Q, st)
  | _, none => (P, st)
  | some (x,y), some (z,w) =>
    let dx := frSub n z x
    let tangent := Nat.beq dx.1 0
    bif tangent && Nat.beq (frAdd n y w).1 0 then (none, st)
    else
      let d := bif tangent then frMul n (2,1) y else dx
      let v := bif tangent then frAdd n (frMul n (3,1) (frMul n x x)) (a,1) else frSub n w y
      let k := frDiv n v d
      let x' := frSub n (frSub n (frMul n k k) x) z
      let y' := frSub n (frMul n k (frSub n x x')) y
      (some (x',y'), (st.1*d.1%n,(d.2,d.1,st.1)::st.2))

def frLoop (n a q : ℕ) (Q : RP) : ℕ → RP → Batch → Batch
  | 0, _, st => st
  | k+1, P, st =>
    let (D, st) := frPointAdd n a P P st
    let (S, st) := bif q.testBit k then frPointAdd n a D Q st else (D,st)
    frLoop n a q Q k S st

def batchFinish (n : ℕ) (ws : List (ℕ × ℕ × ℕ)) (v : ℕ) (acc : List ℕ) : List ℕ :=
  match ws with
  | [] => acc
  | (u,d,k)::tail => batchFinish n tail (v*d%n) ((u*v%n*k%n)::acc)

def autoTrace (n a x y q : ℕ) : List ℕ :=
  let st := frLoop n a q (some ((x,1),(y,1))) (q.log2+1) none (1,[])
  batchFinish n st.2 (invCandidate n st.1) []
theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

def checkRough (n a b x y u q : ℕ) (ws : List ℕ) : Bool :=
  3 < n && (n % 6 == 1 || n % 6 == 5) &&
  onCurve n a b x y && (4*a*a*a+27*b*b)*u % n == 1 &&
  2*Nat.sqrt n + 1 < q && replayDone n a b q (.affine x y) ws

theorem rough_sound {n a b x y u q : ℕ} {ws : List ℕ}
    (hq : q.Prime) (h : checkRough n a b x y u q ws = true) : n.Prime := by
  simp only [checkRough, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hm⟩, hc⟩, hd⟩, hsize⟩, hr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  letI : Fact p.Prime := ⟨hp⟩
  have hsmall : p ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hnp)
  have h3 := prime_divisor_gt_three hp hdvd hm
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep hp h3 hdvd hd hc
  have hzero : q • P = 0 :=
    replay_zero hdvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  have hl := prime_order_le_card hq hP0 hzero
  have hu := card_short_le p a b
  omega

/-- Recover the constant coefficient from the point and verify a complete step. -/
def compactCheck (n a x y q : ℕ) : Bool :=
  let b := modSub n (y*y) (x*x*x+a*x)
  let d := (4*a*a*a+27*b*b) % n
  checkRough n a b x y (invCandidate n d) q (autoTrace n a x y q)

theorem compact_sound (n a x y q : ℕ) (hq : q.Prime)
    (h : compactCheck n a x y q = true) : n.Prime :=
  rough_sound hq h

end Hex.ECPP

/- The Pocklington verifier is adapted from LostBee’s Apache-2.0 proof of sibling H1 (PR 44922).
This proof reuses both verifiers from OeisA38771.conjecture2.R1.H1.R1.H4. -/
namespace PfA38771

open Finset

-- Modular exponentiation the kernel can evaluate

/-- `b ^ e % m` by binary exponentiation with fuel `k` (correct when `e < 2 ^ k`). -/
noncomputable def pm (k : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ m => 1 % m)
    (fun _ ih b e m =>
      bif Nat.beq e 0 then 1 % m
      else bif Nat.beq (e % 2) 1 then b * ih (b * b % m) (e / 2) m % m
      else ih (b * b % m) (e / 2) m) k

theorem pm_eq (k : ℕ) : ∀ b e m : ℕ, e < 2 ^ k → pm k b e m = b ^ e % m := by
  induction k with
  | zero =>
    intro b e m he
    have : e = 0 := by simpa using he
    subst this
    rfl
  | succ k ih =>
    intro b e m he
    show (bif Nat.beq e 0 then 1 % m
      else bif Nat.beq (e % 2) 1 then b * pm k (b * b % m) (e / 2) m % m
      else pm k (b * b % m) (e / 2) m) = b ^ e % m
    have he2 : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
    have key : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
      rw [← Nat.pow_mod, ← sq, ← pow_mul]
    rw [ih _ _ _ he2, key]
    cases h0 : Nat.beq e 0
    · cases h1 : Nat.beq (e % 2) 1
      · have hev : e % 2 = 0 := by
          have : e % 2 ≠ 1 := fun h => by rw [h] at h1; exact absurd h1 (by decide)
          omega
        simp only [cond_false]
        rw [show 2 * (e / 2) = e by omega]
      · have hod : e % 2 = 1 := by simpa using h1
        simp only [cond_false, cond_true]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
    · have : e = 0 := by simpa using h0
      subst this
      simp

-- Pocklington's criterion

/-- The factored part `∏ q ^ e`. -/
def fprod (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun p => p.1 ^ p.2).prod

/-- All first components are prime. -/
def AllPrime : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: l => p.1.Prime ∧ AllPrime l

theorem mem_of_dvd_fprod (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (q : ℕ) (hq : q.Prime)
    (hd : q ∣ fprod fs) : ∃ p ∈ fs, q = p.1 := by
  induction fs with
  | nil =>
    simp only [fprod, List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hq.one_lt.ne'
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := hfs
    simp only [fprod, List.map_cons, List.prod_cons] at hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
    · exact ⟨p, List.mem_cons_self .., (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)⟩
    · obtain ⟨r, hr, e⟩ := ih hl h
      exact ⟨r, List.mem_cons_of_mem _ hr, e⟩

theorem cast_mod_zmod (x N p : ℕ) (hp : p ∣ N) : ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  conv_rhs => rw [← Nat.mod_add_div x N]
  push_cast
  rw [(ZMod.natCast_eq_zero_iff N p).mpr hp, zero_mul, add_zero]

/-- Pocklington: if `N - 1 = F * R` with `N < (F + 1) ^ 2`, `a ^ (N - 1) ≡ 1`, and
`gcd (a ^ ((N - 1) / q) - 1, N) = 1` for every prime `q ∣ F`, then `N` is prime. -/
theorem pocklington (N R a : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (hsq : N < (fprod fs + 1) ^ 2)
    (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1) : N.Prime := by
  set F := fprod fs with hFdef
  by_contra hN
  have hN1 : N ≠ 1 := by omega
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime hN1
  have := Fact.mk hp
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hsq2 : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hN
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · rw [h] at hsq; simp at hsq; omega
    · exact h
  set x : ZMod p := (a : ZMod p)
  set y : ZMod p := x ^ R
  have hx : x ^ (N - 1) = 1 := by
    have := cast_mod_zmod (a ^ (N - 1)) N p hpN
    rw [ha] at this
    simpa [x] using this.symm
  have hy : y ^ F = 1 := by
    rw [← pow_mul, mul_comm, ← hFR, hx]
  have hord : orderOf y = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF hy
    intro q hq hqF heq
    obtain ⟨r, hr, rfl⟩ := mem_of_dvd_fprod fs hfs q hq hqF
    have hdiv : (N - 1) / r.1 = R * (F / r.1) := by
      rw [hFR, mul_comm, Nat.mul_div_assoc _ hqF]
    have hx1 : x ^ ((N - 1) / r.1) = 1 := by
      rw [hdiv, pow_mul]
      exact heq
    have hcast : ((a ^ ((N - 1) / r.1) % N + N - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, cast_mod_zmod _ N p hpN,
        (ZMod.natCast_eq_zero_iff N p).mpr hpN]
      push_cast
      rw [show (a : ZMod p) = x from rfl, hx1]
      ring
    have hdvd : p ∣ a ^ ((N - 1) / r.1) % N + N - 1 :=
      (ZMod.natCast_eq_zero_iff _ p).mp hcast
    have := Nat.dvd_gcd hdvd hpN
    rw [hg r hr] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hF.ne'] at hy
    exact zero_ne_one hy
  have hfer : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
  have hFp : F ∣ p - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hfer
  have hFle : F + 1 ≤ p := by
    have := Nat.le_of_dvd (by have := hp.two_le; omega) hFp
    omega
  have : (F + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hFle 2
  omega

-- The kernel-checkable form

/-- Everything in Pocklington's criterion except the primality of the `q`s, as one Boolean,
with modular powers computed by `pm` (fuel `k`, needs `N - 1 < 2 ^ k`). -/
noncomputable def pockB (N R a k : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.blt 1 N && Nat.beq (N - 1) (fprod fs * R) && Nat.blt N ((fprod fs + 1) ^ 2) &&
    Nat.blt (N - 1) (2 ^ k) && Nat.beq (pm k a (N - 1) N) 1 &&
    fs.all (fun p => Nat.beq (Nat.gcd (pm k a ((N - 1) / p.1) N + N - 1) N) 1)

theorem pock_of (N R a k : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : pockB N R a k fs = true) : N.Prime := by
  simp only [pockB, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, hFR⟩, hsq⟩, hk⟩, ha⟩, hg⟩ := h
  refine pocklington N R a fs hfs h1 hFR hsq ?_ ?_
  · rw [← pm_eq k _ _ _ hk]; exact ha
  · intro p hp
    have := hg p hp
    rw [← pm_eq k _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hk)]
    exact this

end PfA38771

namespace HammingPrimeCertificate

open OMA.S_oeis_a061712

/-- A step consists of the curve coefficient, an affine point and its proposed prime order. -/
private abbrev Step := ℕ × ℕ × ℕ × ℕ

private def chainCheck (n terminal : ℕ) : List Step → Bool
  | [] => n == terminal
  | (a, x, y, q) :: tail =>
      Hex.ECPP.compactCheck n a x y q && chainCheck q terminal tail

private theorem chain_sound (steps : List Step) (n terminal : ℕ)
    (hterminal : terminal.Prime) (hcheck : chainCheck n terminal steps = true) : n.Prime := by
  induction steps generalizing n with
  | nil =>
    have h : n = terminal := by simpa [chainCheck] using hcheck
    simpa [h] using hterminal
  | cons head tail ih =>
    obtain ⟨a, x, y, q⟩ := head
    have hc : Hex.ECPP.compactCheck n a x y q = true ∧ chainCheck q terminal tail = true := by
      simpa only [chainCheck, Bool.and_eq_true] using hcheck
    exact Hex.ECPP.compact_sound n a x y q (ih q hc.2) hc.1

private theorem p2 : Nat.Prime 0x2 :=
  by norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness1 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 1 ∧ p < 2 ^ (1 + 3)) :=
  ⟨by
    refine ⟨0x2, ?_, by decide +kernel, by decide +kernel⟩
    exact p2⟩

private theorem p3 : Nat.Prime 0x3 :=
  by norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness2 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 2 ∧ p < 2 ^ (2 + 3)) :=
  ⟨by
    refine ⟨0x3, ?_, by decide +kernel, by decide +kernel⟩
    exact p3⟩

private theorem p7 : Nat.Prime 0x7 :=
  by norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness3 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 3 ∧ p < 2 ^ (3 + 3)) :=
  ⟨by
    refine ⟨0x7, ?_, by decide +kernel, by decide +kernel⟩
    exact p7⟩

private theorem p23 : Nat.Prime 0x17 :=
  by norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness4 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 4 ∧ p < 2 ^ (4 + 3)) :=
  ⟨by
    refine ⟨0x17, ?_, by decide +kernel, by decide +kernel⟩
    exact p23⟩

private theorem p59 : Nat.Prime 0x3b :=
  by norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness5 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 5 ∧ p < 2 ^ (5 + 3)) :=
  ⟨by
    refine ⟨0x3b, ?_, by decide +kernel, by decide +kernel⟩
    exact p59⟩

private theorem p311 : Nat.Prime 0x137 :=
  by norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness6 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 6 ∧ p < 2 ^ (6 + 3)) :=
  ⟨by
    refine ⟨0x137, ?_, by decide +kernel, by decide +kernel⟩
    exact p311⟩

private theorem p439 : Nat.Prime 0x1b7 :=
  by norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness7 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 7 ∧ p < 2 ^ (7 + 3)) :=
  ⟨by
    refine ⟨0x1b7, ?_, by decide +kernel, by decide +kernel⟩
    exact p439⟩

private theorem p863 : Nat.Prime 0x35f :=
  by norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness8 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 8 ∧ p < 2 ^ (8 + 3)) :=
  ⟨by
    refine ⟨0x35f, ?_, by decide +kernel, by decide +kernel⟩
    exact p863⟩

private theorem p1951 : Nat.Prime 0x79f :=
  by norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness9 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 9 ∧ p < 2 ^ (9 + 3)) :=
  ⟨by
    refine ⟨0x79f, ?_, by decide +kernel, by decide +kernel⟩
    exact p1951⟩

private theorem p4027 : Nat.Prime 0xfbb :=
  by norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness10 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 10 ∧ p < 2 ^ (10 + 3)) :=
  ⟨by
    refine ⟨0xfbb, ?_, by decide +kernel, by decide +kernel⟩
    exact p4027⟩

private theorem p7103 : Nat.Prime 0x1bbf :=
  by norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness11 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 11 ∧ p < 2 ^ (11 + 3)) :=
  ⟨by
    refine ⟨0x1bbf, ?_, by decide +kernel, by decide +kernel⟩
    exact p7103⟩

private theorem p14303 : Nat.Prime 0x37df :=
  by norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness12 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 12 ∧ p < 2 ^ (12 + 3)) :=
  ⟨by
    refine ⟨0x37df, ?_, by decide +kernel, by decide +kernel⟩
    exact p14303⟩

private theorem p15359 : Nat.Prime 0x3bff :=
  by norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness13 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 13 ∧ p < 2 ^ (13 + 3)) :=
  ⟨by
    refine ⟨0x3bff, ?_, by decide +kernel, by decide +kernel⟩
    exact p15359⟩

private theorem p89983 : Nat.Prime 0x15f7f :=
  by norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness14 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 14 ∧ p < 2 ^ (14 + 3)) :=
  ⟨by
    refine ⟨0x15f7f, ?_, by decide +kernel, by decide +kernel⟩
    exact p89983⟩

private theorem p43 : Nat.Prime 0x2b :=
  by norm_num

private theorem p2237 : Nat.Prime 0x8bd :=
  by norm_num

private theorem p192383 : Nat.Prime 0x2ef7f :=
  PfA38771.pock_of _ 1 5 18 [(0x2, 1), (0x2b, 1), (0x8bd, 1)] ⟨p2, p43, p2237, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness15 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 15 ∧ p < 2 ^ (15 + 3)) :=
  ⟨by
    refine ⟨0x2ef7f, ?_, by decide +kernel, by decide +kernel⟩
    exact p192383⟩

private theorem p11 : Nat.Prime 0xb :=
  by norm_num

private theorem p13 : Nat.Prime 0xd :=
  by norm_num

private theorem p401 : Nat.Prime 0x191 :=
  by norm_num

private theorem p229373 : Nat.Prime 0x37ffd :=
  PfA38771.pock_of _ 1 2 18 [(0x2, 2), (0xb, 1), (0xd, 1), (0x191, 1)] ⟨p2, p11, p13, p401, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness16 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 16 ∧ p < 2 ^ (16 + 3)) :=
  ⟨by
    refine ⟨0x37ffd, ?_, by decide +kernel, by decide +kernel⟩
    exact p229373⟩

private theorem p5 : Nat.Prime 0x5 :=
  by norm_num

private theorem p251 : Nat.Prime 0xfb :=
  by norm_num

private theorem p745471 : Nat.Prime 0xb5fff :=
  PfA38771.pock_of _ 1 6 20 [(0x2, 1), (0x3, 3), (0x5, 1), (0xb, 1), (0xfb, 1)] ⟨p2, p3, p5, p11, p251, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness17 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 17 ∧ p < 2 ^ (17 + 3)) :=
  ⟨by
    refine ⟨0xb5fff, ?_, by decide +kernel, by decide +kernel⟩
    exact p745471⟩

private theorem p53 : Nat.Prime 0x35 :=
  by norm_num

private theorem p2473 : Nat.Prime 0x9a9 :=
  by norm_num

private theorem p1834967 : Nat.Prime 0x1bffd7 :=
  PfA38771.pock_of _ 1 5 21 [(0x2, 1), (0x7, 1), (0x35, 1), (0x9a9, 1)] ⟨p2, p7, p53, p2473, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness18 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 18 ∧ p < 2 ^ (18 + 3)) :=
  ⟨by
    refine ⟨0x1bffd7, ?_, by decide +kernel, by decide +kernel⟩
    exact p1834967⟩

private theorem p71 : Nat.Prime 0x47 :=
  by norm_num

private theorem p641 : Nat.Prime 0x281 :=
  by norm_num

private theorem p4095991 : Nat.Prime 0x3e7ff7 :=
  PfA38771.pock_of _ 1 6 22 [(0x2, 1), (0x3, 2), (0x5, 1), (0x47, 1), (0x281, 1)] ⟨p2, p3, p5, p71, p641, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness19 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 19 ∧ p < 2 ^ (19 + 3)) :=
  ⟨by
    refine ⟨0x3e7ff7, ?_, by decide +kernel, by decide +kernel⟩
    exact p4095991⟩

private theorem p19 : Nat.Prime 0x13 :=
  by norm_num

private theorem p170393 : Nat.Prime 0x29999 :=
  PfA38771.pock_of _ 1 3 18 [(0x2, 3), (0x13, 2), (0x3b, 1)] ⟨p2, p19, p59, trivial⟩ (by decide +kernel)

private theorem p340787 : Nat.Prime 0x53333 :=
  PfA38771.pock_of _ 1 2 19 [(0x2, 1), (0x29999, 1)] ⟨p2, p170393, trivial⟩ (by decide +kernel)

private theorem p6815741 : Nat.Prime 0x67fffd :=
  PfA38771.pock_of _ 1 2 23 [(0x2, 2), (0x5, 1), (0x53333, 1)] ⟨p2, p5, p340787, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness20 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 20 ∧ p < 2 ^ (20 + 3)) :=
  ⟨by
    refine ⟨0x67fffd, ?_, by decide +kernel, by decide +kernel⟩
    exact p6815741⟩

private theorem p29 : Nat.Prime 0x1d :=
  by norm_num

private theorem p1453 : Nat.Prime 0x5ad :=
  by norm_num

private theorem p7331839 : Nat.Prime 0x6fdfff :=
  PfA38771.pock_of _ 1 3 23 [(0x2, 1), (0x3, 1), (0x1d, 2), (0x5ad, 1)] ⟨p2, p3, p29, p1453, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness21 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 21 ∧ p < 2 ^ (21 + 3)) :=
  ⟨by
    refine ⟨0x6fdfff, ?_, by decide +kernel, by decide +kernel⟩
    exact p7331839⟩

private theorem p157 : Nat.Prime 0x9d :=
  by norm_num

private theorem p283 : Nat.Prime 0x11b :=
  by norm_num

private theorem p31457149 : Nat.Prime 0x1dfff7d :=
  PfA38771.pock_of _ 1 6 25 [(0x2, 2), (0x3, 1), (0x3b, 1), (0x9d, 1), (0x11b, 1)] ⟨p2, p3, p59, p157, p283, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness22 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 22 ∧ p < 2 ^ (22 + 3)) :=
  ⟨by
    refine ⟨0x1dfff7d, ?_, by decide +kernel, by decide +kernel⟩
    exact p31457149⟩

private theorem p113 : Nat.Prime 0x71 :=
  by norm_num

private theorem p29358079 : Nat.Prime 0x1bff7ff :=
  PfA38771.pock_of _ 1 6 25 [(0x2, 1), (0x3, 1), (0x13, 1), (0x2b, 1), (0x35, 1), (0x71, 1)] ⟨p2, p3, p19, p43, p53, p113, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness23 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 23 ∧ p < 2 ^ (23 + 3)) :=
  ⟨by
    refine ⟨0x1bff7ff, ?_, by decide +kernel, by decide +kernel⟩
    exact p29358079⟩

private theorem p193 : Nat.Prime 0xc1 :=
  by norm_num

private theorem p5869 : Nat.Prime 0x16ed :=
  by norm_num

private theorem p133660607 : Nat.Prime 0x7f77fbf :=
  PfA38771.pock_of _ 1 5 27 [(0x2, 1), (0x3b, 1), (0xc1, 1), (0x16ed, 1)] ⟨p2, p59, p193, p5869, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness24 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 24 ∧ p < 2 ^ (24 + 3)) :=
  ⟨by
    refine ⟨0x7f77fbf, ?_, by decide +kernel, by decide +kernel⟩
    exact p133660607⟩

private theorem p17 : Nat.Prime 0x11 :=
  by norm_num

private theorem p67 : Nat.Prime 0x43 :=
  by norm_num

private theorem p181 : Nat.Prime 0xb5 :=
  by norm_num

private theorem p121271 : Nat.Prime 0x1d9b7 :=
  PfA38771.pock_of _ 1 13 17 [(0x2, 1), (0x5, 1), (0x43, 1), (0xb5, 1)] ⟨p2, p5, p67, p181, trivial⟩ (by decide +kernel)

private theorem p243269627 : Nat.Prime 0xe7ffffb :=
  PfA38771.pock_of _ 1 2 28 [(0x2, 1), (0x11, 1), (0x3b, 1), (0x1d9b7, 1)] ⟨p2, p17, p59, p121271, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness25 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 25 ∧ p < 2 ^ (25 + 3)) :=
  ⟨by
    refine ⟨0xe7ffffb, ?_, by decide +kernel, by decide +kernel⟩
    exact p243269627⟩

private theorem p41 : Nat.Prime 0x29 :=
  by norm_num

private theorem p57163 : Nat.Prime 0xdf4b :=
  by norm_num

private theorem p398426111 : Nat.Prime 0x17bf7fff :=
  PfA38771.pock_of _ 1 13 29 [(0x2, 1), (0x5, 1), (0x11, 1), (0x29, 1), (0xdf4b, 1)] ⟨p2, p5, p17, p41, p57163, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness26 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 26 ∧ p < 2 ^ (26 + 3)) :=
  ⟨by
    refine ⟨0x17bf7fff, ?_, by decide +kernel, by decide +kernel⟩
    exact p398426111⟩

private theorem p109 : Nat.Prime 0x6d :=
  by norm_num

private theorem p547 : Nat.Prime 0x223 :=
  by norm_num

private theorem p357739 : Nat.Prime 0x5756b :=
  PfA38771.pock_of _ 1 2 19 [(0x2, 1), (0x3, 1), (0x6d, 1), (0x223, 1)] ⟨p2, p3, p109, p547, trivial⟩ (by decide +kernel)

private theorem p53660851 : Nat.Prime 0x332ccb3 :=
  PfA38771.pock_of _ 1 10 26 [(0x2, 1), (0x3, 1), (0x5, 2), (0x5756b, 1)] ⟨p2, p3, p5, p357739, trivial⟩ (by decide +kernel)

private theorem p536608511 : Nat.Prime 0x1ffbfeff :=
  PfA38771.pock_of _ 1 38 29 [(0x2, 1), (0x5, 1), (0x332ccb3, 1)] ⟨p2, p5, p53660851, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness27 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 27 ∧ p < 2 ^ (27 + 3)) :=
  ⟨by
    refine ⟨0x1ffbfeff, ?_, by decide +kernel, by decide +kernel⟩
    exact p536608511⟩

private theorem p107 : Nat.Prime 0x6b :=
  by norm_num

private theorem p1753 : Nat.Prime 0x6d9 :=
  by norm_num

private theorem p564467 : Nat.Prime 0x89cf3 :=
  PfA38771.pock_of _ 1 2 20 [(0x2, 1), (0x7, 1), (0x17, 1), (0x6d9, 1)] ⟨p2, p7, p23, p1753, trivial⟩ (by decide +kernel)

private theorem p1811939071 : Nat.Prime 0x6bfffeff :=
  PfA38771.pock_of _ 1 3 31 [(0x2, 1), (0x3, 1), (0x5, 1), (0x6b, 1), (0x89cf3, 1)] ⟨p2, p3, p5, p107, p564467, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness28 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 28 ∧ p < 2 ^ (28 + 3)) :=
  ⟨by
    refine ⟨0x6bfffeff, ?_, by decide +kernel, by decide +kernel⟩
    exact p1811939071⟩

private theorem p25801 : Nat.Prime 0x64c9 :=
  by norm_num

private theorem p154807 : Nat.Prime 0x25cb7 :=
  PfA38771.pock_of _ 1 3 18 [(0x2, 1), (0x3, 1), (0x64c9, 1)] ⟨p2, p3, p25801, trivial⟩ (by decide +kernel)

private theorem p2786527 : Nat.Prime 0x2a84df :=
  PfA38771.pock_of _ 1 3 22 [(0x2, 1), (0x3, 2), (0x25cb7, 1)] ⟨p2, p3, p154807, trivial⟩ (by decide +kernel)

private theorem p3221225213 : Nat.Prime 0xbffffefd :=
  PfA38771.pock_of _ 1 2 32 [(0x2, 2), (0x11, 2), (0x2a84df, 1)] ⟨p2, p17, p2786527, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness29 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 29 ∧ p < 2 ^ (29 + 3)) :=
  ⟨by
    refine ⟨0xbffffefd, ?_, by decide +kernel, by decide +kernel⟩
    exact p3221225213⟩

private theorem p1277 : Nat.Prime 0x4fd :=
  by norm_num

private theorem p4703 : Nat.Prime 0x125f :=
  by norm_num

private theorem p122279 : Nat.Prime 0x1dda7 :=
  PfA38771.pock_of _ 1 11 17 [(0x2, 1), (0xd, 1), (0x125f, 1)] ⟨p2, p13, p4703, trivial⟩ (by decide +kernel)

private theorem p978233 : Nat.Prime 0xeed39 :=
  PfA38771.pock_of _ 1 3 20 [(0x2, 3), (0x1dda7, 1)] ⟨p2, p122279, trivial⟩ (by decide +kernel)

private theorem p7495221247 : Nat.Prime 0x1bebfffff :=
  PfA38771.pock_of _ 1 3 33 [(0x2, 1), (0x3, 1), (0x4fd, 1), (0xeed39, 1)] ⟨p2, p3, p1277, p978233, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness30 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 30 ∧ p < 2 ^ (30 + 3)) :=
  ⟨by
    refine ⟨0x1bebfffff, ?_, by decide +kernel, by decide +kernel⟩
    exact p7495221247⟩

private theorem p2729 : Nat.Prime 0xaa9 :=
  by norm_num

private theorem p277 : Nat.Prime 0x115 :=
  by norm_num

private theorem p2999911 : Nat.Prime 0x2dc667 :=
  PfA38771.pock_of _ 1 12 22 [(0x2, 1), (0x3, 1), (0x5, 1), (0x13, 2), (0x115, 1)] ⟨p2, p3, p5, p19, p277, trivial⟩ (by decide +kernel)

private theorem p16373514239 : Nat.Prime 0x3cfefffff :=
  PfA38771.pock_of _ 1 11 34 [(0x2, 1), (0xaa9, 1), (0x2dc667, 1)] ⟨p2, p2729, p2999911, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness31 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 31 ∧ p < 2 ^ (31 + 3)) :=
  ⟨by
    refine ⟨0x3cfefffff, ?_, by decide +kernel, by decide +kernel⟩
    exact p16373514239⟩

private theorem p227 : Nat.Prime 0xe3 :=
  by norm_num

private theorem p661 : Nat.Prime 0x295 :=
  by norm_num

private theorem p3719 : Nat.Prime 0xe87 :=
  by norm_num

private theorem p25669140479 : Nat.Prime 0x5f9ffffff :=
  PfA38771.pock_of _ 1 11 35 [(0x2, 1), (0x17, 1), (0xe3, 1), (0x295, 1), (0xe87, 1)] ⟨p2, p23, p227, p661, p3719, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness32 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 32 ∧ p < 2 ^ (32 + 3)) :=
  ⟨by
    refine ⟨0x5f9ffffff, ?_, by decide +kernel, by decide +kernel⟩
    exact p25669140479⟩

private theorem p8287 : Nat.Prime 0x205f :=
  by norm_num

private theorem p1663 : Nat.Prime 0x67f :=
  by norm_num

private theorem p4097633 : Nat.Prime 0x3e8661 :=
  PfA38771.pock_of _ 1 3 22 [(0x2, 5), (0x7, 1), (0xb, 1), (0x67f, 1)] ⟨p2, p7, p11, p1663, trivial⟩ (by decide +kernel)

private theorem p67914169343 : Nat.Prime 0xfcffffbff :=
  PfA38771.pock_of _ 1 5 36 [(0x2, 1), (0x205f, 1), (0x3e8661, 1)] ⟨p2, p8287, p4097633, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness33 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 33 ∧ p < 2 ^ (33 + 3)) :=
  ⟨by
    refine ⟨0xfcffffbff, ?_, by decide +kernel, by decide +kernel⟩
    exact p67914169343⟩

private theorem p271 : Nat.Prime 0x10f :=
  by norm_num

private theorem p63331 : Nat.Prime 0xf763 :=
  by norm_num

private theorem p103079182207 : Nat.Prime 0x17ffff7f7f :=
  PfA38771.pock_of _ 1 3 37 [(0x2, 1), (0x3, 1), (0x7, 1), (0xb, 1), (0xd, 1), (0x10f, 1), (0xf763, 1)] ⟨p2, p3, p7, p11, p13, p271, p63331, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness34 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 34 ∧ p < 2 ^ (34 + 3)) :=
  ⟨by
    refine ⟨0x17ffff7f7f, ?_, by decide +kernel, by decide +kernel⟩
    exact p103079182207⟩

private theorem p31 : Nat.Prime 0x1f :=
  by norm_num

private theorem p1879 : Nat.Prime 0x757 :=
  by norm_num

private theorem p12289 : Nat.Prime 0x3001 :=
  by norm_num

private theorem p122891 : Nat.Prime 0x1e00b :=
  PfA38771.pock_of _ 1 10 17 [(0x2, 1), (0x5, 1), (0x3001, 1)] ⟨p2, p5, p12289, trivial⟩ (by decide +kernel)

private theorem p14316555719 : Nat.Prime 0x355554dc7 :=
  PfA38771.pock_of _ 1 7 34 [(0x2, 1), (0x1f, 1), (0x757, 1), (0x1e00b, 1)] ⟨p2, p31, p1879, p122891, trivial⟩ (by decide +kernel)

private theorem p257698002943 : Nat.Prime 0x3bffff77ff :=
  PfA38771.pock_of _ 1 5 38 [(0x2, 1), (0x3, 2), (0x355554dc7, 1)] ⟨p2, p3, p14316555719, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness35 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 35 ∧ p < 2 ^ (35 + 3)) :=
  ⟨by
    refine ⟨0x3bffff77ff, ?_, by decide +kernel, by decide +kernel⟩
    exact p257698002943⟩

private theorem p509 : Nat.Prime 0x1fd :=
  by norm_num

private theorem p47 : Nat.Prime 0x2f :=
  by norm_num

private theorem p2724121 : Nat.Prime 0x299119 :=
  PfA38771.pock_of _ 1 19 22 [(0x2, 3), (0x3, 2), (0x5, 1), (0x7, 1), (0x17, 1), (0x2f, 1)] ⟨p2, p3, p5, p7, p23, p47, trivial⟩ (by decide +kernel)

private theorem p274542362623 : Nat.Prime 0x3febffffff :=
  PfA38771.pock_of _ 1 6 38 [(0x2, 1), (0x3, 2), (0xb, 1), (0x1fd, 1), (0x299119, 1)] ⟨p2, p3, p11, p509, p2724121, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness36 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 36 ∧ p < 2 ^ (36 + 3)) :=
  ⟨by
    refine ⟨0x3febffffff, ?_, by decide +kernel, by decide +kernel⟩
    exact p274542362623⟩

private theorem p1187 : Nat.Prime 0x4a3 :=
  by norm_num

private theorem p1367 : Nat.Prime 0x557 :=
  by norm_num

private theorem p14947 : Nat.Prime 0x3a63 :=
  by norm_num

private theorem p824616812543 : Nat.Prime 0xbffefdffff :=
  PfA38771.pock_of _ 1 5 40 [(0x2, 1), (0x11, 1), (0x4a3, 1), (0x557, 1), (0x3a63, 1)] ⟨p2, p17, p1187, p1367, p14947, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness37 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 37 ∧ p < 2 ^ (37 + 3)) :=
  ⟨by
    refine ⟨0xbffefdffff, ?_, by decide +kernel, by decide +kernel⟩
    exact p824616812543⟩

private theorem p239 : Nat.Prime 0xef :=
  by norm_num

private theorem p12721 : Nat.Prime 0x31b1 :=
  by norm_num

private theorem p71693 : Nat.Prime 0x1180d :=
  by norm_num

private theorem p2179695900671 : Nat.Prime 0x1fb7ffff7ff :=
  PfA38771.pock_of _ 1 7 41 [(0x2, 1), (0x5, 1), (0xef, 1), (0x31b1, 1), (0x1180d, 1)] ⟨p2, p5, p239, p12721, p71693, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness38 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 38 ∧ p < 2 ^ (38 + 3)) :=
  ⟨by
    refine ⟨0x1fb7ffff7ff, ?_, by decide +kernel, by decide +kernel⟩
    exact p2179695900671⟩

private theorem p13417 : Nat.Prime 0x3469 :=
  by norm_num

private theorem p383 : Nat.Prime 0x17f :=
  by norm_num

private theorem p174649 : Nat.Prime 0x2aa39 :=
  PfA38771.pock_of _ 1 7 18 [(0x2, 3), (0x3, 1), (0x13, 1), (0x17f, 1)] ⟨p2, p3, p19, p383, trivial⟩ (by decide +kernel)

private theorem p3289944948733 : Nat.Prime 0x2fdfffffffd :=
  PfA38771.pock_of _ 1 2 42 [(0x2, 2), (0x3, 3), (0xd, 1), (0x3469, 1), (0x2aa39, 1)] ⟨p2, p3, p13, p13417, p174649, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness39 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 39 ∧ p < 2 ^ (39 + 3)) :=
  ⟨by
    refine ⟨0x2fdfffffffd, ?_, by decide +kernel, by decide +kernel⟩
    exact p3289944948733⟩

private theorem p3067 : Nat.Prime 0xbfb :=
  by norm_num

private theorem p7717 : Nat.Prime 0x1e25 :=
  by norm_num

private theorem p662705093 : Nat.Prime 0x278013c5 :=
  PfA38771.pock_of _ 1 3 30 [(0x2, 2), (0x7, 1), (0xbfb, 1), (0x1e25, 1)] ⟨p2, p7, p3067, p7717, trivial⟩ (by decide +kernel)

private theorem p4393734766591 : Nat.Prime 0x3fefeffffff :=
  PfA38771.pock_of _ 1 14 42 [(0x2, 1), (0x3, 1), (0x5, 1), (0xd, 1), (0x11, 1), (0x278013c5, 1)] ⟨p2, p3, p5, p13, p17, p662705093, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness40 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 40 ∧ p < 2 ^ (40 + 3)) :=
  ⟨by
    refine ⟨0x3fefeffffff, ?_, by decide +kernel, by decide +kernel⟩
    exact p4393734766591⟩

private theorem p97 : Nat.Prime 0x61 :=
  by norm_num

private theorem p61 : Nat.Prime 0x3d :=
  by norm_num

private theorem p563 : Nat.Prime 0x233 :=
  by norm_num

private theorem p480803 : Nat.Prime 0x75623 :=
  PfA38771.pock_of _ 1 2 19 [(0x2, 1), (0x7, 1), (0x3d, 1), (0x233, 1)] ⟨p2, p7, p61, p563, trivial⟩ (by decide +kernel)

private theorem p279827347 : Nat.Prime 0x10add393 :=
  PfA38771.pock_of _ 1 2 29 [(0x2, 1), (0x3, 1), (0x61, 1), (0x75623, 1)] ⟨p2, p3, p97, p480803, trivial⟩ (by decide +kernel)

private theorem p8796092825599 : Nat.Prime 0x7fffffcffff :=
  PfA38771.pock_of _ 1 6 43 [(0x2, 1), (0x3, 1), (0xd, 2), (0x1f, 1), (0x10add393, 1)] ⟨p2, p3, p13, p31, p279827347, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness41 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 41 ∧ p < 2 ^ (41 + 3)) :=
  ⟨by
    refine ⟨0x7fffffcffff, ?_, by decide +kernel, by decide +kernel⟩
    exact p8796092825599⟩

private theorem p1657 : Nat.Prime 0x679 :=
  by norm_num

private theorem p9721 : Nat.Prime 0x25f9 :=
  by norm_num

private theorem p14627 : Nat.Prime 0x3923 :=
  by norm_num

private theorem p117017 : Nat.Prime 0x1c919 :=
  PfA38771.pock_of _ 1 3 17 [(0x2, 3), (0x3923, 1)] ⟨p2, p14627, trivial⟩ (by decide +kernel)

private theorem p26388241317887 : Nat.Prime 0x17fffdbfffff :=
  PfA38771.pock_of _ 1 5 45 [(0x2, 1), (0x7, 1), (0x679, 1), (0x25f9, 1), (0x1c919, 1)] ⟨p2, p7, p1657, p9721, p117017, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness42 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 42 ∧ p < 2 ^ (42 + 3)) :=
  ⟨by
    refine ⟨0x17fffdbfffff, ?_, by decide +kernel, by decide +kernel⟩
    exact p26388241317887⟩

private theorem p37 : Nat.Prime 0x25 :=
  by norm_num

private theorem p719 : Nat.Prime 0x2cf :=
  by norm_num

private theorem p59793541273 : Nat.Prime 0xdebf90899 :=
  PfA38771.pock_of _ 1 5 36 [(0x2, 3), (0x3, 2), (0x13, 1), (0x1f, 1), (0x25, 1), (0x35, 1), (0x2cf, 1)] ⟨p2, p3, p19, p31, p37, p53, p719, trivial⟩ (by decide +kernel)

private theorem p239174165093 : Nat.Prime 0x37afe42265 :=
  PfA38771.pock_of _ 1 2 38 [(0x2, 2), (0xdebf90899, 1)] ⟨p2, p59793541273, trivial⟩ (by decide +kernel)

private theorem p70317204537343 : Nat.Prime 0x3ff3ffff7fff :=
  PfA38771.pock_of _ 1 6 46 [(0x2, 1), (0x3, 1), (0x7, 2), (0x37afe42265, 1)] ⟨p2, p3, p7, p239174165093, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness43 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 43 ∧ p < 2 ^ (43 + 3)) :=
  ⟨by
    refine ⟨0x3ff3ffff7fff, ?_, by decide +kernel, by decide +kernel⟩
    exact p70317204537343⟩

private theorem p10399 : Nat.Prime 0x289f :=
  by norm_num

private theorem p40733798113 : Nat.Prime 0x97bec6ee1 :=
  PfA38771.pock_of _ 1 11 36 [(0x2, 5), (0x3, 2), (0x7, 1), (0x1d, 1), (0x43, 1), (0x289f, 1)] ⟨p2, p3, p7, p29, p67, p10399, trivial⟩ (by decide +kernel)

private theorem p140694538682303 : Nat.Prime 0x7ff5ffffffbf :=
  PfA38771.pock_of _ 1 5 47 [(0x2, 1), (0xb, 1), (0x9d, 1), (0x97bec6ee1, 1)] ⟨p2, p11, p157, p40733798113, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness44 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 44 ∧ p < 2 ^ (44 + 3)) :=
  ⟨by
    refine ⟨0x7ff5ffffffbf, ?_, by decide +kernel, by decide +kernel⟩
    exact p140694538682303⟩

private theorem p126961 : Nat.Prime 0x1eff1 :=
  PfA38771.pock_of _ 1 17 17 [(0x2, 4), (0x3, 1), (0x5, 1), (0x17, 2)] ⟨p2, p3, p5, p23, trivial⟩ (by decide +kernel)

private theorem p127 : Nat.Prime 0x7f :=
  by norm_num

private theorem p576581 : Nat.Prime 0x8cc45 :=
  PfA38771.pock_of _ 1 3 20 [(0x2, 2), (0x5, 1), (0x7f, 1), (0xe3, 1)] ⟨p2, p5, p127, p227, trivial⟩ (by decide +kernel)

private theorem p136304545234943 : Nat.Prime 0x7bf7dfffffff :=
  PfA38771.pock_of _ 1 5 47 [(0x2, 1), (0x7, 2), (0x13, 1), (0x1eff1, 1), (0x8cc45, 1)] ⟨p2, p7, p19, p126961, p576581, trivial⟩ (by decide +kernel)

private theorem p272609090469887 : Nat.Prime 0xf7efbfffffff :=
  PfA38771.pock_of _ 1 5 48 [(0x2, 1), (0x7bf7dfffffff, 1)] ⟨p2, p136304545234943, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness45 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 45 ∧ p < 2 ^ (45 + 3)) :=
  ⟨by
    refine ⟨0xf7efbfffffff, ?_, by decide +kernel, by decide +kernel⟩
    exact p272609090469887⟩

private theorem p1801 : Nat.Prime 0x709 :=
  by norm_num

private theorem p1987 : Nat.Prime 0x7c3 :=
  by norm_num

private theorem p554153851977727 : Nat.Prime 0x1f7ffff7f7fff :=
  PfA38771.pock_of _ 1 3 49 [(0x2, 1), (0x3, 1), (0x7, 1), (0xb, 1), (0xd, 1), (0x13, 1), (0x17, 1), (0x3b, 1), (0x709, 1), (0x7c3, 1)] ⟨p2, p3, p7, p11, p13, p19, p23, p59, p1801, p1987, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness46 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 46 ∧ p < 2 ^ (46 + 3)) :=
  ⟨by
    refine ⟨0x1f7ffff7f7fff, ?_, by decide +kernel, by decide +kernel⟩
    exact p554153851977727⟩

private theorem p521 : Nat.Prime 0x209 :=
  by norm_num

private theorem p43067 : Nat.Prime 0xa83b :=
  by norm_num

private theorem p258403 : Nat.Prime 0x3f163 :=
  PfA38771.pock_of _ 1 2 18 [(0x2, 1), (0x3, 1), (0xa83b, 1)] ⟨p2, p3, p43067, trivial⟩ (by decide +kernel)

private theorem p27703902437 : Nat.Prime 0x6734800e5 :=
  PfA38771.pock_of _ 1 2 35 [(0x2, 2), (0x7, 2), (0x223, 1), (0x3f163, 1)] ⟨p2, p7, p547, p258403, trivial⟩ (by decide +kernel)

private theorem p1125831187234807 : Nat.Prime 0x3ffeffffdfff7 :=
  PfA38771.pock_of _ 1 5 50 [(0x2, 1), (0x3, 1), (0xd, 1), (0x209, 1), (0x6734800e5, 1)] ⟨p2, p3, p13, p521, p27703902437, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness47 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 47 ∧ p < 2 ^ (47 + 3)) :=
  ⟨by
    refine ⟨0x3ffeffffdfff7, ?_, by decide +kernel, by decide +kernel⟩
    exact p1125831187234807⟩

private theorem p191 : Nat.Prime 0xbf :=
  by norm_num

private theorem p599 : Nat.Prime 0x257 :=
  by norm_num

private theorem p2411 : Nat.Prime 0x96b :=
  by norm_num

private theorem p2689 : Nat.Prime 0xa81 :=
  by norm_num

private theorem p90764507 : Nat.Prime 0x568f4db :=
  PfA38771.pock_of _ 1 2 27 [(0x2, 1), (0x7, 1), (0x96b, 1), (0xa81, 1)] ⟨p2, p7, p2411, p2689, trivial⟩ (by decide +kernel)

private theorem p3267522253 : Nat.Prime 0xc2c26ecd :=
  PfA38771.pock_of _ 1 2 32 [(0x2, 2), (0x3, 2), (0x568f4db, 1)] ⟨p2, p3, p90764507, trivial⟩ (by decide +kernel)

private theorem p2243003720660863 : Nat.Prime 0x7f7fffffff77f :=
  PfA38771.pock_of _ 1 3 51 [(0x2, 1), (0x3, 1), (0xbf, 1), (0x257, 1), (0xc2c26ecd, 1)] ⟨p2, p3, p191, p599, p3267522253, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness48 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 48 ∧ p < 2 ^ (48 + 3)) :=
  ⟨by
    refine ⟨0x7f7fffffff77f, ?_, by decide +kernel, by decide +kernel⟩
    exact p2243003720660863⟩

private theorem p137 : Nat.Prime 0x89 :=
  by norm_num

private theorem p17257 : Nat.Prime 0x4369 :=
  by norm_num

private theorem p94397 : Nat.Prime 0x170bd :=
  by norm_num

private theorem p13215581 : Nat.Prime 0xc9a75d :=
  PfA38771.pock_of _ 1 2 24 [(0x2, 2), (0x5, 1), (0x7, 1), (0x170bd, 1)] ⟨p2, p5, p7, p94397, trivial⟩ (by decide +kernel)

private theorem p158586973 : Nat.Prime 0x973d85d :=
  PfA38771.pock_of _ 1 6 28 [(0x2, 2), (0x3, 1), (0xc9a75d, 1)] ⟨p2, p3, p13215581, trivial⟩ (by decide +kernel)

private theorem p951521839 : Nat.Prime 0x38b7122f :=
  PfA38771.pock_of _ 1 7 30 [(0x2, 1), (0x3, 1), (0x973d85d, 1)] ⟨p2, p3, p158586973, trivial⟩ (by decide +kernel)

private theorem p4499192990920703 : Nat.Prime 0xffbfdffffefff :=
  PfA38771.pock_of _ 1 5 52 [(0x2, 1), (0x89, 1), (0x4369, 1), (0x38b7122f, 1)] ⟨p2, p137, p17257, p951521839, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness49 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 49 ∧ p < 2 ^ (49 + 3)) :=
  ⟨by
    refine ⟨0xffbfdffffefff, ?_, by decide +kernel, by decide +kernel⟩
    exact p4499192990920703⟩

private theorem p281 : Nat.Prime 0x119 :=
  by norm_num

private theorem p2311 : Nat.Prime 0x907 :=
  by norm_num

private theorem p5417 : Nat.Prime 0x1529 :=
  by norm_num

private theorem p141121 : Nat.Prime 0x22741 :=
  PfA38771.pock_of _ 1 11 18 [(0x2, 6), (0x3, 2), (0x5, 1), (0x7, 2)] ⟨p2, p3, p5, p7, trivial⟩ (by decide +kernel)

private theorem p8935713819066367 : Nat.Prime 0x1fbefbffffffff :=
  PfA38771.pock_of _ 1 3 53 [(0x2, 1), (0x3, 2), (0x119, 1), (0x907, 1), (0x1529, 1), (0x22741, 1)] ⟨p2, p3, p281, p2311, p5417, p141121, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness50 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 50 ∧ p < 2 ^ (50 + 3)) :=
  ⟨by
    refine ⟨0x1fbefbffffffff, ?_, by decide +kernel, by decide +kernel⟩
    exact p8935713819066367⟩

private theorem p541 : Nat.Prime 0x21d :=
  by norm_num

private theorem p9643 : Nat.Prime 0x25ab :=
  by norm_num

private theorem p9199423 : Nat.Prime 0x8c5f3f :=
  PfA38771.pock_of _ 1 3 24 [(0x2, 1), (0x3, 2), (0x35, 1), (0x25ab, 1)] ⟨p2, p3, p53, p9643, trivial⟩ (by decide +kernel)

private theorem p79630205489 : Nat.Prime 0x128a548231 :=
  PfA38771.pock_of _ 1 3 37 [(0x2, 4), (0x21d, 1), (0x8c5f3f, 1)] ⟨p2, p541, p9199423, trivial⟩ (by decide +kernel)

private theorem p17944029765302239 : Nat.Prime 0x3fbffffffff7df :=
  PfA38771.pock_of _ 1 3 54 [(0x2, 1), (0x3, 4), (0xd, 1), (0x6b, 1), (0x128a548231, 1)] ⟨p2, p3, p13, p107, p79630205489, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness51 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 51 ∧ p < 2 ^ (51 + 3)) :=
  ⟨by
    refine ⟨0x3fbffffffff7df, ?_, by decide +kernel, by decide +kernel⟩
    exact p17944029765302239⟩

private theorem p1787 : Nat.Prime 0x6fb :=
  by norm_num

private theorem p2399 : Nat.Prime 0x95f :=
  by norm_num

private theorem p2447 : Nat.Prime 0x98f :=
  by norm_num

private theorem p6133 : Nat.Prime 0x17f5 :=
  by norm_num

private theorem p13510798882111231 : Nat.Prime 0x2ffffffffffeff :=
  PfA38771.pock_of _ 1 6 54 [(0x2, 1), (0x3, 1), (0x5, 1), (0x7, 1), (0x6fb, 1), (0x95f, 1), (0x98f, 1), (0x17f5, 1)] ⟨p2, p3, p5, p7, p1787, p2399, p2447, p6133, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness52 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 52 ∧ p < 2 ^ (52 + 3)) :=
  ⟨by
    refine ⟨0x2ffffffffffeff, ?_, by decide +kernel, by decide +kernel⟩
    exact p13510798882111231⟩

private theorem p523 : Nat.Prime 0x20b :=
  by norm_num

private theorem p486391 : Nat.Prime 0x76bf7 :=
  PfA38771.pock_of _ 1 3 19 [(0x2, 1), (0x3, 1), (0x5, 1), (0x1f, 1), (0x20b, 1)] ⟨p2, p3, p5, p31, p523, trivial⟩ (by decide +kernel)

private theorem p2239 : Nat.Prime 0x8bf :=
  by norm_num

private theorem p7877 : Nat.Prime 0x1ec5 :=
  by norm_num

private theorem p246912443 : Nat.Prime 0xeb795bb :=
  PfA38771.pock_of _ 1 2 28 [(0x2, 1), (0x7, 1), (0x8bf, 1), (0x1ec5, 1)] ⟨p2, p7, p2239, p7877, trivial⟩ (by decide +kernel)

private theorem p36028797018963901 : Nat.Prime 0x7fffffffffffbd :=
  PfA38771.pock_of _ 1 2 55 [(0x2, 2), (0x3, 1), (0x5, 2), (0x76bf7, 1), (0xeb795bb, 1)] ⟨p2, p3, p5, p486391, p246912443, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness53 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 53 ∧ p < 2 ^ (53 + 3)) :=
  ⟨by
    refine ⟨0x7fffffffffffbd, ?_, by decide +kernel, by decide +kernel⟩
    exact p36028797018963901⟩

private theorem p103 : Nat.Prime 0x67 :=
  by norm_num

private theorem p7247 : Nat.Prime 0x1c4f :=
  by norm_num

private theorem p4478647 : Nat.Prime 0x4456b7 :=
  PfA38771.pock_of _ 1 5 23 [(0x2, 1), (0x3, 1), (0x67, 1), (0x1c4f, 1)] ⟨p2, p3, p103, p7247, trivial⟩ (by decide +kernel)

private theorem p2179 : Nat.Prime 0x883 :=
  by norm_num

private theorem p14843 : Nat.Prime 0x39fb :=
  by norm_num

private theorem p3687090259 : Nat.Prime 0xdbc48853 :=
  PfA38771.pock_of _ 1 10 32 [(0x2, 1), (0x3, 1), (0x13, 1), (0x883, 1), (0x39fb, 1)] ⟨p2, p3, p19, p2179, p14843, trivial⟩ (by decide +kernel)

private theorem p99079054363197439 : Nat.Prime 0x15fffdfffffffff :=
  PfA38771.pock_of _ 1 3 57 [(0x2, 1), (0x3, 1), (0x4456b7, 1), (0xdbc48853, 1)] ⟨p2, p3, p4478647, p3687090259, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness54 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 54 ∧ p < 2 ^ (54 + 3)) :=
  ⟨by
    refine ⟨0x15fffdfffffffff, ?_, by decide +kernel, by decide +kernel⟩
    exact p99079054363197439⟩

private theorem p349 : Nat.Prime 0x15d :=
  by norm_num

private theorem p479 : Nat.Prime 0x1df :=
  by norm_num

private theorem p1493 : Nat.Prime 0x5d5 :=
  by norm_num

private theorem p79 : Nat.Prime 0x4f :=
  by norm_num

private theorem p201451 : Nat.Prime 0x312eb :=
  PfA38771.pock_of _ 1 2 18 [(0x2, 1), (0x3, 1), (0x5, 2), (0x11, 1), (0x4f, 1)] ⟨p2, p3, p5, p17, p79, trivial⟩ (by decide +kernel)

private theorem p4431923 : Nat.Prime 0x43a033 :=
  PfA38771.pock_of _ 1 2 23 [(0x2, 1), (0xb, 1), (0x312eb, 1)] ⟨p2, p11, p201451, trivial⟩ (by decide +kernel)

private theorem p6338952875363 : Nat.Prime 0x5c3e708cd63 :=
  PfA38771.pock_of _ 1 2 43 [(0x2, 1), (0x1df, 1), (0x5d5, 1), (0x43a033, 1)] ⟨p2, p479, p1493, p4431923, trivial⟩ (by decide +kernel)

private theorem p252201579099192319 : Nat.Prime 0x37ffffffdfffbff :=
  PfA38771.pock_of _ 1 3 58 [(0x2, 1), (0x3, 1), (0x13, 1), (0x15d, 1), (0x5c3e708cd63, 1)] ⟨p2, p3, p19, p349, p6338952875363, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness55 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 55 ∧ p < 2 ^ (55 + 3)) :=
  ⟨by
    refine ⟨0x37ffffffdfffbff, ?_, by decide +kernel, by decide +kernel⟩
    exact p252201579099192319⟩

private theorem p25163 : Nat.Prime 0x624b :=
  by norm_num

private theorem p16567 : Nat.Prime 0x40b7 :=
  by norm_num

private theorem p21487 : Nat.Prime 0x53ef :=
  by norm_num

private theorem p83298180187 : Nat.Prime 0x1364f55c5b :=
  PfA38771.pock_of _ 1 2 37 [(0x2, 1), (0x3, 2), (0xd, 1), (0x40b7, 1), (0x53ef, 1)] ⟨p2, p3, p13, p16567, p21487, trivial⟩ (by decide +kernel)

private theorem p431782614257369087 : Nat.Prime 0x5fdfffffeffffff :=
  PfA38771.pock_of _ 1 5 59 [(0x2, 1), (0x67, 1), (0x624b, 1), (0x1364f55c5b, 1)] ⟨p2, p103, p25163, p83298180187, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness56 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 56 ∧ p < 2 ^ (56 + 3)) :=
  ⟨by
    refine ⟨0x5fdfffffeffffff, ?_, by decide +kernel, by decide +kernel⟩
    exact p431782614257369087⟩

private theorem p167 : Nat.Prime 0xa7 :=
  by norm_num

private theorem p229 : Nat.Prime 0xe5 :=
  by norm_num

private theorem p229459 : Nat.Prime 0x38053 :=
  PfA38771.pock_of _ 1 2 18 [(0x2, 1), (0x3, 1), (0xa7, 1), (0xe5, 1)] ⟨p2, p3, p167, p229, trivial⟩ (by decide +kernel)

private theorem p73 : Nat.Prime 0x49 :=
  by norm_num

private theorem p1217 : Nat.Prime 0x4c1 :=
  by norm_num

private theorem p128641769 : Nat.Prime 0x7aaeae9 :=
  PfA38771.pock_of _ 1 3 27 [(0x2, 3), (0x49, 1), (0xb5, 1), (0x4c1, 1)] ⟨p2, p73, p181, p1217, trivial⟩ (by decide +kernel)

private theorem p1116312165448417279 : Nat.Prime 0xf7defffffffffff :=
  PfA38771.pock_of _ 1 3 60 [(0x2, 1), (0x3, 2), (0xb, 1), (0xbf, 1), (0x38053, 1), (0x7aaeae9, 1)] ⟨p2, p3, p11, p191, p229459, p128641769, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness57 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 57 ∧ p < 2 ^ (57 + 3)) :=
  ⟨by
    refine ⟨0xf7defffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    exact p1116312165448417279⟩

private theorem p337 : Nat.Prime 0x151 :=
  by norm_num

private theorem p769 : Nat.Prime 0x301 :=
  by norm_num

private theorem p106123 : Nat.Prime 0x19e8b :=
  PfA38771.pock_of _ 1 2 17 [(0x2, 1), (0x3, 1), (0x17, 1), (0x301, 1)] ⟨p2, p3, p23, p769, trivial⟩ (by decide +kernel)

private theorem p636739 : Nat.Prime 0x9b743 :=
  PfA38771.pock_of _ 1 2 20 [(0x2, 1), (0x3, 1), (0x19e8b, 1)] ⟨p2, p3, p106123, trivial⟩ (by decide +kernel)

private theorem p233577514327 : Nat.Prime 0x36624e0557 :=
  PfA38771.pock_of _ 1 3 38 [(0x2, 1), (0x3, 1), (0xd, 1), (0x125f, 1), (0x9b743, 1)] ⟨p2, p3, p13, p4703, p636739, trivial⟩ (by decide +kernel)

private theorem p1729382222550532031 : Nat.Prime 0x17fffff7ffffffbf :=
  PfA38771.pock_of _ 1 11 61 [(0x2, 1), (0x5, 1), (0xd, 3), (0x151, 1), (0x36624e0557, 1)] ⟨p2, p5, p13, p337, p233577514327, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness58 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 58 ∧ p < 2 ^ (58 + 3)) :=
  ⟨by
    refine ⟨0x17fffff7ffffffbf, ?_, by decide +kernel, by decide +kernel⟩
    exact p1729382222550532031⟩

private theorem p2423 : Nat.Prime 0x977 :=
  by norm_num

private theorem p61379 : Nat.Prime 0xefc3 :=
  by norm_num

private theorem p2394761 : Nat.Prime 0x248a89 :=
  PfA38771.pock_of _ 1 3 22 [(0x2, 3), (0x5, 1), (0x13, 1), (0x17, 1), (0x89, 1)] ⟨p2, p5, p19, p23, p137, trivial⟩ (by decide +kernel)

private theorem p234686579 : Nat.Prime 0xdfd0873 :=
  PfA38771.pock_of _ 1 2 28 [(0x2, 1), (0x7, 2), (0x248a89, 1)] ⟨p2, p7, p2394761, trivial⟩ (by decide +kernel)

private theorem p2303591209332899839 : Nat.Prime 0x1ff7fffffbffffff :=
  PfA38771.pock_of _ 1 19 61 [(0x2, 1), (0x3, 1), (0xb, 1), (0x977, 1), (0xefc3, 1), (0xdfd0873, 1)] ⟨p2, p3, p11, p2423, p61379, p234686579, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness59 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 59 ∧ p < 2 ^ (59 + 3)) :=
  ⟨by
    refine ⟨0x1ff7fffffbffffff, ?_, by decide +kernel, by decide +kernel⟩
    exact p2303591209332899839⟩

private theorem p269 : Nat.Prime 0x10d :=
  by norm_num

private theorem p98939 : Nat.Prime 0x1827b :=
  by norm_num

private theorem p33703 : Nat.Prime 0x83a7 :=
  by norm_num

private theorem p124542561089 : Nat.Prime 0x1cff50ab41 :=
  PfA38771.pock_of _ 1 6 37 [(0x2, 6), (0xb, 1), (0x1d, 1), (0xb5, 1), (0x83a7, 1)] ⟨p2, p11, p29, p181, p33703, trivial⟩ (by decide +kernel)

private theorem p6629298650952499199 : Nat.Prime 0x5bffffffdfffffff :=
  PfA38771.pock_of _ 1 13 63 [(0x2, 1), (0x10d, 1), (0x1827b, 1), (0x1cff50ab41, 1)] ⟨p2, p269, p98939, p124542561089, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness60 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 60 ∧ p < 2 ^ (60 + 3)) :=
  ⟨by
    refine ⟨0x5bffffffdfffffff, ?_, by decide +kernel, by decide +kernel⟩
    exact p6629298650952499199⟩

private theorem p3361 : Nat.Prime 0xd21 :=
  by norm_num

private theorem p1087 : Nat.Prime 0x43f :=
  by norm_num

private theorem p115223 : Nat.Prime 0x1c217 :=
  PfA38771.pock_of _ 1 5 17 [(0x2, 1), (0x35, 1), (0x43f, 1)] ⟨p2, p53, p1087, trivial⟩ (by decide +kernel)

private theorem p179 : Nat.Prime 0xb3 :=
  by norm_num

private theorem p2097523 : Nat.Prime 0x200173 :=
  PfA38771.pock_of _ 1 2 22 [(0x2, 1), (0x3, 3), (0x7, 1), (0x1f, 1), (0xb3, 1)] ⟨p2, p3, p7, p31, p179, trivial⟩ (by decide +kernel)

private theorem p16068843470457896959 : Nat.Prime 0xdeffffffffff7fff :=
  PfA38771.pock_of _ 1 3 64 [(0x2, 1), (0x3, 2), (0x7, 1), (0x9d, 1), (0xd21, 1), (0x1c217, 1), (0x200173, 1)] ⟨p2, p3, p7, p157, p3361, p115223, p2097523, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness61 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 61 ∧ p < 2 ^ (61 + 3)) :=
  ⟨by
    refine ⟨0xdeffffffffff7fff, ?_, by decide +kernel, by decide +kernel⟩
    exact p16068843470457896959⟩

private theorem p419 : Nat.Prime 0x1a3 :=
  by norm_num

private theorem p11789 : Nat.Prime 0x2e0d :=
  by norm_num

private theorem p181816465529 : Nat.Prime 0x2a551b1879 :=
  PfA38771.pock_of _ 1 3 38 [(0x2, 3), (0x2b, 1), (0x6b, 1), (0x1a3, 1), (0x2e0d, 1)] ⟨p2, p43, p107, p419, p11789, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness62 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 62 ∧ p < 2 ^ (62 + 3)) :=
  ⟨by
    refine ⟨0x1ff7fffffbffffffd, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x1, 0x766ed40e7ebb6be9, 0xbb8cddc19fce4ac7, 0x2a551b1879)]
      _ _ p181816465529 (by decide +kernel)⟩

private theorem p2887 : Nat.Prime 0xb47 :=
  by norm_num

private theorem p8343431 : Nat.Prime 0x7f4f87 :=
  PfA38771.pock_of _ 1 13 23 [(0x2, 1), (0x5, 1), (0x11, 2), (0xb47, 1)] ⟨p2, p5, p17, p2887, trivial⟩ (by decide +kernel)

private theorem p101139070583 : Nat.Prime 0x178c5bbe77 :=
  PfA38771.pock_of _ 1 5 37 [(0x2, 1), (0xb, 1), (0x13, 1), (0x1d, 1), (0x7f4f87, 1)] ⟨p2, p11, p19, p29, p8343431, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness63 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 63 ∧ p < 2 ^ (63 + 3)) :=
  ⟨by
    refine ⟨0x3fffffbffdfffbfff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x3fffffbff15dfbfff, 0x792ebeb1f327781a, 0x30cfde135f3273c19, 0x178c5bbe77)]
      _ _ p101139070583 (by decide +kernel)⟩

private theorem p307 : Nat.Prime 0x133 :=
  by norm_num

private theorem p1637 : Nat.Prime 0x665 :=
  by norm_num

private theorem p1789 : Nat.Prime 0x6fd :=
  by norm_num

private theorem p329177 : Nat.Prime 0x505d9 :=
  PfA38771.pock_of _ 1 3 19 [(0x2, 3), (0x17, 1), (0x6fd, 1)] ⟨p2, p23, p1789, trivial⟩ (by decide +kernel)

private theorem p661723455773 : Nat.Prime 0x9a11caa11d :=
  PfA38771.pock_of _ 1 2 40 [(0x2, 2), (0x133, 1), (0x665, 1), (0x505d9, 1)] ⟨p2, p307, p1637, p329177, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness64 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 64 ∧ p < 2 ^ (64 + 3)) :=
  ⟨by
    refine ⟨0x7fff7ff7fbfffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x7fff7fd5bee9fffff, 0x48974f7f5c00353c7, 0x3fe703af78516e5d4, 0x9a11caa11d)]
      _ _ p661723455773 (by decide +kernel)⟩

private theorem p2383 : Nat.Prime 0x94f :=
  by norm_num

private theorem p701 : Nat.Prime 0x2bd :=
  by norm_num

private theorem p2230583 : Nat.Prime 0x220937 :=
  PfA38771.pock_of _ 1 5 22 [(0x2, 1), (0x25, 1), (0x2b, 1), (0x2bd, 1)] ⟨p2, p37, p43, p701, trivial⟩ (by decide +kernel)

private theorem p42523834313 : Nat.Prime 0x9e69e37c9 :=
  PfA38771.pock_of _ 1 3 36 [(0x2, 3), (0x94f, 1), (0x220937, 1)] ⟨p2, p2383, p2230583, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness65 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 65 ∧ p < 2 ^ (65 + 3)) :=
  ⟨by
    refine ⟨0xfffffdfbffffffeff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0xc3fecdae6325f2223, 0x2688b6ce0fcec6063, 0x9daae63941e038be3, 0x9e69e37c9)]
      _ _ p42523834313 (by decide +kernel)⟩

private theorem p1153 : Nat.Prime 0x481 :=
  by norm_num

private theorem p1237 : Nat.Prime 0x4d5 :=
  by norm_num

private theorem p8557567 : Nat.Prime 0x8293ff :=
  PfA38771.pock_of _ 1 5 24 [(0x2, 1), (0x3, 1), (0x481, 1), (0x4d5, 1)] ⟨p2, p3, p1153, p1237, trivial⟩ (by decide +kernel)

private theorem p23117 : Nat.Prime 0x5a4d :=
  by norm_num

private theorem p395650552679 : Nat.Prime 0x5c1e9c5367 :=
  PfA38771.pock_of _ 1 7 39 [(0x2, 1), (0x8293ff, 1), (0x5a4d, 1)] ⟨p2, p8557567, p23117, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness66 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 66 ∧ p < 2 ^ (66 + 3)) :=
  ⟨by
    refine ⟨0xff7fffffffffffff7, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x2709fe9e84638986b, 0x6ab04675de565b65a, 0xfd56583227ffe6f69, 0x5c1e9c5367)]
      _ _ p395650552679 (by decide +kernel)⟩

private theorem p11933 : Nat.Prime 0x2e9d :=
  by norm_num

private theorem p188437 : Nat.Prime 0x2e015 :=
  PfA38771.pock_of _ 1 5 18 [(0x2, 2), (0x3, 1), (0x29, 1), (0x17f, 1)] ⟨p2, p3, p41, p383, trivial⟩ (by decide +kernel)

private theorem p903944725843 : Nat.Prime 0xd2774de553 :=
  PfA38771.pock_of _ 1 2 40 [(0x2, 1), (0x3, 1), (0x43, 1), (0x2e9d, 1), (0x2e015, 1)] ⟨p2, p3, p67, p11933, p188437, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness67 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 67 ∧ p < 2 ^ (67 + 3)) :=
  ⟨by
    refine ⟨0x3bfffffdfffffffff7, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x1e1dd49f57125b9e1a, 0x24a561577d86e0e38e, 0xd2774de553)]
      _ _ p903944725843 (by decide +kernel)⟩

private theorem p1423 : Nat.Prime 0x58f :=
  by norm_num

private theorem p4931 : Nat.Prime 0x1343 :=
  by norm_num

private theorem p7043 : Nat.Prime 0x1b83 :=
  by norm_num

private theorem p1680260074607 : Nat.Prime 0x187374e0c6f :=
  PfA38771.pock_of _ 1 5 41 [(0x2, 1), (0x11, 1), (0x58f, 1), (0x1343, 1), (0x1b83, 1)] ⟨p2, p17, p1423, p4931, p7043, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness68 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 68 ∧ p < 2 ^ (68 + 3)) :=
  ⟨by
    refine ⟨0x7ffffd7ffff7ffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x7ffffd7fff2ddfffff, 0x74ef0c7903cb6b4485, 0x62a459b6e4f744f401, 0x187374e0c6f)]
      _ _ p1680260074607 (by decide +kernel)⟩

private theorem p4723 : Nat.Prime 0x1273 :=
  by norm_num

private theorem p34591 : Nat.Prime 0x871f :=
  by norm_num

private theorem p6534931721 : Nat.Prime 0x185832509 :=
  PfA38771.pock_of _ 1 3 33 [(0x2, 3), (0x5, 1), (0x1273, 1), (0x871f, 1)] ⟨p2, p5, p4723, p34591, trivial⟩ (by decide +kernel)

private theorem p1215497300107 : Nat.Prime 0x11b0148e88b :=
  PfA38771.pock_of _ 1 3 41 [(0x2, 1), (0x3, 1), (0x1f, 1), (0x185832509, 1)] ⟨p2, p3, p31, p6534931721, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness69 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 69 ∧ p < 2 ^ (69 + 3)) :=
  ⟨by
    refine ⟨0xffffffffffcff7ffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0xe0ac6f24c2df945d45, 0xbab68eb780593ce944, 0x11b0148e88b)]
      _ _ p1215497300107 (by decide +kernel)⟩

private theorem p63079 : Nat.Prime 0xf667 :=
  by norm_num

private theorem p295966669 : Nat.Prime 0x11a417cd :=
  PfA38771.pock_of _ 1 2 29 [(0x2, 2), (0x3, 1), (0x11, 1), (0x17, 1), (0xf667, 1)] ⟨p2, p3, p17, p23, p63079, trivial⟩ (by decide +kernel)

private theorem p2959666691 : Nat.Prime 0xb068ee03 :=
  PfA38771.pock_of _ 1 2 32 [(0x2, 1), (0x5, 1), (0x11a417cd, 1)] ⟨p2, p5, p295966669, trivial⟩ (by decide +kernel)

private theorem p432111336887 : Nat.Prime 0x649bd7bdb7 :=
  PfA38771.pock_of _ 1 5 39 [(0x2, 1), (0x49, 1), (0xb068ee03, 1)] ⟨p2, p73, p2959666691, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness70 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 70 ∧ p < 2 ^ (70 + 3)) :=
  ⟨by
    refine ⟨0x1ffff9fffffffffffdf, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x1ffdf093da420ffffdf, 0x19ecb88ba403831a9a3, 0x193275846ecdaea0946, 0x649bd7bdb7)]
      _ _ p432111336887 (by decide +kernel)⟩

private theorem p3833 : Nat.Prime 0xef9 :=
  by norm_num

private theorem p229981 : Nat.Prime 0x3825d :=
  PfA38771.pock_of _ 1 2 18 [(0x2, 2), (0x3, 1), (0x5, 1), (0xef9, 1)] ⟨p2, p3, p5, p3833, trivial⟩ (by decide +kernel)

private theorem p527966461777 : Nat.Prime 0x7aed40df51 :=
  PfA38771.pock_of _ 1 7 39 [(0x2, 4), (0x3, 1), (0xd, 2), (0x11b, 1), (0x3825d, 1)] ⟨p2, p3, p13, p283, p229981, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness71 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 71 ∧ p < 2 ^ (71 + 3)) :=
  ⟨by
    refine ⟨0x3dfffffffff7ffffeff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x4345adbb292180bc66, 0x333074f0d3881c5b000, 0x7aed40df51)]
      _ _ p527966461777 (by decide +kernel)⟩

private theorem p15083 : Nat.Prime 0x3aeb :=
  by norm_num

private theorem p601 : Nat.Prime 0x259 :=
  by norm_num

private theorem p5827 : Nat.Prime 0x16c3 :=
  by norm_num

private theorem p119068919 : Nat.Prime 0x718d8f7 :=
  PfA38771.pock_of _ 1 7 27 [(0x2, 1), (0x11, 1), (0x259, 1), (0x16c3, 1)] ⟨p2, p17, p601, p5827, trivial⟩ (by decide +kernel)

private theorem p10775499031663 : Nat.Prime 0x9ccddcac46f :=
  PfA38771.pock_of _ 1 3 44 [(0x2, 1), (0x3, 1), (0x3aeb, 1), (0x718d8f7, 1)] ⟨p2, p3, p15083, p119068919, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness72 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 72 ∧ p < 2 ^ (72 + 3)) :=
  ⟨by
    refine ⟨0x6fffffffbfffffbffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x482e3a5709b455f1e86, 0x1efd631577fa767fe18, 0x9ccddcac46f)]
      _ _ p10775499031663 (by decide +kernel)⟩

private theorem p18575621 : Nat.Prime 0x11b7105 :=
  PfA38771.pock_of _ 1 3 25 [(0x2, 2), (0x5, 1), (0x7, 1), (0x115, 1), (0x1df, 1)] ⟨p2, p5, p7, p277, p479, trivial⟩ (by decide +kernel)

private theorem p3623 : Nat.Prime 0xe27 :=
  by norm_num

private theorem p1615187397193 : Nat.Prime 0x17810abca49 :=
  PfA38771.pock_of _ 1 10 41 [(0x2, 3), (0x3, 1), (0x11b7105, 1), (0xe27, 1)] ⟨p2, p3, p18575621, p3623, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness73 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 73 ∧ p < 2 ^ (73 + 3)) :=
  ⟨by
    refine ⟨0xfff7ffefff7ffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0xd2c4033e8547b730289, 0x4378ac313c628c2a5bd, 0x17810abca49)]
      _ _ p1615187397193 (by decide +kernel)⟩

private theorem p89 : Nat.Prime 0x59 :=
  by norm_num

private theorem p81421 : Nat.Prime 0x13e0d :=
  by norm_num

private theorem p1405814987 : Nat.Prime 0x53cb08cb :=
  PfA38771.pock_of _ 1 2 31 [(0x2, 1), (0x59, 1), (0x61, 1), (0x13e0d, 1)] ⟨p2, p89, p97, p81421, trivial⟩ (by decide +kernel)

private theorem p48205395904231 : Nat.Prime 0x2bd7b17fc6e7 :=
  PfA38771.pock_of _ 1 3 46 [(0x2, 1), (0x3, 3), (0x5, 1), (0x7f, 1), (0x53cb08cb, 1)] ⟨p2, p3, p5, p127, p1405814987, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness74 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 74 ∧ p < 2 ^ (74 + 3)) :=
  ⟨by
    refine ⟨0x1ffdf7fffff7ffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x1eca0a8dc95a309686b, 0x137091ddc3bcfcef8e70, 0x2bd7b17fc6e7)]
      _ _ p48205395904231 (by decide +kernel)⟩

private theorem p151 : Nat.Prime 0x97 :=
  by norm_num

private theorem p364213 : Nat.Prime 0x58eb5 :=
  PfA38771.pock_of _ 1 2 19 [(0x2, 2), (0x3, 2), (0x43, 1), (0x97, 1)] ⟨p2, p3, p67, p151, trivial⟩ (by decide +kernel)

private theorem p30007509071 : Nat.Prime 0x6fc96404f :=
  PfA38771.pock_of _ 1 7 35 [(0x2, 1), (0x5, 1), (0x7, 1), (0xb, 1), (0x6b, 1), (0x58eb5, 1)] ⟨p2, p5, p7, p11, p107, p364213, trivial⟩ (by decide +kernel)

private theorem p11342838428839 : Nat.Prime 0xa50f5daf4a7 :=
  PfA38771.pock_of _ 1 11 44 [(0x2, 1), (0x3, 3), (0x7, 1), (0x6fc96404f, 1)] ⟨p2, p3, p7, p30007509071, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness75 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 75 ∧ p < 2 ^ (75 + 3)) :=
  ⟨by
    refine ⟨0x3fffffb7fbffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x3fffffb7fbfffceb9c5c, 0xc35e4e60988c1e1a6f9, 0x1c461a1801f2b3f98af4, 0xa50f5daf4a7)]
      _ _ p11342838428839 (by decide +kernel)⟩

private theorem p1297 : Nat.Prime 0x511 :=
  by norm_num

private theorem p3769 : Nat.Prime 0xeb9 :=
  by norm_num

private theorem p3927299 : Nat.Prime 0x3bed03 :=
  PfA38771.pock_of _ 1 2 22 [(0x2, 1), (0x209, 1), (0xeb9, 1)] ⟨p2, p521, p3769, trivial⟩ (by decide +kernel)

private theorem p11766462714931 : Nat.Prime 0xab397d49433 :=
  PfA38771.pock_of _ 1 2 44 [(0x2, 1), (0x3, 1), (0x5, 1), (0x7, 1), (0xb, 1), (0x511, 1), (0x3bed03, 1)] ⟨p2, p3, p5, p7, p11, p1297, p3927299, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness76 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 76 ∧ p < 2 ^ (76 + 3)) :=
  ⟨by
    refine ⟨0x7fff7fffff7ffff7ffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x35a96dac4e9321e5270f, 0x482c3629e8f1163dabc5, 0xab397d49433)]
      _ _ p11766462714931 (by decide +kernel)⟩

private theorem p89591 : Nat.Prime 0x15df7 :=
  by norm_num

private theorem p7204843535299 : Nat.Prime 0x68d8223bbc3 :=
  PfA38771.pock_of _ 1 2 43 [(0x2, 1), (0x3, 1), (0x25, 1), (0x97, 1), (0x95f, 1), (0x15df7, 1)] ⟨p2, p3, p37, p151, p2399, p89591, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness77 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 77 ∧ p < 2 ^ (77 + 3)) :=
  ⟨by
    refine ⟨0xfffffdfff7ffffbfffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x14b3835095c99e2f3b54, 0x1ea508eed3f4a8452d56, 0x68d8223bbc3)]
      _ _ p7204843535299 (by decide +kernel)⟩

private theorem p1399 : Nat.Prime 0x577 :=
  by norm_num

private theorem p46279 : Nat.Prime 0xb4c7 :=
  by norm_num

private theorem p1295813 : Nat.Prime 0x13c5c5 :=
  PfA38771.pock_of _ 1 2 21 [(0x2, 2), (0x7, 1), (0xb4c7, 1)] ⟨p2, p7, p46279, trivial⟩ (by decide +kernel)

private theorem p43508217289 : Nat.Prime 0xa214ab5c9 :=
  PfA38771.pock_of _ 1 7 36 [(0x2, 3), (0x3, 1), (0x577, 1), (0x13c5c5, 1)] ⟨p2, p3, p1399, p1295813, trivial⟩ (by decide +kernel)

private theorem p522098607469 : Nat.Prime 0x798f80856d :=
  PfA38771.pock_of _ 1 2 39 [(0x2, 2), (0x3, 1), (0xa214ab5c9, 1)] ⟨p2, p3, p43508217289, trivial⟩ (by decide +kernel)

private theorem p59519241251467 : Nat.Prime 0x3621e73b6a8b :=
  PfA38771.pock_of _ 1 7 46 [(0x2, 1), (0x3, 1), (0x13, 1), (0x798f80856d, 1)] ⟨p2, p3, p19, p522098607469, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness78 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 78 ∧ p < 2 ^ (78 + 3)) :=
  ⟨by
    refine ⟨0x1fdffffffffff7ffffdff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0xf7dac051b174748562d8, 0xa773bfc93f61a8a4d1af, 0x3621e73b6a8b)]
      _ _ p59519241251467 (by decide +kernel)⟩

private theorem p27059 : Nat.Prime 0x69b3 :=
  by norm_num

private theorem p6844631 : Nat.Prime 0x6870d7 :=
  PfA38771.pock_of _ 1 17 23 [(0x2, 1), (0x5, 1), (0xd, 1), (0x25, 1), (0x58f, 1)] ⟨p2, p5, p13, p37, p1423, trivial⟩ (by decide +kernel)

private theorem p7778772549619 : Nat.Prime 0x71322f97ff3 :=
  PfA38771.pock_of _ 1 7 43 [(0x2, 1), (0x3, 1), (0x7, 1), (0x69b3, 1), (0x6870d7, 1)] ⟨p2, p3, p7, p27059, p6844631, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness79 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 79 ∧ p < 2 ^ (79 + 3)) :=
  ⟨by
    refine ⟨0x3ffffffefffffdf7fffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x5df565c21690d8ea915f, 0x3837218ded1bf3e6ac3f8, 0x71322f97ff3)]
      _ _ p7778772549619 (by decide +kernel)⟩

private theorem p503 : Nat.Prime 0x1f7 :=
  by norm_num

private theorem p1319 : Nat.Prime 0x527 :=
  by norm_num

private theorem p229507 : Nat.Prime 0x38083 :=
  PfA38771.pock_of _ 1 3 18 [(0x2, 1), (0x3, 1), (0x1d, 1), (0x527, 1)] ⟨p2, p3, p29, p1319, trivial⟩ (by decide +kernel)

private theorem p180532850120641 : Nat.Prime 0xa4319466d7c1 :=
  PfA38771.pock_of _ 1 22 48 [(0x2, 6), (0x3, 3), (0x5, 1), (0xb5, 1), (0x1f7, 1), (0x38083, 1)] ⟨p2, p3, p5, p181, p503, p229507, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness80 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 80 ∧ p < 2 ^ (80 + 3)) :=
  ⟨by
    refine ⟨0x7fffeffffffffffffeeff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x1b4fc0370eef1b4722199, 0x21ee4b99aa951735f624, 0xa4319466d7c1)]
      _ _ p180532850120641 (by decide +kernel)⟩

private theorem p241 : Nat.Prime 0xf1 :=
  by norm_num

private theorem p144360553 : Nat.Prime 0x89ac469 :=
  PfA38771.pock_of _ 1 15 28 [(0x2, 3), (0x3, 1), (0x7, 1), (0x1f, 1), (0x35, 1), (0x20b, 1)] ⟨p2, p3, p7, p31, p53, p523, trivial⟩ (by decide +kernel)

private theorem p99989027266603 : Nat.Prime 0x5af08273a02b :=
  PfA38771.pock_of _ 1 2 47 [(0x2, 1), (0x3, 1), (0xf1, 1), (0x1df, 1), (0x89ac469, 1)] ⟨p2, p3, p241, p479, p144360553, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness81 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 81 ∧ p < 2 ^ (81 + 3)) :=
  ⟨by
    refine ⟨0xfbffffefffffffffdffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0xfbfffde693da420fdffff, 0xf0fa40cb5d328a06d87f4, 0xc1f14df9d1b61fb17c49, 0x5af08273a02b)]
      _ _ p99989027266603 (by decide +kernel)⟩

private theorem p2617 : Nat.Prime 0xa39 :=
  by norm_num

private theorem p104681 : Nat.Prime 0x198e9 :=
  PfA38771.pock_of _ 1 6 17 [(0x2, 3), (0x5, 1), (0xa39, 1)] ⟨p2, p5, p2617, trivial⟩ (by decide +kernel)

private theorem p118289531 : Nat.Prime 0x70cf47b :=
  PfA38771.pock_of _ 1 2 27 [(0x2, 1), (0x5, 1), (0x71, 1), (0x198e9, 1)] ⟨p2, p5, p113, p104681, trivial⟩ (by decide +kernel)

private theorem p14514835190887 : Nat.Prime 0xd337f987467 :=
  PfA38771.pock_of _ 1 5 44 [(0x2, 1), (0x3, 2), (0x11, 1), (0x191, 1), (0x70cf47b, 1)] ⟨p2, p3, p17, p401, p118289531, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness82 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 82 ∧ p < 2 ^ (82 + 3)) :=
  ⟨by
    refine ⟨0x1fffffbffffffaffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0xf5f1f35f1ed1648aace7e, 0x60110199b64f19d772b13, 0xd337f987467)]
      _ _ p14514835190887 (by decide +kernel)⟩

private theorem p19861 : Nat.Prime 0x4d95 :=
  by norm_num

private theorem p158209 : Nat.Prime 0x26a01 :=
  PfA38771.pock_of _ 1 11 18 [(0x2, 9), (0x3, 1), (0x67, 1)] ⟨p2, p3, p103, trivial⟩ (by decide +kernel)

private theorem p1361 : Nat.Prime 0x551 :=
  by norm_num

private theorem p857431 : Nat.Prime 0xd1557 :=
  PfA38771.pock_of _ 1 3 20 [(0x2, 1), (0x3, 2), (0x5, 1), (0x7, 1), (0x551, 1)] ⟨p2, p3, p5, p7, p1361, trivial⟩ (by decide +kernel)

private theorem p129322090211040913 : Nat.Prime 0x1cb71c180a3de91 :=
  PfA38771.pock_of _ 1 5 57 [(0x2, 4), (0x3, 1), (0x4d95, 1), (0x26a01, 1), (0xd1557, 1)] ⟨p2, p3, p19861, p158209, p857431, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness83 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 83 ∧ p < 2 ^ (83 + 3)) :=
  ⟨by
    refine ⟨0x3fffffffff7fdfffffefff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x848eb34016293366975cc, 0x15d8280d83299594365b0d, 0x1cb71c180a3de91)]
      _ _ p129322090211040913 (by decide +kernel)⟩

private theorem p991 : Nat.Prime 0x3df :=
  by norm_num

private theorem p49727 : Nat.Prime 0xc23f :=
  by norm_num

private theorem p5019642289 : Nat.Prime 0x12b31a9b1 :=
  PfA38771.pock_of _ 1 11 33 [(0x2, 4), (0x3, 2), (0x2bd, 1), (0xc23f, 1)] ⟨p2, p3, p701, p49727, trivial⟩ (by decide +kernel)

private theorem p89540379151183 : Nat.Prime 0x516fbe7e0b4f :=
  PfA38771.pock_of _ 1 3 47 [(0x2, 1), (0x3, 2), (0x3df, 1), (0x12b31a9b1, 1)] ⟨p2, p3, p991, p5019642289, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness84 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 84 ∧ p < 2 ^ (84 + 3)) :=
  ⟨by
    refine ⟨0x7fdffbfffffffffffdffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x7fdffbffffffff35ddffff, 0x7fb9e0a34bc47ca5bc682c, 0x27a6e14dd109bc79d63c72, 0x516fbe7e0b4f)]
      _ _ p89540379151183 (by decide +kernel)⟩

private theorem p257 : Nat.Prime 0x101 :=
  by norm_num

private theorem p331 : Nat.Prime 0x14b :=
  by norm_num

private theorem p1439 : Nat.Prime 0x59f :=
  by norm_num

private theorem p1447 : Nat.Prime 0x5a7 :=
  by norm_num

private theorem p4164467 : Nat.Prime 0x3f8b73 :=
  PfA38771.pock_of _ 1 2 22 [(0x2, 1), (0x59f, 1), (0x5a7, 1)] ⟨p2, p1439, p1447, trivial⟩ (by decide +kernel)

private theorem p1334846835440953 : Nat.Prime 0x4be093f74bd39 :=
  PfA38771.pock_of _ 1 5 51 [(0x2, 3), (0x3, 1), (0x9d, 1), (0x101, 1), (0x14b, 1), (0x3f8b73, 1)] ⟨p2, p3, p157, p257, p331, p4164467, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness85 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 85 ∧ p < 2 ^ (85 + 3)) :=
  ⟨by
    refine ⟨0xfdfffffeffffffffff7fff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x72764874714216a1ba6549, 0xd0dfe9f8c36401771266cf, 0x4be093f74bd39)]
      _ _ p1334846835440953 (by decide +kernel)⟩

private theorem p84211 : Nat.Prime 0x148f3 :=
  by norm_num

private theorem p27115943 : Nat.Prime 0x19dc1a7 :=
  PfA38771.pock_of _ 1 5 25 [(0x2, 1), (0x7, 1), (0x17, 1), (0x148f3, 1)] ⟨p2, p7, p23, p84211, trivial⟩ (by decide +kernel)

private theorem p596065804475389 : Nat.Prime 0x21e1e6289dbfd :=
  PfA38771.pock_of _ 1 2 50 [(0x2, 2), (0x3, 1), (0xd, 1), (0x1d, 1), (0x2b, 1), (0x71, 1), (0x19dc1a7, 1)] ⟨p2, p3, p13, p29, p43, p113, p27115943, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness86 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 86 ∧ p < 2 ^ (86 + 3)) :=
  ⟨by
    refine ⟨0x1ffffffffffffffffbfeffb, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x11d5c9fdbf6c5e27c450b91, 0xc672006b60e43d4fd5c277, 0x21e1e6289dbfd)]
      _ _ p596065804475389 (by decide +kernel)⟩

private theorem p3923 : Nat.Prime 0xf53 :=
  by norm_num

private theorem p83987 : Nat.Prime 0x14813 :=
  by norm_num

private theorem p101 : Nat.Prime 0x65 :=
  by norm_num

private theorem p211 : Nat.Prime 0xd3 :=
  by norm_num

private theorem p449 : Nat.Prime 0x1c1 :=
  by norm_num

private theorem p95686391 : Nat.Prime 0x5b40ef7 :=
  PfA38771.pock_of _ 1 11 27 [(0x2, 1), (0x5, 1), (0x65, 1), (0xd3, 1), (0x1c1, 1)] ⟨p2, p5, p101, p211, p449, trivial⟩ (by decide +kernel)

private theorem p189161087332544347 : Nat.Prime 0x2a00901b7c86f5b :=
  PfA38771.pock_of _ 1 3 58 [(0x2, 1), (0x3, 1), (0xf53, 1), (0x14813, 1), (0x5b40ef7, 1)] ⟨p2, p3, p3923, p83987, p95686391, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness87 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 87 ∧ p < 2 ^ (87 + 3)) :=
  ⟨by
    refine ⟨0x3fffdffffffffffffe7ffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x9c9462245f19bc591a7f8f, 0x3541ea301fc58d2ae623ed, 0x2a00901b7c86f5b)]
      _ _ p189161087332544347 (by decide +kernel)⟩

private theorem p11159 : Nat.Prime 0x2b97 :=
  by norm_num

private theorem p803449 : Nat.Prime 0xc4279 :=
  PfA38771.pock_of _ 1 7 20 [(0x2, 3), (0x3, 2), (0x2b97, 1)] ⟨p2, p3, p11159, trivial⟩ (by decide +kernel)

private theorem p32137961 : Nat.Prime 0x1ea62e9 :=
  PfA38771.pock_of _ 1 6 25 [(0x2, 3), (0x5, 1), (0xc4279, 1)] ⟨p2, p5, p803449, trivial⟩ (by decide +kernel)

private theorem p36830103307 : Nat.Prime 0x8933ec70b :=
  PfA38771.pock_of _ 1 3 36 [(0x2, 1), (0x3, 1), (0xbf, 1), (0x1ea62e9, 1)] ⟨p2, p3, p191, p32137961, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness88 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 88 ∧ p < 2 ^ (88 + 3)) :=
  ⟨by
    refine ⟨0x7fffffdffffffbfdfffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x7fffffdfffffd9c0e9fffff, 0x449f783e53e69c6e71f98e5, 0x44ed5bd8a6529563d4d22b5, 0xfee64f0c34f4eba85),
      (0x0, 0x252a226b7d55ee668, 0xfad9da1405bba48d0, 0x8933ec70b)]
      _ _ p36830103307 (by decide +kernel)⟩

private theorem p983 : Nat.Prime 0x3d7 :=
  by norm_num

private theorem p55511 : Nat.Prime 0xd8d7 :=
  by norm_num

private theorem p1397322893 : Nat.Prime 0x5349748d :=
  PfA38771.pock_of _ 1 2 31 [(0x2, 2), (0x7, 1), (0x1d, 1), (0x1f, 1), (0xd8d7, 1)] ⟨p2, p7, p29, p31, p55511, trivial⟩ (by decide +kernel)

private theorem p181311029304109 : Nat.Prime 0xa4e6c37edb2d :=
  PfA38771.pock_of _ 1 2 48 [(0x2, 2), (0x3, 1), (0xb, 1), (0x3d7, 1), (0x5349748d, 1)] ⟨p2, p3, p11, p983, p1397322893, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness89 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 89 ∧ p < 2 ^ (89 + 3)) :=
  ⟨by
    refine ⟨0xffffffffffbffffffdff7ff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0xc0c4fe8708347e4bef94d78, 0xc750eb7099026f63dc163, 0xa4e6c37edb2d)]
      _ _ p181311029304109 (by decide +kernel)⟩

private theorem p7417 : Nat.Prime 0x1cf9 :=
  by norm_num

private theorem p887 : Nat.Prime 0x377 :=
  by norm_num

private theorem p143291 : Nat.Prime 0x22fbb :=
  PfA38771.pock_of _ 1 2 18 [(0x2, 1), (0x5, 1), (0x7, 1), (0x17, 1), (0x59, 1)] ⟨p2, p5, p7, p23, p89, trivial⟩ (by decide +kernel)

private theorem p1719493 : Nat.Prime 0x1a3cc5 :=
  PfA38771.pock_of _ 1 5 21 [(0x2, 2), (0x3, 1), (0x22fbb, 1)] ⟨p2, p3, p143291, trivial⟩ (by decide +kernel)

private theorem p45755708731 : Nat.Prime 0xaa740b53b :=
  PfA38771.pock_of _ 1 10 36 [(0x2, 1), (0x3, 1), (0x5, 1), (0x377, 1), (0x1a3cc5, 1)] ⟨p2, p3, p5, p887, p1719493, trivial⟩ (by decide +kernel)

private theorem p5112949800916821583 : Nat.Prime 0x46f4d8c11e0d264f :=
  PfA38771.pock_of _ 1 3 63 [(0x2, 1), (0x3, 5), (0x1f, 1), (0x1cf9, 1), (0xaa740b53b, 1)] ⟨p2, p3, p31, p7417, p45755708731, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness90 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 90 ∧ p < 2 ^ (90 + 3)) :=
  ⟨by
    refine ⟨0x1fff7fffffffffffff7fdfff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0xb89c62ae3e5d2ec98bace8e, 0x1d5daa931f0c909535505f61, 0x46f4d8c11e0d264f)]
      _ _ p5112949800916821583 (by decide +kernel)⟩

private theorem p13451 : Nat.Prime 0x348b :=
  by norm_num

private theorem p175777669 : Nat.Prime 0xa7a2785 :=
  PfA38771.pock_of _ 1 2 28 [(0x2, 2), (0x3, 3), (0xb, 2), (0x348b, 1)] ⟨p2, p3, p11, p13451, trivial⟩ (by decide +kernel)

private theorem p703110677 : Nat.Prime 0x29e89e15 :=
  PfA38771.pock_of _ 1 2 30 [(0x2, 2), (0xa7a2785, 1)] ⟨p2, p175777669, trivial⟩ (by decide +kernel)

private theorem p6391276053931 : Nat.Prime 0x5d015bd25ab :=
  PfA38771.pock_of _ 1 13 43 [(0x2, 1), (0x3, 2), (0x5, 1), (0x65, 1), (0x29e89e15, 1)] ⟨p2, p3, p5, p101, p703110677, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness91 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 91 ∧ p < 2 ^ (91 + 3)) :=
  ⟨by
    refine ⟨0x2fffffffff7fffffdfffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x239139890fab96efec55092d, 0x160317691e6acb7a5d48a1b4, 0x26734f9cdf17a39b9),
      (0x0, 0x23f0a1a153b4f0e6, 0x20e2ea91c3cedd7f0, 0x5d015bd25ab)]
      _ _ p6391276053931 (by decide +kernel)⟩

private theorem p59357 : Nat.Prime 0xe7dd :=
  by norm_num

private theorem p1061 : Nat.Prime 0x425 :=
  by norm_num

private theorem p30794996623 : Nat.Prime 0x72b865b8f :=
  PfA38771.pock_of _ 1 3 35 [(0x2, 1), (0x3, 1), (0xd, 1), (0x25, 1), (0x59, 1), (0x71, 1), (0x425, 1)] ⟨p2, p3, p13, p37, p89, p113, p1061, trivial⟩ (by decide +kernel)

private theorem p6152706736580049427 : Nat.Prime 0x5562ce2db101ba13 :=
  PfA38771.pock_of _ 1 3 63 [(0x2, 1), (0x3, 2), (0xb, 1), (0x11, 1), (0xe7dd, 1), (0x72b865b8f, 1)] ⟨p2, p3, p11, p17, p59357, p30794996623, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness92 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 92 ∧ p < 2 ^ (92 + 3)) :=
  ⟨by
    refine ⟨0x7ffffdfffdffffffdfffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x54c049d6f25f2ff8a0ce324a, 0x2d097cf9a3ead38a0114e40e, 0x5562ce2db101ba13)]
      _ _ p6152706736580049427 (by decide +kernel)⟩

private theorem p2969 : Nat.Prime 0xb99 :=
  by norm_num

private theorem p3079 : Nat.Prime 0xc07 :=
  by norm_num

private theorem p9434080633 : Nat.Prime 0x23250a579 :=
  PfA38771.pock_of _ 1 5 34 [(0x2, 3), (0x3, 1), (0x2b, 1), (0xb99, 1), (0xc07, 1)] ⟨p2, p3, p43, p2969, p3079, trivial⟩ (by decide +kernel)

private theorem p561516479276161 : Nat.Prime 0x1feb23e486481 :=
  PfA38771.pock_of _ 1 7 49 [(0x2, 7), (0x3, 1), (0x5, 1), (0x1f, 1), (0x23250a579, 1)] ⟨p2, p3, p5, p31, p9434080633, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness93 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 93 ∧ p < 2 ^ (93 + 3)) :=
  ⟨by
    refine ⟨0xbfffffffdffffffffffff7ff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0xafccbe80b664a3a0d65b6562, 0x32327841666ecbc9c84d50f6, 0x1feb23e486481)]
      _ _ p561516479276161 (by decide +kernel)⟩

private theorem p317 : Nat.Prime 0x13d :=
  by norm_num

private theorem p51307 : Nat.Prime 0xc86b :=
  by norm_num

private theorem p31092043 : Nat.Prime 0x1da6d4b :=
  PfA38771.pock_of _ 1 5 25 [(0x2, 1), (0x3, 1), (0x65, 1), (0xc86b, 1)] ⟨p2, p3, p101, p51307, trivial⟩ (by decide +kernel)

private theorem p36960666116251 : Nat.Prime 0x219d935fe09b :=
  PfA38771.pock_of _ 1 3 46 [(0x2, 1), (0x3, 1), (0x5, 4), (0x13d, 1), (0x1da6d4b, 1)] ⟨p2, p3, p5, p317, p31092043, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness94 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 94 ∧ p < 2 ^ (94 + 3)) :=
  ⟨by
    refine ⟨0x17dffffffffbfffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0xfb30de412695bc69669ed5b6, 0x110f03a22bc69a045dd291891, 0x1b97a3a5f2f4662c8d5a6758, 0xe36569a150951d5c237),
      (0xe36360352ad72d5c237, 0x850a9adf1dc024d518f, 0x927aa86738946d22e74, 0x219d935fe09b)]
      _ _ p36960666116251 (by decide +kernel)⟩

private theorem p1279 : Nat.Prime 0x4ff :=
  by norm_num

private theorem p2032193 : Nat.Prime 0x1f0241 :=
  PfA38771.pock_of _ 1 3 21 [(0x2, 6), (0x71, 1), (0x119, 1)] ⟨p2, p113, p281, trivial⟩ (by decide +kernel)

private theorem p3919 : Nat.Prime 0xf4f :=
  by norm_num

private theorem p117571 : Nat.Prime 0x1cb43 :=
  PfA38771.pock_of _ 1 3 17 [(0x2, 1), (0x3, 1), (0x5, 1), (0xf4f, 1)] ⟨p2, p3, p5, p3919, trivial⟩ (by decide +kernel)

private theorem p3344977484843 : Nat.Prime 0x30ad031dc2b :=
  PfA38771.pock_of _ 1 2 42 [(0x2, 1), (0x7, 1), (0x1f0241, 1), (0x1cb43, 1)] ⟨p2, p7, p2032193, p117571, trivial⟩ (by decide +kernel)

private theorem p1343363027777857859 : Nat.Prime 0x12a4958e6b17a943 :=
  PfA38771.pock_of _ 1 2 61 [(0x2, 1), (0x9d, 1), (0x4ff, 1), (0x30ad031dc2b, 1)] ⟨p2, p157, p1279, p3344977484843, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness95 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 95 ∧ p < 2 ^ (95 + 3)) :=
  ⟨by
    refine ⟨0x3bf7ffffffbffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x3bf7ffffffbffffff35dfffff, 0x2206ebdade4fd3d613443ffab, 0x17ee529538edb283d1ecfb2f3, 0x12a4958e6b17a943)]
      _ _ p1343363027777857859 (by decide +kernel)⟩

private theorem p1621 : Nat.Prime 0x655 :=
  by norm_num

private theorem p603013 : Nat.Prime 0x93385 :=
  PfA38771.pock_of _ 1 2 20 [(0x2, 2), (0x3, 1), (0x1f, 1), (0x655, 1)] ⟨p2, p3, p31, p1621, trivial⟩ (by decide +kernel)

private theorem p9648209 : Nat.Prime 0x933851 :=
  PfA38771.pock_of _ 1 3 24 [(0x2, 4), (0x93385, 1)] ⟨p2, p603013, trivial⟩ (by decide +kernel)

private theorem p506820418771 : Nat.Prime 0x7600d9dcd3 :=
  PfA38771.pock_of _ 1 3 39 [(0x2, 1), (0x3, 1), (0x5, 1), (0x11, 1), (0x67, 1), (0x933851, 1)] ⟨p2, p3, p5, p17, p103, p9648209, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness96 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 96 ∧ p < 2 ^ (96 + 3)) :=
  ⟨by
    refine ⟨0x7fdfbfdffffffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x7fdfbfdffffffffff35dfffff, 0x5aff89dc015c98767980a190d, 0x6ff11b9ea4603a1e40fce8f67, 0x4f2afa82991a3bbdf),
      (0x0, 0x23eb744bd03c8470c, 0x20559af19dfb79967, 0x7600d9dcd3)]
      _ _ p506820418771 (by decide +kernel)⟩

private theorem p83777 : Nat.Prime 0x14741 :=
  by norm_num

private theorem p670217 : Nat.Prime 0xa3a09 :=
  PfA38771.pock_of _ 1 3 20 [(0x2, 3), (0x14741, 1)] ⟨p2, p83777, trivial⟩ (by decide +kernel)

private theorem p900771649 : Nat.Prime 0x35b0af41 :=
  PfA38771.pock_of _ 1 11 30 [(0x2, 6), (0x3, 1), (0x7, 1), (0xa3a09, 1)] ⟨p2, p3, p7, p670217, trivial⟩ (by decide +kernel)

private theorem p506233666739 : Nat.Prime 0x75dde0bcb3 :=
  PfA38771.pock_of _ 1 2 39 [(0x2, 1), (0x119, 1), (0x35b0af41, 1)] ⟨p2, p281, p900771649, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness97 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 97 ∧ p < 2 ^ (97 + 3)) :=
  ⟨by
    refine ⟨0xffffffffffbffffff7ffbffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0xffffffffffbfffffeb5dbffff, 0x6c160061341a0e39a1c2f6cc6, 0xc340efc077655379ebf806271, 0x88d042d4e55844ce2b),
      (0x88d042d4e54f4bee2b, 0x86ad0c9b91317fd3df, 0x35c698c3590ca8ac3e, 0x75dde0bcb3)]
      _ _ p506233666739 (by decide +kernel)⟩

private theorem p6361 : Nat.Prime 0x18d9 :=
  by norm_num

private theorem p992317 : Nat.Prime 0xf243d :=
  PfA38771.pock_of _ 1 5 20 [(0x2, 2), (0x3, 1), (0xd, 1), (0x18d9, 1)] ⟨p2, p3, p13, p6361, trivial⟩ (by decide +kernel)

private theorem p3969269 : Nat.Prime 0x3c90f5 :=
  PfA38771.pock_of _ 1 2 22 [(0x2, 2), (0xf243d, 1)] ⟨p2, p992317, trivial⟩ (by decide +kernel)

private theorem p5479 : Nat.Prime 0x1567 :=
  by norm_num

private theorem p4733857 : Nat.Prime 0x483ba1 :=
  PfA38771.pock_of _ 1 5 23 [(0x2, 5), (0x3, 3), (0x1567, 1)] ⟨p2, p3, p5479, trivial⟩ (by decide +kernel)

private theorem p496317787915838663 : Nat.Prime 0x6e34666046e64c7 :=
  PfA38771.pock_of _ 1 5 59 [(0x2, 1), (0x2f, 1), (0x119, 1), (0x3c90f5, 1), (0x483ba1, 1)] ⟨p2, p47, p281, p3969269, p4733857, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness98 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 98 ∧ p < 2 ^ (98 + 3)) :=
  ⟨by
    refine ⟨0x1ffffffffbfffffddfffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x1ffffffffbfffffddf35dfffff, 0x1a5c010f4b21cb893a456825d7, 0x115205e04cec811f2dda6081ce, 0x6e34666046e64c7)]
      _ _ p496317787915838663 (by decide +kernel)⟩

private theorem p907 : Nat.Prime 0x38b :=
  by norm_num

private theorem p16252991 : Nat.Prime 0xf8003f :=
  PfA38771.pock_of _ 1 19 24 [(0x2, 1), (0x5, 1), (0xd, 1), (0x1f, 1), (0x25, 1), (0x6d, 1)] ⟨p2, p5, p13, p31, p37, p109, trivial⟩ (by decide +kernel)

private theorem p32505983 : Nat.Prime 0x1f0007f :=
  PfA38771.pock_of _ 1 5 25 [(0x2, 1), (0xf8003f, 1)] ⟨p2, p16252991, trivial⟩ (by decide +kernel)

private theorem p530692678459 : Nat.Prime 0x7b8fbfa33b :=
  PfA38771.pock_of _ 1 2 39 [(0x2, 1), (0x3, 2), (0x38b, 1), (0x1f0007f, 1)] ⟨p2, p3, p907, p32505983, trivial⟩ (by decide +kernel)

private theorem p60498965344327 : Nat.Prime 0x37060356b047 :=
  PfA38771.pock_of _ 1 3 46 [(0x2, 1), (0x3, 1), (0x13, 1), (0x7b8fbfa33b, 1)] ⟨p2, p3, p19, p530692678459, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness99 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 99 ∧ p < 2 ^ (99 + 3)) :=
  ⟨by
    refine ⟨0x3ffff7ffffffffffffffefdfff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0xa9ffb5de8c142173970a99b53, 0x11a127af84214e66def5789bdf, 0x1538c1781b60ab6721bd),
      (0x0, 0x46845ec5b99eeeacdb1, 0x1463066e006d85579056, 0x37060356b047)]
      _ _ p60498965344327 (by decide +kernel)⟩

private theorem p2677 : Nat.Prime 0xa75 :=
  by norm_num

private theorem p642105221 : Nat.Prime 0x2645bf85 :=
  PfA38771.pock_of _ 1 2 30 [(0x2, 2), (0x5, 1), (0x43, 1), (0xb3, 1), (0xa75, 1)] ⟨p2, p5, p67, p179, p2677, trivial⟩ (by decide +kernel)

private theorem p916926255589 : Nat.Prime 0xd57d1051e5 :=
  PfA38771.pock_of _ 1 6 40 [(0x2, 2), (0x3, 1), (0x7, 1), (0x11, 1), (0x2645bf85, 1)] ⟨p2, p3, p7, p17, p642105221, trivial⟩ (by decide +kernel)

private theorem p465798537839213 : Nat.Prime 0x1a7a42c62826d :=
  PfA38771.pock_of _ 1 2 49 [(0x2, 2), (0x7f, 1), (0xd57d1051e5, 1)] ⟨p2, p127, p916926255589, trivial⟩ (by decide +kernel)

private theorem p2794791227035279 : Nat.Prime 0x9edd90a4f0e8f :=
  PfA38771.pock_of _ 1 3 52 [(0x2, 1), (0x3, 1), (0x1a7a42c62826d, 1)] ⟨p2, p3, p465798537839213, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness100 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 100 ∧ p < 2 ^ (100 + 3)) :=
  ⟨by
    refine ⟨0x7fbffffffd7fffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x7fbffffffd7ffffffffceb9c5c, 0x1f69241680068fba09bae4d309, 0x37a292f628ba474c471a4e5e14, 0x306af16aa8941269fab),
      (0x0, 0x2db655889fa3b94944c, 0x19b738ea17aa3093b02, 0x9edd90a4f0e8f)]
      _ _ p2794791227035279 (by decide +kernel)⟩

private theorem p263 : Nat.Prime 0x107 :=
  by norm_num

private theorem p255637 : Nat.Prime 0x3e695 :=
  PfA38771.pock_of _ 1 2 18 [(0x2, 2), (0x3, 5), (0x107, 1)] ⟨p2, p3, p263, trivial⟩ (by decide +kernel)

private theorem p7594193251 : Nat.Prime 0x1c4a63163 :=
  PfA38771.pock_of _ 1 10 33 [(0x2, 1), (0x3, 2), (0x5, 3), (0x7, 1), (0x11, 1), (0x71, 1), (0xfb, 1)] ⟨p2, p3, p5, p7, p17, p113, p251, trivial⟩ (by decide +kernel)

private theorem p91130319013 : Nat.Prime 0x1537ca50a5 :=
  PfA38771.pock_of _ 1 2 37 [(0x2, 2), (0x3, 1), (0x1c4a63163, 1)] ⟨p2, p3, p7594193251, trivial⟩ (by decide +kernel)

private theorem p9085549730995249591 : Nat.Prime 0x7e165b57d11e21b7 :=
  PfA38771.pock_of _ 1 6 63 [(0x2, 1), (0x3, 1), (0x5, 1), (0xd, 1), (0x3e695, 1), (0x1537ca50a5, 1)] ⟨p2, p3, p5, p13, p255637, p91130319013, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness101 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 101 ∧ p < 2 ^ (101 + 3)) :=
  ⟨by
    refine ⟨0xffffffffff7fffffffffffbfdf, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x762132a9cd12a6f4de50bd025f, 0x1491a44f77520b43b648b1c1d4, 0x7e165b57d11e21b7)]
      _ _ p9085549730995249591 (by decide +kernel)⟩

private theorem p2357 : Nat.Prime 0x935 :=
  by norm_num

private theorem p356449 : Nat.Prime 0x57061 :=
  PfA38771.pock_of _ 1 13 19 [(0x2, 5), (0x3, 1), (0x2f, 1), (0x4f, 1)] ⟨p2, p3, p47, p79, trivial⟩ (by decide +kernel)

private theorem p23071 : Nat.Prime 0x5a1f :=
  by norm_num

private theorem p138427 : Nat.Prime 0x21cbb :=
  PfA38771.pock_of _ 1 2 18 [(0x2, 1), (0x3, 1), (0x5a1f, 1)] ⟨p2, p3, p23071, trivial⟩ (by decide +kernel)

private theorem p1406758565831806657 : Nat.Prime 0x1385cf7659248ec1 :=
  PfA38771.pock_of _ 1 5 61 [(0x2, 6), (0x3, 3), (0x7, 1), (0x935, 1), (0x57061, 1), (0x21cbb, 1)] ⟨p2, p3, p7, p2357, p356449, p138427, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness102 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 102 ∧ p < 2 ^ (102 + 3)) :=
  ⟨by
    refine ⟨0x1fffffffff7efffffffffff7fff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x17e3af9857d8ced9a1a3f233b86, 0x1a1b9c80db64c75342379484f20, 0xa5579eb5ea48130a3dd180b43b, 0x1385cf7659248ec1)]
      _ _ p1406758565831806657 (by decide +kernel)⟩

private theorem p139 : Nat.Prime 0x8b :=
  by norm_num

private theorem p1069 : Nat.Prime 0x42d :=
  by norm_num

private theorem p1543637 : Nat.Prime 0x178dd5 :=
  PfA38771.pock_of _ 1 2 21 [(0x2, 2), (0x13, 2), (0x42d, 1)] ⟨p2, p19, p1069, trivial⟩ (by decide +kernel)

private theorem p1766303549977 : Nat.Prime 0x19b3fe54a19 :=
  PfA38771.pock_of _ 1 17 41 [(0x2, 3), (0x3, 1), (0x7, 3), (0x8b, 1), (0x178dd5, 1)] ⟨p2, p3, p7, p139, p1543637, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness103 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 103 ∧ p < 2 ^ (103 + 3)) :=
  ⟨by
    refine ⟨0x3fffeffffffffffffffffdeffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x3fffeffffffffffffff35beffff, 0x3ac8c635e221d2d95d1f0ea8883, 0x12f53c0d1c516f322d7c3b6c964, 0x348d39e05e0bdf2bb1),
      (0x1, 0xc51fde0e983ff6988, 0x5473f75fe787190ad, 0x19b3fe54a19)]
      _ _ p1766303549977 (by decide +kernel)⟩

private theorem p2203 : Nat.Prime 0x89b :=
  by norm_num

private theorem p3851 : Nat.Prime 0xf0b :=
  by norm_num

private theorem p16843 : Nat.Prime 0x41cb :=
  by norm_num

private theorem p312933155396011 : Nat.Prime 0x11c9c6d90d9ab :=
  PfA38771.pock_of _ 1 3 49 [(0x2, 1), (0x3, 1), (0x5, 1), (0x49, 1), (0x89b, 1), (0xf0b, 1), (0x41cb, 1)] ⟨p2, p3, p5, p73, p2203, p3851, p16843, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness104 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 104 ∧ p < 2 ^ (104 + 3)) :=
  ⟨by
    refine ⟨0x7bffffffdffffdfffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x7bffffffdffffdffddc2e9fffff, 0x36e40a7e835fb49fa81d1dad84c, 0x514af76171b34122f22c99881dc, 0x10282cef6c452073f1),
      (0x0, 0xf0c929f64ba1c821a, 0x6bbae59d22dfb8fd8, 0x11c9c6d90d9ab)]
      _ _ p312933155396011 (by decide +kernel)⟩

private theorem p83 : Nat.Prime 0x53 :=
  by norm_num

private theorem p16798149263659 : Nat.Prime 0xf471fb8412b :=
  PfA38771.pock_of _ 1 2 44 [(0x2, 1), (0x3, 1), (0x7, 1), (0x11, 1), (0x53, 1), (0x119, 1), (0x2bd, 1), (0x59f, 1)] ⟨p2, p3, p7, p17, p83, p281, p701, p1439, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness105 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 105 ∧ p < 2 ^ (105 + 3)) :=
  ⟨by
    refine ⟨0xff7ffefffbfffffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0xff7ffefffbfffffffff35dfffff, 0x82cbe17f1ecc33a7cd31db074df, 0xf1c80ec40392d11178f4e5a041c, 0xbcfa8428b41467c6c18130f),
      (0xbcfa8428b41467c6903af6c, 0x697ebfb687189825ec27a27, 0x4c48b4972ab6c2d98bf9a8f, 0x7a5289f955d54af5b4e1),
      (0x0, 0x1a87f086835037e44275, 0x753d1c6691e3e97fec8f, 0xf471fb8412b)]
      _ _ p16798149263659 (by decide +kernel)⟩

private theorem p178501 : Nat.Prime 0x2b945 :=
  PfA38771.pock_of _ 1 6 18 [(0x2, 2), (0x3, 1), (0x5, 3), (0x7, 1), (0x11, 1)] ⟨p2, p3, p5, p7, p17, trivial⟩ (by decide +kernel)

private theorem p457 : Nat.Prime 0x1c9 :=
  by norm_num

private theorem p116993 : Nat.Prime 0x1c901 :=
  PfA38771.pock_of _ 1 3 17 [(0x2, 8), (0x1c9, 1)] ⟨p2, p457, trivial⟩ (by decide +kernel)

private theorem p324538583 : Nat.Prime 0x135810d7 :=
  PfA38771.pock_of _ 1 5 29 [(0x2, 1), (0x13, 1), (0x49, 1), (0x1c901, 1)] ⟨p2, p19, p73, p116993, trivial⟩ (by decide +kernel)

private theorem p27261240973 : Nat.Prime 0x658e5868d :=
  PfA38771.pock_of _ 1 2 35 [(0x2, 2), (0x3, 1), (0x7, 1), (0x135810d7, 1)] ⟨p2, p3, p7, p324538583, trivial⟩ (by decide +kernel)

private theorem p107055493048272407 : Nat.Prime 0x17c56675a658617 :=
  PfA38771.pock_of _ 1 5 57 [(0x2, 1), (0xb, 1), (0x2b945, 1), (0x658e5868d, 1)] ⟨p2, p11, p178501, p27261240973, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness106 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 106 ∧ p < 2 ^ (106 + 3)) :=
  ⟨by
    refine ⟨0x1fff7fffffeffff7ffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x1fff7fffffeffff7ffff35dfffff, 0x18d997f5e8dab2856b6dbbad35d1, 0x1d0dcf0260ca48dce77322f59b87, 0x17c56675a658617)]
      _ _ p107055493048272407 (by decide +kernel)⟩

private theorem p76421 : Nat.Prime 0x12a85 :=
  by norm_num

private theorem p12829 : Nat.Prime 0x321d :=
  by norm_num

private theorem p111612301 : Nat.Prime 0x6a7118d :=
  PfA38771.pock_of _ 1 2 27 [(0x2, 2), (0x3, 1), (0x5, 2), (0x1d, 1), (0x321d, 1)] ⟨p2, p3, p5, p29, p12829, trivial⟩ (by decide +kernel)

private theorem p14693264510473964557 : Nat.Prime 0xcbe8f63959a78c0d :=
  PfA38771.pock_of _ 1 5 64 [(0x2, 2), (0x3, 2), (0x6d, 1), (0x1b7, 1), (0x12a85, 1), (0x6a7118d, 1)] ⟨p2, p3, p109, p439, p76421, p111612301, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness107 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 107 ∧ p < 2 ^ (107 + 3)) :=
  ⟨by
    refine ⟨0x3fffffffeffffffffefffffffffd, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x777ef7ead7c78586affe5c2a2e9, 0x2b300f1a3a197acce5431b3e7d5f, 0x330004e1fe3edbddc4335aed3627, 0xcbe8f63959a78c0d)]
      _ _ p14693264510473964557 (by decide +kernel)⟩

private theorem p6977 : Nat.Prime 0x1b41 :=
  by norm_num

private theorem p1409 : Nat.Prime 0x581 :=
  by norm_num

private theorem p143719 : Nat.Prime 0x23167 :=
  PfA38771.pock_of _ 1 6 18 [(0x2, 1), (0x3, 1), (0x11, 1), (0x581, 1)] ⟨p2, p3, p17, p1409, trivial⟩ (by decide +kernel)

private theorem p902454716701 : Nat.Prime 0xd21e7e291d :=
  PfA38771.pock_of _ 1 10 40 [(0x2, 2), (0x3, 2), (0x5, 2), (0x1b41, 1), (0x23167, 1)] ⟨p2, p3, p5, p6977, p143719, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness108 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 108 ∧ p < 2 ^ (108 + 3)) :=
  ⟨by
    refine ⟨0x7ffff7ffffffffffffffff7ffbff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x7ffff7ffffffffffffff355ffbff, 0x78571462d593dcede59d3e0e4b22, 0x2bb0e8c19aa802c1c24d3967ca71, 0x3994ce90d2667f1d1),
      (0x0, 0x27545994b4b88afc1, 0x2ef5613cffb7a270c, 0xd21e7e291d)]
      _ _ p902454716701 (by decide +kernel)⟩

private theorem p197 : Nat.Prime 0xc5 :=
  by norm_num

private theorem p321037 : Nat.Prime 0x4e60d :=
  PfA38771.pock_of _ 1 2 19 [(0x2, 2), (0x3, 1), (0x1f, 1), (0x35f, 1)] ⟨p2, p3, p31, p863, trivial⟩ (by decide +kernel)

private theorem p535193 : Nat.Prime 0x82a99 :=
  PfA38771.pock_of _ 1 3 20 [(0x2, 3), (0x7, 1), (0x13, 1), (0x1f7, 1)] ⟨p2, p7, p19, p503, trivial⟩ (by decide +kernel)

private theorem p1258773937 : Nat.Prime 0x4b075db1 :=
  PfA38771.pock_of _ 1 15 31 [(0x2, 4), (0x3, 1), (0x7, 2), (0x82a99, 1)] ⟨p2, p3, p7, p535193, trivial⟩ (by decide +kernel)

private theorem p1114543677202141103 : Nat.Prime 0xf77a791be4a8faf :=
  PfA38771.pock_of _ 1 5 60 [(0x2, 1), (0x7, 1), (0xc5, 1), (0x4e60d, 1), (0x4b075db1, 1)] ⟨p2, p7, p197, p321037, p1258773937, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness109 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 109 ∧ p < 2 ^ (109 + 3)) :=
  ⟨by
    refine ⟨0xfffffbfffef7ffffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0xfffffbfffef7fffffffffceb9c5c, 0xd5543dd7b700e74b8f8546049a23, 0x923559d27ba1a64479891f367ef4, 0xf77a791be4a8faf)]
      _ _ p1114543677202141103 (by decide +kernel)⟩

private theorem p25969 : Nat.Prime 0x6571 :=
  by norm_num

private theorem p9041 : Nat.Prime 0x2351 :=
  by norm_num

private theorem p15158562587861311 : Nat.Prime 0x35daa1e25ae13f :=
  PfA38771.pock_of _ 1 3 54 [(0x2, 1), (0x3, 2), (0x5, 1), (0x1f, 1), (0x49, 1), (0x13d, 1), (0x6571, 1), (0x2351, 1)] ⟨p2, p3, p5, p31, p73, p317, p25969, p9041, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness110 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 110 ∧ p < 2 ^ (110 + 3)) :=
  ⟨by
    refine ⟨0x1ffffffffffdfdfffffffbfffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x14f2654681e68dc280af89c8de97a, 0x118600da1bf730876c5526b8c5973, 0x13fadd1f1c158665b9dd9c4fc44f0, 0x944fcbcbda0831c554d05),
      (0x0, 0x2adfaa6c63821f3703d64, 0x8fcf309055c8c1366e187, 0x35daa1e25ae13f)]
      _ _ p15158562587861311 (by decide +kernel)⟩

private theorem p19819 : Nat.Prime 0x4d6b :=
  by norm_num

private theorem p71189849 : Nat.Prime 0x43e4559 :=
  PfA38771.pock_of _ 1 3 27 [(0x2, 3), (0x1c1, 1), (0x4d6b, 1)] ⟨p2, p449, p19819, trivial⟩ (by decide +kernel)

private theorem p823666552931 : Nat.Prime 0xbfc65a3063 :=
  PfA38771.pock_of _ 1 6 40 [(0x2, 1), (0x5, 1), (0xd, 1), (0x59, 1), (0x43e4559, 1)] ⟨p2, p5, p13, p89, p71189849, trivial⟩ (by decide +kernel)

private theorem p1647333105863 : Nat.Prime 0x17f8cb460c7 :=
  PfA38771.pock_of _ 1 5 41 [(0x2, 1), (0xbfc65a3063, 1)] ⟨p2, p823666552931, trivial⟩ (by decide +kernel)

private theorem p2470999658794501 : Nat.Prime 0x8c75c70e70e05 :=
  PfA38771.pock_of _ 1 2 52 [(0x2, 2), (0x3, 1), (0x5, 3), (0x17f8cb460c7, 1)] ⟨p2, p3, p5, p1647333105863, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness111 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 111 ∧ p < 2 ^ (111 + 3)) :=
  ⟨by
    refine ⟨0x3ffffffffffffffffffbfffffdeff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x3ffffffffffffffffffbffceb7b5c, 0x37e890ae909f023af1ba0b8334139, 0x23123b488b716eb5fb9414698e0f8, 0x81f8064420a73a916505),
      (0x80326f20eb1e5ef4ac8, 0x1bb5a9e42c8a8f5b0993, 0x691f4faec2da729a1e70, 0x8c75c70e70e05)]
      _ _ p2470999658794501 (by decide +kernel)⟩

private theorem p397 : Nat.Prime 0x18d :=
  by norm_num

private theorem p779928733 : Nat.Prime 0x2e7cc49d :=
  PfA38771.pock_of _ 1 2 30 [(0x2, 2), (0x3, 2), (0xb, 3), (0x29, 1), (0x18d, 1)] ⟨p2, p3, p11, p41, p397, trivial⟩ (by decide +kernel)

private theorem p424281230753 : Nat.Prime 0x62c921cda1 :=
  PfA38771.pock_of _ 1 3 39 [(0x2, 5), (0x11, 1), (0x2e7cc49d, 1)] ⟨p2, p17, p779928733, trivial⟩ (by decide +kernel)

private theorem p560051224593961 : Nat.Prime 0x1fd5d164c4629 :=
  PfA38771.pock_of _ 1 17 49 [(0x2, 3), (0x3, 1), (0x5, 1), (0xb, 1), (0x62c921cda1, 1)] ⟨p2, p3, p5, p11, p424281230753, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness112 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 112 ∧ p < 2 ^ (112 + 3)) :=
  ⟨by
    refine ⟨0x7fffefffbfffffffffffffbffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x6fbad25044aba8318e271058f0edf, 0x461e102b368022f3cd9b6d3296393, 0x368364ef429c9116f),
      (0x0, 0x29544fb27450706bc, 0x39395be61682d718, 0x1fd5d164c4629)]
      _ _ p560051224593961 (by decide +kernel)⟩

private theorem p9377 : Nat.Prime 0x24a1 :=
  by norm_num

private theorem p821 : Nat.Prime 0x335 :=
  by norm_num

private theorem p172638239 : Nat.Prime 0xa4a401f :=
  PfA38771.pock_of _ 1 7 28 [(0x2, 1), (0x2f, 1), (0x335, 1), (0x8bd, 1)] ⟨p2, p47, p821, p2237, trivial⟩ (by decide +kernel)

private theorem p3049873397222053 : Nat.Prime 0xad5d7fc738aa5 :=
  PfA38771.pock_of _ 1 6 52 [(0x2, 2), (0x3, 1), (0x9d, 1), (0x24a1, 1), (0xa4a401f, 1)] ⟨p2, p3, p157, p9377, p172638239, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness113 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 113 ∧ p < 2 ^ (113 + 3)) :=
  ⟨by
    refine ⟨0xffffffff7ffffffffffffff7fefff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0xfc618e91ef8b40d9d847309aa795d, 0xb6d17d065bdbdfd79f25e04755311, 0x144d76565cf788fba359f),
      (0x0, 0x3aee04a45889f07fde28, 0xabc46b3d85b35bdeecef, 0xad5d7fc738aa5)]
      _ _ p3049873397222053 (by decide +kernel)⟩

private theorem p2749 : Nat.Prime 0xabd :=
  by norm_num

private theorem p576701 : Nat.Prime 0x8ccbd :=
  PfA38771.pock_of _ 1 2 20 [(0x2, 2), (0x5, 2), (0x49, 1), (0x4f, 1)] ⟨p2, p5, p73, p79, trivial⟩ (by decide +kernel)

private theorem p8579919877189 : Nat.Prime 0x7cdab139445 :=
  PfA38771.pock_of _ 1 7 43 [(0x2, 2), (0x3, 1), (0xb, 1), (0x29, 1), (0xabd, 1), (0x8ccbd, 1)] ⟨p2, p3, p11, p41, p2749, p576701, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness114 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 114 ∧ p < 2 ^ (114 + 3)) :=
  ⟨by
    refine ⟨0x1ffdf7fffffffdffffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0xb567b7ee155014e8803fc03f20298, 0x17b36cc9b61d2d5fe20a71ab9a63d3, 0x2c6e419ee69885ff0bf13),
      (0x0, 0x28a978d2538c1a250270c, 0x22b818c0578284b212cc5, 0x7cdab139445)]
      _ _ p8579919877189 (by decide +kernel)⟩

private theorem p199 : Nat.Prime 0xc7 :=
  by norm_num

private theorem p733 : Nat.Prime 0x2dd :=
  by norm_num

private theorem p1451 : Nat.Prime 0x5ab :=
  by norm_num

private theorem p264083 : Nat.Prime 0x40793 :=
  PfA38771.pock_of _ 1 2 19 [(0x2, 1), (0x7, 1), (0xd, 1), (0x5ab, 1)] ⟨p2, p7, p13, p1451, trivial⟩ (by decide +kernel)

private theorem p528167 : Nat.Prime 0x80f27 :=
  PfA38771.pock_of _ 1 5 20 [(0x2, 1), (0x40793, 1)] ⟨p2, p264083, trivial⟩ (by decide +kernel)

private theorem p3698022517873 : Nat.Prime 0x35d03518c71 :=
  PfA38771.pock_of _ 1 5 42 [(0x2, 4), (0x3, 1), (0xc7, 1), (0x2dd, 1), (0x80f27, 1)] ⟨p2, p3, p199, p733, p528167, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness115 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 115 ∧ p < 2 ^ (115 + 3)) :=
  ⟨by
    refine ⟨0x3ffffffdffffffffdfffffefffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x29604ff745d538505d22c50fe6ea4e, 0x3b7395410fae7a13007acd3d52df0d, 0x861476caad416eae0af),
      (0x0, 0x66e19ba9ef29342cb97, 0x3039f876d22ece19723, 0x35d03518c71)]
      _ _ p3698022517873 (by decide +kernel)⟩

private theorem p22621 : Nat.Prime 0x585d :=
  by norm_num

private theorem p8623 : Nat.Prime 0x21af :=
  by norm_num

private theorem p105941466774961 : Nat.Prime 0x605a6b7e7db1 :=
  PfA38771.pock_of _ 1 7 47 [(0x2, 4), (0x3, 1), (0x5, 1), (0x1f, 1), (0x49, 1), (0x585d, 1), (0x21af, 1)] ⟨p2, p3, p5, p31, p73, p22621, p8623, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness116 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 116 ∧ p < 2 ^ (116 + 3)) :=
  ⟨by
    refine ⟨0x7fffffffffffffffbffffffffdfff7, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x303e15b0921501b0d55e46170da74d, 0x72ea7817d99d3bd3f3271333adbe89, 0x2a6fce93e82b056fc527c4fcca18a7, 0x219cb05a8605bc936c0a1),
      (0x0, 0xce42d52cf44967577a74, 0x18560a25f16d4ffc69f6, 0x605a6b7e7db1)]
      _ _ p105941466774961 (by decide +kernel)⟩

private theorem p48487 : Nat.Prime 0xbd67 :=
  by norm_num

private theorem p2404328941909 : Nat.Prime 0x22fcd2c2955 :=
  PfA38771.pock_of _ 1 2 42 [(0x2, 2), (0x3, 2), (0x2b, 1), (0x67, 1), (0x137, 1), (0xbd67, 1)] ⟨p2, p3, p43, p103, p311, p48487, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness117 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 117 ∧ p < 2 ^ (117 + 3)) :=
  ⟨by
    refine ⟨0xfbffffffdfffffff7fffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0xbb87659ba8b437ba06f851c5b9a46b, 0xb1ee7ee4624ab06640741a5b04e6da, 0x918bf166c5e6e8fb354f),
      (0x0, 0x5bc7421c409180e32fac, 0x513759aeb022f586ef1a, 0x22fcd2c2955)]
      _ _ p2404328941909 (by decide +kernel)⟩

private theorem p4129 : Nat.Prime 0x1021 :=
  by norm_num

private theorem p229181 : Nat.Prime 0x37f3d :=
  PfA38771.pock_of _ 1 2 18 [(0x2, 2), (0x5, 1), (0x7, 1), (0x665, 1)] ⟨p2, p5, p7, p1637, trivial⟩ (by decide +kernel)

private theorem p234222983 : Nat.Prime 0xdf5f587 :=
  PfA38771.pock_of _ 1 5 28 [(0x2, 1), (0x7, 1), (0x49, 1), (0x37f3d, 1)] ⟨p2, p7, p73, p229181, trivial⟩ (by decide +kernel)

private theorem p951331252368684217 : Nat.Prime 0xd33cebbd129b4b9 :=
  PfA38771.pock_of _ 1 5 60 [(0x2, 3), (0x3, 1), (0x11, 1), (0x96b, 1), (0x1021, 1), (0xdf5f587, 1)] ⟨p2, p3, p17, p2411, p4129, p234222983, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness118 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 118 ∧ p < 2 ^ (118 + 3)) :=
  ⟨by
    refine ⟨0x1ffffffffbfffffffffffefffbfffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x2a6935373ffcc61cb5bbe24c933491, 0xd983fda8734a418ea93cfcf16bd3a2, 0xb06fcb5a96ae905e395),
      (0x0, 0x19518a7dad794210c76, 0x71fd6f301cec27aff96, 0xd33cebbd129b4b9)]
      _ _ p951331252368684217 (by decide +kernel)⟩

private theorem p13907 : Nat.Prime 0x3653 :=
  by norm_num

private theorem p562403 : Nat.Prime 0x894e3 :=
  PfA38771.pock_of _ 1 2 20 [(0x2, 1), (0x1f, 1), (0x2f, 1), (0xc1, 1)] ⟨p2, p31, p47, p193, trivial⟩ (by decide +kernel)

private theorem p4739731143727 : Nat.Prime 0x44f8dfdbc2f :=
  PfA38771.pock_of _ 1 3 43 [(0x2, 1), (0x3, 1), (0x65, 1), (0x3653, 1), (0x894e3, 1)] ⟨p2, p3, p101, p13907, p562403, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness119 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 119 ∧ p < 2 ^ (119 + 3)) :=
  ⟨by
    refine ⟨0x3ffffffffffffeffffff77fffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x181e78432a3e2e9d9fb6ebb6cf81269, 0x32e554efb69224bb1d6b053e481ddba, 0x220fbd47e30c7b3023),
      (0x0, 0x1f0dca9c529ca119a6, 0xb652ca38872801dd3, 0x44f8dfdbc2f)]
      _ _ p4739731143727 (by decide +kernel)⟩

private theorem p17686633 : Nat.Prime 0x10de069 :=
  PfA38771.pock_of _ 1 7 25 [(0x2, 3), (0x3, 1), (0x17, 1), (0xb3, 2)] ⟨p2, p3, p23, p179, trivial⟩ (by decide +kernel)

private theorem p101981125879 : Nat.Prime 0x17be8c7cf7 :=
  PfA38771.pock_of _ 1 6 37 [(0x2, 1), (0x3, 1), (0x1f, 2), (0x10de069, 1)] ⟨p2, p3, p31, p17686633, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness120 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 120 ∧ p < 2 ^ (120 + 3)) :=
  ⟨by
    refine ⟨0x7ffff7fffffffffffffff7dffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x2695785bb4ff53e99bb9babfd6eca45, 0x346e18bbe13d558188ca5c691d3839a, 0x57c8edd7558046df01),
      (0x0, 0x36e5f3895ad26cdc42, 0x2de0d001f1809ff129, 0x17be8c7cf7)]
      _ _ p101981125879 (by decide +kernel)⟩

private theorem p1609 : Nat.Prime 0x649 :=
  by norm_num

private theorem p35999 : Nat.Prime 0x8c9f :=
  by norm_num

private theorem p719981 : Nat.Prime 0xafc6d :=
  PfA38771.pock_of _ 1 2 20 [(0x2, 2), (0x5, 1), (0x8c9f, 1)] ⟨p2, p5, p35999, trivial⟩ (by decide +kernel)

private theorem p27359279 : Nat.Prime 0x1a1782f :=
  PfA38771.pock_of _ 1 17 25 [(0x2, 1), (0x13, 1), (0xafc6d, 1)] ⟨p2, p19, p719981, trivial⟩ (by decide +kernel)

private theorem p1582117612001341 : Nat.Prime 0x59eed7641983d :=
  PfA38771.pock_of _ 1 6 51 [(0x2, 2), (0x3, 1), (0x5, 1), (0x257, 1), (0x649, 1), (0x1a1782f, 1)] ⟨p2, p3, p5, p599, p1609, p27359279, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness121 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 121 ∧ p < 2 ^ (121 + 3)) :=
  ⟨by
    refine ⟨0xfffffdfbfffffffffffff7fffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x1a798fc501fa1919065d168f67ff708, 0xb5c6f8f4b5e441c789471c5c33dbc92, 0x4f0bf91bc55210c27),
      (0x0, 0x309e3a4f6bf974ee, 0x142313d8fc4e86a3, 0x59eed7641983d)]
      _ _ p1582117612001341 (by decide +kernel)⟩

private theorem p10243 : Nat.Prime 0x2803 :=
  by norm_num

private theorem p614041 : Nat.Prime 0x95e99 :=
  PfA38771.pock_of _ 1 11 20 [(0x2, 3), (0x3, 1), (0x5, 1), (0x7, 1), (0x11, 1), (0x2b, 1)] ⟨p2, p3, p5, p7, p17, p43, trivial⟩ (by decide +kernel)

private theorem p2830329883351 : Nat.Prime 0x292fcceaad7 :=
  PfA38771.pock_of _ 1 3 42 [(0x2, 1), (0x3, 2), (0x5, 2), (0x2803, 1), (0x95e99, 1)] ⟨p2, p3, p5, p10243, p614041, trivial⟩ (by decide +kernel)

private theorem p16981979300107 : Nat.Prime 0xf71ecd8010b :=
  PfA38771.pock_of _ 1 2 44 [(0x2, 1), (0x3, 1), (0x292fcceaad7, 1)] ⟨p2, p3, p2830329883351, trivial⟩ (by decide +kernel)

private theorem p3871891280424397 : Nat.Prime 0xdc176f060edcd :=
  PfA38771.pock_of _ 1 2 52 [(0x2, 2), (0x3, 1), (0x13, 1), (0xf71ecd8010b, 1)] ⟨p2, p3, p19, p16981979300107, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness122 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 122 ∧ p < 2 ^ (122 + 3)) :=
  ⟨by
    refine ⟨0x1effffffffffff77ffffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x1effffffffffff77fffffddc2e9fffff, 0x11c64790ffac68945b1522d53e17f821, 0x13a453f2608b7f2583d9a93a9272ce0e, 0xae2bbfc203e8b4b4487841),
      (0x6d8cbfcc9ac926b1be13c0, 0xa8adee9406c22b3a8b2851, 0x8af7fade805026bb77ecd0, 0xdc176f060edcd)]
      _ _ p3871891280424397 (by decide +kernel)⟩

private theorem p131497 : Nat.Prime 0x201a9 :=
  PfA38771.pock_of _ 1 5 18 [(0x2, 3), (0x3, 1), (0x1567, 1)] ⟨p2, p3, p5479, trivial⟩ (by decide +kernel)

private theorem p1049 : Nat.Prime 0x419 :=
  by norm_num

private theorem p19091801 : Nat.Prime 0x1235159 :=
  PfA38771.pock_of _ 1 6 25 [(0x2, 3), (0x5, 2), (0x7, 1), (0xd, 1), (0x419, 1)] ⟨p2, p5, p7, p13, p1049, trivial⟩ (by decide +kernel)

private theorem p3665625793 : Nat.Prime 0xda7d02c1 :=
  PfA38771.pock_of _ 1 5 32 [(0x2, 6), (0x3, 1), (0x1235159, 1)] ⟨p2, p3, p19091801, trivial⟩ (by decide +kernel)

private theorem p36656257931 : Nat.Prime 0x888e21b8b :=
  PfA38771.pock_of _ 1 2 36 [(0x2, 1), (0x5, 1), (0xda7d02c1, 1)] ⟨p2, p5, p3665625793, trivial⟩ (by decide +kernel)

private theorem p28921127694916243 : Nat.Prime 0x66bf9cc6c25a93 :=
  PfA38771.pock_of _ 1 2 55 [(0x2, 1), (0x3, 1), (0x201a9, 1), (0x888e21b8b, 1)] ⟨p2, p3, p131497, p36656257931, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness123 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 123 ∧ p < 2 ^ (123 + 3)) :=
  ⟨by
    refine ⟨0x3ffffffff7ffffffffffffffbfffff7f, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x9045063cef9cdfbe1751dab411657f1, 0x316b7177d72b7efa1ddc408d3264254f, 0x7a9eddd60b4d311d335),
      (0x0, 0x40d0051e8afb84684a7, 0x47c0944a6e22fd69d0e, 0x66bf9cc6c25a93)]
      _ _ p28921127694916243 (by decide +kernel)⟩

private theorem p7451 : Nat.Prime 0x1d1b :=
  by norm_num

private theorem p34501 : Nat.Prime 0x86c5 :=
  by norm_num

private theorem p2904856546301 : Nat.Prime 0x2a456f14bfd :=
  PfA38771.pock_of _ 1 2 42 [(0x2, 2), (0x5, 2), (0x71, 1), (0x1d1b, 1), (0x86c5, 1)] ⟨p2, p5, p113, p7451, p34501, trivial⟩ (by decide +kernel)

private theorem p34858278555613 : Nat.Prime 0x1fb4134f8fdd :=
  PfA38771.pock_of _ 1 2 45 [(0x2, 2), (0x3, 1), (0x2a456f14bfd, 1)] ⟨p2, p3, p2904856546301, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness124 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 124 ∧ p < 2 ^ (124 + 3)) :=
  ⟨by
    refine ⟨0x3fffffffdffffdffffffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x3fffffffdffffdfffffffffffceb9c5c, 0x2e902fe531a0d032b128d05dad94dc59, 0x97524d8f575a27fb4b27a233d5776f4, 0x930856d9cf63dba574d39),
      (0x193b3080be3c5f3a93138, 0x2715b1f24955afa72b496, 0x4176f8c6885dc9370260a, 0x1fb4134f8fdd)]
      _ _ p34858278555613 (by decide +kernel)⟩

private theorem p14753 : Nat.Prime 0x39a1 :=
  by norm_num

private theorem p1381 : Nat.Prime 0x565 :=
  by norm_num

private theorem p3322687 : Nat.Prime 0x32b33f :=
  PfA38771.pock_of _ 1 3 22 [(0x2, 1), (0x3, 1), (0x191, 1), (0x565, 1)] ⟨p2, p3, p401, p1381, trivial⟩ (by decide +kernel)

private theorem p478466929 : Nat.Prime 0x1c84d371 :=
  PfA38771.pock_of _ 1 7 29 [(0x2, 4), (0x3, 2), (0x32b33f, 1)] ⟨p2, p3, p3322687, trivial⟩ (by decide +kernel)

private theorem p4828234660819309 : Nat.Prime 0x112740fbd9b16d :=
  PfA38771.pock_of _ 1 6 53 [(0x2, 2), (0x3, 2), (0x13, 1), (0x39a1, 1), (0x1c84d371, 1)] ⟨p2, p3, p19, p14753, p478466929, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness125 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 125 ∧ p < 2 ^ (125 + 3)) :=
  ⟨by
    refine ⟨0xffffffffefffffffffffff7ffffffff7, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0xae583fe2e69e2a5060440ce76b7e63e, 0x19a38e374326140561478e8956bc00e8, 0x1aaa988a038b8dff32f55157b),
      (0x0, 0xb2737c08bc9fb5d07c21e1ef, 0x4a0ad612be32dea60b02f8c4, 0x112740fbd9b16d)]
      _ _ p4828234660819309 (by decide +kernel)⟩

private theorem p1171811 : Nat.Prime 0x11e163 :=
  PfA38771.pock_of _ 1 2 21 [(0x2, 1), (0x5, 1), (0x11, 1), (0x3d, 1), (0x71, 1)] ⟨p2, p5, p17, p61, p113, trivial⟩ (by decide +kernel)

private theorem p144659 : Nat.Prime 0x23513 :=
  PfA38771.pock_of _ 1 2 18 [(0x2, 1), (0x97, 1), (0x1df, 1)] ⟨p2, p151, p479, trivial⟩ (by decide +kernel)

private theorem p289319 : Nat.Prime 0x46a27 :=
  PfA38771.pock_of _ 1 7 19 [(0x2, 1), (0x23513, 1)] ⟨p2, p144659, trivial⟩ (by decide +kernel)

private theorem p75264035449399 : Nat.Prime 0x4473c618ea37 :=
  PfA38771.pock_of _ 1 6 47 [(0x2, 1), (0x3, 1), (0x25, 1), (0x11e163, 1), (0x46a27, 1)] ⟨p2, p3, p37, p1171811, p289319, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness126 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 126 ∧ p < 2 ^ (126 + 3)) :=
  ⟨by
    refine ⟨0x1fffffff7fdffffdfffffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x5d7f16c06ca0b1e38371ef4dd6cf8667, 0x1aeae25f8e6320c1831dedeb499867d6f, 0xf6a7f06d1db5c5cbed87),
      (0x0, 0x2e8a6f9b62f1084d78f8, 0x18b9c5ef88e6c29f36eb, 0x4473c618ea37)]
      _ _ p75264035449399 (by decide +kernel)⟩

private theorem p65827 : Nat.Prime 0x10123 :=
  by norm_num

private theorem p14549 : Nat.Prime 0x38d5 :=
  by norm_num

private theorem p26431 : Nat.Prime 0x673f :=
  by norm_num

private theorem p475759 : Nat.Prime 0x7426f :=
  PfA38771.pock_of _ 1 11 19 [(0x2, 1), (0x3, 2), (0x673f, 1)] ⟨p2, p3, p26431, trivial⟩ (by decide +kernel)

private theorem p13843635383 : Nat.Prime 0x339251cb7 :=
  PfA38771.pock_of _ 1 5 34 [(0x2, 1), (0x38d5, 1), (0x7426f, 1)] ⟨p2, p14549, p475759, trivial⟩ (by decide +kernel)

private theorem p5467709918140447 : Nat.Prime 0x136cda6b67d81f :=
  PfA38771.pock_of _ 1 6 53 [(0x2, 1), (0x3, 1), (0x10123, 1), (0x339251cb7, 1)] ⟨p2, p3, p65827, p13843635383, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness127 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 127 ∧ p < 2 ^ (127 + 3)) :=
  ⟨by
    refine ⟨0x3fffffeffdfefffffffffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x3fffffeffdfeffffffffffddc2e9fffff, 0x357623e8337869f48ac4569335ad0bebb, 0x15a82d1dc998fc1e6d2d5e2bcecaee802, 0x1bc380021c5b9ef155e7927),
      (0x0, 0x1a9b0a428eedfd98bb09e3a, 0xfde69f2fcd8d61191d26d, 0x509a6d506cce5b44b),
      (0x0, 0x3de4e77595bb7e14d, 0x34cf6e6c9fb25633, 0x136cda6b67d81f)]
      _ _ p5467709918140447 (by decide +kernel)⟩

private theorem p4951 : Nat.Prime 0x1357 :=
  by norm_num

private theorem p9551 : Nat.Prime 0x254f :=
  by norm_num

private theorem p48463 : Nat.Prime 0xbd4f :=
  by norm_num

private theorem p361964428367 : Nat.Prime 0x5446c2dc4f :=
  PfA38771.pock_of _ 1 5 39 [(0x2, 1), (0x11, 1), (0x17, 1), (0x254f, 1), (0xbd4f, 1)] ⟨p2, p17, p23, p9551, p48463, trivial⟩ (by decide +kernel)

private theorem p4989167103408527329 : Nat.Prime 0x453d150bfbbad7e1 :=
  PfA38771.pock_of _ 1 21 63 [(0x2, 5), (0x3, 1), (0x1d, 1), (0x1357, 1), (0x5446c2dc4f, 1)] ⟨p2, p3, p29, p4951, p361964428367, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness128 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 128 ∧ p < 2 ^ (128 + 3)) :=
  ⟨by
    refine ⟨0x7bffffffffffffff7fffffffffffffffd, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x71e8960c3d4ed1a33c2dd2fd3651b6a6e, 0x3f210dea23993c6e0a97e4e1d617cd87e, 0x71821ad08c25bbd8ca5808fedb9f27822, 0x127a2c8cc8f3e7aedda27dd),
      (0x0, 0x83403b0ea498733d435fb4, 0x2bfedcfc0d0cc9f84ec7cb, 0x453d150bfbbad7e1)]
      _ _ p4989167103408527329 (by decide +kernel)⟩

private theorem p2371 : Nat.Prime 0x943 :=
  by norm_num

private theorem p10559 : Nat.Prime 0x293f :=
  by norm_num

private theorem p147827 : Nat.Prime 0x24173 :=
  PfA38771.pock_of _ 1 2 18 [(0x2, 1), (0x7, 1), (0x293f, 1)] ⟨p2, p7, p10559, trivial⟩ (by decide +kernel)

private theorem p103093 : Nat.Prime 0x192b5 :=
  PfA38771.pock_of _ 1 2 17 [(0x2, 2), (0x3, 1), (0xb, 2), (0x47, 1)] ⟨p2, p3, p11, p71, trivial⟩ (by decide +kernel)

private theorem p1649489 : Nat.Prime 0x192b51 :=
  PfA38771.pock_of _ 1 3 21 [(0x2, 4), (0x192b5, 1)] ⟨p2, p103093, trivial⟩ (by decide +kernel)

private theorem p3298979 : Nat.Prime 0x3256a3 :=
  PfA38771.pock_of _ 1 2 22 [(0x2, 1), (0x192b51, 1)] ⟨p2, p1649489, trivial⟩ (by decide +kernel)

private theorem p39313687886180663 : Nat.Prime 0x8bab9741443137 :=
  PfA38771.pock_of _ 1 5 56 [(0x2, 1), (0x11, 1), (0x943, 1), (0x24173, 1), (0x3256a3, 1)] ⟨p2, p17, p2371, p147827, p3298979, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness129 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 129 ∧ p < 2 ^ (129 + 3)) :=
  ⟨by
    refine ⟨0xffdffffffffffefffffffffffffbfffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0xf2830528ff498e30917f3c09ed0a944c5, 0x5cfa377aff702d2c22f09fdb8bca35a29, 0xd15c42cf9b7d7558017ca9fa17fbe5eca, 0x5476de1b1cae2b9b7b01b87),
      (0x5476de1b1cae2b9b49bb7e4, 0x403a903c90de2ea828f8f81, 0x14026d548025fd0854ee05d, 0x8bab9741443137)]
      _ _ p39313687886180663 (by decide +kernel)⟩

private theorem p743 : Nat.Prime 0x2e7 :=
  by norm_num

private theorem p1291 : Nat.Prime 0x50b :=
  by norm_num

private theorem p270916351 : Nat.Prime 0x1025daff :=
  PfA38771.pock_of _ 1 3 29 [(0x2, 1), (0x3, 1), (0x5, 2), (0x50b, 1), (0x577, 1)] ⟨p2, p3, p5, p1291, p1399, trivial⟩ (by decide +kernel)

private theorem p13003984849 : Nat.Prime 0x307190fd1 :=
  PfA38771.pock_of _ 1 13 34 [(0x2, 4), (0x3, 1), (0x1025daff, 1)] ⟨p2, p3, p270916351, trivial⟩ (by decide +kernel)

private theorem p426672186402357121 : Nat.Prime 0x5ebd817ca0d3f81 :=
  PfA38771.pock_of _ 1 11 59 [(0x2, 7), (0x3, 1), (0x5, 1), (0x17, 1), (0x2e7, 1), (0x307190fd1, 1)] ⟨p2, p3, p5, p23, p743, p13003984849, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness130 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 130 ∧ p < 2 ^ (130 + 3)) :=
  ⟨by
    refine ⟨0x1ffffdffffffffffffdfffffffffff7fff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0xd49b75d59ead3ea8e4135d2fc1123909, 0x9fdb2c3137656f231d5e793487ab49751, 0x4633229168b339cd977f),
      (0x0, 0x2610b6e876935a6c5c7c, 0xe0680a9567be5234594, 0x5ebd817ca0d3f81)]
      _ _ p426672186402357121 (by decide +kernel)⟩

private theorem p23977 : Nat.Prime 0x5da9 :=
  by norm_num

private theorem p1321 : Nat.Prime 0x529 :=
  by norm_num

private theorem p1427 : Nat.Prime 0x593 :=
  by norm_num

private theorem p37701341 : Nat.Prime 0x23f46dd :=
  PfA38771.pock_of _ 1 2 26 [(0x2, 2), (0x5, 1), (0x529, 1), (0x593, 1)] ⟨p2, p5, p1321, p1427, trivial⟩ (by decide +kernel)

private theorem p1578322982812123 : Nat.Prime 0x59b79f4bb39db :=
  PfA38771.pock_of _ 1 3 51 [(0x2, 1), (0x3, 2), (0x61, 1), (0x5da9, 1), (0x23f46dd, 1)] ⟨p2, p3, p97, p23977, p37701341, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness131 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 131 ∧ p < 2 ^ (131 + 3)) :=
  ⟨by
    refine ⟨0x3ffffffffffffdfffffffefffffbffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x3ffffffffffffdfffffffeffff31dfffff, 0x17f7b5dc015b22f9dc73376a4b2fcbcfbc, 0x2e829a5820d9bdc558159f3b2ea6ea5055, 0x54e18dbfa3b15dc0ce5),
      (0x0, 0x41bccf6b902fe2493e7, 0x23d4f7513f0f19bbe3f, 0x59b79f4bb39db)]
      _ _ p1578322982812123 (by decide +kernel)⟩

private theorem p593 : Nat.Prime 0x251 :=
  by norm_num

private theorem p79399 : Nat.Prime 0x13627 :=
  by norm_num

private theorem p115184111991019 : Nat.Prime 0x68c2641438eb :=
  PfA38771.pock_of _ 1 2 47 [(0x2, 1), (0x3, 1), (0x7, 2), (0x35, 1), (0x9d, 1), (0x251, 1), (0x13627, 1)] ⟨p2, p3, p7, p53, p157, p593, p79399, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness132 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 132 ∧ p < 2 ^ (132 + 3)) :=
  ⟨by
    refine ⟨0x7fffefffffffffffffeffffffffbffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x1d7b1efa3b9ccd3bdfcb0210ad97a1a0a, 0x2ba614b697aa86a7bdc0f8b34226ba920f, 0x1a0e5f1ecb9e0e64b5835d9),
      (0x0, 0x1a2a31af8031f57d242ade, 0xcdc50577102fc4ba546dec, 0x68c2641438eb)]
      _ _ p115184111991019 (by decide +kernel)⟩

private theorem p7591 : Nat.Prime 0x1da7 :=
  by norm_num

private theorem p668009 : Nat.Prime 0xa3169 :=
  PfA38771.pock_of _ 1 3 20 [(0x2, 3), (0xb, 1), (0x1da7, 1)] ⟨p2, p11, p7591, trivial⟩ (by decide +kernel)

private theorem p1336019 : Nat.Prime 0x1462d3 :=
  PfA38771.pock_of _ 1 2 21 [(0x2, 1), (0xa3169, 1)] ⟨p2, p668009, trivial⟩ (by decide +kernel)

private theorem p22632161861 : Nat.Prime 0x544fb6245 :=
  PfA38771.pock_of _ 1 2 35 [(0x2, 2), (0x5, 1), (0x7, 1), (0xb, 2), (0x1462d3, 1)] ⟨p2, p5, p7, p11, p1336019, trivial⟩ (by decide +kernel)

private theorem p4481168048479 : Nat.Prime 0x4135a6e015f :=
  PfA38771.pock_of _ 1 6 43 [(0x2, 1), (0x3, 2), (0xb, 1), (0x544fb6245, 1)] ⟨p2, p3, p11, p22632161861, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness133 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 133 ∧ p < 2 ^ (133 + 3)) :=
  ⟨by
    refine ⟨0xf7fffbffffffffffffffffffffffffffbf, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0xf7fffbfffffffffffffffffffffceb9c1c, 0x5e7ff5d46811d5b72e896b7785e1891e5c, 0xac6bbb1313d2d3786577056e62aea1ac39, 0x378e8b0603b5ecc0b339fd98e3),
      (0x0, 0x17890389e84e64339b09efc020, 0xbd05632e44d479dbe5f78ee5, 0x1150690e35bff28c5b5b),
      (0x0, 0xf3b3db19f16b86b1322, 0xd957c8e8b2f7fa2bcfc, 0x4135a6e015f)]
      _ _ p4481168048479 (by decide +kernel)⟩

private theorem p163 : Nat.Prime 0xa3 :=
  by norm_num

private theorem p379 : Nat.Prime 0x17b :=
  by norm_num

private theorem p7489 : Nat.Prime 0x1d41 :=
  by norm_num

private theorem p45413297 : Nat.Prime 0x2b4f3b1 :=
  PfA38771.pock_of _ 1 3 26 [(0x2, 4), (0x17b, 1), (0x1d41, 1)] ⟨p2, p379, p7489, trivial⟩ (by decide +kernel)

private theorem p44414204467 : Nat.Prime 0xa574afa33 :=
  PfA38771.pock_of _ 1 2 36 [(0x2, 1), (0x3, 1), (0xa3, 1), (0x2b4f3b1, 1)] ⟨p2, p3, p163, p45413297, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness134 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 134 ∧ p < 2 ^ (134 + 3)) :=
  ⟨by
    refine ⟨0x1ffffffffbfffffffffff7ffffffffffffd, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x1ffffffffbfffffffffff7fffff35dffffd, 0x1240836450254758fa66e6396d799ee00da, 0x2147798b4f9d83a00154b7445701840260, 0x13ce0adc7bc11caa6d3e19fd9a6397),
      (0x0, 0x10e40c481a7b7c953f4263c67ad385, 0x4fc248ffd44ddb56a9218e1d5d8a9, 0x1081c1e3258138ac71),
      (0x0, 0x8c68b1352e415d77b, 0xe14f35ed279a1d005, 0xa574afa33)]
      _ _ p44414204467 (by decide +kernel)⟩

private theorem p18797 : Nat.Prime 0x496d :=
  by norm_num

private theorem p240101 : Nat.Prime 0x3a9e5 :=
  PfA38771.pock_of _ 1 3 18 [(0x2, 2), (0x5, 2), (0x7, 4)] ⟨p2, p5, p7, trivial⟩ (by decide +kernel)

private theorem p480203 : Nat.Prime 0x753cb :=
  PfA38771.pock_of _ 1 2 19 [(0x2, 1), (0x3a9e5, 1)] ⟨p2, p240101, trivial⟩ (by decide +kernel)

private theorem p15601 : Nat.Prime 0x3cf1 :=
  by norm_num

private theorem p1185677 : Nat.Prime 0x12178d :=
  PfA38771.pock_of _ 1 2 21 [(0x2, 2), (0x13, 1), (0x3cf1, 1)] ⟨p2, p19, p15601, trivial⟩ (by decide +kernel)

private theorem p513713576099784337 : Nat.Prime 0x72113c693b92691 :=
  PfA38771.pock_of _ 1 10 59 [(0x2, 4), (0x3, 1), (0x496d, 1), (0x753cb, 1), (0x12178d, 1)] ⟨p2, p3, p18797, p480203, p1185677, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness135 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 135 ∧ p < 2 ^ (135 + 3)) :=
  ⟨by
    refine ⟨0x3ffffffffffffefffffdffffffffdffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0xa648fbaea8a6f59cfbacce5d1f58ad7a09, 0x18d650b0205476cacb8030d02a30b52af1c, 0x4cfa4eeb6e0178ab6232675),
      (0x0, 0x15d9e7e5212804867b94236, 0x399b27002b544cdfb213e4f, 0x72113c693b92691)]
      _ _ p513713576099784337 (by decide +kernel)⟩

private theorem p3137 : Nat.Prime 0xc41 :=
  by norm_num

private theorem p5309 : Nat.Prime 0x14bd :=
  by norm_num

private theorem p13159 : Nat.Prime 0x3367 :=
  by norm_num

private theorem p871796075693167 : Nat.Prime 0x318e4d768846f :=
  PfA38771.pock_of _ 1 5 50 [(0x2, 1), (0x3, 2), (0xd, 1), (0x11, 1), (0xc41, 1), (0x14bd, 1), (0x3367, 1)] ⟨p2, p3, p13, p17, p3137, p5309, p13159, trivial⟩ (by decide +kernel)

private theorem p1537848277522746589 : Nat.Prime 0x155788dc4c308cdd :=
  PfA38771.pock_of _ 1 6 61 [(0x2, 2), (0x3, 2), (0x7, 2), (0x318e4d768846f, 1)] ⟨p2, p3, p7, p871796075693167, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness136 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 136 ∧ p < 2 ^ (136 + 3)) :=
  ⟨by
    refine ⟨0x7ffffffffffbfffffffeffffffffeffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x2ab6e348f4eb6c0107d2c86b77c6c963d67, 0x64dd385d35bf20713eccaa3177cb3b1b118, 0xc5769121bf6d375cf5b0afa0f),
      (0x0, 0x972f1c64e58397f85714ec85d, 0x4c55e3fe2767bb4870130c350, 0x155788dc4c308cdd)]
      _ _ p1537848277522746589 (by decide +kernel)⟩

private theorem p9437 : Nat.Prime 0x24dd :=
  by norm_num

private theorem p8961031 : Nat.Prime 0x88bc07 :=
  PfA38771.pock_of _ 1 6 24 [(0x2, 1), (0x3, 4), (0x5, 1), (0xd, 1), (0x17, 1), (0x25, 1)] ⟨p2, p3, p5, p13, p23, p37, trivial⟩ (by decide +kernel)

private theorem p2001152065280209 : Nat.Prime 0x71c0985fe18d1 :=
  PfA38771.pock_of _ 1 22 51 [(0x2, 4), (0x3, 1), (0x11, 1), (0x1d, 1), (0x24dd, 1), (0x88bc07, 1)] ⟨p2, p3, p17, p29, p9437, p8961031, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness137 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 137 ∧ p < 2 ^ (137 + 3)) :=
  ⟨by
    refine ⟨0xfffffffef7ffffffffffffffffffffffdff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x16271a13d3f41b4d123c8c6829a492b463a, 0x1a5c0d75ccbfef69e0cee1a04c237530d16, 0x1ea13d8c66e12136cdded5f1),
      (0x0, 0x3443ba4b6ce44edb7ea051f, 0xc61d6bb34273aa956b5b2be, 0x30b8cadfad3e6cb97f),
      (0x0, 0x28704bac016b3bdd86, 0x2fc765521ce755036c, 0x71c0985fe18d1)]
      _ _ p2001152065280209 (by decide +kernel)⟩

private theorem p829 : Nat.Prime 0x33d :=
  by norm_num

private theorem p2084107 : Nat.Prime 0x1fcd0b :=
  PfA38771.pock_of _ 1 5 21 [(0x2, 1), (0x3, 1), (0x1a3, 1), (0x33d, 1)] ⟨p2, p3, p419, p829, trivial⟩ (by decide +kernel)

private theorem p233 : Nat.Prime 0xe9 :=
  by norm_num

private theorem p1777 : Nat.Prime 0x6f1 :=
  by norm_num

private theorem p427290313 : Nat.Prime 0x1977eec9 :=
  PfA38771.pock_of _ 1 5 29 [(0x2, 3), (0x3, 1), (0x2b, 1), (0xe9, 1), (0x6f1, 1)] ⟨p2, p3, p43, p233, p1777, trivial⟩ (by decide +kernel)

private theorem p2163960519623843131 : Nat.Prime 0x1e07eea0a0261d3b :=
  PfA38771.pock_of _ 1 2 61 [(0x2, 1), (0x3, 5), (0x5, 1), (0x1fcd0b, 1), (0x1977eec9, 1)] ⟨p2, p3, p5, p2084107, p427290313, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness138 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 138 ∧ p < 2 ^ (138 + 3)) :=
  ⟨by
    refine ⟨0x1ff7fffffffffffffffffff7ffffffff7fff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x1ff7ffffffffffffffffdf613da420ff7fff, 0x4861353a32c88c8f8a7d6065a1cfb2f41af, 0x6ad6a1aa97ea19ca1d7407b9418c8ccd669, 0x203460b3feccb638064598dac1a3),
      (0x203460b3feccb63806458fe1e1a3, 0x1845e0284436519883288d9c24d3, 0xeb2c821796518bc8458589157c8, 0x55e101dffccc8fad7a358501699),
      (0x0, 0x35b64d7f99d59db8570390635d0, 0x434260a2475d52aa329d7c42d29, 0x1e07eea0a0261d3b)]
      _ _ p2163960519623843131 (by decide +kernel)⟩

private theorem p389 : Nat.Prime 0x185 :=
  by norm_num

private theorem p133039 : Nat.Prime 0x207af :=
  PfA38771.pock_of _ 1 6 18 [(0x2, 1), (0x3, 2), (0x13, 1), (0x185, 1)] ⟨p2, p3, p19, p389, trivial⟩ (by decide +kernel)

private theorem p23189 : Nat.Prime 0x5a95 :=
  by norm_num

private theorem p556537 : Nat.Prime 0x87df9 :=
  PfA38771.pock_of _ 1 19 20 [(0x2, 3), (0x3, 1), (0x5a95, 1)] ⟨p2, p3, p23189, trivial⟩ (by decide +kernel)

private theorem p2226149 : Nat.Prime 0x21f7e5 :=
  PfA38771.pock_of _ 1 2 22 [(0x2, 2), (0x87df9, 1)] ⟨p2, p556537, trivial⟩ (by decide +kernel)

private theorem p303864917368087 : Nat.Prime 0x1145d10759d17 :=
  PfA38771.pock_of _ 1 3 49 [(0x2, 1), (0x3, 3), (0x13, 1), (0x207af, 1), (0x21f7e5, 1)] ⟨p2, p3, p19, p133039, p2226149, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness139 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 139 ∧ p < 2 ^ (139 + 3)) :=
  ⟨by
    refine ⟨0x3ffbffffffffffffbffff7ffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x3ffbffffffffffffbffff7fffffffceb9c5c, 0x18e99e654396d59a532b80c99bacd48be7a0, 0x1f8a4882f4ebb3a15185626d8c4c56dead7d, 0xd56ed21fd58cbcaafb639fe4f6f),
      (0xd56ed21fd58cbcaad92689e4f6f, 0x62fd0ccb302138a37895e5f0a74, 0x6f7226ffadb52c49de5d33a17fe, 0x265ca29059313cc782a7f17),
      (0x0, 0x139df46afc04d7e94483cda, 0x23ae304e2d63b4660e5f6cd, 0x1145d10759d17)]
      _ _ p303864917368087 (by decide +kernel)⟩

private theorem p293 : Nat.Prime 0x125 :=
  by norm_num

private theorem p75149 : Nat.Prime 0x1258d :=
  by norm_num

private theorem p247540807 : Nat.Prime 0xec12c47 :=
  PfA38771.pock_of _ 1 5 28 [(0x2, 1), (0x3, 3), (0x3d, 1), (0x1258d, 1)] ⟨p2, p3, p61, p75149, trivial⟩ (by decide +kernel)

private theorem p145392548401674601 : Nat.Prime 0x20489c0a0787969 :=
  PfA38771.pock_of _ 1 14 58 [(0x2, 3), (0x3, 1), (0x5, 2), (0xd, 1), (0x101, 1), (0x125, 1), (0xec12c47, 1)] ⟨p2, p3, p5, p13, p257, p293, p247540807, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness140 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 140 ∧ p < 2 ^ (140 + 3)) :=
  ⟨by
    refine ⟨0x7ffffffffff7ffdfffffffffffffffff7fff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x24c252f58179a93f4be9bb941727caaa43cf, 0xd5aa508b9e2c1f9477c2c40166db1f03972, 0x53dac612a287253cf6b5b8f),
      (0x0, 0x33b86e8caba52e5f87d28e8, 0x9815c9f52762a7226caa21, 0x18367507ab6739839),
      (0x0, 0x179fe9f3fdce4b44c, 0xae2a7bb9cdb530a2, 0x20489c0a0787969)]
      _ _ p145392548401674601 (by decide +kernel)⟩

private theorem p1051 : Nat.Prime 0x41b :=
  by norm_num

private theorem p347 : Nat.Prime 0x15b :=
  by norm_num

private theorem p2557 : Nat.Prime 0x9fd :=
  by norm_num

private theorem p7098233 : Nat.Prime 0x6c4f79 :=
  PfA38771.pock_of _ 1 3 23 [(0x2, 3), (0x15b, 1), (0x9fd, 1)] ⟨p2, p347, p2557, trivial⟩ (by decide +kernel)

private theorem p511072777 : Nat.Prime 0x1e765a09 :=
  PfA38771.pock_of _ 1 5 29 [(0x2, 3), (0x3, 2), (0x6c4f79, 1)] ⟨p2, p3, p7098233, trivial⟩ (by decide +kernel)

private theorem p233049186313 : Nat.Prime 0x3642d06009 :=
  PfA38771.pock_of _ 1 7 38 [(0x2, 3), (0x3, 1), (0x13, 1), (0x1e765a09, 1)] ⟨p2, p3, p19, p511072777, trivial⟩ (by decide +kernel)

private theorem p2796590235757 : Nat.Prime 0x28b21c4806d :=
  PfA38771.pock_of _ 1 2 42 [(0x2, 2), (0x3, 1), (0x3642d06009, 1)] ⟨p2, p3, p233049186313, trivial⟩ (by decide +kernel)

private theorem p1216835563841171299 : Nat.Prime 0x10e3117f8cd0af63 :=
  PfA38771.pock_of _ 1 2 61 [(0x2, 1), (0x3, 2), (0x17, 1), (0x41b, 1), (0x28b21c4806d, 1)] ⟨p2, p3, p23, p1051, p2796590235757, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness141 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 141 ∧ p < 2 ^ (141 + 3)) :=
  ⟨by
    refine ⟨0xfffffffffffdffffffeffffff7ffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x97a80618b66ddcb913b59e806482bed6afe3, 0x618d9d52ec5b904d6c88f4e24e1dc2fafa6b, 0x919d85e6f4f38a4e39ae58d36ef3),
      (0x919d85e6f4f38a4e39ae55bf0b50, 0x31be128e4531a397449def81cfaf, 0x910fd183f7f3fcd9c1cefaeb9200, 0x10e3117f8cd0af63)]
      _ _ p1216835563841171299 (by decide +kernel)⟩

private theorem p109001 : Nat.Prime 0x1a9c9 :=
  PfA38771.pock_of _ 1 3 17 [(0x2, 3), (0x5, 3), (0x6d, 1)] ⟨p2, p5, p109, trivial⟩ (by decide +kernel)

private theorem p218003 : Nat.Prime 0x35393 :=
  PfA38771.pock_of _ 1 2 18 [(0x2, 1), (0x1a9c9, 1)] ⟨p2, p109001, trivial⟩ (by decide +kernel)

private theorem p38368529 : Nat.Prime 0x2497511 :=
  PfA38771.pock_of _ 1 3 26 [(0x2, 4), (0xb, 1), (0x35393, 1)] ⟨p2, p11, p218003, trivial⟩ (by decide +kernel)

private theorem p2024959356565531 : Nat.Prime 0x731b09721f81b :=
  PfA38771.pock_of _ 1 3 51 [(0x2, 1), (0x3, 1), (0x5, 1), (0x7, 1), (0xb, 2), (0x1f, 1), (0x43, 1), (0x2497511, 1)] ⟨p2, p3, p5, p7, p11, p31, p67, p38368529, trivial⟩ (by decide +kernel)

private theorem p2879492205036185083 : Nat.Prime 0x27f602e77eb025fb :=
  PfA38771.pock_of _ 1 3 62 [(0x2, 1), (0x3, 2), (0x4f, 1), (0x731b09721f81b, 1)] ⟨p2, p3, p79, p2024959356565531, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness142 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 142 ∧ p < 2 ^ (142 + 3)) :=
  ⟨by
    refine ⟨0x1fffffffffffffffb7ffffffffffffffffdff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x1fffffffffffffffb7ffffffffddc2e9ffdff, 0x18abff9799d3efa93709392e1c460503969a5, 0x1e6cbad64f5d59bb2990c1b50c12de39d8f9d, 0x5e705a9e5c496de413dd0e76aaf765),
      (0x0, 0x2377702264781b06086a689ebf359, 0x4e9e486faa95ee502a78012689dce, 0x1f4fc645bfbedcca3af4a0cbd),
      (0x0, 0x708430a9c9717b661d5c4a7a, 0x1c86bcc4904c5b528834658f1, 0x27f602e77eb025fb)]
      _ _ p2879492205036185083 (by decide +kernel)⟩

private theorem p131 : Nat.Prime 0x83 :=
  by norm_num

private theorem p1229 : Nat.Prime 0x4cd :=
  by norm_num

private theorem p8945581 : Nat.Prime 0x887fad :=
  PfA38771.pock_of _ 1 6 24 [(0x2, 2), (0x3, 1), (0x5, 1), (0x7, 1), (0x13, 2), (0x3b, 1)] ⟨p2, p3, p5, p7, p19, p59, trivial⟩ (by decide +kernel)

private theorem p5760918381677 : Nat.Prime 0x53d517e646d :=
  PfA38771.pock_of _ 1 2 43 [(0x2, 2), (0x83, 1), (0x4cd, 1), (0x887fad, 1)] ⟨p2, p131, p1229, p8945581, trivial⟩ (by decide +kernel)

private theorem p4597212868578247 : Nat.Prime 0x10552407fd0bc7 :=
  PfA38771.pock_of _ 1 3 53 [(0x2, 1), (0x3, 1), (0x7, 1), (0x13, 1), (0x53d517e646d, 1)] ⟨p2, p3, p7, p19, p5760918381677, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness143 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 143 ∧ p < 2 ^ (143 + 3)) :=
  ⟨by
    refine ⟨0x3ffdffffffffffffffffffffffffffffffb7f, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x32a833ab82f53479f9bac1ab704723b6c984c, 0x37beaaa5e0393ac80e214dd7be17e8edb6722, 0x279f92a1442254e7bc7a434f),
      (0x0, 0x1fbc3dfa24582830fed82054, 0x13e9504354cd1c514818050d, 0x10552407fd0bc7)]
      _ _ p4597212868578247 (by decide +kernel)⟩

private theorem p1873 : Nat.Prime 0x751 :=
  by norm_num

private theorem p4463 : Nat.Prime 0x116f :=
  by norm_num

private theorem p66873593 : Nat.Prime 0x3fc68f9 :=
  PfA38771.pock_of _ 1 3 26 [(0x2, 3), (0x751, 1), (0x116f, 1)] ⟨p2, p1873, p4463, trivial⟩ (by decide +kernel)

private theorem p54568851889 : Nat.Prime 0xcb48e99b1 :=
  PfA38771.pock_of _ 1 21 36 [(0x2, 4), (0x3, 1), (0x11, 1), (0x3fc68f9, 1)] ⟨p2, p3, p17, p66873593, trivial⟩ (by decide +kernel)

private theorem p198302007249884443 : Nat.Prime 0x2c0829ffc60551b :=
  PfA38771.pock_of _ 1 2 58 [(0x2, 1), (0x3, 1), (0x13, 1), (0x7f, 1), (0xfb, 1), (0xcb48e99b1, 1)] ⟨p2, p3, p19, p127, p251, p54568851889, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness144 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 144 ∧ p < 2 ^ (144 + 3)) :=
  ⟨by
    refine ⟨0x7fffffffffffefffffffffffbefffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x78b62c3734c8baf7f93b236d08ae4b75028de, 0x5594abc72af495c9390e62c374b8e5761a5ae, 0x3f8668bb890ba7b107123f489210cc20b),
      (0x0, 0xc1ed4adb39a30904c8423043c35dfc6d, 0xd9865694fd1faf7b692fcca5e926b101, 0x2fcd9900a2965977b481),
      (0x0, 0x1d1188bb12ffdacab021, 0x29d01fa998978c176621, 0x2c0829ffc60551b)]
      _ _ p198302007249884443 (by decide +kernel)⟩

private theorem p149 : Nat.Prime 0x95 :=
  by norm_num

private theorem p757 : Nat.Prime 0x2f5 :=
  by norm_num

private theorem p1579103 : Nat.Prime 0x18185f :=
  PfA38771.pock_of _ 1 5 21 [(0x2, 1), (0x7, 1), (0x95, 1), (0x2f5, 1)] ⟨p2, p7, p149, p757, trivial⟩ (by decide +kernel)

private theorem p60089 : Nat.Prime 0xeab9 :=
  by norm_num

private theorem p480713 : Nat.Prime 0x755c9 :=
  PfA38771.pock_of _ 1 3 19 [(0x2, 3), (0xeab9, 1)] ⟨p2, p60089, trivial⟩ (by decide +kernel)

private theorem p2884279 : Nat.Prime 0x2c02b7 :=
  PfA38771.pock_of _ 1 3 22 [(0x2, 1), (0x3, 1), (0x755c9, 1)] ⟨p2, p3, p480713, trivial⟩ (by decide +kernel)

private theorem p1004310811034738923 : Nat.Prime 0xdf0075c8fcf60eb :=
  PfA38771.pock_of _ 1 2 60 [(0x2, 1), (0x3, 1), (0xb, 1), (0xd, 1), (0x101, 1), (0x18185f, 1), (0x2c02b7, 1)] ⟨p2, p3, p11, p13, p257, p1579103, p2884279, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness145 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 145 ∧ p < 2 ^ (145 + 3)) :=
  ⟨by
    refine ⟨0xffff7ffffffffffffffdffffffffffffbffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0xffff7ffffffffffffffdffffffffffce79c5c, 0x68f40252f4a6d685801ef84ff1b53a1642c41, 0x8fbb25c89b1e79134bc5810f85a68110052f0, 0xcbc09f0a463d682a38b047b32f15),
      (0x31463a3, 0x125b900ab5e252601b49c7f37be9, 0x586348dce6086180a84fc32f4e38, 0xdf0075c8fcf60eb)]
      _ _ p1004310811034738923 (by decide +kernel)⟩

private theorem p1249 : Nat.Prime 0x4e1 :=
  by norm_num

private theorem p1511 : Nat.Prime 0x5e7 :=
  by norm_num

private theorem p147685141 : Nat.Prime 0x8cd7f15 :=
  PfA38771.pock_of _ 1 2 28 [(0x2, 2), (0x3, 3), (0x5, 1), (0xb5, 1), (0x5e7, 1)] ⟨p2, p3, p5, p181, p1511, trivial⟩ (by decide +kernel)

private theorem p5533762233271 : Nat.Prime 0x5086deea3b7 :=
  PfA38771.pock_of _ 1 6 43 [(0x2, 1), (0x3, 1), (0x5, 1), (0x4e1, 1), (0x8cd7f15, 1)] ⟨p2, p3, p5, p1249, p147685141, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness146 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 146 ∧ p < 2 ^ (146 + 3)) :=
  ⟨by
    refine ⟨0x1dfffffffffffffffffffffffdff7fffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0xfd29ff754d47c66013f9eb728213f3b49a67c, 0x18adfce832c693d59e3276ec1a87965f532b29, 0xb373d9b5fbc24b76ca44a3658a2d),
      (0x0, 0xab8f582cd4cb3174162871da39ad, 0x9585c90061f7a41837cfa4e1dc76, 0x2ba61c065bf7b63b9018d),
      (0x0, 0xf4da2a009476120d1142, 0x793278804636ab483e4f, 0x5086deea3b7)]
      _ _ p5533762233271 (by decide +kernel)⟩

private theorem p44773 : Nat.Prime 0xaee5 :=
  by norm_num

private theorem p29867 : Nat.Prime 0x74ab :=
  by norm_num

private theorem p179203 : Nat.Prime 0x2bc03 :=
  PfA38771.pock_of _ 1 2 18 [(0x2, 1), (0x3, 1), (0x74ab, 1)] ⟨p2, p3, p29867, trivial⟩ (by decide +kernel)

private theorem p12061372438619617 : Nat.Prime 0x2ad9c11bb525e1 :=
  PfA38771.pock_of _ 1 10 54 [(0x2, 5), (0x3, 1), (0x7, 1), (0x8bd, 1), (0xaee5, 1), (0x2bc03, 1)] ⟨p2, p3, p7, p2237, p44773, p179203, trivial⟩ (by decide +kernel)

private theorem p2171047038951531061 : Nat.Prime 0x1e211bc77b5ea235 :=
  PfA38771.pock_of _ 1 7 61 [(0x2, 2), (0x3, 2), (0x5, 1), (0x2ad9c11bb525e1, 1)] ⟨p2, p3, p5, p12061372438619617, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness147 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 147 ∧ p < 2 ^ (147 + 3)) :=
  ⟨by
    refine ⟨0x3dffffffffffeffffffffffff7ffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x2aeaf8f189f7d73f41ac0d622c127cad5d99f5, 0x2ea31a57de099d5a11650dfe1e9b878857ad5e, 0x18f08897ace9ce71a5d3818d0f),
      (0x0, 0x17eae30df5b1a7a677d7e4c448, 0x1260a017da4ae339f086844ee3, 0x1e211bc77b5ea235)]
      _ _ p2171047038951531061 (by decide +kernel)⟩

private theorem p1301 : Nat.Prime 0x515 :=
  by norm_num

private theorem p16781651041 : Nat.Prime 0x3e843ac61 :=
  PfA38771.pock_of _ 1 19 34 [(0x2, 5), (0x3, 1), (0x5, 1), (0x7, 1), (0xb, 1), (0x15d, 1), (0x515, 1)] ⟨p2, p3, p5, p7, p11, p349, p1301, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness148 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 148 ∧ p < 2 ^ (148 + 3)) :=
  ⟨by
    refine ⟨0x7ffbfffffffffffffffffffffeffffffffefff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x5d73719c4f9dcfdd3730089b4b11b4f12abd88, 0x417d8a6eae6d543dbde8db749094091b9f1460, 0x7f3fae4601cbb435cbc2cc3e0bbc025a609605, 0x16eedb1a7831abc48e6f04f35c2ced5bd),
      (0x15dee0fb4e443fd4bff3df8ea1031d95b, 0xb1c90eb20a00dc9aed3f38fe4069de46, 0x5811c49fa67a6efe5ff6a3687717bb29, 0x4d2da0b79518c380ae4d059),
      (0x3bbdf8a8cf0c31dba6a915, 0x48805e901da2f4b76c2be35, 0x2813ba52eece028c89225b, 0x2591c32cac2bce423),
      (0x2591c32cab9c40423, 0xedb1b7e404e2bb7e, 0x1a1629f0a5be6da5f, 0x3e843ac61)]
      _ _ p16781651041 (by decide +kernel)⟩

private theorem p62233 : Nat.Prime 0xf319 :=
  by norm_num

private theorem p59992613 : Nat.Prime 0x3936a25 :=
  PfA38771.pock_of _ 1 2 26 [(0x2, 2), (0xf1, 1), (0xf319, 1)] ⟨p2, p241, p62233, trivial⟩ (by decide +kernel)

private theorem p720247554603253 : Nat.Prime 0x28f0fb3a478f5 :=
  PfA38771.pock_of _ 1 2 50 [(0x2, 2), (0x3, 3), (0xd, 1), (0x11, 1), (0x1f7, 1), (0x3936a25, 1)] ⟨p2, p3, p13, p17, p503, p59992613, trivial⟩ (by decide +kernel)

private theorem p198788325070497829 : Nat.Prime 0x2c23cedad526825 :=
  PfA38771.pock_of _ 1 10 58 [(0x2, 2), (0x3, 1), (0x17, 1), (0x28f0fb3a478f5, 1)] ⟨p2, p3, p23, p720247554603253, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness149 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 149 ∧ p < 2 ^ (149 + 3)) :=
  ⟨by
    refine ⟨0xf7fffffffffffffeffffffffffffffffffbfff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0xf7fffffffffffffefff23c4008b226325fbfff, 0xf68c69b4e50468fcd72f211c8c39741ef8bb5a, 0xb351fb87b65570f14e5a0add53084f7fadb4e, 0x22d188022c65a156dd2a639d885681),
      (0x1e847f86a5afc9ee644bdf113de767, 0x14f0dc225d504e7a70d9d050145a44, 0x1b7e1a8d6ae543df1c4aeb5fb43d4b, 0x1347ea426f8db08f19db575),
      (0x0, 0x97fb052c965b426abe2a0a, 0x7d300d1f3fec535568112c, 0x2c23cedad526825)]
      _ _ p198788325070497829 (by decide +kernel)⟩

private theorem p17597 : Nat.Prime 0x44bd :=
  by norm_num

private theorem p41257 : Nat.Prime 0xa129 :=
  by norm_num

private theorem p11059 : Nat.Prime 0x2b33 :=
  by norm_num

private theorem p530833 : Nat.Prime 0x81991 :=
  PfA38771.pock_of _ 1 5 20 [(0x2, 4), (0x3, 1), (0x2b33, 1)] ⟨p2, p3, p11059, trivial⟩ (by decide +kernel)

private theorem p11561533646830711 : Nat.Prime 0x2913275213fc77 :=
  PfA38771.pock_of _ 1 3 54 [(0x2, 1), (0x3, 1), (0x5, 1), (0x44bd, 1), (0xa129, 1), (0x81991, 1)] ⟨p2, p3, p5, p17597, p41257, p530833, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness150 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 150 ∧ p < 2 ^ (150 + 3)) :=
  ⟨by
    refine ⟨0x1fffbffffffffffffff7ffffffffffdffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x1fffbffffffffffffff7ffffffffffd35dfffff, 0xf760f092a2395d0bdb1013de6c6a0aa8df692, 0xbf82cc234f2f80594ad6cd71700c808f742dbd, 0x32a1ec7ba503254c932885d4a53f833053),
      (0x0, 0xa88d1adfa5596e0ef08461b1b82a790c, 0x1294ccab1f1af05684399afbeea9b2241a, 0x6de0c95ca2b64763e08c9),
      (0x0, 0x28104277c6c09698559e5, 0xac9cee9fc09adedcf011, 0x2913275213fc77)]
      _ _ p11561533646830711 (by decide +kernel)⟩

private theorem p8237 : Nat.Prime 0x202d :=
  by norm_num

private theorem p47148589 : Nat.Prime 0x2cf6e2d :=
  PfA38771.pock_of _ 1 2 26 [(0x2, 2), (0x3, 3), (0x35, 1), (0x202d, 1)] ⟨p2, p3, p53, p8237, trivial⟩ (by decide +kernel)

private theorem p469317054907 : Nat.Prime 0x6d4579f1bb :=
  PfA38771.pock_of _ 1 3 39 [(0x2, 1), (0x3, 2), (0x7, 1), (0x4f, 1), (0x2cf6e2d, 1)] ⟨p2, p3, p7, p79, p47148589, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness151 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 151 ∧ p < 2 ^ (151 + 3)) :=
  ⟨by
    refine ⟨0x3fff7fffffffffffffffffffffeffffffffdfff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x2738330b9c60aa68bcba11806b52cb9e188d43d, 0xbdbe1dc0a5e455837e8b3b7096474fb1630e35, 0xa90a071a4a3c9d57951fdf8f5ebd48d),
      (0x0, 0x7a0d7a9c179e73201d71a1741342282, 0x2abaed604c4f88400b9f245279a112d, 0x1a8c87f06ec344c623),
      (0x0, 0x517b98960d087059e, 0x1161e97a41603d2d7f, 0x6d4579f1bb)]
      _ _ p469317054907 (by decide +kernel)⟩

private theorem p2637083 : Nat.Prime 0x283d1b :=
  PfA38771.pock_of _ 1 2 22 [(0x2, 1), (0x7, 2), (0x47, 1), (0x17b, 1)] ⟨p2, p7, p71, p379, trivial⟩ (by decide +kernel)

private theorem p8233 : Nat.Prime 0x2029 :=
  by norm_num

private theorem p4149433 : Nat.Prime 0x3f50b9 :=
  PfA38771.pock_of _ 1 5 22 [(0x2, 3), (0x3, 2), (0x7, 1), (0x2029, 1)] ⟨p2, p3, p7, p8233, trivial⟩ (by decide +kernel)

private theorem p49793197 : Nat.Prime 0x2f7c8ad :=
  PfA38771.pock_of _ 1 2 26 [(0x2, 2), (0x3, 1), (0x3f50b9, 1)] ⟨p2, p3, p4149433, trivial⟩ (by decide +kernel)

private theorem p497931971 : Nat.Prime 0x1dadd6c3 :=
  PfA38771.pock_of _ 1 2 29 [(0x2, 1), (0x5, 1), (0x2f7c8ad, 1)] ⟨p2, p5, p49793197, trivial⟩ (by decide +kernel)

private theorem p31514110461134233 : Nat.Prime 0x6ff5ea9f72c599 :=
  PfA38771.pock_of _ 1 15 55 [(0x2, 3), (0x3, 1), (0x283d1b, 1), (0x1dadd6c3, 1)] ⟨p2, p3, p2637083, p497931971, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness152 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 152 ∧ p < 2 ^ (152 + 3)) :=
  ⟨by
    refine ⟨0x7ffffffffdfffffffffffffffffffefff7fffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x7ffffffffdfffffffffffffffffffeffc6b9c5c, 0x236f5dadfcb5602a6b57b5a881cb13c131b833c, 0x69311705acd24629c34e6191c8d3c3a039ce464, 0x29bc54c312133b3175ddd71d803f07),
      (0x29bc54c312133b3175ddd71a6bdb64, 0x7b6097b8a5f911b7a2c530c243395, 0x2ae68e895e252b2428bc3d3112f6a, 0x1d7a629777c93b440ee8d249),
      (0x5818374b3b8f29a8f3fa952, 0x11abafdab5c0053c90cc9a75, 0x11b4fa65b945723b83e41420, 0x6ff5ea9f72c599)]
      _ _ p31514110461134233 (by decide +kernel)⟩

private theorem p359 : Nat.Prime 0x167 :=
  by norm_num

private theorem p26821 : Nat.Prime 0x68c5 :=
  by norm_num

private theorem p481436951 : Nat.Prime 0x1cb22517 :=
  PfA38771.pock_of _ 1 7 29 [(0x2, 1), (0x5, 2), (0x167, 1), (0x68c5, 1)] ⟨p2, p5, p359, p26821, trivial⟩ (by decide +kernel)

private theorem p2036478302731 : Nat.Prime 0x1da2790da0b :=
  PfA38771.pock_of _ 1 10 41 [(0x2, 1), (0x3, 2), (0x5, 1), (0x2f, 1), (0x1cb22517, 1)] ⟨p2, p3, p5, p47, p481436951, trivial⟩ (by decide +kernel)

private theorem p70608775712289233 : Nat.Prime 0xfada4eb25b31d1 :=
  PfA38771.pock_of _ 1 3 56 [(0x2, 4), (0xb, 1), (0xc5, 1), (0x1da2790da0b, 1)] ⟨p2, p11, p197, p2036478302731, trivial⟩ (by decide +kernel)

private theorem p7343312674078080233 : Nat.Prime 0x65e8aff8750c3ce9 :=
  PfA38771.pock_of _ 1 3 63 [(0x2, 3), (0xd, 1), (0xfada4eb25b31d1, 1)] ⟨p2, p13, p70608775712289233, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness153 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 153 ∧ p < 2 ^ (153 + 3)) :=
  ⟨by
    refine ⟨0xffffffffbffffffff7fffffffffffffffffffbf, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0xffffffffbffffffff7ffffffffffffffceb9c1c, 0xff9b8ace0595f299d6794f62fa6cc7b1f9a730f, 0x71e97cd68425e30fe691f9f8e472f968645ffdc, 0x30d9ea40d0bcbc54a2bce556b),
      (0x30d9ea40d0bcbc54a28b9f1c8, 0x12eab1a3731e30a28f11c551b, 0x24fdd840704293f49e84fce1e, 0x65e8aff8750c3ce9)]
      _ _ p7343312674078080233 (by decide +kernel)⟩

private theorem p4370761 : Nat.Prime 0x42b149 :=
  PfA38771.pock_of _ 1 13 23 [(0x2, 3), (0x3, 4), (0x5, 1), (0x13, 1), (0x47, 1)] ⟨p2, p3, p5, p19, p71, trivial⟩ (by decide +kernel)

private theorem p122381309 : Nat.Prime 0x74b63fd :=
  PfA38771.pock_of _ 1 2 27 [(0x2, 2), (0x7, 1), (0x42b149, 1)] ⟨p2, p7, p4370761, trivial⟩ (by decide +kernel)

private theorem p1531234938209 : Nat.Prime 0x16484b6ed61 :=
  PfA38771.pock_of _ 1 3 41 [(0x2, 5), (0x11, 1), (0x17, 1), (0x74b63fd, 1)] ⟨p2, p17, p23, p122381309, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness154 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 154 ∧ p < 2 ^ (154 + 3)) :=
  ⟨by
    refine ⟨0x1dffbffffffffffffdffffffffffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x1dffbffffffffffffdfffffffffffffffceb9c5c, 0x886da21cf2d0463bcd45e6e791c06b4873fd801, 0x1522a4440f00a14554ce782c4fe2dab8a359d7f, 0x8f3a25c81bf99f8fee2e074a8206f),
      (0x8f3a25c81bf99f8fee2e07193bccc, 0x7d678c1b0e97ddddbe675980d8a49, 0x4243dc9b56f616cc3b63f20c3f768, 0x58b43375e5ce226023a051),
      (0xf0a92b6904fd714d0c609, 0x573707b22ff3d54d7c91e3, 0x5201e69e969d35713b4cf9, 0x27b934734d285fd79),
      (0xec4a2baf68c80d3f, 0x14d9786c11eb42734, 0x2d34285bcd8f4142, 0x16484b6ed61)]
      _ _ p1531234938209 (by decide +kernel)⟩

private theorem p3109 : Nat.Prime 0xc25 :=
  by norm_num

private theorem p32236579 : Nat.Prime 0x1ebe423 :=
  PfA38771.pock_of _ 1 2 25 [(0x2, 1), (0x3, 2), (0xb, 2), (0x13, 2), (0x29, 1)] ⟨p2, p3, p11, p19, p41, trivial⟩ (by decide +kernel)

private theorem p28864374943969 : Nat.Prime 0x1a4082d0b0e1 :=
  PfA38771.pock_of _ 1 13 45 [(0x2, 5), (0x3, 2), (0xc25, 1), (0x1ebe423, 1)] ⟨p2, p3, p3109, p32236579, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness155 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 155 ∧ p < 2 ^ (155 + 3)) :=
  ⟨by
    refine ⟨0x3fff7ffffffffffff7ffffffffffffffffffffef, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0xffaa1e259c6c73d700cc22a2e43dbaa7b4543ff, 0x1157704223aaeeb170c0926658178b525e934813, 0x9a205a9a55349d3ef398bf54f6adb5),
      (0x0, 0x58bb7020a4b5fcb47b562ecebbabd9, 0x2d4948afafbc6a45896b8f2581728b, 0x4037b409bb3bb32959701),
      (0x0, 0x2bb4f9ebcd1fbf7ad7a98, 0x39d648f286d53b46e7c54, 0x1a4082d0b0e1)]
      _ _ p28864374943969 (by decide +kernel)⟩

private theorem p4189513 : Nat.Prime 0x3fed49 :=
  PfA38771.pock_of _ 1 5 22 [(0x2, 3), (0x3, 1), (0xe3, 1), (0x301, 1)] ⟨p2, p3, p227, p769, trivial⟩ (by decide +kernel)

private theorem p493943582701 : Nat.Prime 0x730154efed :=
  PfA38771.pock_of _ 1 6 39 [(0x2, 2), (0x3, 2), (0x5, 2), (0x83, 1), (0x3fed49, 1)] ⟨p2, p3, p5, p131, p4189513, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness156 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 156 ∧ p < 2 ^ (156 + 3)) :=
  ⟨by
    refine ⟨0x7ffffeffffffffffffefffffefffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x3d8161bf59858293a7f13909e00067b76ef6474e, 0x60f3f3a85c90d3847ba415d92ed713c79893d9bc, 0x9f7ea5a77b0ca0be0bc87a6da7),
      (0x0, 0x7daf00d2831350b14799346c81, 0x588e15f72ed92aa24d099f1825, 0x64c67bb4c7ff0170cd5),
      (0x0, 0x613df5c08a6b79a4835, 0x41575ccaaeaf4afca0, 0x730154efed)]
      _ _ p493943582701 (by decide +kernel)⟩

private theorem p4441 : Nat.Prime 0x1159 :=
  by norm_num

private theorem p399691 : Nat.Prime 0x6194b :=
  PfA38771.pock_of _ 1 12 19 [(0x2, 1), (0x3, 2), (0x5, 1), (0x1159, 1)] ⟨p2, p3, p5, p4441, trivial⟩ (by decide +kernel)

private theorem p1047190421 : Nat.Prime 0x3e6adb95 :=
  PfA38771.pock_of _ 1 3 30 [(0x2, 2), (0x5, 1), (0x83, 1), (0x6194b, 1)] ⟨p2, p5, p131, p399691, trivial⟩ (by decide +kernel)

private theorem p383271694087 : Nat.Prime 0x593cc5ef07 :=
  PfA38771.pock_of _ 1 3 39 [(0x2, 1), (0x3, 1), (0x3d, 1), (0x3e6adb95, 1)] ⟨p2, p3, p61, p1047190421, trivial⟩ (by decide +kernel)

private theorem p5061485992112923 : Nat.Prime 0x11fb650a98731b :=
  PfA38771.pock_of _ 1 3 53 [(0x2, 1), (0x3, 1), (0x1f, 1), (0x47, 1), (0x593cc5ef07, 1)] ⟨p2, p3, p31, p71, p383271694087, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness157 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 157 ∧ p < 2 ^ (157 + 3)) :=
  ⟨by
    refine ⟨0x7fffffffffffbfffffdfffffffffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x787b840bef0730194bd095b8efea31dcec217d13, 0x3122e69697cc2b552f129ea6243c5fd07adecc9c, 0x8ea800e92ec584233964b9258149b1),
      (0x0, 0x3c826db6f9b2cc1bc49865931af30, 0x7bdfc346dca637414968db59d8b540, 0x13cfe74ba51f8c3c6e5b),
      (0x0, 0xc431d0450be1233d5cf, 0xa089bb256c8efb2fda8, 0x11fb650a98731b)]
      _ _ p5061485992112923 (by decide +kernel)⟩

private theorem p63667 : Nat.Prime 0xf8b3 :=
  by norm_num

private theorem p5978713303 : Nat.Prime 0x1645becd7 :=
  PfA38771.pock_of _ 1 5 33 [(0x2, 1), (0x3, 3), (0x25, 1), (0x2f, 1), (0xf8b3, 1)] ⟨p2, p3, p37, p47, p63667, trivial⟩ (by decide +kernel)

private theorem p9936621509587 : Nat.Prime 0x9098ccb9bd3 :=
  PfA38771.pock_of _ 1 3 44 [(0x2, 1), (0x3, 1), (0x115, 1), (0x1645becd7, 1)] ⟨p2, p3, p277, p5978713303, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness158 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 158 ∧ p < 2 ^ (158 + 3)) :=
  ⟨by
    refine ⟨0x1fffffffffffffffffffff77ffffffffff7ffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x128a057abb5bf3f8f501b62411b6a5232f9513ce, 0x2a0636c55136daebaf9ec13f1c05ddfa5f8031b8, 0x1164a2a9e8a1eeba4ed8aedeeb65deb),
      (0x0, 0x6f76661c096f208476a30fdd837540, 0xd52215573fe97c8445681d69868bd6, 0xbcf5ae405067f7aed2d3),
      (0x0, 0x9d0f37135d87a94e6710, 0x8e5da3e84713d6ad4f78, 0x9098ccb9bd3)]
      _ _ p9936621509587 (by decide +kernel)⟩

private theorem p2341 : Nat.Prime 0x925 :=
  by norm_num

private theorem p1571 : Nat.Prime 0x623 :=
  by norm_num

private theorem p23989171 : Nat.Prime 0x16e0bb3 :=
  PfA38771.pock_of _ 1 2 25 [(0x2, 1), (0x3, 1), (0x5, 1), (0x1fd, 1), (0x623, 1)] ⟨p2, p3, p5, p509, p1571, trivial⟩ (by decide +kernel)

private theorem p673903791733 : Nat.Prime 0x9ce7cbce75 :=
  PfA38771.pock_of _ 1 2 40 [(0x2, 2), (0x3, 1), (0x925, 1), (0x16e0bb3, 1)] ⟨p2, p3, p2341, p23989171, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness159 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 159 ∧ p < 2 ^ (159 + 3)) :=
  ⟨by
    refine ⟨0x3fffffffffbffffffffffbfffffffffffffffffdf, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0xc0e093e62eec9a5083678b3990e9493222329095, 0x5ded19e39119d18f67d0079eb5f06dc453e2705b, 0x2459a8ba55b22b1620e0a815302d730713174eb8e, 0x731ea160f4d69196849a31e2d9d),
      (0x1, 0x65253cdf5e0e993686e5bab5fe5, 0x709f4197cb224f0e529d1e50ba2, 0x1789f18f5398a7c6035226e05),
      (0xbef4283ef1ec18dc897b0843, 0x1508b5e44b42e1979cc450024, 0x83b365a2ddde23a0d27e5572, 0xbc4f8c7a9cc66b36b6af1b0d),
      (0x0, 0x78fbe4baf5f7df4558a637fa, 0x275950960b85ff5b70520622, 0x1f2394250c41b3a7f5),
      (0x0, 0x100ee9731956ef7973, 0x49e59cc3c6e0d0cfa, 0x9ce7cbce75)]
      _ _ p673903791733 (by decide +kernel)⟩

private theorem p653 : Nat.Prime 0x28d :=
  by norm_num

private theorem p43853 : Nat.Prime 0xab4d :=
  by norm_num

private theorem p19387 : Nat.Prime 0x4bbb :=
  by norm_num

private theorem p269810824950739 : Nat.Prime 0xf5643a60b3d3 :=
  PfA38771.pock_of _ 1 2 48 [(0x2, 1), (0x3, 5), (0x28d, 1), (0xab4d, 1), (0x4bbb, 1)] ⟨p2, p3, p653, p43853, p19387, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness160 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 160 ∧ p < 2 ^ (160 + 3)) :=
  ⟨by
    refine ⟨0x7ffeffffffffffffffffffffffffbffffffffffbf, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x79ec7017c767426b836c03ef1e0d6fc9ed56ff0d9, 0xf57ac6132601109594bebbd51f44e025edffdeab, 0x7189781223a489d42a0716479aeaef9d41),
      (0x0, 0x6a2ce1804ffc4409e5b362a13b06e34393, 0x2c8d9a46cc1e833aa3225d128bab563928, 0x432505b7ee419a62b4472bf),
      (0x0, 0x16300cfd8f059899dbdd71a, 0xc61a4c6605402f5557451c, 0xf5643a60b3d3)]
      _ _ p269810824950739 (by decide +kernel)⟩

private theorem p787 : Nat.Prime 0x313 :=
  by norm_num

private theorem p1601 : Nat.Prime 0x641 :=
  by norm_num

private theorem p2289431 : Nat.Prime 0x22ef17 :=
  PfA38771.pock_of _ 1 7 22 [(0x2, 1), (0x5, 1), (0xb, 1), (0xd, 1), (0x641, 1)] ⟨p2, p5, p11, p13, p1601, trivial⟩ (by decide +kernel)

private theorem p42875209159813 : Nat.Prime 0x26fea99c9485 :=
  PfA38771.pock_of _ 1 2 46 [(0x2, 2), (0x3, 2), (0x295, 1), (0x313, 1), (0x22ef17, 1)] ⟨p2, p3, p661, p787, p2289431, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness161 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 161 ∧ p < 2 ^ (161 + 3)) :=
  ⟨by
    refine ⟨0xffffffbffffffffd7ffffffffffffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x4d35c77712ae06c7a89a0be3924ed59ba203629d3, 0x93ac2f65c5ed304f3caed6f371d5a772c1f4be70d, 0x82aa423486c522a990870d52703),
      (0x0, 0x3be52ef0e426fa9d43332355cbe, 0x767528784edf4efa02db5371e86, 0x8ee3bd0574c2ada61f),
      (0x0, 0x3ede56756022325ebd, 0x7a1d5d484b6882f087, 0x26fea99c9485)]
      _ _ p42875209159813 (by decide +kernel)⟩

private theorem p587 : Nat.Prime 0x24b :=
  by norm_num

private theorem p63705121 : Nat.Prime 0x3cc1021 :=
  PfA38771.pock_of _ 1 11 26 [(0x2, 5), (0x3, 1), (0x5, 1), (0x11, 1), (0x25, 1), (0xd3, 1)] ⟨p2, p3, p5, p17, p37, p211, trivial⟩ (by decide +kernel)

private theorem p2542853609837 : Nat.Prime 0x2500de2d96d :=
  PfA38771.pock_of _ 1 2 42 [(0x2, 2), (0x11, 1), (0x24b, 1), (0x3cc1021, 1)] ⟨p2, p17, p587, p63705121, trivial⟩ (by decide +kernel)

private theorem p671313352996969 : Nat.Prime 0x2628e51f03869 :=
  PfA38771.pock_of _ 1 17 50 [(0x2, 3), (0x3, 1), (0xb, 1), (0x2500de2d96d, 1)] ⟨p2, p3, p11, p2542853609837, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness162 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 162 ∧ p < 2 ^ (162 + 3)) :=
  ⟨by
    refine ⟨0x1ffffbffffffffffffffffffffeffffffffffffffb, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x990a894c7a5acef8b84614c8a078cc6dbb5492afe, 0xa767b28aac31489ea1b1722c9ab97a603d0fe17d7, 0x3da2a6dc15175fe14a215f0677ed1d1),
      (0x0, 0x36856262eef71f8bbb12b36030d36e4, 0x129a3ae929837996f7a33cf9d9f8563, 0x8b2902272200c0f7a56f43095),
      (0x0, 0x358a1bb5f9b09963548a4e30b, 0x2e3150f5e9134466c880a4aaf, 0x3782b65763bf056197e19),
      (0x0, 0x2bc03297fec98b93af89a, 0x1212a25ff47a7b93954, 0x2628e51f03869)]
      _ _ p671313352996969 (by decide +kernel)⟩

private theorem p25726849 : Nat.Prime 0x1888f81 :=
  PfA38771.pock_of _ 1 23 25 [(0x2, 7), (0x3, 1), (0x7, 1), (0x11, 1), (0x233, 1)] ⟨p2, p3, p7, p17, p563, trivial⟩ (by decide +kernel)

private theorem p266221433453 : Nat.Prime 0x3dfc08b26d :=
  PfA38771.pock_of _ 1 3 38 [(0x2, 2), (0xd, 1), (0xc7, 1), (0x1888f81, 1)] ⟨p2, p13, p199, p25726849, trivial⟩ (by decide +kernel)

private theorem p55906501025131 : Nat.Prime 0x32d8bf225d6b :=
  PfA38771.pock_of _ 1 7 46 [(0x2, 1), (0x3, 1), (0x5, 1), (0x7, 1), (0x3dfc08b26d, 1)] ⟨p2, p3, p5, p7, p266221433453, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness163 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 163 ∧ p < 2 ^ (163 + 3)) :=
  ⟨by
    refine ⟨0x3ffffffffdbfffbfffffffffffffffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x3ffffffffdbfffbffffffffffffffffffffceb9c5c, 0x319b9cbc35f2c5aa79e5e11ef2d512902e845bd8e4, 0x398eebf131d837e507736493a2866fe7427e774477, 0x16bbd9446701666a62af2fea3e6065),
      (0x1, 0x96ebdeb64a2f7f5cdcfb8f33c4775, 0x898078a8dfcdef17b6bfbd74a81eb, 0x3a32d00b45224def452637f87c81),
      (0x3a32d00b45224def452634e418de, 0xffa99bf9d06ed2f341a8ae8752f, 0x3883d1bbb8ffea2e7fadb852d26b, 0x3998077734c47de9adb427),
      (0x0, 0x146909e33c7a88d65de15a, 0x10de2f18695b1145a89bf6, 0x32d8bf225d6b)]
      _ _ p55906501025131 (by decide +kernel)⟩

private theorem p4133 : Nat.Prime 0x1025 :=
  by norm_num

private theorem p6053 : Nat.Prime 0x17a5 :=
  by norm_num

private theorem p52836007489 : Nat.Prime 0xc4d457e41 :=
  PfA38771.pock_of _ 1 7 36 [(0x2, 6), (0x3, 1), (0xb, 1), (0x1025, 1), (0x17a5, 1)] ⟨p2, p3, p11, p4133, p6053, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness164 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 164 ∧ p < 2 ^ (164 + 3)) :=
  ⟨by
    refine ⟨0x5fffffffffffffffffffffeffffffffffdffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x5fffffffffffffffffffffeffffffffffd35dfffff, 0x44827c80e4055facd4f10f6a9d3ca33ef92ef52e6b, 0x138f54e12cbd9d82c6ecb1cb5702cf4d55c7eb0351, 0x1e45e01100645513e06674983699265),
      (0x1e45e01100645513e06674980552ec2, 0xc5004a6546dfd1173fe7793bb93354, 0x1ddf4ccab9b201059ab34927537690b, 0xb13505441f0ab71b581fd4d),
      (0x0, 0x75f59d09633c12502999e25, 0x1defc18206f2f54dc34957b, 0x17333a25bfdd76f3c7),
      (0x0, 0x3edcb65c1fbfa8693, 0xd15f71f31cfbb5b49, 0xc4d457e41)]
      _ _ p52836007489 (by decide +kernel)⟩

private theorem p4099 : Nat.Prime 0x1003 :=
  by norm_num

private theorem p1867 : Nat.Prime 0x74b :=
  by norm_num

private theorem p3987913 : Nat.Prime 0x3cd9c9 :=
  PfA38771.pock_of _ 1 7 22 [(0x2, 3), (0x3, 1), (0x59, 1), (0x74b, 1)] ⟨p2, p3, p89, p1867, trivial⟩ (by decide +kernel)

private theorem p50024380673 : Nat.Prime 0xba5af7901 :=
  PfA38771.pock_of _ 1 3 36 [(0x2, 8), (0x7, 2), (0x3cd9c9, 1)] ⟨p2, p7, p3987913, trivial⟩ (by decide +kernel)

private theorem p59054381677044577 : Nat.Prime 0xd1cda5b24a6361 :=
  PfA38771.pock_of _ 1 5 56 [(0x2, 5), (0x3, 2), (0x1003, 1), (0xba5af7901, 1)] ⟨p2, p3, p4099, p50024380673, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness165 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 165 ∧ p < 2 ^ (165 + 3)) :=
  ⟨by
    refine ⟨0xffffffbfffdffffffffff7ffffffffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0xf1ff4780644cf8d603c7fb7d5d0e648786aa67a428, 0xc5c8bde60ceaa974d20ec3abe0193fbbb79d4f05a9, 0x7cb7ea8b846be7ab62f1673d8b5688aa7e313),
      (0x0, 0xad6cd54d156c2be8eb6cf9dc84765e1f45d1, 0x233991814a9904e59663e35f2ac0df4f111d3, 0xf3ac4b42aa3815f1f99ccd6fbd),
      (0x0, 0xb08f996f16d986bb14ab77789b, 0x177c3e2b8bb342d4c9c168ba6e, 0xd1cda5b24a6361)]
      _ _ p59054381677044577 (by decide +kernel)⟩

private theorem p947 : Nat.Prime 0x3b3 :=
  by norm_num

private theorem p4813 : Nat.Prime 0x12cd :=
  by norm_num

private theorem p2352950563 : Nat.Prime 0x8c3f2d23 :=
  PfA38771.pock_of _ 1 2 32 [(0x2, 1), (0x3, 1), (0x3b, 1), (0x565, 1), (0x12cd, 1)] ⟨p2, p3, p59, p1381, p4813, trivial⟩ (by decide +kernel)

private theorem p13369465098967 : Nat.Prime 0xc28d237d2d7 :=
  PfA38771.pock_of _ 1 5 44 [(0x2, 1), (0x3, 1), (0x3b3, 1), (0x8c3f2d23, 1)] ⟨p2, p3, p947, p2352950563, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness166 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 166 ∧ p < 2 ^ (166 + 3)) :=
  ⟨by
    refine ⟨0x1fffffbfffffffffffffffdfffffffffffff7ffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x1fffffbfffffffffffffffdfffffffffffff4eb9c5c, 0x101cda851c6947e48de6bb36a30356e0c53978320f4, 0x73a680788315f9d517404e5c08bd9c5d59563f73e3, 0x478101af02cb5139715ab36c558befdc9),
      (0x2add1e29b8eb013107bdadfec3b481ad9, 0xe987b9ad541bec09e9395d96615eb573, 0x3c73b5325cce115a56ee2cd9d62d0e3fc, 0x5e5b0f6ae6a8019d49c63f8481ff185),
      (0x0, 0x581eb115c168ad1cc8a57acc2792d6e, 0x147371be5dd56935e0aa216c778507a, 0x191e449b15ba2482d27),
      (0x0, 0x9c7ce53e241e1d8a23, 0x78694efe6c423cbc6a, 0xc28d237d2d7)]
      _ _ p13369465098967 (by decide +kernel)⟩

private theorem p8867 : Nat.Prime 0x22a3 :=
  by norm_num

private theorem p5843 : Nat.Prime 0x16d3 :=
  by norm_num

private theorem p245407 : Nat.Prime 0x3be9f :=
  PfA38771.pock_of _ 1 6 18 [(0x2, 1), (0x3, 1), (0x7, 1), (0x16d3, 1)] ⟨p2, p3, p7, p5843, trivial⟩ (by decide +kernel)

private theorem p237063163 : Nat.Prime 0xe214bfb :=
  PfA38771.pock_of _ 1 2 28 [(0x2, 1), (0x3, 1), (0x7, 1), (0x17, 1), (0x3be9f, 1)] ⟨p2, p3, p7, p23, p245407, trivial⟩ (by decide +kernel)

private theorem p12612234397927 : Nat.Prime 0xb7883c048e7 :=
  PfA38771.pock_of _ 1 6 44 [(0x2, 1), (0x3, 1), (0x22a3, 1), (0xe214bfb, 1)] ⟨p2, p3, p8867, p237063163, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness167 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 167 ∧ p < 2 ^ (167 + 3)) :=
  ⟨by
    refine ⟨0x3ffffffffffffffdfffffffffff7fefffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x647aabb5a23d5a37ca76bf5cd44ff5fb8fee1e61af, 0x36932889f7d0b7d7ca8b8789c63fadb42a3852aabdd, 0xba730b223d4d598e390a2d5177bf1),
      (0x0, 0xaa4fad1a069561b0114188d27952c, 0x278c92d3dbe2181790abbb6b962e3, 0x3b57808c3bb28e2973),
      (0x0, 0x305195e953210c2c34, 0x25556b9f00234dde2e, 0xb7883c048e7)]
      _ _ p12612234397927 (by decide +kernel)⟩

private theorem p997 : Nat.Prime 0x3e5 :=
  by norm_num

private theorem p3739 : Nat.Prime 0xe9b :=
  by norm_num

private theorem p37277831 : Nat.Prime 0x238d087 :=
  PfA38771.pock_of _ 1 13 26 [(0x2, 1), (0x5, 1), (0x3e5, 1), (0xe9b, 1)] ⟨p2, p5, p997, p3739, trivial⟩ (by decide +kernel)

private theorem p2534892509 : Nat.Prime 0x971763dd :=
  PfA38771.pock_of _ 1 2 32 [(0x2, 2), (0x11, 1), (0x238d087, 1)] ⟨p2, p17, p37277831, trivial⟩ (by decide +kernel)

private theorem p111535270397 : Nat.Prime 0x19f80529fd :=
  PfA38771.pock_of _ 1 2 37 [(0x2, 2), (0xb, 1), (0x971763dd, 1)] ⟨p2, p11, p2534892509, trivial⟩ (by decide +kernel)

private theorem p10038174335731 : Nat.Prime 0x92131d0c2f3 :=
  PfA38771.pock_of _ 1 2 44 [(0x2, 1), (0x3, 2), (0x5, 1), (0x19f80529fd, 1)] ⟨p2, p3, p5, p111535270397, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness168 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 168 ∧ p < 2 ^ (168 + 3)) :=
  ⟨by
    refine ⟨0x7ffffffffff7fffffffdfffffffffffbfffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x7ffffffffff7fffffffdffff23c40087226325fffff, 0x4b88bcffd10ff36d0e13ac50e6cb1a1841789a44253, 0x527da89cb3a532fcc33244cccad1aaf0b363636ce91, 0x1c94b627cfa018554c24e9885fb2317476d56f),
      (0x1c94b627cfa018554c24e9885fb231716271cc, 0x1b064f62d46dd1bcfeac499a04bfe3e91ee449, 0x1a0d66087cd4c0d70beab4a9c0b5c2b96d9f74, 0x195655778767e82bd982274b83f3),
      (0x0, 0x10fcf244a15d1cbbdfd46a42501e, 0x15604a1bc96d41200d617ee00057, 0x2972c366d7896a5b794c9),
      (0x0, 0x1095181bb1c6af5d040c9, 0x7c192f1b6cd75b9ddb5e, 0x92131d0c2f3)]
      _ _ p10038174335731 (by decide +kernel)⟩

private theorem p26717 : Nat.Prime 0x685d :=
  by norm_num

private theorem p150517 : Nat.Prime 0x24bf5 :=
  PfA38771.pock_of _ 1 2 18 [(0x2, 2), (0x3, 2), (0x25, 1), (0x71, 1)] ⟨p2, p3, p37, p113, trivial⟩ (by decide +kernel)

private theorem p9031021 : Nat.Prime 0x89cd6d :=
  PfA38771.pock_of _ 1 2 24 [(0x2, 2), (0x3, 1), (0x5, 1), (0x24bf5, 1)] ⟨p2, p3, p5, p150517, trivial⟩ (by decide +kernel)

private theorem p220208236688101621 : Nat.Prime 0x30e56397c68d0f5 :=
  PfA38771.pock_of _ 1 2 58 [(0x2, 2), (0x3, 1), (0x5, 1), (0x7, 1), (0x29, 1), (0x35, 1), (0x685d, 1), (0x89cd6d, 1)] ⟨p2, p3, p5, p7, p41, p53, p26717, p9031021, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness169 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 169 ∧ p < 2 ^ (169 + 3)) :=
  ⟨by
    refine ⟨0xfffffffffffffffffffffbffffffdffffffffff7fff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0xc89ceac1646e47098956233b47f35a4322e4c81caa3, 0xe2268cf41206036730d19c5727bd221fb256ab07507, 0xc97678ce1c5c879db40a1e0380b672b628a45db),
      (0x0, 0x81f7876b4b1b618a27f5c9c309bc61879874aa2, 0x5d5dda54bc85ffb6a729a8cc0373a3e640889fd, 0x108d0b4556ac7885b8656b5b),
      (0x0, 0x436eb63df754c8ace5e0ff9, 0x7eec25689a6ea07a0afa5d0, 0x30e56397c68d0f5)]
      _ _ p220208236688101621 (by decide +kernel)⟩

private theorem p30497 : Nat.Prime 0x7721 :=
  by norm_num

private theorem p48353 : Nat.Prime 0xbce1 :=
  by norm_num

private theorem p676426550443993 : Nat.Prime 0x26734d4417fd9 :=
  PfA38771.pock_of _ 1 5 50 [(0x2, 3), (0x3, 2), (0x17, 1), (0x115, 1), (0x7721, 1), (0xbce1, 1)] ⟨p2, p3, p23, p277, p30497, p48353, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness170 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 170 ∧ p < 2 ^ (170 + 3)) :=
  ⟨by
    refine ⟨0x1ffffdffffffffffffffffffdfffffffffff7fffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x7bee602feb17cb37bfda78caa36dc5490275ceed2e, 0x95a0daeed434563834dd0283637abf12128a2725b2b, 0x7c89e959226440f3cd68de5b9ea4993feb),
      (0x0, 0x1675a50f635e3ff92f6e3a8f38149cd363, 0x480fdb4a0fe756964725b027b9c67642d9, 0x49216247b91c8c3b9d8c3d03),
      (0x0, 0x4914bb23cc38d517cbe7061d, 0x1a78d9b755e018971389578e, 0x26734d4417fd9)]
      _ _ p676426550443993 (by decide +kernel)⟩

private theorem p827 : Nat.Prime 0x33b :=
  by norm_num

private theorem p487 : Nat.Prime 0x1e7 :=
  by norm_num

private theorem p1559 : Nat.Prime 0x617 :=
  by norm_num

private theorem p40998583 : Nat.Prime 0x27196b7 :=
  PfA38771.pock_of _ 1 3 26 [(0x2, 1), (0x3, 3), (0x1e7, 1), (0x617, 1)] ⟨p2, p3, p487, p1559, trivial⟩ (by decide +kernel)

private theorem p7669 : Nat.Prime 0x1df5 :=
  by norm_num

private theorem p4739443 : Nat.Prime 0x485173 :=
  PfA38771.pock_of _ 1 3 23 [(0x2, 1), (0x3, 1), (0x67, 1), (0x1df5, 1)] ⟨p2, p3, p103, p7669, trivial⟩ (by decide +kernel)

private theorem p6749179073366749447 : Nat.Prime 0x5da9e69bc9867107 :=
  PfA38771.pock_of _ 1 6 63 [(0x2, 1), (0x3, 1), (0x7, 1), (0x33b, 1), (0x27196b7, 1), (0x485173, 1)] ⟨p2, p3, p7, p827, p40998583, p4739443, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness171 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 171 ∧ p < 2 ^ (171 + 3)) :=
  ⟨by
    refine ⟨0x3ffffffffffffffffffffffffffffbfff7fffffbffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x3ffffffffffffffffffffffffffffbfff5dc2e9bffff, 0xc3b28158a1a475fa1b84623ad10b3e9f65f1a7f4dac, 0x315c2e99a4971e753e34ccf7b928fd2afd72fe72e04d, 0x172b964aabdefa3ee7ee795e1227d8b1),
      (0x1, 0xd24b5c25d48b1b186391b8f1084a9a7, 0xe58a9920f423bb3795d550db9546557, 0x4762f5793a4ffd40ebb271e5),
      (0x0, 0xe445f40d1b4f9c54c1a76b7, 0x14197acb69b9f56aaa9a050e, 0x5da9e69bc9867107)]
      _ _ p6749179073366749447 (by decide +kernel)⟩

private theorem p367 : Nat.Prime 0x16f :=
  by norm_num

private theorem p395627 : Nat.Prime 0x6096b :=
  PfA38771.pock_of _ 1 5 19 [(0x2, 1), (0x7, 2), (0xb, 1), (0x16f, 1)] ⟨p2, p7, p11, p367, trivial⟩ (by decide +kernel)

private theorem p22717 : Nat.Prime 0x58bd :=
  by norm_num

private theorem p127372129037 : Nat.Prime 0x1da7f8730d :=
  PfA38771.pock_of _ 1 2 37 [(0x2, 2), (0x1f, 1), (0x67, 1), (0x1b7, 1), (0x58bd, 1)] ⟨p2, p31, p103, p439, p22717, trivial⟩ (by decide +kernel)

private theorem p1209404479068508777 : Nat.Prime 0x10c8aaf74ca51269 :=
  PfA38771.pock_of _ 1 7 61 [(0x2, 3), (0x3, 1), (0x6096b, 1), (0x1da7f8730d, 1)] ⟨p2, p3, p395627, p127372129037, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness172 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 172 ∧ p < 2 ^ (172 + 3)) :=
  ⟨by
    refine ⟨0x7fffffffffffffffffffdffffffffffffffff77fffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x7fffffffffffffffffffdffffffffffffffff46b9c5c, 0x5179a91e22a5d08750640be4e138f5302e167c22b4d4, 0x39edaaca4dbd7f60c8cc8b665ed31251b188f888854a, 0x273819285d7156cce6ac8886398d),
      (0x1, 0x1b1ab2190d8e40570070b4684c0b, 0xc060c2f6858d607966303319bdb, 0x10c8aaf74ca51269)]
      _ _ p1209404479068508777 (by decide +kernel)⟩

private theorem p39779 : Nat.Prime 0x9b63 :=
  by norm_num

private theorem p91575395017 : Nat.Prime 0x155251a2c9 :=
  PfA38771.pock_of _ 1 10 37 [(0x2, 3), (0x3, 1), (0x7, 1), (0x47, 1), (0xc1, 1), (0x9b63, 1)] ⟨p2, p3, p7, p71, p193, p39779, trivial⟩ (by decide +kernel)

private theorem p97802521878157 : Nat.Prime 0x58f36c931e8d :=
  PfA38771.pock_of _ 1 5 47 [(0x2, 2), (0x3, 1), (0x59, 1), (0x155251a2c9, 1)] ⟨p2, p3, p89, p91575395017, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness173 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 173 ∧ p < 2 ^ (173 + 3)) :=
  ⟨by
    refine ⟨0xffffffff7ffffefffffffffffffffffffffffffffbff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0xffffffff7ffffefffffffffff23c4008b226325ffbff, 0x5eca02a98f4140c09eaf21ef27a64fc25e17aa8b190a, 0xd3ab8eeec5af2a240e6f16060aefa55b04b0f9be2682, 0x31534aae179ad030d82bc6b811614abe156bb1f),
      (0x0, 0x102b3fa5aeb0114f3016305e74c8136bb48e0a4, 0x21b362f27084b82012dbeaca2d7e2bf592df6d9, 0x1c369190491aa4059712ddcc880011727),
      (0x0, 0x22c6afc1049affb04ab2ae623595b594, 0x47530f2e2a74ca75d27d7dc23c73c541, 0x4490d9532f2f8989c6e722b),
      (0x0, 0xdcbd7001901614aebc1f92, 0x1dfe979aee122394afd6d3b, 0x58f36c931e8d)]
      _ _ p97802521878157 (by decide +kernel)⟩

private theorem p1093 : Nat.Prime 0x445 :=
  by norm_num

private theorem p7177 : Nat.Prime 0x1c09 :=
  by norm_num

private theorem p200467 : Nat.Prime 0x30f13 :=
  PfA38771.pock_of _ 1 3 18 [(0x2, 1), (0x3, 2), (0x7, 1), (0x25, 1), (0x2b, 1)] ⟨p2, p3, p7, p37, p43, trivial⟩ (by decide +kernel)

private theorem p537059175973776241 : Nat.Prime 0x77404799f47eb71 :=
  PfA38771.pock_of _ 1 13 59 [(0x2, 4), (0x3, 1), (0x5, 1), (0x445, 1), (0x58f, 1), (0x1c09, 1), (0x30f13, 1)] ⟨p2, p3, p5, p1093, p1423, p7177, p200467, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness174 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 174 ∧ p < 2 ^ (174 + 3)) :=
  ⟨by
    refine ⟨0x1ffffff7dffffffffffdfffffffffffffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x15ce36380500696f85ff46c97f600bfeb5a9bfc1edd67, 0x93fc981eadcc15158f544e848e74a00f05ee3a5f7027, 0xb51516edfef38a8b661ffc95913ca476d),
      (0x0, 0x565e0d076657fd30322d9dfa46b5f578c, 0x5942bd63f4afdd404383fcfef68bcf4f, 0xebf0d294c056618475f8f9),
      (0x0, 0x228a8fc605e85361ff5b9d, 0xcd2db961294e66d6cd12e9, 0x77404799f47eb71)]
      _ _ p537059175973776241 (by decide +kernel)⟩

private theorem p1531 : Nat.Prime 0x5fb :=
  by norm_num

private theorem p491 : Nat.Prime 0x1eb :=
  by norm_num

private theorem p410477 : Nat.Prime 0x6436d :=
  PfA38771.pock_of _ 1 2 19 [(0x2, 2), (0xb, 1), (0x13, 1), (0x1eb, 1)] ⟨p2, p11, p19, p491, trivial⟩ (by decide +kernel)

private theorem p1097256741103 : Nat.Prime 0xff799928ef :=
  PfA38771.pock_of _ 1 19 40 [(0x2, 1), (0x3, 2), (0x61, 1), (0x5fb, 1), (0x6436d, 1)] ⟨p2, p3, p97, p1531, p410477, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness175 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 175 ∧ p < 2 ^ (175 + 3)) :=
  ⟨by
    refine ⟨0x3fffffbffffffffffffffffbffffffffffffffffdffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x3fffffbffffffffffffffffbfffffffffffff35ddffff, 0x1535eeb91456512483f9d5e99552286579ab4026e30f4, 0x3298abefe25efc205d16a516f3b29b71d0e10ece817, 0x4f8526d58a27edf654a0014ca6891),
      (0x468515104c08403a5761dc1d627ce, 0x1809a7e2bd809cce4e4540bbf0415, 0x2a78222efb5e5dd7bc83bbdab3eb0, 0x27c2936ac513f6e8a3e7ed3b4a799),
      (0x0, 0xd4b0f99a01f7a4138c5274f9a1da, 0x19057514874ff49faaa3b588f4ae5, 0x215c284500382f4def730235f),
      (0x0, 0x1b2ec8f3a5718c1ce8ac71db1, 0x135eccefd7146b5d678bb96aa, 0x8a70847145bc91919),
      (0x0, 0x7a13efeea87a211bd, 0x368c6f1d73f003068, 0xff799928ef)]
      _ _ p1097256741103 (by decide +kernel)⟩

private theorem p15551 : Nat.Prime 0x3cbf :=
  by norm_num

private theorem p31307 : Nat.Prime 0x7a4b :=
  by norm_num

private theorem p2921130943 : Nat.Prime 0xae1cebbf :=
  PfA38771.pock_of _ 1 6 32 [(0x2, 1), (0x3, 1), (0x3cbf, 1), (0x7a4b, 1)] ⟨p2, p3, p15551, p31307, trivial⟩ (by decide +kernel)

private theorem p17526785659 : Nat.Prime 0x414ad867b :=
  PfA38771.pock_of _ 1 3 35 [(0x2, 1), (0x3, 1), (0xae1cebbf, 1)] ⟨p2, p3, p2921130943, trivial⟩ (by decide +kernel)

private theorem p102952338960967 : Nat.Prime 0x5da27597b247 :=
  PfA38771.pock_of _ 1 5 47 [(0x2, 1), (0x3, 1), (0xb, 1), (0x59, 1), (0x414ad867b, 1)] ⟨p2, p3, p11, p89, p17526785659, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness176 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 176 ∧ p < 2 ^ (176 + 3)) :=
  ⟨by
    refine ⟨0x7ffffffffffffffffffbffffffefffffffffeffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x55adb524d2ae0815b8ea1559c217dcbf015a2f0d12200, 0x7fda787bdb67e76113dd29ea9c7bafee3e12f81348516, 0x18ad11591c72590af15c100031779cb3),
      (0x0, 0x13209fc1ae05457c0c04f71f7491774, 0x389dd660b9821c248506946e0f9af8e, 0x345bc105a883d19077d1),
      (0x0, 0xa233aba145d5a9e0a9, 0x218b7c968bd1d0de7ce2, 0x5da27597b247)]
      _ _ p102952338960967 (by decide +kernel)⟩

private theorem p24571 : Nat.Prime 0x5ffb :=
  by norm_num

private theorem p2389 : Nat.Prime 0x955 :=
  by norm_num

private theorem p7753 : Nat.Prime 0x1e49 :=
  by norm_num

private theorem p185219171 : Nat.Prime 0xb0a3863 :=
  PfA38771.pock_of _ 1 2 28 [(0x2, 1), (0x5, 1), (0x955, 1), (0x1e49, 1)] ⟨p2, p5, p2389, p7753, trivial⟩ (by decide +kernel)

private theorem p170199055333472119 : Nat.Prime 0x25cab239a423777 :=
  PfA38771.pock_of _ 1 12 58 [(0x2, 1), (0x3, 1), (0x17, 1), (0x10f, 1), (0x5ffb, 1), (0xb0a3863, 1)] ⟨p2, p3, p23, p271, p24571, p185219171, trivial⟩ (by decide +kernel)

private theorem p680796221333888477 : Nat.Prime 0x972ac8e6908dddd :=
  PfA38771.pock_of _ 1 2 60 [(0x2, 2), (0x25cab239a423777, 1)] ⟨p2, p170199055333472119, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness177 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 177 ∧ p < 2 ^ (177 + 3)) :=
  ⟨by
    refine ⟨0xfffffffffffffffffffffbfffffffffffffdfefffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x63fabe71dd78b64dcbfc974ac8221fe7e47f035cdefc1, 0x38261b0f87ff047aeca0285e883d48b2d857cdd5fa60e, 0x3fdcf94359ae34d789954797b505d00207d608aaac47f, 0x2a208bf520f9e20e2d841998eb3ded3746ba7df13),
      (0x2a208bf520f9e20e2d841998eb3ded37468937b70, 0x1c152c26cd3c60ecf1b6b26bc97147fbb57b3f604, 0x12ac035c9a1e138f60a48466c6c7babf89b113765, 0x1945b96a4ad3892aa1d6279066ede77d),
      (0xac098b432d596c57ccfb277aaba7850, 0x9c6c3fbc526306fe2fc518fa95168f2, 0x17d9fd7ab47fb288d665c104403d81e6, 0x92073b6f743e1cdb5371),
      (0x327c7dc935118f593c88, 0x6933df6e7b59c1d26db2, 0x40028f57765e145847fe, 0x972ac8e6908dddd)]
      _ _ p680796221333888477 (by decide +kernel)⟩

private theorem p499 : Nat.Prime 0x1f3 :=
  by norm_num

private theorem p773 : Nat.Prime 0x305 :=
  by norm_num

private theorem p2380841 : Nat.Prime 0x245429 :=
  PfA38771.pock_of _ 1 3 22 [(0x2, 3), (0x5, 1), (0x7, 1), (0xb, 1), (0x305, 1)] ⟨p2, p5, p7, p11, p773, trivial⟩ (by decide +kernel)

private theorem p1627 : Nat.Prime 0x65b :=
  by norm_num

private theorem p5473229 : Nat.Prime 0x5383cd :=
  PfA38771.pock_of _ 1 2 23 [(0x2, 2), (0x1d, 2), (0x65b, 1)] ⟨p2, p29, p1627, trivial⟩ (by decide +kernel)

private theorem p76625207 : Nat.Prime 0x4913537 :=
  PfA38771.pock_of _ 1 7 27 [(0x2, 1), (0x7, 1), (0x5383cd, 1)] ⟨p2, p7, p5473229, trivial⟩ (by decide +kernel)

private theorem p2731013543852532391 : Nat.Prime 0x25e682593e1c62a7 :=
  PfA38771.pock_of _ 1 6 62 [(0x2, 1), (0x3, 1), (0x5, 1), (0x1f3, 1), (0x245429, 1), (0x4913537, 1)] ⟨p2, p3, p5, p499, p2380841, p76625207, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness178 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 178 ∧ p < 2 ^ (178 + 3)) :=
  ⟨by
    refine ⟨0x1fffffff7ffffffffffdfffdffffffffffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x1b3985a1f7deec4b00fbb85f5b891f0a337c06b13c57d6, 0x1987d22a3fecfb403223dd46be2029e74c20f3c970ac6e, 0x324189f248fcc4944910c6da69e285),
      (0x0, 0x28c4252313b3c1396107ecc7483719, 0x291120d3126145965571d677db35b, 0xbb222398689f98c33),
      (0x0, 0x13ac55bd90a59fc48, 0x77729f2168de41541, 0x25e682593e1c62a7)]
      _ _ p2731013543852532391 (by decide +kernel)⟩

private theorem p1861 : Nat.Prime 0x745 :=
  by norm_num

private theorem p18199 : Nat.Prime 0x4717 :=
  by norm_num

private theorem p21881 : Nat.Prime 0x5579 :=
  by norm_num

private theorem p8892877507909 : Nat.Prime 0x81688ce0d45 :=
  PfA38771.pock_of _ 1 11 44 [(0x2, 2), (0x3, 1), (0x745, 1), (0x4717, 1), (0x5579, 1)] ⟨p2, p3, p1861, p18199, p21881, trivial⟩ (by decide +kernel)

private theorem p13773057469434253567 : Nat.Prime 0xbf23bacbb0ab50ff :=
  PfA38771.pock_of _ 1 5 64 [(0x2, 1), (0x3, 3), (0x17, 1), (0x1d, 1), (0x2b, 1), (0x81688ce0d45, 1)] ⟨p2, p3, p23, p29, p43, p8892877507909, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness179 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 179 ∧ p < 2 ^ (179 + 3)) :=
  ⟨by
    refine ⟨0x3fffffffffffffffffffffffff7fffffefffffff7fffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x35d32f6748860e3ecb89429b9a373c136ad5411ecf394f, 0x8aab0417b8da633308fefcad3932da6fb1cf2fb897d44, 0x170f314b5444e8ce824bbdbdb6090cc2e55),
      (0x0, 0x1600bf21cf60d23a6d7f9fc1bd542d363da, 0x14bf5b2ba9cff0133fb3adb52a96e259fc0, 0x4be03e3ee73ceda04f4582a753),
      (0x0, 0x429517d9c27b52cbaa262d95da, 0x10e012cfce81b236ccb00563fd, 0x44bd88809a8f1ca60ca5),
      (0x0, 0x2ab958b04330e50a9fda, 0x6bdfe17e75f86fbc362, 0xbf23bacbb0ab50ff)]
      _ _ p13773057469434253567 (by decide +kernel)⟩

private theorem p173 : Nat.Prime 0xad :=
  by norm_num

private theorem p1733 : Nat.Prime 0x6c5 :=
  by norm_num

private theorem p1021 : Nat.Prime 0x3fd :=
  by norm_num

private theorem p171529 : Nat.Prime 0x29e09 :=
  PfA38771.pock_of _ 1 11 18 [(0x2, 3), (0x3, 1), (0x7, 1), (0x3fd, 1)] ⟨p2, p3, p7, p1021, trivial⟩ (by decide +kernel)

private theorem p4802813 : Nat.Prime 0x4948fd :=
  PfA38771.pock_of _ 1 2 23 [(0x2, 2), (0x7, 1), (0x29e09, 1)] ⟨p2, p7, p171529, trivial⟩ (by decide +kernel)

private theorem p9605627 : Nat.Prime 0x9291fb :=
  PfA38771.pock_of _ 1 2 24 [(0x2, 1), (0x4948fd, 1)] ⟨p2, p4802813, trivial⟩ (by decide +kernel)

private theorem p20302966647963151 : Nat.Prime 0x482170caf03e0f :=
  PfA38771.pock_of _ 1 3 55 [(0x2, 1), (0x3, 1), (0x5, 2), (0x2f, 1), (0xad, 1), (0x6c5, 1), (0x9291fb, 1)] ⟨p2, p3, p5, p47, p173, p1733, p9605627, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness180 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 180 ∧ p < 2 ^ (180 + 3)) :=
  ⟨by
    refine ⟨0x7ffffffffffffffffffffffff7fffffffffffffdfffbff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x7ffffffffffffffffffffffff7f23c4008b226305ffbff, 0x4a9f44b93ca847464d27a6c43c30dfc36b39cb144c29d6, 0x7f8ff44b29d866708eed972a0808658a6038a54e45adf6, 0x3f47cefd775283d62620b149a0d202a486699),
      (0x2a9e57f70fbf363e56cb8e8690b7f853e8a17, 0x17aad2d65d458d3896dd352cdd800599b3c4, 0x206e4413bf9310fe3b913cfc333b42d5bbddb, 0x3f5ac566abb10b526eeaabd3f81),
      (0x1, 0xa2a59f79a7ad42701c7b58fcfc, 0xc6063c7ca2c303930922910f5a, 0x23608dc739ce2c62fd549),
      (0x0, 0x5b684d1872d37e95e4ec, 0x1049241a2bb657b7b6e8d, 0x482170caf03e0f)]
      _ _ p20302966647963151 (by decide +kernel)⟩

private theorem p60383 : Nat.Prime 0xebdf :=
  by norm_num

private theorem p254833 : Nat.Prime 0x3e371 :=
  PfA38771.pock_of _ 1 7 18 [(0x2, 4), (0x3, 1), (0x14bd, 1)] ⟨p2, p3, p5309, trivial⟩ (by decide +kernel)

private theorem p369301944937 : Nat.Prime 0x55fc1c7a69 :=
  PfA38771.pock_of _ 1 5 39 [(0x2, 3), (0x3, 1), (0xebdf, 1), (0x3e371, 1)] ⟨p2, p3, p60383, p254833, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness181 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 181 ∧ p < 2 ^ (181 + 3)) :=
  ⟨by
    refine ⟨0xbfffffffffff5fffffffffffffffffffffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x216f67234beaa344ffaeee5d3cecad2ae847f185db303d, 0x36d547e0131dfad2dd3ba9384c167cb12894635ac9ef62, 0x38e0ce0a7f1e8dc9413d96e5e6c8e85cc31b),
      (0x0, 0xb5b8ee97ffb82b363166de2b027d47f0c1f, 0x282d95b77133c0b1b32ffa01302e00fc063, 0x164943d248abfeaf861a335a6993cfb7),
      (0x0, 0xefd7b615a1f6d2a8e6dbd26026a981b, 0x7a1980b6a57218babf1c0daafeaf7b, 0x1c9e26f24b719f82419bcba7d),
      (0x0, 0x5103ac1633e9de647def1856, 0x14c162cea62f1c7e6e1b4661d, 0x75815350f4d255d1c5),
      (0x0, 0x19af8a7491787578aa, 0x20703082b891314544, 0x55fc1c7a69)]
      _ _ p369301944937 (by decide +kernel)⟩

private theorem p1097 : Nat.Prime 0x449 :=
  by norm_num

private theorem p34687 : Nat.Prime 0x877f :=
  by norm_num

private theorem p6240468797 : Nat.Prime 0x173f5ff3d :=
  PfA38771.pock_of _ 1 2 33 [(0x2, 2), (0x29, 1), (0x449, 1), (0x877f, 1)] ⟨p2, p41, p1097, p34687, trivial⟩ (by decide +kernel)

private theorem p3624277063233691 : Nat.Prime 0xce042c2ebf09b :=
  PfA38771.pock_of _ 1 7 52 [(0x2, 1), (0x3, 5), (0x5, 1), (0xef, 1), (0x173f5ff3d, 1)] ⟨p2, p3, p5, p239, p6240468797, trivial⟩ (by decide +kernel)

private theorem p13851986935679167003 : Nat.Prime 0xc03c24ba1e822a1b :=
  PfA38771.pock_of _ 1 3 64 [(0x2, 1), (0x3, 1), (0x7, 2), (0xd, 1), (0xce042c2ebf09b, 1)] ⟨p2, p3, p7, p13, p3624277063233691, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness182 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 182 ∧ p < 2 ^ (182 + 3)) :=
  ⟨by
    refine ⟨0x1fffffffffffffdfffffffffbfffdffffffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x1fffffffffffffdfffffffffbfffdffdf693da420ffffff, 0xb63235ec33705da21adf4aa69cff5a03b8d6a613400c8a, 0x12ce59d8da78d6ff676fbd452dda04f108b83042183856a, 0x1f27191f352eed3e9d6592e0d74d8f7f2ed5),
      (0x1ee871b5c136e5e98c5830dd3e91b1c3e8c6, 0xff058d130c04e5556d62a48764180eaa6bf, 0x8639cee7b36cc952b93f01d58b387b7181b, 0x43921d36acc91f8b3862be676e031c5),
      (0x0, 0x11cb8e2d04d29ea7bd66697a6a46a79, 0x1c60fe39a3f302e1940c2da0633573a, 0xc03c24ba1e822a1b)]
      _ _ p13851986935679167003 (by decide +kernel)⟩

private theorem p38377 : Nat.Prime 0x95e9 :=
  by norm_num

private theorem p9743 : Nat.Prime 0x260f :=
  by norm_num

private theorem p10499311676881 : Nat.Prime 0x98c8fbe2dd1 :=
  PfA38771.pock_of _ 1 19 44 [(0x2, 4), (0x3, 3), (0x5, 1), (0xd, 1), (0x95e9, 1), (0x260f, 1)] ⟨p2, p3, p5, p13, p38377, p9743, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness183 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 183 ∧ p < 2 ^ (183 + 3)) :=
  ⟨by
    refine ⟨0x3ffefffffffffffffffffffffffffffff7fffffefffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x2b7d73b285c6132ddb64587403ca42496bf0f023cd529f1, 0x10ee82b921eed21c717274fe6d3081bcb5ca0ebdfb21315, 0x4044e7eeceb25919e6917c94dbe2f52ad055ad33077403, 0x146ad6b1b9b61f49309a93365b32cb0b505cb58a791),
      (0x0, 0xc1f7ad21eb7152dbc5d3d8e57ad249aab7fc1f6ce4, 0x4aa5bbd4468043a7860bb059cc2dcc07d750ea10e1, 0x6cf957ca1eb7640ab234baa6a3),
      (0x0, 0x65b960f75e31fafe8ee0544275, 0x4dffe1c01695ee1dbc8607da91, 0x5f4c038ddf9bd7131),
      (0x0, 0x159bb41d891a4f921, 0x5894e0d3f5afa5e52, 0x98c8fbe2dd1)]
      _ _ p10499311676881 (by decide +kernel)⟩

private theorem p13877 : Nat.Prime 0x3635 :=
  by norm_num

private theorem p647 : Nat.Prime 0x287 :=
  by norm_num

private theorem p10333 : Nat.Prime 0x285d :=
  by norm_num

private theorem p53483609 : Nat.Prime 0x3301859 :=
  PfA38771.pock_of _ 1 3 26 [(0x2, 3), (0x287, 1), (0x285d, 1)] ⟨p2, p647, p10333, trivial⟩ (by decide +kernel)

private theorem p17649590971 : Nat.Prime 0x41bff62bb :=
  PfA38771.pock_of _ 1 2 35 [(0x2, 1), (0x3, 1), (0x5, 1), (0xb, 1), (0x3301859, 1)] ⟨p2, p3, p5, p11, p53483609, trivial⟩ (by decide +kernel)

private theorem p20573563407983629 : Nat.Prime 0x49178c02b2640d :=
  PfA38771.pock_of _ 1 6 55 [(0x2, 2), (0x3, 1), (0x7, 1), (0x3635, 1), (0x41bff62bb, 1)] ⟨p2, p3, p7, p13877, p17649590971, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness184 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 184 ∧ p < 2 ^ (184 + 3)) :=
  ⟨by
    refine ⟨0x7fffffffffffff7ffffffffffffffffbffdffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x7fc4edf46ed9453a7d8e7427764bc2f3470f8a1115fe624, 0x3db4c4eb9e59e354f76c331b5576c714cd5262ba79a9296, 0x2cb83fe50e23cea473e13e4efd89664f1bd6c55975d61d4, 0x716253443526169696969691946018e7ebeb076000a9),
      (0x0, 0x1d948c3ea9d0deea9dbff410c23770b77cf8b6e634dc, 0x50fadab3c85df6614b10da9d94fb86d67ed55b01d928, 0x165d5b04139a2c3a509929d9efae2b),
      (0x0, 0xba74aafd836de40eef5cc46faa6a9, 0xdd7cf3b3c2f20c181de58bb81253e, 0x3dfc35b6c8266d623dfb82db),
      (0x0, 0x2cef93ec55e6f2c37a6993d5, 0x2b611db4b541485ec72107dc, 0x6e32269a47627bfdedf3feb),
      (0x0, 0x62ef20c2d999bd0ba7898ca, 0x31a796c98fdf7afc48ac147, 0x49178c02b2640d)]
      _ _ p20573563407983629 (by decide +kernel)⟩

private theorem p21589 : Nat.Prime 0x5455 :=
  by norm_num

private theorem p18892145299 : Nat.Prime 0x4660f4293 :=
  PfA38771.pock_of _ 1 2 35 [(0x2, 1), (0x3, 1), (0xd, 2), (0x35f, 1), (0x5455, 1)] ⟨p2, p3, p13, p863, p21589, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness185 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 185 ∧ p < 2 ^ (185 + 3)) :=
  ⟨by
    refine ⟨0xfffffffffffffffffeffffffdfffffff7ffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0xe838b1c6a30d9b5ddd2e2bf1cdc63e7fc715fafe7f79889, 0x3201467757e14714032766d1238965c1b6926bce599ffdc, 0x59c7b58ddffcdf6472bfa8f00ce31dabc0663bd),
      (0x0, 0x29478b03b6a4a0463db738a21fae77c2d875589, 0xd97cebe093d73c16129b0c80ab031265e376eb, 0xf56738a4214857eaa2c7bf69a5346ee1),
      (0x0, 0x4f62e1392e296a46d75a216506d2d9f7, 0xc6701eaebe18d28aa8ff041f36b9e335, 0x68e5b099335314bab5),
      (0x0, 0x4d201113a234743c30, 0x14edfab4d30afc30ac, 0x114d7980312bb083f),
      (0x0, 0x372978c21f54f2f1, 0x1104084370544de2a, 0x4660f4293)]
      _ _ p18892145299 (by decide +kernel)⟩

private theorem p443 : Nat.Prime 0x1bb :=
  by norm_num

private theorem p2325590521 : Nat.Prime 0x8a9db1f9 :=
  PfA38771.pock_of _ 1 19 32 [(0x2, 3), (0x3, 1), (0x5, 1), (0xb, 1), (0x29, 1), (0x61, 1), (0x1bb, 1)] ⟨p2, p3, p5, p11, p41, p97, p443, trivial⟩ (by decide +kernel)

private theorem p306977948773 : Nat.Prime 0x47794fc465 :=
  PfA38771.pock_of _ 1 2 39 [(0x2, 2), (0x3, 1), (0xb, 1), (0x8a9db1f9, 1)] ⟨p2, p3, p11, p2325590521, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness186 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 186 ∧ p < 2 ^ (186 + 3)) :=
  ⟨by
    refine ⟨0x1fffffffffffdfff7ffffffffffffffffffffffffffffff7, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x3eb457657a82f6c764613bb9766fbdb4e35e61592f10663, 0x4d44d31c4f86444dd6eb6ba0d9c534214b605837dcbbaf4, 0x2b490ad26c66b916b4b5a66cfca5eed316e3),
      (0x0, 0x1e6c70a93cd00c0e946860bde0ac1fe7d487, 0x8dbdb1c9141820d0dc850b096f322dffa60, 0x626866c6ad87cc852bc4c006f1af995),
      (0x0, 0x464e044b617d8d4d5461597d308b6ba, 0x2c269d0037f46059bdf7cc4bebca99d, 0x11345e9f483edd527),
      (0x0, 0xec61ffde79db2ca9, 0x33027e97834c2ce8, 0x47794fc465)]
      _ _ p306977948773 (by decide +kernel)⟩

private theorem p2521 : Nat.Prime 0x9d9 :=
  by norm_num

private theorem p129977719 : Nat.Prime 0x7bf4d77 :=
  PfA38771.pock_of _ 1 3 27 [(0x2, 1), (0x3, 1), (0xd, 1), (0x295, 1), (0x9d9, 1)] ⟨p2, p3, p13, p661, p2521, trivial⟩ (by decide +kernel)

private theorem p22616123107 : Nat.Prime 0x54406a6e3 :=
  PfA38771.pock_of _ 1 3 35 [(0x2, 1), (0x3, 1), (0x1d, 1), (0x7bf4d77, 1)] ⟨p2, p3, p29, p129977719, trivial⟩ (by decide +kernel)

private theorem p8006107579879 : Nat.Prime 0x7481132c5e7 :=
  PfA38771.pock_of _ 1 3 43 [(0x2, 1), (0x3, 1), (0x3b, 1), (0x54406a6e3, 1)] ⟨p2, p3, p59, p22616123107, trivial⟩ (by decide +kernel)

private theorem p1441099364378221 : Nat.Prime 0x51eac17b3266d :=
  PfA38771.pock_of _ 1 6 51 [(0x2, 2), (0x3, 2), (0x5, 1), (0x7481132c5e7, 1)] ⟨p2, p3, p5, p8006107579879, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness187 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 187 ∧ p < 2 ^ (187 + 3)) :=
  ⟨by
    refine ⟨0x3efffdfffffffffffffffffffffffffffffffffdffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x2246c13ee6eed26e3bd265e5a8b458b9c66ff18c1bc51893, 0x3659928031f48fd7dd7f455f15a2505071add354f2658077, 0x1935b7c593c1f9cc2e049a0f0c4e49a40e5ab2ac75eeb),
      (0x0, 0xbace3fee58128a9dc111e51ddddce1d825766cd34d3e, 0x404d9359b64e064ba0bcb534c83a7b9c500dbbcec0da, 0x4ddaa752677b78528e75e7149e8ce68b),
      (0x0, 0x4c0d67ff6352c4dae07ccbe082893a35, 0x1d629cef95461a939512c25581e34b0f, 0x18b8356a41423e1e30001d7cb),
      (0x0, 0xc665472acaba5192285699d9, 0x4c42229954611e0d3483a0e2, 0x51eac17b3266d)]
      _ _ p1441099364378221 (by decide +kernel)⟩

private theorem p1283 : Nat.Prime 0x503 :=
  by norm_num

private theorem p3911 : Nat.Prime 0xf47 :=
  by norm_num

private theorem p12823 : Nat.Prime 0x3217 :=
  by norm_num

private theorem p30391 : Nat.Prime 0x76b7 :=
  by norm_num

private theorem p11474643731844512413 : Nat.Prime 0x9f3e1fadc8c13a9d :=
  PfA38771.pock_of _ 1 2 64 [(0x2, 2), (0x3, 2), (0xa3, 1), (0x503, 1), (0xf47, 1), (0x3217, 1), (0x76b7, 1)] ⟨p2, p3, p163, p1283, p3911, p12823, p30391, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness188 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 188 ∧ p < 2 ^ (188 + 3)) :=
  ⟨by
    refine ⟨0x7ffdfffffff7fffffffffffffffffffffffffffffff7ffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x2618992d851f5cf0cc88c7ac7abce75a7ed41a6abe21888f, 0x3af0e19b7c8100a6a3f0524e78dfac1eaa66d04bcb1eb18b, 0xae32fb5287b0524f011c89d2c47c1eed565d8e0d),
      (0x0, 0x3a66b1b847da6ec5b9013256f9cd97471facd36a, 0x542fe532d432495b9810f922df26bb1e5357f6d2, 0xf8b7c4d595e230af249937c338917ba451),
      (0x2580d5588353a445ba0178d71955698af, 0x3bab0302aacb29938b9dc2e8c16ebf5ed8, 0x719eedbdf73688bd510c1efa8858bb7b9c, 0x100a434ae2da4d7112625d67202f1),
      (0x1, 0xb21d4f9fc0b71e83ec55b9d4d2c6, 0x8eb999abad3a66fce34e46637022, 0x9f3e1fadc8c13a9d)]
      _ _ p11474643731844512413 (by decide +kernel)⟩

private theorem p191801 : Nat.Prime 0x2ed39 :=
  PfA38771.pock_of _ 1 3 18 [(0x2, 3), (0x5, 2), (0x7, 1), (0x89, 1)] ⟨p2, p5, p7, p137, trivial⟩ (by decide +kernel)

private theorem p5463186799621 : Nat.Prime 0x4f7ff4efc05 :=
  PfA38771.pock_of _ 1 2 43 [(0x2, 2), (0x3, 1), (0x5, 1), (0xb, 1), (0x67, 1), (0x1a3, 1), (0x2ed39, 1)] ⟨p2, p3, p5, p11, p103, p419, p191801, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness189 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 189 ∧ p < 2 ^ (189 + 3)) :=
  ⟨by
    refine ⟨0xffffffffeffffffff7f7ffffffffffffffffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x29d11907ea70bc69d825f2aa5b050c619ffe9818af7096ad, 0xd04f174d0671e27b725c210456b35a550ca66993d4f81122, 0x13a011e17bd1e77e3102b381a0d73ba5bd47b89),
      (0x0, 0x4ab5b99123dc8011ceadce533c23b42b696b89, 0x11177fa08c897556853c8a53da3e80b5b1830c5, 0x1001e390660bb063cb5e9d9094dd5b),
      (0x0, 0x5b3145c152536aba80b1f4e7fe0ac, 0xf7d4f2d7608162a376a639a72abd1, 0x2331d961dcdc6842ef184d6f),
      (0x0, 0x1bf48150285ceb7e257c26e3, 0x141519cea65c1a5a1bbe1b19, 0x67d1fc2c051a0c03d),
      (0x0, 0x321348afc372d9f58, 0x30cde63664c660f1d, 0x4f7ff4efc05)]
      _ _ p5463186799621 (by decide +kernel)⟩

private theorem p391733 : Nat.Prime 0x5fa35 :=
  PfA38771.pock_of _ 1 2 19 [(0x2, 2), (0xb, 1), (0x1d, 1), (0x133, 1)] ⟨p2, p11, p29, p307, trivial⟩ (by decide +kernel)

private theorem p298500547 : Nat.Prime 0x11cac1c3 :=
  PfA38771.pock_of _ 1 3 29 [(0x2, 1), (0x3, 1), (0x7f, 1), (0x5fa35, 1)] ⟨p2, p3, p127, p391733, trivial⟩ (by decide +kernel)

private theorem p2711578968949 : Nat.Prime 0x27756b38375 :=
  PfA38771.pock_of _ 1 2 42 [(0x2, 2), (0x3, 1), (0x2f5, 1), (0x11cac1c3, 1)] ⟨p2, p3, p757, p298500547, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness190 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 190 ∧ p < 2 ^ (190 + 3)) :=
  ⟨by
    refine ⟨0x1fbffefffffffbfffffffffffffffffffffffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x1de54e60fb535f45d68d66fe9ba6f6af72899bbd95b1abe40, 0x1a1c6eb57d18dee82e42dde7b03eb15579488ff5b6f121dc2, 0xcd61f9986ec0fa3d8a143e0d3778e99820a61f),
      (0x7e520bb9bc6ea56c16a8272ef4c9659298ae74, 0x289e6fd9695adfb6d46a9efc9126018cae6ae8, 0x26b09946375a230958301747a2e188a9e82daa, 0x8e7cdc5653c666d822c5dd4cb60a250d73c3),
      (0x8e7cdc5653c666d822c5dd4cb60a1c1493c3, 0x628af6286eea1e308948d98612567258c0db, 0x28034c0500a36b89d855ca2e1a0c067f5756, 0x2e6bf4afc085dddca3677d048db49),
      (0x115e710ee42e3b97c809bb82ab47a, 0x37349a64d43886c5dd2cff7fd5ac, 0x2a49f83d464ddd21416e98f12b39b, 0x1bbca2188ac21454589),
      (0x0, 0x8a223fc6f2dafb3662, 0x1538b6fa2fcc8cd7f9e, 0x27756b38375)]
      _ _ p2711578968949 (by decide +kernel)⟩

private theorem p2857 : Nat.Prime 0xb29 :=
  by norm_num

private theorem p81223 : Nat.Prime 0x13d47 :=
  by norm_num

private theorem p1263193 : Nat.Prime 0x134659 :=
  PfA38771.pock_of _ 1 5 21 [(0x2, 3), (0x3, 1), (0x7, 1), (0x49, 1), (0x67, 1)] ⟨p2, p3, p7, p73, p103, trivial⟩ (by decide +kernel)

private theorem p50527721 : Nat.Prime 0x302fde9 :=
  PfA38771.pock_of _ 1 3 26 [(0x2, 3), (0x5, 1), (0x134659, 1)] ⟨p2, p5, p1263193, trivial⟩ (by decide +kernel)

private theorem p4547494891 : Nat.Prime 0x10f0d43eb :=
  PfA38771.pock_of _ 1 2 33 [(0x2, 1), (0x3, 2), (0x5, 1), (0x302fde9, 1)] ⟨p2, p3, p5, p50527721, trivial⟩ (by decide +kernel)

private theorem p6331589305248281407 : Nat.Prime 0x57de52ed4afc733f :=
  PfA38771.pock_of _ 1 3 63 [(0x2, 1), (0x3, 1), (0xb29, 1), (0x13d47, 1), (0x10f0d43eb, 1)] ⟨p2, p3, p2857, p81223, p4547494891, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness191 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 191 ∧ p < 2 ^ (191 + 3)) :=
  ⟨by
    refine ⟨0x3fffffffffff7dffffffffffffffffffffffffffbffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x1bc12cee320408970903e529f09c874715183843e648ba8cf, 0x1c20b3d61f41587cc1e9b34103dba4d71b2cb9c4569140f55, 0xbc2fc821d09477d26c6d87cf30380a8083d6e9f89365b7),
      (0x0, 0x26bcac88c27b8c9c8d2e038129414859a5198483d9f3c, 0x63b6a54c288e2566224e6b28dfe79d6eef1586e6a99390, 0x5d86ac2f99b969b7035e76b6bd997dfc1199c907),
      (0x0, 0x42f08e2c4d0967b117159d40f213d70e09030818, 0x2af76a4e0c4c0f44f425a8bcc21d011085beb6e9, 0x6bcf8ee0a20684f5edf12e88f63615),
      (0x0, 0x1e71d3ef49a6be12a9d7fb0327aaab, 0x3982797a6ce811abc2bdb3763e1bd7, 0x23e83b5648b213e1ff73804beb),
      (0x0, 0x20f435d3f3435e6b815322d3c6, 0x1aff6dc37486706af0e9693ec3, 0x57de52ed4afc733f)]
      _ _ p6331589305248281407 (by decide +kernel)⟩

private theorem p409 : Nat.Prime 0x199 :=
  by norm_num

private theorem p4157 : Nat.Prime 0x103d :=
  by norm_num

private theorem p2806585804639 : Nat.Prime 0x28d758cc75f :=
  PfA38771.pock_of _ 1 3 42 [(0x2, 1), (0x3, 3), (0x7, 1), (0xb, 1), (0x18d, 1), (0x199, 1), (0x103d, 1)] ⟨p2, p3, p7, p11, p397, p409, p4157, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness192 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 192 ∧ p < 2 ^ (192 + 3)) :=
  ⟨by
    refine ⟨0x7fdffdffffffffffffffffffdffffffffffffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x34b066b72207e6019e03cb07bc2cf7b0c04a68594c2464974, 0x463f285fa2fa18af631b220c150259b620d6ae0dc36818bd6, 0x130847a75adc08bdbf66060c68b64710f40daf15),
      (0x0, 0x110489059dcadca4d785c22853534a39c1e9d07, 0x14e1b9cc2100cd0ca47472abdebce79ea08068b, 0xfa3f1ac92e5b3653bb57c23c8e6b),
      (0x0, 0x4004646324d2295beff2cfc284d4, 0xe66caede5800eafefd8097d4ff4e, 0x344dbb9d9e5ae13b43),
      (0x0, 0x1312a18689843c8380, 0x1c9672e337af230eea, 0x28d758cc75f)]
      _ _ p2806585804639 (by decide +kernel)⟩

private theorem p1667 : Nat.Prime 0x683 :=
  by norm_num

private theorem p9781 : Nat.Prime 0x2635 :=
  by norm_num

private theorem p2327879 : Nat.Prime 0x238547 :=
  PfA38771.pock_of _ 1 7 22 [(0x2, 1), (0x7, 1), (0x11, 1), (0x2635, 1)] ⟨p2, p7, p17, p9781, trivial⟩ (by decide +kernel)

private theorem p28987889968711 : Nat.Prime 0x1a5d44e26647 :=
  PfA38771.pock_of _ 1 3 45 [(0x2, 1), (0x3, 2), (0x5, 1), (0x53, 1), (0x683, 1), (0x238547, 1)] ⟨p2, p3, p5, p83, p1667, p2327879, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness193 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 193 ∧ p < 2 ^ (193 + 3)) :=
  ⟨by
    refine ⟨0xdfffffffffffffffffefffffffffffffffffffffffff7ffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x4fcdbe1b3e992ea8c22c0e397cc372502927144699181fd00, 0x7226c99121bec9ede8c231bd26e413c18c2c355b0ade0f035, 0x77dc61ba78fffeb6eae68cdcddf1ecde5e474b555b5),
      (0x0, 0x1e921101fe50b5761238b5601710db89d9bf33d62ba, 0x148eaf648c4aff72c88e060ecfa6f9f6c34f295fd4e, 0xf5ae7babd786853a206ac5d456994d),
      (0x0, 0x8b8077035f629acb774dbb08153a61, 0xb77c68c15eaa3afee644fba01451e5, 0x1813fb8480de0008f87),
      (0x0, 0x6168fd1707ad81d8b, 0xb715068a45a0f7a52e, 0x1a5d44e26647)]
      _ _ p28987889968711 (by decide +kernel)⟩

private theorem p1193 : Nat.Prime 0x4a9 :=
  by norm_num

private theorem p2470001 : Nat.Prime 0x25b071 :=
  PfA38771.pock_of _ 1 3 22 [(0x2, 4), (0x5, 4), (0xd, 1), (0x13, 1)] ⟨p2, p5, p13, p19, trivial⟩ (by decide +kernel)

private theorem p1632684270705511 : Nat.Prime 0x5cceaedfc5b67 :=
  PfA38771.pock_of _ 1 14 51 [(0x2, 1), (0x3, 1), (0x5, 1), (0xb, 1), (0x17, 1), (0x49, 1), (0x4a9, 1), (0x25b071, 1)] ⟨p2, p3, p5, p11, p23, p73, p1193, p2470001, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness194 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 194 ∧ p < 2 ^ (194 + 3)) :=
  ⟨by
    refine ⟨0x1fffffffbffffffffffffffffffffffffffffffff7fdffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x6551b26dcbaa2d7c710e2759ec380710f428939cd42bfea21, 0x1792a3bc5ec54578bc901dab7ec786eaced6ee066c3364f56e, 0x167b4678c5e34d92189774eaae64aa2f6b4d5e6b739a1db03e, 0x1d02d54699e5075db826fbcea0f721340322a8436a75a9b),
      (0x12f087d1fc031ba46ceba11b2a6e4fefc04c70f79d16ce0, 0x54503651bd5f50adc7c800ed478f85fdfb140ed7223f43, 0x6e18f19baee0fd76079d16862e8543740baa0df0ef8347, 0x8604b17f4746c2336adc95d46be2a415f0dd),
      (0x0, 0x7ff9f339a132855ed51a10d69a49e1866d5f, 0x5324cb3fdca150c95c83f03030f2e1085c8e, 0x17a4df61e83c553d6a116019698eaf1),
      (0x0, 0x58afdf68c36139399aec2a6eaee84e, 0x243c4f7316fcb5553de8a34dd6b0b4, 0x112386b3b766f697c958a70eb),
      (0x0, 0x894384ec8b06369f7baceb53, 0x19db85906eae847222608708, 0x5cceaedfc5b67)]
      _ _ p1632684270705511 (by decide +kernel)⟩

private theorem p31601 : Nat.Prime 0x7b71 :=
  by norm_num

private theorem p328373 : Nat.Prime 0x502b5 :=
  PfA38771.pock_of _ 1 2 19 [(0x2, 2), (0xb, 1), (0x11, 1), (0x1b7, 1)] ⟨p2, p11, p17, p439, trivial⟩ (by decide +kernel)

private theorem p1058445347647 : Nat.Prime 0xf670424b3f :=
  PfA38771.pock_of _ 1 3 40 [(0x2, 1), (0x3, 1), (0x11, 1), (0x7b71, 1), (0x502b5, 1)] ⟨p2, p3, p17, p31601, p328373, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness195 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 195 ∧ p < 2 ^ (195 + 3)) :=
  ⟨by
    refine ⟨0x3fffffffff7ffffffffff7ffefffffffffffffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x3fffffffff7ffffffffff7ffeffffffffffffffffffceb9c5c, 0x8dd68b3ab2caa4d843fafd82a4f16a4509dc1796d7d6ffbca, 0x2e6310ca7da974ec9b90ee58b9c524c79739a59e098890adb, 0x509e1745803d020a457b73bb68ecbb9a213ba0f),
      (0x27f75108c7c4effa3cf39c13ca9fff45324cca1, 0x495d01724bbd44a755b431b7d9db298d9d7c082, 0x501f9eab455122c25536d9e7a6ef6beba9686f0, 0x371df2375fe7516756b7ece13),
      (0x0, 0x30b05210e05e0d7bdffb254a2, 0x20dda57c334959c7f2261f592, 0x83b601377a045157199),
      (0x0, 0x1497afd8ec44ba61452, 0x7858373f1c53ff6fa73, 0xf670424b3f)]
      _ _ p1058445347647 (by decide +kernel)⟩

private theorem p631 : Nat.Prime 0x277 :=
  by norm_num

private theorem p1067653 : Nat.Prime 0x104a85 :=
  PfA38771.pock_of _ 1 2 21 [(0x2, 2), (0x3, 2), (0x2f, 1), (0x277, 1)] ⟨p2, p3, p47, p631, trivial⟩ (by decide +kernel)

private theorem p8024479949 : Nat.Prime 0x1de4bd8cd :=
  PfA38771.pock_of _ 1 2 33 [(0x2, 2), (0x757, 1), (0x104a85, 1)] ⟨p2, p1879, p1067653, trivial⟩ (by decide +kernel)

private theorem p122886885938987 : Nat.Prime 0x6fc3d52f172b :=
  PfA38771.pock_of _ 1 2 47 [(0x2, 1), (0xd, 1), (0x13, 1), (0x1f, 1), (0x1de4bd8cd, 1)] ⟨p2, p13, p19, p31, p8024479949, trivial⟩ (by decide +kernel)

private theorem p407984461317436841 : Nat.Prime 0x5a973b4bab475a9 :=
  PfA38771.pock_of _ 1 3 59 [(0x2, 3), (0x5, 1), (0x53, 1), (0x6fc3d52f172b, 1)] ⟨p2, p5, p83, p122886885938987, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness196 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 196 ∧ p < 2 ^ (196 + 3)) :=
  ⟨by
    refine ⟨0x7fffffdfffffffefffffffffffffdfffffffffffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x7fffffdfffffffefffffffffffffdfffffdf693da420ffffff, 0x52e5d1699a59e1a106b99d66eb348aa291ddfa46820c15ffec, 0x3846ccb779a5a258e29cb751fe8dd0b90433878cad082c0c1e, 0x3c59694904b68380843fefda14f53eace6ca2220214a87),
      (0x3c59694904b68380843fefda14f53eace6c7fe4ec14a87, 0x125387c4b0fafa09c17a15cf6e841c81066d68c71d7027, 0x1c057fb8980d7d32bde30d3fdba1bce5b8381530468a07, 0x4efbe7fe7d3f25613efae2db812fb7),
      (0x4efbe7fe7d3f25613efae2d86ccc14, 0x4916605d26864a04546c761762e872, 0x2f91afd12955e7b84f99c2e3e990fd, 0x93972eb44d12f590e563f065d9d),
      (0x3b00e07fd8bbc500ff37b388b7b, 0x78e1176cc7f84ef1abdebc7e971, 0x576561a77f5e3cc1fb6f7c63586, 0x5a973b4bab475a9)]
      _ _ p407984461317436841 (by decide +kernel)⟩

private theorem p73561 : Nat.Prime 0x11f59 :=
  by norm_num

private theorem p7944589 : Nat.Prime 0x79398d :=
  PfA38771.pock_of _ 1 2 23 [(0x2, 2), (0x3, 3), (0x11f59, 1)] ⟨p2, p3, p73561, trivial⟩ (by decide +kernel)

private theorem p1704734018443 : Nat.Prime 0x18cea10cb8b :=
  PfA38771.pock_of _ 1 2 41 [(0x2, 1), (0x3, 2), (0x7, 1), (0xd, 1), (0x83, 1), (0x79398d, 1)] ⟨p2, p3, p7, p13, p131, p7944589, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness197 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 197 ∧ p < 2 ^ (197 + 3)) :=
  ⟨by
    refine ⟨0xfffffffeffffffffffffffffffffffffffffbffdffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0xfffffffeffffffffffffffffffffffffffffbffdfffceb9c5c, 0x9c6966d15704db7b69d60e3a7749f86e8fdb45925ecc9b9fe4, 0xd366ce95ae12af81bdae3c6998647ec18fbbe541af8f200d50, 0x1c37837832254c75f519f73c9f469f1281aaaf663),
      (0x0, 0x39f4c5d05589f1627322dbd8e9c5632f3649c807, 0xff16194b51fa8a1e423d481abe021f140877c2f5, 0x35e3d86d682557e3cb59d32987fb3),
      (0x0, 0x27d38d8638da21dcb8762a502bdf3, 0x2f286193dc0bacf748c1730b1232b, 0x3ede7f83a5772d9058e0b3be69),
      (0x0, 0x311c0c56148117f243ad929ac6, 0x3ba773bb0c7317e54ec28cb4e7, 0x2828f50f5f1b25e8bcff),
      (0x0, 0xe06bf0bb4af75b14eb3, 0x1898ef32062afbcb899c, 0x18cea10cb8b)]
      _ _ p1704734018443 (by decide +kernel)⟩

private theorem p577 : Nat.Prime 0x241 :=
  by norm_num

private theorem p853 : Nat.Prime 0x355 :=
  by norm_num

private theorem p94229 : Nat.Prime 0x17015 :=
  by norm_num

private theorem p775480547377 : Nat.Prime 0xb48e3e1831 :=
  PfA38771.pock_of _ 1 5 40 [(0x2, 4), (0x3, 2), (0x43, 1), (0x355, 1), (0x17015, 1)] ⟨p2, p3, p67, p853, p94229, trivial⟩ (by decide +kernel)

private theorem p851054228641078159 : Nat.Prime 0xbcf8d4fd6bedb8f :=
  PfA38771.pock_of _ 1 6 60 [(0x2, 1), (0x3, 1), (0x13d, 1), (0x241, 1), (0xb48e3e1831, 1)] ⟨p2, p3, p317, p577, p775480547377, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness198 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 198 ∧ p < 2 ^ (198 + 3)) :=
  ⟨by
    refine ⟨0x1ffffffffffff7fffffffffffffffffffffffbff7ffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x18a31455757030e776090317ab0e8582780af2a7e979be394ae, 0xb4e0f4c3515cbcb7a34db3fc201a8af11d0b4faca4a9527948, 0x1defe00a868813b15579e80e22eb7759a5ebe5c25ad5a1944c, 0xe32e19e5d03cfe4485ef98ef9c12002b6cc7c9afb),
      (0x0, 0x7b6de7dd20f0496d98881ea2d37bc756b442c6efc, 0x477a6bb02032b53af6e5a4ee9b36c2a4ae3b1e8a6, 0x81d1335ec022da704c88aa5a63dc37bb40cfda11),
      (0x0, 0x51b5069e736b7384989cdab71773a1fb8c474e35, 0x3a7df5b06b05343293e8ec92fc4b8f6f7421809c, 0x2eccd0245694a8efa69c4bb9fc32dc2396d),
      (0x2eccd0245694a8efa69a424dd674ec2396d, 0x1026880625d25b8b87b65be3664cb77f297, 0x13cfc7b46f47163b36c4c84b68444023d0a, 0x43494f49d24de9bcfbb952746daa5),
      (0x0, 0x200f34941e596599b09fcd775270c, 0xb89ba29e5c3d4b46b888851f2052, 0xbcf8d4fd6bedb8f)]
      _ _ p851054228641078159 (by decide +kernel)⟩

private theorem p673 : Nat.Prime 0x2a1 :=
  by norm_num

private theorem p421 : Nat.Prime 0x1a5 :=
  by norm_num

private theorem p26647 : Nat.Prime 0x6817 :=
  by norm_num

private theorem p12257621 : Nat.Prime 0xbb0955 :=
  PfA38771.pock_of _ 1 2 24 [(0x2, 2), (0x5, 1), (0x17, 1), (0x6817, 1)] ⟨p2, p5, p23, p26647, trivial⟩ (by decide +kernel)

private theorem p10320916883 : Nat.Prime 0x2672cb193 :=
  PfA38771.pock_of _ 1 2 34 [(0x2, 1), (0x1a5, 1), (0xbb0955, 1)] ⟨p2, p421, p12257621, trivial⟩ (by decide +kernel)

private theorem p291731036614879 : Nat.Prime 0x10953ecceb0df :=
  PfA38771.pock_of _ 1 3 49 [(0x2, 1), (0x3, 1), (0x7, 1), (0x2a1, 1), (0x2672cb193, 1)] ⟨p2, p3, p7, p673, p10320916883, trivial⟩ (by decide +kernel)

private theorem p3500772439378549 : Nat.Prime 0xc6fef19b04a75 :=
  PfA38771.pock_of _ 1 2 52 [(0x2, 2), (0x3, 1), (0x10953ecceb0df, 1)] ⟨p2, p3, p291731036614879, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness199 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 199 ∧ p < 2 ^ (199 + 3)) :=
  ⟨by
    refine ⟨0x3ff7ffffffffffffffffffffffff7fffffffffffbffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x0, 0x37d7f158b574c0e1098bd20a7beff33b85731b882539cc6349c, 0x32d9bf407d864b5c82a6963d12af57547eef2b51522817cee96, 0x4c702f27c5aa8cca869d7d65ab6678c7),
      (0x0, 0x3e0fb3cd59692160a2bff5529ea0d392, 0x13573d5f99c2659de2bd9b6dffc8d3f7, 0x4a5b0ddb0597d5201f093d05),
      (0x0, 0x378e9cc9d2aa64a61d9460f0, 0x23889c3e2a2aa43e3a3af539, 0xc6fef19b04a75)]
      _ _ p3500772439378549 (by decide +kernel)⟩

private theorem p2063 : Nat.Prime 0x80f :=
  by norm_num

private theorem p118801 : Nat.Prime 0x1d011 :=
  PfA38771.pock_of _ 1 17 17 [(0x2, 4), (0x3, 3), (0x5, 2), (0xb, 1)] ⟨p2, p3, p5, p11, trivial⟩ (by decide +kernel)

private theorem p9209 : Nat.Prime 0x23f9 :=
  by norm_num

private theorem p184181 : Nat.Prime 0x2cf75 :=
  PfA38771.pock_of _ 1 2 18 [(0x2, 2), (0x5, 1), (0x23f9, 1)] ⟨p2, p5, p9209, trivial⟩ (by decide +kernel)

private theorem p97232141239243663 : Nat.Prime 0x159701e0750d38f :=
  PfA38771.pock_of _ 1 3 57 [(0x2, 1), (0x3, 1), (0x167, 1), (0x80f, 1), (0x1d011, 1), (0x2cf75, 1)] ⟨p2, p3, p359, p2063, p118801, p184181, trivial⟩ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private def witness200 :
    PLift (∃ p : ℕ, p.Prime ∧ hammingWeight p = 200 ∧ p < 2 ^ (200 + 3)) :=
  ⟨by
    refine ⟨0x7fffffdffffffffffffffffffffffefffffff7fffffffffffff, ?_, by decide +kernel, by decide +kernel⟩
    refine chain_sound [
      (0x7fffffdffffffffffffffffffffffeff23c3f88b226325fffff, 0x69bdcc5bb2ff36863a90c6309c4d94bc95490126dcc5ddf10c2, 0x6752257e7d309adc62e52dfd72c8fc9067c1399123ae74ce4ca, 0x4d83a97a775273cbb799f4169c91616e6351),
      (0x0, 0x64c148afb05e34c55c2d3883a316fa70131, 0x21cb32ef092bbf6a2a2a33c961fd72b47795, 0x536f2101ef9abf033ad36ee92e3f7),
      (0x0, 0x7c1ba3aa48cdcc76bec939ccb4e1, 0x45f8387ab0141818bdba00a9165ce, 0x147e56c7eb4659247),
      (0x0, 0xe313f3dc5f6d26be, 0xba1b7431cfc03dea, 0x159701e0750d38f)]
      _ _ p97232141239243663 (by decide +kernel)⟩

end HammingPrimeCertificate

open HammingPrimeCertificate in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a061712_R1.H1 := by
  intro n lo hi
  interval_cases n
  · exact witness1.down
  · exact witness2.down
  · exact witness3.down
  · exact witness4.down
  · exact witness5.down
  · exact witness6.down
  · exact witness7.down
  · exact witness8.down
  · exact witness9.down
  · exact witness10.down
  · exact witness11.down
  · exact witness12.down
  · exact witness13.down
  · exact witness14.down
  · exact witness15.down
  · exact witness16.down
  · exact witness17.down
  · exact witness18.down
  · exact witness19.down
  · exact witness20.down
  · exact witness21.down
  · exact witness22.down
  · exact witness23.down
  · exact witness24.down
  · exact witness25.down
  · exact witness26.down
  · exact witness27.down
  · exact witness28.down
  · exact witness29.down
  · exact witness30.down
  · exact witness31.down
  · exact witness32.down
  · exact witness33.down
  · exact witness34.down
  · exact witness35.down
  · exact witness36.down
  · exact witness37.down
  · exact witness38.down
  · exact witness39.down
  · exact witness40.down
  · exact witness41.down
  · exact witness42.down
  · exact witness43.down
  · exact witness44.down
  · exact witness45.down
  · exact witness46.down
  · exact witness47.down
  · exact witness48.down
  · exact witness49.down
  · exact witness50.down
  · exact witness51.down
  · exact witness52.down
  · exact witness53.down
  · exact witness54.down
  · exact witness55.down
  · exact witness56.down
  · exact witness57.down
  · exact witness58.down
  · exact witness59.down
  · exact witness60.down
  · exact witness61.down
  · exact witness62.down
  · exact witness63.down
  · exact witness64.down
  · exact witness65.down
  · exact witness66.down
  · exact witness67.down
  · exact witness68.down
  · exact witness69.down
  · exact witness70.down
  · exact witness71.down
  · exact witness72.down
  · exact witness73.down
  · exact witness74.down
  · exact witness75.down
  · exact witness76.down
  · exact witness77.down
  · exact witness78.down
  · exact witness79.down
  · exact witness80.down
  · exact witness81.down
  · exact witness82.down
  · exact witness83.down
  · exact witness84.down
  · exact witness85.down
  · exact witness86.down
  · exact witness87.down
  · exact witness88.down
  · exact witness89.down
  · exact witness90.down
  · exact witness91.down
  · exact witness92.down
  · exact witness93.down
  · exact witness94.down
  · exact witness95.down
  · exact witness96.down
  · exact witness97.down
  · exact witness98.down
  · exact witness99.down
  · exact witness100.down
  · exact witness101.down
  · exact witness102.down
  · exact witness103.down
  · exact witness104.down
  · exact witness105.down
  · exact witness106.down
  · exact witness107.down
  · exact witness108.down
  · exact witness109.down
  · exact witness110.down
  · exact witness111.down
  · exact witness112.down
  · exact witness113.down
  · exact witness114.down
  · exact witness115.down
  · exact witness116.down
  · exact witness117.down
  · exact witness118.down
  · exact witness119.down
  · exact witness120.down
  · exact witness121.down
  · exact witness122.down
  · exact witness123.down
  · exact witness124.down
  · exact witness125.down
  · exact witness126.down
  · exact witness127.down
  · exact witness128.down
  · exact witness129.down
  · exact witness130.down
  · exact witness131.down
  · exact witness132.down
  · exact witness133.down
  · exact witness134.down
  · exact witness135.down
  · exact witness136.down
  · exact witness137.down
  · exact witness138.down
  · exact witness139.down
  · exact witness140.down
  · exact witness141.down
  · exact witness142.down
  · exact witness143.down
  · exact witness144.down
  · exact witness145.down
  · exact witness146.down
  · exact witness147.down
  · exact witness148.down
  · exact witness149.down
  · exact witness150.down
  · exact witness151.down
  · exact witness152.down
  · exact witness153.down
  · exact witness154.down
  · exact witness155.down
  · exact witness156.down
  · exact witness157.down
  · exact witness158.down
  · exact witness159.down
  · exact witness160.down
  · exact witness161.down
  · exact witness162.down
  · exact witness163.down
  · exact witness164.down
  · exact witness165.down
  · exact witness166.down
  · exact witness167.down
  · exact witness168.down
  · exact witness169.down
  · exact witness170.down
  · exact witness171.down
  · exact witness172.down
  · exact witness173.down
  · exact witness174.down
  · exact witness175.down
  · exact witness176.down
  · exact witness177.down
  · exact witness178.down
  · exact witness179.down
  · exact witness180.down
  · exact witness181.down
  · exact witness182.down
  · exact witness183.down
  · exact witness184.down
  · exact witness185.down
  · exact witness186.down
  · exact witness187.down
  · exact witness188.down
  · exact witness189.down
  · exact witness190.down
  · exact witness191.down
  · exact witness192.down
  · exact witness193.down
  · exact witness194.down
  · exact witness195.down
  · exact witness196.down
  · exact witness197.down
  · exact witness198.down
  · exact witness199.down
  · exact witness200.down
