import Mathlib

/-!
# Prime witnesses for OEIS A283450, exponents 101 through 120

For every exponent in this range, an explicit prime `p` makes `n * (p^n - 1) + 1` prime.
For eleven exponents, factors of `n*(p^n-1)` suffice for Pocklington or the
Brillhart–Lehmer–Selfridge test. For the other nine, PARI/GP supplied elliptic
certificates. The kernel checks each elliptic step and each terminal prime.
Scaling each elliptic point so its two coordinates agree saves one field element per step.

The elliptic verifier below retains its original Apache-2.0 attribution.
It comes from Left to Solve, OeisA38771.conjecture2.R1.H1.R1.H4.
The multiplicative verifier comes from LostBee, OeisA38771.conjecture2.R1.H1.R1.H1,
PR 44922 on the same project (Apache 2.0).
-/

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
  let : Fact p.Prime := ⟨prime⟩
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
  let : Fact p.Prime := ⟨prime⟩
  let : (shortCurve p a b).toAffine.IsElliptic :=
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
  let : Fact q.Prime := ⟨hq⟩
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
  let : Fact p.Prime := ⟨hp⟩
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

namespace PocklingtonBlocks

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

-- Pocklington's and the Brillhart–Lehmer–Selfridge criteria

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

/-- Under Pocklington's hypotheses every prime factor `p` of `N` satisfies `p ≡ 1 (mod F)`. -/
theorem pock_dvd (N R a : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1)
    (p : ℕ) (hp : p.Prime) (hpN : p ∣ N) : fprod fs ∣ p - 1 := by
  set F := fprod fs with hFdef
  have := Fact.mk hp
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · rw [h, zero_mul] at hFR; omega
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
  exact hord ▸ orderOf_dvd_of_pow_eq_one hfer

theorem le_of_pock_dvd {F p : ℕ} (hp : p.Prime) (h : F ∣ p - 1) : F + 1 ≤ p := by
  have h2 := hp.two_le
  have := Nat.le_of_dvd (by omega) h
  omega

/-- Pocklington: if `N - 1 = F * R` with `N < (F + 1) ^ 2`, `a ^ (N - 1) ≡ 1`, and
`gcd (a ^ ((N - 1) / q) - 1, N) = 1` for every prime `q ∣ F`, then `N` is prime. -/
theorem pocklington (N R a : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (hsq : N < (fprod fs + 1) ^ 2)
    (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1) : N.Prime := by
  by_contra hN
  have hp : N.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq2 : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hN
  have hFle := le_of_pock_dvd hp
    (pock_dvd N R a fs hfs h1 hFR ha hg _ hp (Nat.minFac_dvd N))
  have : (fprod fs + 1) ^ 2 ≤ N.minFac ^ 2 := Nat.pow_le_pow_left hFle 2
  omega

/-- Brillhart–Lehmer–Selfridge: the same hypotheses with only `N < F ^ 3`, plus: writing
`R = c₂ F + c₁` with `0 < c₁ < F`, `c₁ ^ 2 - 4 c₂` is not a perfect square. -/
theorem bls (N R a s : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (hcube : N < fprod fs ^ 3)
    (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1)
    (hc1 : 0 < R % fprod fs)
    (hd : (R % fprod fs) ^ 2 < 4 * (R / fprod fs) ∨
      (s ^ 2 < (R % fprod fs) ^ 2 - 4 * (R / fprod fs) ∧
        (R % fprod fs) ^ 2 - 4 * (R / fprod fs) < (s + 1) ^ 2)) : N.Prime := by
  have hD := pock_dvd N R a fs hfs h1 hFR ha hg
  set F := fprod fs with hFdef
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · rw [h, zero_mul] at hFR; omega
    · exact h
  by_contra hN
  have hp : N.minFac.Prime := Nat.minFac_prime (by omega)
  have hpd : N.minFac ∣ N := Nat.minFac_dvd N
  generalize N.minFac = p at hp hpd
  obtain ⟨y, hy⟩ := hpd
  have hy1 : y ≠ 1 := fun h => hN (by rw [hy, h, mul_one]; exact hp)
  have hy0 : y ≠ 0 := by rintro rfl; rw [mul_zero] at hy; omega
  have hq : y.minFac.Prime := Nat.minFac_prime hy1
  have hqd : y.minFac ∣ y := Nat.minFac_dvd y
  generalize y.minFac = q at hq hqd
  obtain ⟨z, hz⟩ := hqd
  have hqN : q ∣ N := ⟨p * z, by rw [hy, hz]; ring⟩
  have hp1 := hD p hp ⟨y, hy⟩
  have hq1 := hD q hq hqN
  have hpF := le_of_pock_dvd hp hp1
  have hqF := le_of_pock_dvd hq hq1
  have hz1 : z = 1 := by
    by_contra hz1
    have hz0 : z ≠ 0 := by rintro rfl; rw [mul_zero] at hz; exact hy0 hz
    have hr : z.minFac.Prime := Nat.minFac_prime hz1
    have hrz : z.minFac ≤ z := Nat.minFac_le (by omega)
    have hrd : z.minFac ∣ z := Nat.minFac_dvd z
    generalize z.minFac = r at hr hrz hrd
    obtain ⟨t, ht⟩ := hrd
    have hrN : r ∣ N := ⟨p * q * t, by rw [hy, hz, ht]; ring⟩
    have hrF := le_of_pock_dvd hr (hD r hr hrN)
    have h3 : (F + 1) ^ 3 ≤ N := by
      rw [hy, hz]
      calc (F + 1) ^ 3 = (F + 1) * ((F + 1) * (F + 1)) := by ring
        _ ≤ p * (q * z) := Nat.mul_le_mul hpF (Nat.mul_le_mul hqF (le_trans hrF hrz))
    have : F ^ 3 < (F + 1) ^ 3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    omega
  rw [hz1, mul_one] at hz
  obtain ⟨u, hu⟩ := hp1
  obtain ⟨v, hv⟩ := hq1
  have hpe : p = F * u + 1 := by have := hp.two_le; omega
  have hqe : q = F * v + 1 := by have := hq.two_le; omega
  have hNe : N = (F * u + 1) * (F * v + 1) := by rw [hy, hz, hpe, hqe]
  have hR : R = F * (u * v) + (u + v) := by
    have h2 : F * R = F * (F * (u * v) + (u + v)) := by
      rw [← hFR, hNe]
      have : (F * u + 1) * (F * v + 1) = F * (F * (u * v) + (u + v)) + 1 := by ring
      omega
    exact Nat.eq_of_mul_eq_mul_left hF h2
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, mul_zero] at hpe; omega
    · exact h
  have hv1 : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · rw [h, mul_zero] at hqe; omega
    · exact h
  have huv : u * v < F := by
    by_contra hc
    have : F ^ 3 ≤ N := by
      rw [hNe]
      calc F ^ 3 = F * F * F := by ring
        _ ≤ F * F * (u * v) := Nat.mul_le_mul_left _ (by omega)
        _ = (F * u) * (F * v) := by ring
        _ ≤ (F * u + 1) * (F * v + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    omega
  have hsum : u + v < F := by
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
    obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
    have e : (u' + 1) * (v' + 1) + 1 = u' * v' + (u' + 1 + (v' + 1)) := by ring
    have h2 : u' + 1 + (v' + 1) ≤ (u' + 1) * (v' + 1) + 1 := by
      rw [e]; exact Nat.le_add_left _ _
    rcases Nat.lt_or_ge (u' + 1 + (v' + 1)) F with h | h
    · exact h
    · have hEq : u' + 1 + (v' + 1) = F := by omega
      have : R % F = 0 := by rw [hR, hEq]; simp
      omega
  have hc1' : R % F = u + v := by
    rw [hR, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hsum
  have hc2' : R / F = u * v := by
    rw [hR, Nat.mul_add_div hF, Nat.div_eq_of_lt hsum, add_zero]
  rw [hc1', hc2'] at hd
  -- (u + v) ^ 2 - 4 u v is the square of the gap between u and v
  obtain ⟨m, M, w, hmM, hsq⟩ : ∃ m M w : ℕ, M = m + w ∧
      (u + v) ^ 2 = 4 * (u * v) + w ^ 2 := by
    rcases Nat.le_total u v with h | h
    · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨u, u + w, w, rfl, by ring⟩
    · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨v, v + w, w, rfl, by ring⟩
  have hsub : (u + v) ^ 2 - 4 * (u * v) = w ^ 2 := by
    rw [hsq]; exact Nat.add_sub_cancel_left _ _
  rcases hd with hd | ⟨h1, h2⟩
  · rw [hsq] at hd; omega
  · rw [hsub] at h1 h2
    have := (Nat.pow_lt_pow_iff_left (by norm_num : (2 : ℕ) ≠ 0)).mp h1
    have := (Nat.pow_lt_pow_iff_left (by norm_num : (2 : ℕ) ≠ 0)).mp h2
    omega

-- The kernel-checkable forms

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

/-- The Brillhart–Lehmer–Selfridge test as one Boolean (`s` is an integer square root witness). -/
noncomputable def blsB (N R a k s : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.blt 1 N && Nat.beq (N - 1) (fprod fs * R) && Nat.blt N (fprod fs ^ 3) &&
    Nat.blt (N - 1) (2 ^ k) && Nat.beq (pm k a (N - 1) N) 1 &&
    fs.all (fun p => Nat.beq (Nat.gcd (pm k a ((N - 1) / p.1) N + N - 1) N) 1) &&
    Nat.blt 0 (R % fprod fs) &&
    (Nat.blt ((R % fprod fs) ^ 2) (4 * (R / fprod fs)) ||
      (Nat.blt (s ^ 2) ((R % fprod fs) ^ 2 - 4 * (R / fprod fs)) &&
        Nat.blt ((R % fprod fs) ^ 2 - 4 * (R / fprod fs)) ((s + 1) ^ 2)))

theorem bls_of (N R a k s : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : blsB N R a k s fs = true) : N.Prime := by
  simp only [blsB, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, hFR⟩, hcube⟩, hk⟩, ha⟩, hg⟩, hc1⟩, hd⟩ := h
  refine bls N R a s fs hfs h1 hFR hcube ?_ ?_ hc1 hd
  · rw [← pm_eq k _ _ _ hk]; exact ha
  · intro p hp
    have := hg p hp
    rw [← pm_eq k _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hk)]
    exact this

end PocklingtonBlocks
namespace PocklingtonBlocks

-- Certificates with the cofactor R = (N - 1) / F computed by the kernel
theorem pk (N a k : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : pockB N ((N - 1) / fprod fs) a k fs = true) : N.Prime := pock_of N _ a k fs hfs h

theorem bk (N a k s : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : blsB N ((N - 1) / fprod fs) a k s fs = true) : N.Prime := bls_of N _ a k s fs hfs h
end PocklingtonBlocks

namespace NpnCertificates

open PocklingtonBlocks

set_option maxRecDepth 100000

private theorem q0 : Nat.Prime 2 := by norm_num

private theorem q1 : Nat.Prime 3 := by norm_num

private theorem q2 : Nat.Prime 5 := by norm_num

private theorem q3 : Nat.Prime 7 := by norm_num

private theorem q4 : Nat.Prime 11 := by norm_num

private theorem q5 : Nat.Prime 13 := by norm_num

private theorem q6 : Nat.Prime 17 := by norm_num

private theorem q7 : Nat.Prime 19 := by norm_num

private theorem q8 : Nat.Prime 23 := by norm_num

private theorem q9 : Nat.Prime 37 := by norm_num

private theorem q10 : Nat.Prime 41 := by norm_num

private theorem q11 : Nat.Prime 61 := by norm_num

private theorem q12 : Nat.Prime 67 := by norm_num

private theorem q13 : Nat.Prime 71 := by norm_num

private theorem q14 : Nat.Prime 73 := by norm_num

private theorem q15 : Nat.Prime 89 := by norm_num

private theorem q16 : Nat.Prime 97 := by norm_num

private theorem q17 : Nat.Prime 103 := by norm_num

private theorem q18 : Nat.Prime 107 := by norm_num

private theorem q19 : Nat.Prime 109 := by norm_num

private theorem q20 : Nat.Prime 127 := by norm_num

private theorem q21 : Nat.Prime 139 := by norm_num

private theorem q22 : Nat.Prime 149 := by norm_num

private theorem q23 : Nat.Prime 167 := by norm_num

private theorem q24 : Nat.Prime 181 := by norm_num

private theorem q25 : Nat.Prime 199 := by norm_num

private theorem q26 : Nat.Prime 211 := by norm_num

private theorem q27 : Nat.Prime 229 := by norm_num

private theorem q28 : Nat.Prime 257 := by norm_num

private theorem q29 : Nat.Prime 337 := by norm_num

private theorem q30 : Nat.Prime 347 := by norm_num

private theorem q31 : Nat.Prime 367 := by norm_num

private theorem q32 : Nat.Prime 379 := by norm_num

private theorem q33 : Nat.Prime 383 := by norm_num

private theorem q34 : Nat.Prime 419 := by norm_num

private theorem q35 : Nat.Prime 463 := by norm_num

private theorem q36 : Nat.Prime 571 := by norm_num

private theorem q37 : Nat.Prime 619 := by norm_num

private theorem q38 : Nat.Prime 653 := by norm_num

private theorem q39 : Nat.Prime 661 := by norm_num

private theorem q40 : Nat.Prime 673 := by norm_num

private theorem q41 : Nat.Prime 733 := by norm_num

private theorem q42 : Nat.Prime 839 := by norm_num

private theorem q43 : Nat.Prime 971 := by norm_num

private theorem q44 : Nat.Prime 1021 := by norm_num

private theorem q45 : Nat.Prime 1123 := by norm_num

private theorem q46 : Nat.Prime 1129 := by norm_num

private theorem q47 : Nat.Prime 1489 := by norm_num

private theorem q48 : Nat.Prime 1823 := by norm_num

private theorem q49 : Nat.Prime 1901 := by norm_num

private theorem q50 : Nat.Prime 2063 := by norm_num

private theorem q51 : Nat.Prime 2239 := by norm_num

private theorem q52 : Nat.Prime 2339 := by norm_num

private theorem q53 : Nat.Prime 2671 := by norm_num

private theorem q54 : Nat.Prime 2999 := by norm_num

private theorem q55 : Nat.Prime 3389 := by norm_num

private theorem q56 : Nat.Prime 3739 := by norm_num

private theorem q57 : Nat.Prime 4013 := by norm_num

private theorem q58 : Nat.Prime 4111 := by norm_num

private theorem q59 : Nat.Prime 4483 := by norm_num

private theorem q60 : Nat.Prime 4691 := by norm_num

private theorem q61 : Nat.Prime 4759 := by norm_num

private theorem q62 : Nat.Prime 5443 := by norm_num

private theorem q63 : Nat.Prime 5501 := by norm_num

private theorem q64 : Nat.Prime 5651 := by norm_num

private theorem q65 : Nat.Prime 5701 := by norm_num

private theorem q66 : Nat.Prime 5737 := by norm_num

private theorem q67 : Nat.Prime 5779 := by norm_num

private theorem q68 : Nat.Prime 6301 := by norm_num

private theorem q69 : Nat.Prime 7351 := by norm_num

private theorem q70 : Nat.Prime 7411 := by norm_num

private theorem q71 : Nat.Prime 7723 := by norm_num

private theorem q72 : Nat.Prime 9533 := by norm_num

private theorem q73 : Nat.Prime 10597 := by norm_num

private theorem q74 : Nat.Prime 11059 := by norm_num

private theorem q75 : Nat.Prime 11117 := by norm_num

private theorem q76 : Nat.Prime 11831 := by norm_num

private theorem q77 : Nat.Prime 12659 := by norm_num

private theorem q78 : Nat.Prime 12689 := by norm_num

private theorem q79 : Nat.Prime 12703 := by norm_num

private theorem q80 : Nat.Prime 13751 := by norm_num

private theorem q81 : Nat.Prime 14281 := by norm_num

private theorem q82 : Nat.Prime 15467 := by norm_num

private theorem q83 : Nat.Prime 16759 := by norm_num

private theorem q84 : Nat.Prime 18059 := by norm_num

private theorem q85 : Nat.Prime 18793 := by norm_num

private theorem q86 : Nat.Prime 20753 := by norm_num

private theorem q87 : Nat.Prime 22993 := by norm_num

private theorem q88 : Nat.Prime 25037 := by norm_num

private theorem q89 : Nat.Prime 26107 := by norm_num

private theorem q90 : Nat.Prime 28393 := by norm_num

private theorem q91 : Nat.Prime 31387 := by norm_num

private theorem q93 : Nat.Prime 48733 := by norm_num

private theorem q94 : Nat.Prime 61681 :=
  pk _ 3 16 [(257,1)] ⟨q28, trivial⟩ (by decide +kernel)

private theorem q95 : Nat.Prime 76837 :=
  pk _ 2 17 [(337,1)] ⟨q29, trivial⟩ (by decide +kernel)

private theorem q96 : Nat.Prime 78031 :=
  pk _ 2 17 [(17,2)] ⟨q6, trivial⟩ (by decide +kernel)

private theorem q97 : Nat.Prime 98101 :=
  bk _ 2 17 27 [(109,1)] ⟨q19, trivial⟩ (by decide +kernel)

private theorem q98 : Nat.Prime 100393 :=
  bk _ 2 17 59 [(89,1)] ⟨q15, trivial⟩ (by decide +kernel)

private theorem q99 : Nat.Prime 110969 :=
  bk _ 2 17 76 [(97,1)] ⟨q16, trivial⟩ (by decide +kernel)

private theorem q100 : Nat.Prime 120391 :=
  pk _ 2 17 [(4013,1)] ⟨q57, trivial⟩ (by decide +kernel)

private theorem q101 : Nat.Prime 121001 :=
  bk _ 2 17 92 [(5,3)] ⟨q2, trivial⟩ (by decide +kernel)

private theorem q102 : Nat.Prime 121553 :=
  bk _ 2 17 65 [(107,1)] ⟨q18, trivial⟩ (by decide +kernel)

private theorem q103 : Nat.Prime 169553 :=
  pk _ 2 18 [(10597,1)] ⟨q73, trivial⟩ (by decide +kernel)

private theorem q104 : Nat.Prime 194933 :=
  pk _ 2 18 [(48733,1)] ⟨q93, trivial⟩ (by decide +kernel)

private theorem q105 : Nat.Prime 201907 :=
  pk _ 2 18 [(3739,1)] ⟨q56, trivial⟩ (by decide +kernel)

private theorem q106 : Nat.Prime 212669 :=
  pk _ 2 18 [(673,1)] ⟨q40, trivial⟩ (by decide +kernel)

private theorem q107 : Nat.Prime 230453 :=
  pk _ 2 18 [(3389,1)] ⟨q55, trivial⟩ (by decide +kernel)

private theorem q108 : Nat.Prime 413923 :=
  bk _ 2 19 430 [(463,1)] ⟨q35, trivial⟩ (by decide +kernel)

private theorem q109 : Nat.Prime 468187 :=
  pk _ 2 19 [(78031,1)] ⟨q96, trivial⟩ (by decide +kernel)

private theorem q110 : Nat.Prime 519349 :=
  bk _ 2 19 206 [(383,1)] ⟨q33, trivial⟩ (by decide +kernel)

private theorem q111 : Nat.Prime 530693 :=
  pk _ 2 20 [(733,1)] ⟨q41, trivial⟩ (by decide +kernel)

private theorem q112 : Nat.Prime 696763 :=
  pk _ 2 20 [(3,4), (23,1)] ⟨q1, q8, trivial⟩ (by decide +kernel)

private theorem q113 : Nat.Prime 761441 :=
  pk _ 2 20 [(4759,1)] ⟨q61, trivial⟩ (by decide +kernel)

private theorem q114 : Nat.Prime 1134031 :=
  bk _ 2 21 153 [(367,1)] ⟨q31, trivial⟩ (by decide +kernel)

private theorem q115 : Nat.Prime 1457959 :=
  pk _ 2 21 [(5651,1)] ⟨q64, trivial⟩ (by decide +kernel)

private theorem q116 : Nat.Prime 2417999 :=
  bk _ 2 22 364 [(839,1)] ⟨q42, trivial⟩ (by decide +kernel)

private theorem q117 : Nat.Prime 2765437 :=
  pk _ 2 22 [(230453,1)] ⟨q107, trivial⟩ (by decide +kernel)

private theorem q118 : Nat.Prime 2962207 :=
  pk _ 2 22 [(12659,1)] ⟨q77, trivial⟩ (by decide +kernel)

private theorem q119 : Nat.Prime 3475187 :=
  bk _ 2 22 332 [(419,1)] ⟨q34, trivial⟩ (by decide +kernel)

private theorem q120 : Nat.Prime 4607167 :=
  pk _ 2 23 [(20753,1)] ⟨q86, trivial⟩ (by decide +kernel)

private theorem q121 : Nat.Prime 6459863 :=
  pk _ 2 23 [(5737,1)] ⟨q66, trivial⟩ (by decide +kernel)

private theorem q122 : Nat.Prime 8207369 :=
  bk _ 2 23 1044 [(1489,1)] ⟨q47, trivial⟩ (by decide +kernel)

private theorem q123 : Nat.Prime 8577053 :=
  pk _ 2 24 [(194933,1)] ⟨q104, trivial⟩ (by decide +kernel)

private theorem q124 : Nat.Prime 9724241 :=
  pk _ 2 24 [(121553,1)] ⟨q102, trivial⟩ (by decide +kernel)

private theorem q125 : Nat.Prime 9753949 :=
  pk _ 2 24 [(6301,1)] ⟨q68, trivial⟩ (by decide +kernel)

private theorem q126 : Nat.Prime 10593551 :=
  pk _ 2 24 [(11,2), (103,1)] ⟨q4, q17, trivial⟩ (by decide +kernel)

private theorem q127 : Nat.Prime 10835701 :=
  bk _ 2 24 1897 [(1901,1)] ⟨q49, trivial⟩ (by decide +kernel)

private theorem q128 : Nat.Prime 24493501 :=
  pk _ 2 25 [(5443,1)] ⟨q62, trivial⟩ (by decide +kernel)

private theorem q129 : Nat.Prime 25771103 :=
  bk _ 2 25 1661 [(2339,1)] ⟨q52, trivial⟩ (by decide +kernel)

private theorem q130 : Nat.Prime 26760529 :=
  bk _ 2 25 756 [(2239,1)] ⟨q51, trivial⟩ (by decide +kernel)

private theorem q131 : Nat.Prime 30720259 :=
  pk _ 2 25 [(100393,1)] ⟨q98, trivial⟩ (by decide +kernel)

private theorem q132 : Nat.Prime 45145549 :=
  bk _ 2 26 2032 [(5779,1)] ⟨q67, trivial⟩ (by decide +kernel)

private theorem q133 : Nat.Prime 66818501 :=
  bk _ 2 26 1103 [(1123,1)] ⟨q45, trivial⟩ (by decide +kernel)

private theorem q134 : Nat.Prime 107259517 :=
  bk _ 2 27 166 [(1129,1)] ⟨q46, trivial⟩ (by decide +kernel)

private theorem q135 : Nat.Prime 114950951 :=
  pk _ 2 27 [(121001,1)] ⟨q101, trivial⟩ (by decide +kernel)

private theorem q136 : Nat.Prime 147389551 :=
  bk _ 2 28 637 [(1823,1)] ⟨q48, trivial⟩ (by decide +kernel)

private theorem q137 : Nat.Prime 190183351 :=
  bk _ 2 28 883 [(9533,1)] ⟨q72, trivial⟩ (by decide +kernel)

private theorem q138 : Nat.Prime 194484821 :=
  pk _ 2 28 [(9724241,1)] ⟨q124, trivial⟩ (by decide +kernel)

private theorem q139 : Nat.Prime 233273441 :=
  pk _ 2 28 [(1457959,1)] ⟨q115, trivial⟩ (by decide +kernel)

private theorem q140 : Nat.Prime 306668699 :=
  pk _ 2 29 [(212669,1)] ⟨q106, trivial⟩ (by decide +kernel)

private theorem q141 : Nat.Prime 354414271 :=
  pk _ 2 29 [(379,1), (73,1)] ⟨q32, q14, trivial⟩ (by decide +kernel)

private theorem q142 : Nat.Prime 388969643 :=
  pk _ 2 29 [(194484821,1)] ⟨q138, trivial⟩ (by decide +kernel)

private theorem q143 : Nat.Prime 393953713 :=
  pk _ 2 29 [(8207369,1)] ⟨q122, trivial⟩ (by decide +kernel)

private theorem q144 : Nat.Prime 407865361 :=
  bk _ 2 29 14278 [(14281,1)] ⟨q81, trivial⟩ (by decide +kernel)

private theorem q145 : Nat.Prime 422113121 :=
  bk _ 2 29 681 [(971,1)] ⟨q43, trivial⟩ (by decide +kernel)

private theorem q146 : Nat.Prime 426395657 :=
  pk _ 2 29 [(1134031,1)] ⟨q114, trivial⟩ (by decide +kernel)

private theorem q149 : Nat.Prime 703443989 :=
  pk _ 2 30 [(201907,1)] ⟨q105, trivial⟩ (by decide +kernel)

private theorem q150 : Nat.Prime 813630997 :=
  bk _ 2 30 6485 [(11117,1)] ⟨q75, trivial⟩ (by decide +kernel)

private theorem q151 : Nat.Prime 1009278649 :=
  pk _ 2 30 [(347,1), (199,1)] ⟨q30, q25, trivial⟩ (by decide +kernel)

private theorem q152 : Nat.Prime 1956134399 :=
  pk _ 2 31 [(530693,1)] ⟨q111, trivial⟩ (by decide +kernel)

private theorem q153 : Nat.Prime 4534823827 :=
  pk _ 2 33 [(6459863,1)] ⟨q121, trivial⟩ (by decide +kernel)

private theorem q154 : Nat.Prime 4562284561 :=
  bk _ 3 33 18666 [(257,1), (229,1)] ⟨q28, q27, trivial⟩ (by decide +kernel)

private theorem q155 : Nat.Prime 5598048077 :=
  pk _ 2 33 [(45145549,1)] ⟨q132, trivial⟩ (by decide +kernel)

private theorem q156 : Nat.Prime 10879733611 :=
  bk _ 2 34 10597 [(11059,1)] ⟨q74, trivial⟩ (by decide +kernel)

private theorem q158 : Nat.Prime 15165689729 :=
  pk _ 2 34 [(2417999,1)] ⟨q116, trivial⟩ (by decide +kernel)

private theorem q159 : Nat.Prime 17615988547 :=
  bk _ 2 35 1422 [(4111,1)] ⟨q58, trivial⟩ (by decide +kernel)

private theorem q160 : Nat.Prime 19898946827 :=
  bk _ 2 35 44894 [(120391,1)] ⟨q100, trivial⟩ (by decide +kernel)

private theorem q161 : Nat.Prime 21967944007 :=
  bk _ 2 35 6033 [(26107,1)] ⟨q89, trivial⟩ (by decide +kernel)

private theorem q162 : Nat.Prime 25449990509 :=
  pk _ 2 35 [(4607167,1)] ⟨q120, trivial⟩ (by decide +kernel)

private theorem q163 : Nat.Prime 67778000891 :=
  pk _ 2 36 [(25771103,1)] ⟨q129, trivial⟩ (by decide +kernel)

private theorem q164 : Nat.Prime 72365011709 :=
  bk _ 2 37 5610 [(12689,1)] ⟨q78, trivial⟩ (by decide +kernel)

private theorem q165 : Nat.Prime 73791299731 :=
  bk _ 2 37 17960 [(25037,1)] ⟨q88, trivial⟩ (by decide +kernel)

private theorem q166 : Nat.Prime 86069913557 :=
  pk _ 2 37 [(1956134399,1)] ⟨q152, trivial⟩ (by decide +kernel)

private theorem q167 : Nat.Prime 276815808523 :=
  pk _ 2 39 [(8577053,1)] ⟨q123, trivial⟩ (by decide +kernel)

private theorem q168 : Nat.Prime 718571572513 :=
  pk _ 2 40 [(393953713,1)] ⟨q143, trivial⟩ (by decide +kernel)

private theorem q169 : Nat.Prime 1119799582397 :=
  pk _ 2 41 [(25449990509,1)] ⟨q162, trivial⟩ (by decide +kernel)

private theorem q170 : Nat.Prime 2592375952541 :=
  pk _ 2 42 [(2765437,1)] ⟨q117, trivial⟩ (by decide +kernel)

private theorem q171 : Nat.Prime 3336196343243 :=
  pk _ 2 42 [(190183351,1)] ⟨q137, trivial⟩ (by decide +kernel)

private theorem q172 : Nat.Prime 4505774092759 :=
  bk _ 2 43 974419 [(2063,1), (619,1)] ⟨q50, q37, trivial⟩ (by decide +kernel)

private theorem q173 : Nat.Prime 8277961880033 :=
  pk _ 2 43 [(19898946827,1)] ⟨q160, trivial⟩ (by decide +kernel)

private theorem q174 : Nat.Prime 23161037562937 :=
  bk _ 2 45 28390 [(28393,1), (13,2)] ⟨q90, q5, trivial⟩ (by decide +kernel)

private theorem q175 : Nat.Prime 29078814248401 :=
  bk _ 2 45 84716 [(169553,1)] ⟨q103, trivial⟩ (by decide +kernel)

private theorem q176 : Nat.Prime 83453928392371 :=
  pk _ 2 47 [(354414271,1)] ⟨q141, trivial⟩ (by decide +kernel)

private theorem q177 : Nat.Prime 90920746649833 :=
  bk _ 2 47 276993 [(413923,1)] ⟨q108, trivial⟩ (by decide +kernel)

private theorem q178 : Nat.Prime 91396774094053 :=
  pk _ 2 47 [(22993,1), (2999,1)] ⟨q87, q54, trivial⟩ (by decide +kernel)

private theorem q179 : Nat.Prime 119154128293969 :=
  pk _ 2 47 [(21967944007,1)] ⟨q161, trivial⟩ (by decide +kernel)

private theorem q180 : Nat.Prime 264914268186173 :=
  pk _ 2 48 [(15165689729,1)] ⟨q158, trivial⟩ (by decide +kernel)

private theorem q181 : Nat.Prime 289917493481383 :=
  pk _ 2 49 [(426395657,1)] ⟨q146, trivial⟩ (by decide +kernel)

private theorem q182 : Nat.Prime 439181492143369 :=
  pk _ 2 49 [(30720259,1)] ⟨q131, trivial⟩ (by decide +kernel)

private theorem q183 : Nat.Prime 476616513175877 :=
  pk _ 2 49 [(119154128293969,1)] ⟨q179, trivial⟩ (by decide +kernel)

private theorem q184 : Nat.Prime 1835986424632163 :=
  pk _ 2 51 [(83453928392371,1)] ⟨q176, trivial⟩ (by decide +kernel)

private theorem q185 : Nat.Prime 37456015366356497 :=
  pk _ 2 56 [(388969643,1)] ⟨q142, trivial⟩ (by decide +kernel)

private theorem q186 : Nat.Prime 44647293996132983 :=
  pk _ 2 56 [(289917493481383,1)] ⟨q181, trivial⟩ (by decide +kernel)

private theorem q187 : Nat.Prime 372528712156901609 :=
  pk _ 2 59 [(72365011709,1)] ⟨q164, trivial⟩ (by decide +kernel)

private theorem q188 : Nat.Prime 8068069870011031967 :=
  bk _ 2 63 300028555 [(31387,1), (12703,1)] ⟨q91, q79, trivial⟩ (by decide +kernel)

private theorem q190 : Nat.Prime 99313663609727355559 :=
  pk _ 2 67 [(67778000891,1)] ⟨q163, trivial⟩ (by decide +kernel)

private theorem q191 : Nat.Prime 1509464649308412125723 :=
  pk _ 2 71 [(276815808523,1)] ⟨q167, trivial⟩ (by decide +kernel)

private theorem q192 : Nat.Prime 1937354615689410236617 :=
  pk _ 2 71 [(476616513175877,1)] ⟨q183, trivial⟩ (by decide +kernel)

private theorem q194 : Nat.Prime 249633030700125412842907 :=
  pk _ 2 78 [(37456015366356497,1)] ⟨q185, trivial⟩ (by decide +kernel)

private theorem q195 : Nat.Prime 261611598251696810505397 :=
  bk _ 2 78 3308171627 [(73791299731,1)] ⟨q165, trivial⟩ (by decide +kernel)

private theorem q196 : Nat.Prime 955531197001688112837289 :=
  pk _ 2 80 [(3336196343243,1)] ⟨q171, trivial⟩ (by decide +kernel)

private theorem q197 : Nat.Prime 1134142902250692949303651 :=
  bk _ 2 80 2774790819 [(5598048077,1)] ⟨q155, trivial⟩ (by decide +kernel)

private theorem q198 : Nat.Prime 4803378460849459680406337 :=
  pk _ 2 82 [(439181492143369,1)] ⟨q182, trivial⟩ (by decide +kernel)

private theorem q199 : Nat.Prime 28665935910050643385118671 :=
  pk _ 2 85 [(955531197001688112837289,1)] ⟨q196, trivial⟩ (by decide +kernel)

private theorem q200 : Nat.Prime 90053327059682915439872099 :=
  pk _ 2 87 [(8068069870011031967,1)] ⟨q188, trivial⟩ (by decide +kernel)

private theorem q201 : Nat.Prime 243275895251287900821668929 :=
  pk _ 2 88 [(1835986424632163,1)] ⟨q184, trivial⟩ (by decide +kernel)

private theorem q202 : Nat.Prime 17722145082480449080477669201 :=
  pk _ 2 94 [(1937354615689410236617,1)] ⟨q192, trivial⟩ (by decide +kernel)

private theorem q203 : Nat.Prime 22625739370536566918429718853 :=
  pk _ 2 95 [(249633030700125412842907,1)] ⟨q194, trivial⟩ (by decide +kernel)

private theorem q204 : Nat.Prime 1678396548963397344042168838831 :=
  bk _ 2 101 2684935686240 [(8277961880033,1)] ⟨q173, trivial⟩ (by decide +kernel)

private theorem q205 : Nat.Prime 6137721252639798996347163766409 :=
  pk _ 2 103 [(703443989,1), (114950951,1)] ⟨q149, q135, trivial⟩ (by decide +kernel)

private theorem q206 : Nat.Prime 15867262471376342923624370757649 :=
  pk _ 2 104 [(261611598251696810505397,1)] ⟨q195, trivial⟩ (by decide +kernel)

private theorem q207 : Nat.Prime 191513038469470910821024761617801 :=
  pk _ 2 108 [(1509464649308412125723,1)] ⟨q191, trivial⟩ (by decide +kernel)

private theorem q208 : Nat.Prime 233665145444456801332744068760357 :=
  bk _ 2 108 51106824452735 [(91396774094053,1)] ⟨q178, trivial⟩ (by decide +kernel)

private theorem q209 : Nat.Prime 3332125118989032013961117859106291 :=
  pk _ 2 112 [(15867262471376342923624370757649,1)] ⟨q206, trivial⟩ (by decide +kernel)

private theorem q210 : Nat.Prime 199628772675676119638729339919331279 :=
  bk _ 2 118 149948097617119 [(264914268186173,1)] ⟨q180, trivial⟩ (by decide +kernel)

private theorem q211 : Nat.Prime 387742461270383230663187195319320651 :=
  pk _ 2 119 [(99313663609727355559,1)] ⟨q190, trivial⟩ (by decide +kernel)

private theorem q212 : Nat.Prime 798515090702704478554917359677325117 :=
  pk _ 2 120 [(199628772675676119638729339919331279,1)] ⟨q210, trivial⟩ (by decide +kernel)

private theorem q213 : Nat.Prime 71993895320877025693643912463850523347 :=
  pk _ 2 126 [(3332125118989032013961117859106291,1)] ⟨q209, trivial⟩ (by decide +kernel)

private theorem q214 : Nat.Prime 159507359494189904748456847233641349001 :=
  bk _ 2 127 281406273023760 [(4562284561,1), (61681,1)] ⟨q154, q94, trivial⟩ (by decide +kernel)

private theorem q215 : Nat.Prime 370511002086054878049481654890278854289 :=
  pk _ 2 129 [(798515090702704478554917359677325117,1)] ⟨q212, trivial⟩ (by decide +kernel)

private theorem q216 : Nat.Prime 1965655241310662137662401432882850950533 :=
  pk _ 2 131 [(6137721252639798996347163766409,1)] ⟨q205, trivial⟩ (by decide +kernel)

private theorem q217 : Nat.Prime 11950986623265586265144889468999186875603 :=
  pk _ 2 134 [(71993895320877025693643912463850523347,1)] ⟨q213, trivial⟩ (by decide +kernel)

private theorem q218 : Nat.Prime 657963613143978114351038573370932940163603 :=
  pk _ 2 139 [(233665145444456801332744068760357,1)] ⟨q208, trivial⟩ (by decide +kernel)

private theorem q219 : Nat.Prime 165762457404808284682994451270206332659418661 :=
  pk _ 2 147 [(1678396548963397344042168838831,1)] ⟨q204, trivial⟩ (by decide +kernel)

private theorem q220 : Nat.Prime 313773547408999187998581573806964165012605597128587483007 :=
  pk _ 2 188 [(387742461270383230663187195319320651,1)] ⟨q211, trivial⟩ (by decide +kernel)

private theorem q221 : Nat.Prime 14991313336977164584899187208632423974778194200183279640207455999 :=
  pk _ 2 214 [(11950986623265586265144889468999186875603,1)] ⟨q217, trivial⟩ (by decide +kernel)

private theorem q222 : Nat.Prime 15294714358932902701938272896918448860337191624265883752943766871335888470219203 :=
  pk _ 2 264 [(313773547408999187998581573806964165012605597128587483007,1)] ⟨q220, trivial⟩ (by decide +kernel)

private theorem q223 : Nat.Prime 2347553315955328436843371878109872691686217847100115841685720858144918814257802757 :=
  pk _ 2 271 [(243275895251287900821668929,1), (28665935910050643385118671,1)] ⟨q201, q199, trivial⟩ (by decide +kernel)

private theorem q224 : Nat.Prime 16165913595104540440740549549962883620664301588125317753867608866295673915265366443884897 :=
  bk _ 2 294 28141858443639710761182423479520853485 [(90920746649833,1), (29078814248401,1), (10879733611,1)] ⟨q177, q175, q156, trivial⟩ (by decide +kernel)

private theorem q226 : Nat.Prime 6469541171793403638998515915312394541117919235204646194348631656148705215628200828854688990278852593697302604898673594061685761 :=
  bk _ 2 422 11706728013646993087953567182427243201556321837 [(4803378460849459680406337,1), (23161037562937,1), (407865361,1)] ⟨q198, q174, q144, trivial⟩ (by decide +kernel)

private theorem q227 : Nat.Prime 95586085737628353034426908039446233338581084017602148690355459318268832207706780796502386140778402026644701368695221069248236610340591416243675560738289740471082297822353441 :=
  bk _ 2 575 15294714358932902701938272896918448860337191624265883752943766871335888053983914 [(15294714358932902701938272896918448860337191624265883752943766871335888470219203,1)] ⟨q222, trivial⟩ (by decide +kernel)

private theorem q228 : Nat.Prime 58062682708638038194041447191299173273947354902706112918882254339606710286541386448838763634961506115115369289039140940643547706844746961152765163379942661068276280110969575522487025924326761 :=
  bk _ 2 634 14582156751087883092116736599103243682173133648287605635419793920 [(22625739370536566918429718853,1), (17615988547,1), (9753949,1), (2962207,1), (110969,1), (11831,1), (7411,1)] ⟨q203, q159, q125, q118, q99, q76, q70, trivial⟩ (by decide +kernel)

private theorem q229 : Nat.Prime 546437812390761808691063112221323759971538213997819929315277501665845430937110873284254207267058599632740579665114817144633646688696951076281636423168804123125390233271070848023792048462394022903523956117105380313477745063435948301790401 :=
  bk _ 2 787 74555678037090401690534761773137817985603285710748569493709876815804598995922968 [(4534823827,1), (1009278649,1), (813630997,1), (26760529,1), (24493501,1), (696763,1), (519349,1), (18793,1), (7723,1), (7351,1), (4483,1), (3,7), (653,1), (181,1), (127,1)] ⟨q153, q151, q150, q130, q128, q112, q110, q85, q71, q69, q59, q1, q38, q24, q20, trivial⟩ (by decide +kernel)

private theorem q230 : Nat.Prime 45099821054406089114114912551249851609895276365549556609560986827542477896666304223401938538320578133645398656553194453852422739650151619894463383133095373307290194699199447704327816075718763555261532583384657790108970533405580287345027504784887188161 :=
  bk _ 2 833 712799041877692759658053510738 [(370511002086054878049481654890278854289,1), (191513038469470910821024761617801,1), (90053327059682915439872099,1)] ⟨q215, q207, q200, trivial⟩ (by decide +kernel)

private theorem q231 : Nat.Prime 9451927189768082218975185669152128203722200770980637714390204061258302278161323064519602797875108491645476943659136563547556148360010025329059635592607972215725805256506450129660107907473230449970684275414437671440511907972221734030507102559174303878188499756119276977154580499979637803633973962885099869668645640221663315203912666657245316344314740462671532049753672922505512001 :=
  bk _ 7 1259 15418362904153674291686159487853158972015357087911781532078700437192524622479257463101557791089850990665639239435683224250771768 [(372528712156901609,1), (2592375952541,1), (1119799582397,1), (86069913557,1), (422113121,1), (147389551,1), (66818501,1), (10593551,1), (3475187,1), (761441,1), (11,4), (13751,1), (5501,1), (661,1), (571,1), (463,1), (167,1), (5,3), (89,1), (67,1), (2,6)] ⟨q187, q170, q169, q166, q145, q136, q133, q126, q119, q113, q4, q80, q63, q39, q36, q35, q23, q2, q15, q12, q0, trivial⟩ (by decide +kernel)

private theorem q232 : Nat.Prime 17191886124162622835683382032376992412045868971218108880846872229821776295483726004668961456608493066327705547976059639892642094812150913412989509584416710904483911243640043410701254783803700174549824462284231767749901004219179393197942690180952493696431287934112051126787318518053419751299261186163955425127476909053738671128013536125918069477216648492888682474963370298370968301070755464471475113807401087378529822072051964337201 :=
  bk _ 2 1430 128865468045390107112946383319825183035987421340215817597070183303522480840180214625985834860163665591798436095898013339261079665088474101981159942 [(14991313336977164584899187208632423974778194200183279640207455999,1), (657963613143978114351038573370932940163603,1), (4505774092759,1), (718571572513,1), (10835701,1), (76837,1), (16759,1)] ⟨q221, q218, q172, q168, q127, q95, q83, trivial⟩ (by decide +kernel)

private theorem q233 : Nat.Prime 8106404666337704519583960717565964182271911551639942699053742611963169127615521898153698107614658633209059642055076552115599685580368010926331306993390320487607845436147561197673268854108440939469662037393481544529225616452168770534924035199542895785035982173337057608551548510061252471070071537565605543107563198268089762482251954039325270784005013060496324927698544466728462402795438726517547185036831568517261978657415784154964707271151131 :=
  bk _ 2 1468 174072967962755787208123953919459694683418753768420846352320162924313944709276873237136594979386106343186473700790739675569479357001846013306448186 [(1965655241310662137662401432882850950533,1), (17722145082480449080477669201,1), (44647293996132983,1), (306668699,1), (233273441,1), (107259517,1), (468187,1), (98101,1), (4691,1), (1021,1), (7,3), (211,1), (181,1), (127,1), (73,1), (71,1), (61,1), (41,1), (37,1), (19,1), (11,1), (5,1)] ⟨q216, q202, q186, q140, q139, q134, q109, q97, q60, q44, q3, q26, q24, q20, q14, q13, q11, q10, q9, q7, q4, q2, trivial⟩ (by decide +kernel)

private theorem q234 : Nat.Prime 5166279891931392897856187763994575679602223566893455673152899222466044808008095174097898575798175708942889259648335524178998198028839326323894593898272580206720580864004938011331860038995776633265187930743995681406984378083020505669795436204517568336451280863036983594657323066858679218623086839849290012031955629180698355303432182755233554712290954981495215887540885156142734044643218297367437425894774214162295325859030333468777204551890973441 :=
  bk _ 2 1478 104536547690756753554734839584728275153255312091602982334303593453371971454 [(2347553315955328436843371878109872691686217847100115841685720858144918814257802757,1), (165762457404808284682994451270206332659418661,1), (1134142902250692949303651,1)] ⟨q223, q219, q197, trivial⟩ (by decide +kernel)

theorem case102 : ∃ p : ℕ, p.Prime ∧ Nat.Prime (102 * (p^102-1)+1) :=
  ⟨7, q3, q224⟩

theorem case104 : ∃ p : ℕ, p.Prime ∧ Nat.Prime (104 * (p^104-1)+1) :=
  ⟨18059, q84, q234⟩

theorem case105 : ∃ p : ℕ, p.Prime ∧ Nat.Prime (105 * (p^105-1)+1) :=
  ⟨15467, q82, q233⟩

theorem case106 : ∃ p : ℕ, p.Prime ∧ Nat.Prime (106 * (p^106-1)+1) :=
  ⟨41, q10, q227⟩

theorem case108 : ∃ p : ℕ, p.Prime ∧ Nat.Prime (108 * (p^108-1)+1) :=
  ⟨149, q22, q229⟩

theorem case110 : ∃ p : ℕ, p.Prime ∧ Nat.Prime (110 * (p^110-1)+1) :=
  ⟨2671, q53, q231⟩

theorem case112 : ∃ p : ℕ, p.Prime ∧ Nat.Prime (112 * (p^112-1)+1) :=
  ⟨13, q5, q226⟩

theorem case114 : ∃ p : ℕ, p.Prime ∧ Nat.Prime (114 * (p^114-1)+1) :=
  ⟨5701, q65, q232⟩

theorem case116 : ∃ p : ℕ, p.Prime ∧ Nat.Prime (116 * (p^116-1)+1) :=
  ⟨139, q21, q230⟩

theorem case117 : ∃ p : ℕ, p.Prime ∧ Nat.Prime (117 * (p^117-1)+1) :=
  ⟨41, q10, q228⟩

theorem case120 : ∃ p : ℕ, p.Prime ∧ Nat.Prime (120 * (p^120-1)+1) :=
  ⟨2, q0, q214⟩

end NpnCertificates

namespace NpnCandidates

private theorem sameXY (n a x q : ℕ) (hq : q.Prime) (h : Hex.ECPP.compactCheck n a x x q = true) : n.Prime := Hex.ECPP.compact_sound n a x x q hq h

private theorem base2267 : Nat.Prime 2267 := by norm_num

private theorem base107 : Nat.Prime 107 := by norm_num

private theorem base49484077 : Nat.Prime 49484077 := PocklingtonBlocks.pk _ 2 26 [(2267, 1), (107, 1)] ⟨base2267, base107, trivial⟩ (by decide +kernel)

private theorem base197936309 : Nat.Prime 197936309 := PocklingtonBlocks.pk _ 2 28 [(49484077, 1)] ⟨base49484077, trivial⟩ (by decide +kernel)

private theorem base709 : Nat.Prime 709 := by norm_num

private theorem base221209 : Nat.Prime 221209 := PocklingtonBlocks.pk _ 2 18 [(709, 1)] ⟨base709, trivial⟩ (by decide +kernel)

private theorem base2858566637334353167 : Nat.Prime 2858566637334353167 := PocklingtonBlocks.pk _ 2 62 [(197936309, 1), (221209, 1)] ⟨base197936309, base221209, trivial⟩ (by decide +kernel)

private theorem base65309 : Nat.Prime 65309 := by norm_num

private theorem base130619 : Nat.Prime 130619 := PocklingtonBlocks.pk _ 2 17 [(65309, 1)] ⟨base65309, trivial⟩ (by decide +kernel)

private theorem base3918571 : Nat.Prime 3918571 := PocklingtonBlocks.pk _ 2 22 [(130619, 1)] ⟨base130619, trivial⟩ (by decide +kernel)

private theorem base208420954349 : Nat.Prime 208420954349 := PocklingtonBlocks.pk _ 2 38 [(3918571, 1)] ⟨base3918571, trivial⟩ (by decide +kernel)

private theorem base416841908699 : Nat.Prime 416841908699 := PocklingtonBlocks.pk _ 2 39 [(208420954349, 1)] ⟨base208420954349, trivial⟩ (by decide +kernel)

private theorem base182231726791809846323 : Nat.Prime 182231726791809846323 := PocklingtonBlocks.pk _ 2 68 [(416841908699, 1)] ⟨base416841908699, trivial⟩ (by decide +kernel)

private theorem base34988491544027490494017 : Nat.Prime 34988491544027490494017 := PocklingtonBlocks.pk _ 2 75 [(182231726791809846323, 1)] ⟨base182231726791809846323, trivial⟩ (by decide +kernel)

private theorem base8971 : Nat.Prime 8971 := by norm_num

private theorem base773 : Nat.Prime 773 := by norm_num

private theorem base86793240829 : Nat.Prime 86793240829 := PocklingtonBlocks.pk _ 2 37 [(8971, 1), (773, 1)] ⟨base8971, base773, trivial⟩ (by decide +kernel)

private theorem base36877 : Nat.Prime 36877 := by norm_num

private theorem base19028533 : Nat.Prime 19028533 := PocklingtonBlocks.pk _ 2 25 [(36877, 1)] ⟨base36877, trivial⟩ (by decide +kernel)

private theorem base50884195337053390534171 : Nat.Prime 50884195337053390534171 := PocklingtonBlocks.pk _ 2 76 [(86793240829, 1), (19028533, 1)] ⟨base86793240829, base19028533, trivial⟩ (by decide +kernel)

private theorem base17827 : Nat.Prime 17827 := by norm_num

private theorem base859 : Nat.Prime 859 := by norm_num

private theorem base918803581 : Nat.Prime 918803581 := PocklingtonBlocks.pk _ 2 30 [(17827, 1), (859, 1)] ⟨base17827, base859, trivial⟩ (by decide +kernel)

private theorem base71389 : Nat.Prime 71389 := by norm_num

private theorem base713891 : Nat.Prime 713891 := PocklingtonBlocks.pk _ 2 20 [(71389, 1)] ⟨base71389, trivial⟩ (by decide +kernel)

private theorem base81803402660161659233293 : Nat.Prime 81803402660161659233293 := PocklingtonBlocks.pk _ 2 77 [(918803581, 1), (713891, 1)] ⟨base918803581, base713891, trivial⟩ (by decide +kernel)

private def n101_0 : ℕ := 0x160c976c1b192e67487b730966b48f65

set_option maxRecDepth 100000 in
private theorem prime101_0 : Nat.Prime n101_0 :=
  sameXY _ 0 0x1da82bfff5aeaf2373127679e9f88b9 50884195337053390534171 base50884195337053390534171 (by decide +kernel)

private def n101_1 : ℕ := 0xabb29d61303a331a4a9503e2429154012dd7f895

set_option maxRecDepth 100000 in
private theorem prime101_1 : Nat.Prime n101_1 :=
  sameXY _ 0 0x34b1d926a1a2c72002b5be2149020842cba64dd4 n101_0 prime101_0 (by decide +kernel)

private def n101_2 : ℕ := 0x60947886ab20bcbec9f4147cb74a058bd6c87e299

set_option maxRecDepth 100000 in
private theorem prime101_2 : Nat.Prime n101_2 :=
  sameXY _ 0 0x25f08793ed9992c82cda117a1af5f785d664d83c8 n101_1 prime101_1 (by decide +kernel)

private def n101_3 : ℕ := 0x3347b83e0a6e9a7b12063e476b66917041cafe21703cbf087f1

set_option maxRecDepth 100000 in
private theorem prime101_3 : Nat.Prime n101_3 :=
  sameXY _ 0x7148d2e3911f415b3629fdca0326f455157d6442a197883b7 0x2a48d0b64359c0c95a20a4b12958ce8e53a835bf592e9d1cbdb n101_2 prime101_2 (by decide +kernel)

private def n101_4 : ℕ := 0x126dc6364bbfbf843a7a3e61aab901ce54629fb5184e3bffa717b

set_option maxRecDepth 100000 in
private theorem prime101_4 : Nat.Prime n101_4 :=
  sameXY _ 0x6a49e69d04ca476b5b45ddca064f12603c884cd0b947bef327fe 0xdde68ba612226dee972bf7470b833f85adebe69e95dbb66bd83c n101_3 prime101_3 (by decide +kernel)

private def n101_5 : ℕ := 0x39e0c28285e6357b47a7ebeabc293c87ae6393c692418ccb38212b7

set_option maxRecDepth 100000 in
private theorem prime101_5 : Nat.Prime n101_5 :=
  sameXY _ 0x330ba102e003e1d7c0479c4a4902651d2f78a53bae53f44aadee93f 0x29a406b8af85dce88079bde319ec0bf8dde92c6571b3a4484b5cbe6 n101_4 prime101_4 (by decide +kernel)

private def n101_6 : ℕ := 0x408ea594ebeffd8948b5d9d16bee0fb6dc1b4ccb68e684c3d5bf8ebd6d7

set_option maxRecDepth 100000 in
private theorem prime101_6 : Nat.Prime n101_6 :=
  sameXY _ 0 0x1587cf7f599ca3eb555c4e7950f9bb571d57896600347bff5cab35ba036 n101_5 prime101_5 (by decide +kernel)

private def n101_7 : ℕ := 0x730bec49fb78444bfd2127c02cbdb8d8ac5799962fa264582d7906dc064c835991bcb

set_option maxRecDepth 100000 in
private theorem prime101_7 : Nat.Prime n101_7 :=
  sameXY _ 0 0x789febc98d177030801434113e7d0c670c6241a7d8ec010abcf3a5b05aed8919974c n101_6 prime101_6 (by decide +kernel)

private def n101_8 : ℕ := 0x69090e4becefc443f13696aa09686dbb791a2a0e386c3f9af74e9e11016c5529ab74a55ed387961

set_option maxRecDepth 100000 in
private theorem prime101_8 : Nat.Prime n101_8 :=
  sameXY _ 0 0x2912e732408d009c59fcef43bff4dce8f0f3d481d84fd47214807b09d4e1ae79b3aa313ee290e64 n101_7 prime101_7 (by decide +kernel)

private def n101_9 : ℕ := 0xc9b363d7425c07f02d056533d6d89df7c1376f27be3c5b99531e4ea44ee3ee70c4bbac72f7afbeaa9dd2b23369d

set_option maxRecDepth 100000 in
private theorem prime101_9 : Nat.Prime n101_9 :=
  sameXY _ 0 0x28e3a8298bf9e3448629d78c6502f3296f8e5f8591ec2b663b8923b3ef76bb89959d6e7bcb96babe9409e149c67 n101_8 prime101_8 (by decide +kernel)

private def n101_10 : ℕ := 0x3a275a4f58f6f29caf53d13f32db54d545467bb4c23bbcd2fe9daa1b7b5a99a0311bfa4649378277af274c6263d463cd8d51

set_option maxRecDepth 100000 in
private theorem prime101_10 : Nat.Prime n101_10 :=
  sameXY _ 0x21dc1f9184f045fae8b58dca2866b080d940cb9255ddab09e2610dd65c4c7d59fba88476073ad7126dec9fb90fd4acdc484b 0x34dee9ed76e61ef186947186b3d06036b038d027e0eb53455fb88d65de46e41c70d788209fbd9f78f6f9ae76f69d1ef27fdc n101_9 prime101_9 (by decide +kernel)

private def n101_11 : ℕ := 0x181598b18a45693e28d38cd9342161e0b3828b857149982fb203297fa6e70118aee492e6c81c992b05fdf99f1682bd5f2ec6eb961553

set_option maxRecDepth 100000 in
private theorem prime101_11 : Nat.Prime n101_11 :=
  sameXY _ 0x16f3cde56eb9f616e494b5fa1b94735050e7c5c7ba6e928603cf54a4b0c8a9f197be522bc67dc9f497abf016f3986b969f3b91cb925c 0x135c95aa1ec106ead5e7dbe1b03888d713350280b63456bfa06b5111e509a064bd553fb281e99c9e4c7331b501ab4d3dc6c6d18fafca n101_10 prime101_10 (by decide +kernel)

private def n101_12 : ℕ := 0x1c307701fcd891d83304eb60d155fa7161db119125c2a55203185778b9e7b889269a4abb50e0beb7513e76f299db52064a053615a571b79f

set_option maxRecDepth 100000 in
private theorem prime101_12 : Nat.Prime n101_12 :=
  sameXY _ 0x124d0af923c1a0a33bb1b2c345851d3b9f2667a7fa9985914d03ff60011293d44923af9aa5efe5301fa2fba545b22a50c08d46e8c1fc8ad3 0x9cbcce62a248be39e78e5c3d40ea995045049ef932488dd278d9107a5431294eabc8de0e9aa0b7be7581cdd7155c87f8a87547761028240 n101_11 prime101_11 (by decide +kernel)

private def n101_13 : ℕ := 0x37e2af59551eb8f748a804605f20a47e85915ae391d2f3365268d407bfa1b33650733b6e660d461abbd8e667071f7ffad14eeb72b127e3b31b5d971faf

set_option maxRecDepth 100000 in
private theorem prime101_13 : Nat.Prime n101_13 :=
  sameXY _ 0 0x2cd6c0ab09b2aaea2c27132af9d95462eb48476054472df017fbbc2502fc758d1133e7d12111afd7a1a0cb7eb0dd2439dd455c4b9e389f0d28cea732f9 n101_12 prime101_12 (by decide +kernel)

private def n101_14 : ℕ := 0x184e462f501bdd25eb8f362c9cd9bc36495ea78e89e11b5b79bfc108a29479d37b2ff8ba3a0dc4412be881056649d32d328b28826c7407275528a6a90fcdbe0d7

set_option maxRecDepth 100000 in
private theorem prime101_14 : Nat.Prime n101_14 :=
  sameXY _ 0x10603f01e4b2c0c415eb96f31731512cffbd7cf3c9358258097c8962005863d82abeb3dd99f3eb7a5cad299e0ed06644dae9a623ad5617eadc1673173be663de3 0x9ec346e1272a7aacac5abfe14b39ddcb59f14f515e7d3881e9f6492a83f29876cd69ff389ea619288e0f489e08e0bed43a09ba09dc53ce73b2f7750467c342a5 n101_13 prime101_13 (by decide +kernel)

private def n101_15 : ℕ := 0x3239bf07c48993fb5bc2eef2301dedec2d9c983d8aea298806953de2d7f4cfbdfe81b68c973c03a5a78b177581a0a985a7b32653d7477e02b61b0491c6cd41d9cf1

set_option maxRecDepth 100000 in
private theorem prime101_15 : Nat.Prime n101_15 :=
  sameXY _ 0x260f81d57acfd2a7bf914a9d3f87120df752809796290b8da23e5bad1df02ccd043a129bb259ab8265b30ca2fc6334db0b0139515dfc9fa27342b0d8e93c2a715ae 0x4e1ad26739e769f30bcec79b908f271a48b651639cecf1c9cb408a09f71ea4695eb11abc7303d9f5e588a40bd8090c42ea5c71625acef88385926484d2deb260dd n101_14 prime101_14 (by decide +kernel)

private def n101_16 : ℕ := 0xe1d6f765e649bfb388d33f16a6af0ce69598288e1e9c0178debb34386b7d01570b467dbe48438cbf319a3f71f76b8d777c2db4ef62c25f45d35f8195aa0aa4113b24538d

set_option maxRecDepth 100000 in
private theorem prime101_16 : Nat.Prime n101_16 :=
  sameXY _ 0xb840a23292ebb5a940b8f1b2201ca6d7516c01f036996dad8a31589160fd5c27135b7e9f593c55d5cbd8171e94a761a8c1a6fe28884800ef7ae3ffcc6d7bfa015718215f 0x7deb10cc262034db324c449cd6109d609342a8908e39a049a7fbe461bf7596b757cced177d9b818e9f01cba12874996b32db68fc5a00ac5aad5bb31106857f6d12776cad n101_15 prime101_15 (by decide +kernel)

private def n101_17 : ℕ := 0x50adbaf0203393103e3e957983484fa664685e70ec7c8c9d95ea1c0a0fc10a051b6c775ea38edf9ad725000772165fc10c65625b4e41c2482c294f848e374e044b458fc3c07793

set_option maxRecDepth 100000 in
private theorem prime101_17 : Nat.Prime n101_17 :=
  sameXY _ 0 0x1f177ee8d445432619f73d630d63506bad791c389ed52f459600322411fa916d121d07f91b6728606a1c8b653b3f1c211c18f718a3a2232ccecd377a0dd0669d46d96f38a7da2b n101_16 prime101_16 (by decide +kernel)

private def n101_18 : ℕ := 0x94f4b57d61d000a4340fcfbc9c36d49082ef22e788db3724ddbe3efb4294a5962c610b470090a43fee48247fac761063e3b14753218409444a8a46dbab391ce97acfa25620835b65597

set_option maxRecDepth 100000 in
private theorem prime101_18 : Nat.Prime n101_18 :=
  sameXY _ 0x1920874ae790d14fc17ee936bc851ffcf6fc9d0e9183ecc37c93daad88abd245788af4cf8164ecf88e33dc580224e934e3edeacbd2174d7a3982be9c9ab1adefffc226c38b506668c0e 0x10a59ee60d345be2f809abfcf149b9f79210f2760bd21a39caf25135ff591e1dfa6d59f053bb8682a231bc0367bfca1a27cb46bf3a8fb54a07a7fd8073b0903511e0f64f356c4e24237 n101_17 prime101_17 (by decide +kernel)

private def n101_19 : ℕ := 0x108dd9ac34aeae2895bc54c77e040e597e87d9526cced4eb539c9d9e445e52a639903558eedf9717216efc9236d794b7d576dd38057e6f184d0e560385507b540e5e31d9f63beb25b7674742e3730331

set_option maxRecDepth 100000 in
private theorem prime101_19 : Nat.Prime n101_19 :=
  sameXY _ 0 0xed307d0298130a1e2e6e8ee81b8f3cea401684a4e80f76df5fc37e8b6f99fcf4b2fa1425547ed4bd107a8a3268264e1ea417cbd49aab91b621dbe1ecc2243c31e8f2380760b879599350847ce80902e n101_18 prime101_18 (by decide +kernel)

private def n101_20 : ℕ := 0x4d6fd58070f77cda8dbe44156019460a33122e58fee6db1db2627614d667c89c60a51113b59e0ada528e47b564223f0330170d126cfc44a901f153c5ce4cb5f0059db590c3db2bc1ec734207f8b3f797567a39

set_option maxRecDepth 100000 in
private theorem prime101_20 : Nat.Prime n101_20 :=
  sameXY _ 0x41ac4479dffe7fcd263cf0d8e60ea3dd89ce3fa5b072cc0d5e351c96ef127c0ff689a87b9877285f461a48fbb82e638a1bd4f8bc32aa468c339f6715b8ac7ba71d7583f607fe4234f32499ba013df890c04c2c 0x41f6aaa8fda89e01de14de83848f3204696fceed5df984122d578230c094549ae7c5a5cce690122c83e52efce61d32441dbe8e21c68cace8d529f4619166fda886c30780d2f3d8442941456ce5527e0eb11aaf n101_19 prime101_19 (by decide +kernel)

private def n101_21 : ℕ := 0x49986fa69050c2178cc3c48283d22a0ce266c5378ba442b6b444d9da6e3fca4fbaaa688e33fd38615928ec4775f5713dba17ab6ee516acb03454ba326f01a0c0360e711f6832e35fc99462e2e2e8f8f96b55f88405927

set_option maxRecDepth 100000 in
private theorem prime101_21 : Nat.Prime n101_21 :=
  sameXY _ 0x3e6e313e7e0703ae23de0055bacbb61522f339322277867198923beefe10226718ad836f9394ae8dc83761421ac2029de92a9bf36eec0fc9aa93dbee828f1b2f2c3f8a3e53ad23e7dcd4bdc8c80832005d3fef77f739d 0x48b172e1d0ebe49a7afaa55d165d537c04f12e71c876b33d87e1aab2aed49151c012ab8cff8b0f30fb934e971981e7110cd05c2a0e2fb7f831c05d81251eb9bd787162f3f3a16074bee140cf5ddc9cd42aade3b9ffc8c n101_20 prime101_20 (by decide +kernel)

private def n101_22 : ℕ := 0xee0f931a71b0d86a22dd6a516f99ccb13eddb076f0560116acc6809e61b63176f2cf83ec4b122e20f60e9681f5147c649da7bc4f6be176ea6e08f762a9552634f38beade95a6164bbf7290d21b40ca23d758a2948c7e0c3e2e76b

set_option maxRecDepth 100000 in
private theorem prime101_22 : Nat.Prime n101_22 :=
  sameXY _ 0x7bea07892c4bda0a1c87e0dbabdb9aecb6af5bdff6fcc5b0027f61fe452cacf3fa90195331491b671bbf1f0f014b6765a6dfc19352d538faf4ed57fd0c77f9315cee170e9dc6d506eaa82c71257c734544d5269da0efdad3e873b 0x35440e0487828bf5cd7cdcedf8eec1f659bb55a01275624722b3d9a9b985d580dc12c984a3be0574c2f796ae79c94bc1f6a0f896f471822701cc20dcaa81863924e9c1abe375ac299d736a3b0efa5c9615473a9953682e859d61e n101_21 prime101_21 (by decide +kernel)

private def n101_23 : ℕ := 0x61f902df2307f2a07607355031b8c0a075ca462e82dab504afecd550ae60760d5edf6cdfcfc92461eaa372eacdb7cfe304ac58c4df407b77a410da4160ec8388a313cea0ea4c49212272db34ce16428da62aab3a3f4618f4c41c16b83

set_option maxRecDepth 100000 in
private theorem prime101_23 : Nat.Prime n101_23 :=
  sameXY _ 0x3357b9debfaf96505f32b8bee0cbaa66819459a5b17bd7a54c568913b31df948e67e0f7f0b6d10b36b381900d622fa59dd631d2e07102c71c6fb52877f88e15d57563d4f00f8ce77eaeb0727796810ea057e5740a8eae0343070c8117 0x7fbf25bb69a48769aa20c04f896dcbb81071af25a711380daead7e382b3633a4009e793946e2a4e55d91ff7ee9de9a0d18078cfee60952e7365375b2942e2a8d7501fa643e20ce979756cda0894843cfcfc54a84149f84073a0621bb n101_22 prime101_22 (by decide +kernel)

private def n101_24 : ℕ := 0x3bffd3e02592b29f53ac8fdfd44a33a38dc09ed4e2cf1d1006e641399793351921fc41ba564ab69a468fd0bac5b059f715eec846bef55c04fe90a3388cf4715d85dd6f284bfa3a219498cea20129d084fa81a55fb8404f1e16a3970061f3c69b

set_option maxRecDepth 100000 in
private theorem prime101_24 : Nat.Prime n101_24 :=
  sameXY _ 0 0x1467925efaf9daec19dc4e286617b914431ad55d51b6cac2652537332667bf9ec177d9586e5da288027e93f8f694916a7a49c96d8b9ff7f9bcc567551d3ae767a7d0ec39ba9af1fa1133eb0d1ed38d9bbd1a086db22dbc9ab2c62b024e9f895a n101_23 prime101_23 (by decide +kernel)

private def n101_25 : ℕ := 0x969268ac60f1f2f1e4496973b75dc7a9ff59ca4b6ebbd5d58ba6e5b7ffe8d00dba36e6f49bc9545f513cd66e9e320da0040cc8a509418a4da531c354e013ca1e6e96c7726f5d11a51df66e27f2711a39441acfd68580b834fc28453cad72d4e3d94c37

set_option maxRecDepth 100000 in
private theorem prime101_25 : Nat.Prime n101_25 :=
  sameXY _ 0x8b970bd8b49a47387c43d91100f98ab84cf1036f5ecbc604abb0d2e3b9ee475d2228384dc7d60b1d3e0e1236edc031ce1002bb607aa2ed192c733771aa18db1b201136d8ab9cf5e1bfe05659b29541c15f5a1f3034726a79f9fc0afe0fa7c75412dd49 0x5bd8e59909d8fe5c686682842f538e1b4e2215c47b1ee92b656a833430b86f2582e515896ae899a3cbe19d2a67e55d4ea3203db404e11203a7ae4c88e10c3493ae32665b9da1098994a8342b2101507bba2fcf7e81c43c6acf9a20966679c3e25ce95f n101_24 prime101_24 (by decide +kernel)

private def n101_26 : ℕ := 0x977b1709d113c612e33a4720a2a6f541073cd4aa361752ab8fad473ea3d7df22d131d4f076a71d436d0262171070c25ffaa01088a2c9cfa82b722e4b47867cfbd873202f0293600f66f878bd177e5b1a84efd1f4bc9280d26ab780e93112b0ed553f49455eb08e1

set_option maxRecDepth 100000 in
private theorem prime101_26 : Nat.Prime n101_26 :=
  sameXY _ 0x5bea3b7521db73666f01d3034e2d4cb300cc39f1fb7c477cf0b0046584244184b88896671463be3d82bb59d00225f3ef9fed35242112b39c95dfbf66f32069869135b1f2ec3e3047fb5d782ce0ca0d652bb2e114a3fc4da7ecedd4d1d38899cfc000f5356276f0f 0x4350eb47d82f8f59cab30f4b4ed7e6861e3962a4c6ebc83d167b7abe74c2995033877b837b0903ed3500c2bf0f3c808131e5d82fd0dcd460967b0128cf6d8f0f205bd84caf710ef58d95a92bfcd43d45c66c1578e44410d08fd0de4db39cb21c983efd07b5f410c n101_25 prime101_25 (by decide +kernel)

private def n101_27 : ℕ := 0xbe48c266a68869d76a9ab4579548f0e9332d413e2840df5e3b6462637f7c40d4f7de91f0c95c79a1fb60ac18fa3cb26d1b0fb056dc85d9c095db5a75327fc6366dbf7a5654acf9021765c93b3581571492e59406392aad027d9340dfcdcf1986a7d401fac8846ba2b148cad5ed1

set_option maxRecDepth 100000 in
private theorem prime101_27 : Nat.Prime n101_27 :=
  sameXY _ 0x6e34b8e85286ebc1c147a3df01328208aa95260283220b4942168a606b261b06dabefd3e61b9b7c0cc7c5db0ae569e8aa719d67b540cc603ec7e516920b71517315a8a130bb7f72326711b5ab52a3fa755e43b9e579755f1132517842e1e00b0558a4e809810a7428fe6dbc2740 0x9985c1032297f429488e3a01b1e30124f232a707a98f6d4749e38c1879706cc187b40573c4845b4f86504e11e2f743f2fd259035f7b4cfc85ec173e6fdebb8182bd32773f9a7953b27374a0fe152e0435c811fbeab89c656b53a7e9403e2df683f60cecc2704810b55f05ed47f1 n101_26 prime101_26 (by decide +kernel)

private def n101_28 : ℕ := 0x68dab5e7728a315aad05499a370a168870ac52f0914c6755bbf83bdb55d2e6f59aaa0c294fe54e224b35f0352f7c0c4df126702a8d3a5dd79121c186ce0b86199f6c02021051676b6767cd808f1bea077cd9272ed275f4acf9a2c5f78516ac5fa88446cdb1217a20a928fba005e4e07

set_option maxRecDepth 100000 in
private theorem prime101_28 : Nat.Prime n101_28 :=
  sameXY _ 0x5fb6cb75e3fde2872dd1cc984a65fe627ff70cb09ef99ff64c230730dc1acb61495dc1ce893651f3f4876f3a2fe411babf29eb85373dd9a6e69d0c7dc827ab4f7331502725cb4688e5b8d8bf5974e3cbb5036559e5a6203f8fb8df541540fff4dcc42026aa1e54daf2e31f5a56ad6e6 0x310f026cfe80d225c7965331384ae44f9de83e86510eb837a8eebd8a144663828cf3aa7aab50adbb13e08913bb605f3e4d47184d66cdaa2f6b1a5a0dd4669959b8a713231d3d3710cd59113c7afb6d86257a8332a82000209f955730c78adec3e2a4818bc49672ec50a26b6f26c43ce n101_27 prime101_27 (by decide +kernel)

private def n101_29 : ℕ := 0xa1c27f74dd346b68ae7403e3bec47a230040f31729ee2dad2d88daf831cc1580745346600c2daa439f8c6be75ed5c1655892e20e59167d69150c0c7755b35c14f6f8f57635898a7b836e9bea981414317accef332c8bd79a1a87aa987f2ffe09691df9f1d6934321ee73d0cf636e0bf7a60a5dd191

set_option maxRecDepth 100000 in
private theorem prime101_29 : Nat.Prime n101_29 :=
  sameXY _ 0x1fa4876d636edf3def5d2920893cd5c4a7df499364fb5c80d18031345e7f1d97a0a206df1c6d191f3824e6e1b5febf651d21ff89806c959d4940a9cb01f989bb7be45fcd64ed05f1dd37abcc0da9dc49de4c58e35e1079bfe630930a351dacb6ed1c6bb4736dd957fe4082d9edd2ca4e36389caff8 0x8a6ec1684f129cb7e14d2ef8f92332dc84bef86b727c4c6c9d1cda0fdacb30d8b1cfa86c5763a0627a816d2ae65f7077bc4a8bd9571258e31152912fe131416a3c4bfa63ea58ff227ee7fbe9a996fe4b8a58987472d0461ca6140aade97e01f3e10f49d3912d13f9d601dee347c39b33c68f02580 n101_28 prime101_28 (by decide +kernel)

private def n101_30 : ℕ := 0x34692c93c35c9821ca1f8803602708ee6388db3f28227b29c3700ea9f0e2eeb2b7589bfe164c22f1c26393555659a815ec1671b91bf885dcce3d300fc1af6751318204d44a6a7a9c5250b3fbb15d283da7ed544d1d668005bccdcd5b6944e5899bf5abca36099d052580829385722937774e14c5edafeed

set_option maxRecDepth 100000 in
private theorem prime101_30 : Nat.Prime n101_30 :=
  sameXY _ 0x1dc9c2360d0503add93cdefd2ad3f26978bb841f84b01e5324785478927c5bc0a74226d4f48d51580520ff36f939dcae061a84f721c59e0a02a4a4860b6ea54d931c5e4e4df581765c3f99eeeb9c2dd768b0eb23022fd476b7de68084ded98dd6292f8ab0af4f9f1eacd86fb6bf87a018086c185b818c4e 0x2cb329d04fca97a03e38f32a966a5e1535d6712e765aca3459a8be9eec1da66ec6147e79fe2841291e626fa2cd4c889e534a7acb7572c7ac7da7b8d7ad196dc805160e3baa96921857c5db6f6b94ca6f816131977dfffe2a7288ce52dcc1c08bd22c4c04e05ea3758e341be04aa171e67ba46ab85e0c3e1 n101_29 prime101_29 (by decide +kernel)

private def n101_31 : ℕ := 0xf821ef0b90ea603ff8ed47effb38ce489f3bedff02033f19b946856c907262161c078286f1907570944f6d8804d077c7c9ba4268606c99c16069af8ae6d7febfe99bdcd5eaa19f8df09b5c5a95ffbad6d8ce92e9e89ad13978217ce26d52ffb5f1e12a3a8f079d3868ab21590dee0017b1136e964823a8d8b

set_option maxRecDepth 100000 in
private theorem prime101_31 : Nat.Prime n101_31 :=
  sameXY _ 0x3b68cfa0afa630e0467fd95a7d16a0986722f0bbb8475645d8bb16fb9e960e3c3238270b464bdd5c8ab179891bfb880f2f57a09bce5da01403ae26f9de8fae559f7f6ebf018db731b0883dabe8c5e7e2eb4d85173ff264056031669c6a32b38710acd92954f49c47fcca577062325fb24f18b02ac86b000ce 0xb7af38d55f27f06e8cb1fd8eac62e762c076649bf3f22218d87f50dc9dfe86fc2c3051dd040a7fc7d21731ff2089bd485c179870301dcf2da45f3cfe73b53f6bdb0c55b9888c5487af065c5bfc85cdf94454f3d87bcae7f59ed7ffa7b66d590a196d639554671393b694ce762ecd399e916d09f0600288875 n101_30 prime101_30 (by decide +kernel)

private def n101_32 : ℕ := 0xe3e62aad7f7943a6c180eeb2499c8c76733feaf6d6b93b54804ae54b562b0e568e7e65c2309dcddd063773798d6bf8035f27323e1d8fbeb7bbad115a752774255a41c58e2a0e64e6a46e7268625a7b2f1dd428675114f42592157d6ade1da6a03754ec733ac8f77d78fcfaeaeca95a10451420905322cf380bf3

set_option maxRecDepth 100000 in
private theorem prime101_32 : Nat.Prime n101_32 :=
  sameXY _ 0x67d6fd96901ca979f38b350f45f41b9b3bb3e360686116b3b61f829be66005f8c15e65eecc8961e0cb163a2f33563eaef348e69528881db7165a55680ac86d5484d80d718828bfbc13f6f7ddb2b3dd3629b8e0f03a42ff37ff63cf06818d543b97055dd371d2ca23e038ba76a76717da7792e6b4128bb29dc123 0x9d7c817c7d5a9609a3e314a8ec20ba72b9cf5da1a4835e5e676ddd94fadde1a7a9ca4726bbc291887c958c0da2d98b7313c69902ebe342bf9e97266d0e488c418770e866f5717311a2b0799a2d3e83b67a1e083632f513b5a2de7b8e9c8edecabcebf15091052edd3b02390e9643642bd1fda0e1a4de2e4b7939 n101_31 prime101_31 (by decide +kernel)

private def n101_33 : ℕ := 0x326c58c94b08307bd1282acfea516703e517d058851a13a47e3292235f1c9eb81e9eef3bab09aa203af41cc890ce376b9ef98819c64261ce5ec216aae793404bd5fef84100e6631ae3f8836e3a9680f3d8661e4a1e1910eeb4874cc03bf0cd966d649713acba6c3daf0284c3fd0561b8cdb4222297c4d30b324b8759

set_option maxRecDepth 100000 in
private theorem prime101_33 : Nat.Prime n101_33 :=
  sameXY _ 0x1da70fa60c9bdade2979f05cff8903b43b54b2704918ddde1f439785ec420d00de558663927a86b328b3efa011752bfab20b1ee6dc915470b4aab47cc07ddeebff50d6b7bac8d964a1c159a4f4a62253243ccb3e353a9946efad3d02a572b07917d25ca7dc7075e6ae22bfe2d00e837e3914ececdf7d2c54562e7e1f 0x1bdd82298bfe71a9191e761f4822ed7afab47c4eade299d198f1b7b9118bbaa9b638544f845667c35caa2ef8fddc70fa5a3270c27483569af39dac4fdcf86c26ea7ea5f48e33319aeb6cedfbc60b966e46adb5e973e47e9567ed9fc072976c19e5e9e8e8c0e539f5ac55ebb8f6d9b1f593892f495cc1ea8c646e2186 n101_32 prime101_32 (by decide +kernel)

private def n101_34 : ℕ := 0x15e5a87e0991e992f136a5d55232ba351704d62168bd1ae7118dfeff96585f79e70a3e185f2b743e3c9b62617daf3828fbe297e9029f95347b595f46bb8cd4eb73d56ae632db0f830e99a944289831f16c4bc1b413596fb6d5456db638e581423e80a2948ff05cc69c592ee740f388b4dc2704a19eb98b4277d9655992dfb8b

set_option maxRecDepth 100000 in
private theorem prime101_34 : Nat.Prime n101_34 :=
  sameXY _ 0x106f540d10f08b23a8cb01df3cfdc7efaa8781643408b32a0919de9ca52bda70247e9c666c76948b8afa6518c1b0f55a6bd6266c4719f16c0fe1fee8d91ad3091cd455979cbdcd06cdc43449f04256babb215530d0bb083117b422350393539426af5bdf0d8fe93989840f9e2515414cac6ac7dbd8c16af6ad9a0609263e6ca 0x4187d1930781e931dc2e5733b8fba978be61e1317ec2035cf6dc882aeb931871dc93c7c3b30019b12ef74ee7b0729369606d5189375558d489d40c99bdbbdfb31b8db1016b79182c93ec6e1747724c03a698d8b093a2a068eeb801c82af46fb66d1a4d487dff7a70a5f82cd47450a6cf42dedee71ae794b8052401ef8bbe0 n101_33 prime101_33 (by decide +kernel)

private def n101_35 : ℕ := 0x4df7166cc9f61a425b49b253ef1fbddfe8519c5dc4df227c3e12b9dc55c1afd5acc1023a3c7005cfd9e42bef371c33015d2aea999db43ecef3fbdd44ded5c290afa3c9c2164e9bb8751682054f06da9bbb93f041dafdf50518d60c230549fb9add7a3e8d4522ccf05c4ce8b211aaacab70fc18c29030eb6ff41743d6ebaa3b24184fe0ea34a5

set_option maxRecDepth 100000 in
private theorem prime101_35 : Nat.Prime n101_35 :=
  sameXY _ 0x29b83917151ad70046d6054cf501fa12f7bc9805f2cdcabc5833d7a639e8a3debe337470e431843fef13f4b9b6cd4055a46ec3425395cd47dfc6631aa9fd29915827279fd4c46e86881bc4e28cb0126bd844e57b9d4bb6bc8ee779edd402ef957ca4399240afdb2e34ed80388c533cc77d24d030062a74d89f94eef24bfe67e9dd8c41f533d5 0x328945946f4cfb86f52e8a8c919a5a381e42fc2f32d7118f290041df9799907fe211e4859cb092eb3197a9807d52c7ee0380515b957496151de10cd1bee185e561daec986e3918fd4983a116f9a7f949fe5397e947ceb35043b7de3d40eaac4fe9b258e28e9da02ff4f2b3b8d0dd13fb954a376f6ed5c6d930515c59989f7915fb86cd235a35 n101_34 prime101_34 (by decide +kernel)

private def n101_36 : ℕ := 0x24cb2b45370f744470b4b7783c492acb3ad3039b00788d76420b36564b3877cb0696d5dd1ba59dbe2703fdfbd431fed214c7d0d69ebc9fe40a844c5c106940e1e7e37ba6ae06ecd3c42f3f93625758cac9f7d5cfe41d69da02df625e621c29ccc54e8a206782c595a06bf8170c7644e2a8843f71aefc591fcdeee13a71c0b51e06942bc7020fe7d

set_option maxRecDepth 100000 in
private theorem prime101_36 : Nat.Prime n101_36 :=
  sameXY _ 0x157e2dfbb4115de6eb1a614ba0e59f91a830d891b5f55d29cf5144b3c0c6357ac66c47e258730df2e97a0ff1bdbdc84d2af081230fae50b5b68a355a8b3c05e2ddb748177a5a0ccba77e2df626b7a57a7a2b696419f787dcd630bb20fb5573eb508579de728f613c92e65c88214bc9145e52843e0b881c0b9b32a4d425e62cffaf061202110bd95 0xe5cdcc3220c2d683851d9ff1607c654440f14feff28cd0f11214c81d1adf760387b6605b408b2e3b5384bbc56a0955212e65990238fac581f7f5bbe5da3931b92e1bce4c9dba3e4c517cf85a62a341d4c723aa43cfca6335af1a9b220d3f1d2c463c4b251518a35b87c53f2e2bc247c132450867ce28726f74f55b70002bcbe2a5b424b327efef n101_35 prime101_35 (by decide +kernel)

private def n101_37 : ℕ := 0x210e88e02f77e2757d425cd60629bc7296d9953d426c4f183f5612d18794bba067eb8424a6d6cbb8d70d963040a4eaf0beab85a0d29d77a6e172dc9ab6be904af6566117948e7ca772bc100577eff3ea81859b183139b9f19d400c4eb5696bfaa9d917ec4b11ece8b0e34fc8906c417db33decd07ee5e24dc4f6ff9356fea26339867d801735587b7

set_option maxRecDepth 100000 in
private theorem prime101_37 : Nat.Prime n101_37 :=
  sameXY _ 0x19ab6fd37086d4764adafc730f55231dfc334b399b925b17dec62a51d949a45eed258e1f68549efa7321ec4165373dde444b8b2f20faa848584b4c90d6430c7fe4b23f8819bb66866642256709895de84c2226481c01f7cb4937652e408aca270fd25519002f2b9c688cd2d761693a8e2c2e82196ccc75afde141cc41193fbd9221e1b0b267cd2e2d 0x1d5b565f54304529f515308afaa37f4a2cf7ea69a322096aeeea47882f07dbe2f904d11ba95abefebe259de90a7ecfd8191f67cda29757a6317cbfc099bcdb79839dc6a1d2e7a00f4d4971c94b736dd3bb54b0a2d61863f671e198b2a7c12528c47946e4440261a9599f1a8aa54d7e51cb8a334dfae6ee9dbb89d6c8445470a165500b9485c8fdb8f n101_36 prime101_36 (by decide +kernel)

private def n101_38 : ℕ := 0x1d8fa6b0324f3f8329ad7eef2494fc759ec4e7b76e0ac4e398ae31f517985ab9135bcea70f78ad58e7aed02a44beb8fb579ce041c4426cf31ff3261007428f63b35a22525875b17ad33de9492e849d05faf2eb578c0ce3d8d48ac6812a2fd20f0c9ac684301b2ae50f01fdbb7e4f2ce803a569cdce4667039798014f17216a3243f09bbc40b7fe77e69df6f7a8f

set_option maxRecDepth 100000 in
private theorem prime101_38 : Nat.Prime n101_38 :=
  sameXY _ 0xf7164dfc453dcd7c604ed9108be70e4d2363ca7423d2074de90b09ffaf9ba2b3d9a2b8330450c764c285d2af6c9a4d9e92d25b6ebf1fb78f17f5e19252a27a6c44a8815c548695a6a8a2408ea4d6364f81b356fa4ef6e5f17b38005116d5ae9802ce505ed6c083b8eaa3db1fb5a8715f4a61d3c3cf53e15f1891b37b2797bf11e3dd61cb833208e442c3055bcc 0x4e2c275c1dd2ad40bc0ccd8bda4533d141bfa4cf678255b0ae4c3c1d39154e5fc9267379d3da2f673e2d01f062886c0ca9080da2cb7260ba48977e7fc357669c4f1701d07d03ff7c12d32796740fb9e91eda6281d54aafdc712dc71cc617d348f9210fcac90b18ac70df019746936a3f554266957c89b2ac8c263d74e0ee77ccd79bbaad8f496cb64b6b9587b n101_37 prime101_37 (by decide +kernel)

private def n101_39 : ℕ := 0xe0f11864bed3074a112431e3ba5db10f04225337c959f233ddcd8424ff8b52584f4e987f39ba471082f63801a31b47988eadba747169750a071e35a1f73e7b1aa8c1dd2a991f92db219727ea566b6f5a4d8c4ca29b50ed13a9b5d835ddfd502dc76522e40c94c56ba13ba5b6b251fd9f5eebaac95df2b8bc08c6d47d3d3861d3d2ab6c7d235357308b1e74da920d5

set_option maxRecDepth 100000 in
private theorem prime101_39 : Nat.Prime n101_39 :=
  sameXY _ 0x495a4c4da6ee76d910370ebdd79dbeb6ae84d652d3deaad8ca36fc47805325bcebd12266201a1eba41169ed175ab786ec37223b7a55b7e5c8fde26ae6ca4477f3e847b00b96960379abd945e95724444b6bb012535dde4c90bdff19acc3c2f68b3494676ba30405d02e8988eaa4726c1ddc63746a6d395766a289fbd69f13cb40e2faf1ca819eab4211df6b03b46c 0x14f84443c34273bac14b9f2e8c973689b48da6570b9207664ffd7aaadf86389dd415a4dbc9b486aaac61426cceaa34c592cb4804e8114dce6dc0471590ea3b947e074a31fc19c4341626217e89c6ef265b8f9e6d2191bb3775c114214c071a7cca49acf53b9c9424aa7bca28d5f77004c31f9e9d875ff782aebf2a1fe7eae66d8589a1aa205dd309418e62a8a6332 n101_38 prime101_38 (by decide +kernel)

private def n101_40 : ℕ := 0x2304feca02ae80dbf39b4a5995da012e3046f34440cb7e173bbf545b25cde5d0c63042991a09e85b61c0729bfebf61a95fd1eb45abee40c7e0b7cfade42aa8d8a86ee6e5574cd0ac0db6e98dab56c0c232ad11c4df4419a37a6b8ab2dc0af50c94b138d386caf025961016b944265f4d3e1bddcaefd2231ee20b7754eecaae6db7d5bc37b13441f498da3531f3d30df867

set_option maxRecDepth 100000 in
private theorem prime101_40 : Nat.Prime n101_40 :=
  sameXY _ 0x9b6ecd8ea68d1b4236b35270cb12319ad709e7aae3aef36d5bd81be9c5a3a0465c5f6154ff169ef81ac3ff422f4c50d0f7241ce9c8e339e5f2b6e4c52bfd9170e69bedc86b00a1f6808200fa809a4f21fd0a0a8f281b8822fa6cf833cdcae6503f7f65f6f98bbeb04f7b6a733ff1807c1e6ab5a73ba9cda1b77206f586b764668bc066ddf5218140a62be1fc8a7aba81c 0x1b7d02421ed584be3e33365bc688de1796f20e3b6157ac1163fbab2c806f56034f74db1906b638aabe63e978798782029b7d918b1512041ec552cd6d879e308372f492d600791318e63f2ebdbe6b62ca4f04f96ffa5b05016f854716ea470aec25f8478820ed61771391f3ef47a9d53665a2ec598779a3bd20de68053b2137811f9cc3d7a89142b92a73d4c7828d217a6b n101_39 prime101_39 (by decide +kernel)

private def n101_41 : ℕ := 0xa6267b3940a91eaf8fd30ec8f9d0cb09bc5d1fbe1bcb78c50b20cba25364da147fce8879946271c34fd0a9c3ceaed2c330f65e5816b1ecaa525517fdef41c607af61ecccac2a1b2bcf450f18134c9f1467ac7b28ad0e9d04a3b95357d420613fa02909b8e3e66f65955b63bec9641595969bbcefa6c2bd77c259a36ab6b82c486b9e3354f8fc6523d283eeceea74dc13c96559

set_option maxRecDepth 100000 in
private theorem prime101_41 : Nat.Prime n101_41 :=
  sameXY _ 0x682d99f8c9098bbda8d20c570b1ead91600629cef2e8cbbdcf4f68ddf2e96feb529f4430a278e47ad45ff6c061738a04f306d6a4a5849cf8321c23ed74888cc6d158bf5c8b5af3b2047eca46b7d42ef2cbc8aa3f8e8a5666bcd53809ba47193f91500a61e8101a9a31b30e4896b5aaf03967004eaff26ff48178e77b92716ae42ab98829f7fdd90358aeed34bd792d6e40ce61 0x8a59eee9cdab73eea648832b0a3d73f846ed4337f5f99ffe9f97fa4b9117dab3a66fea6ff3c458e3cb6cdfa1d5c0627435bf6db85b334edc8766f59103b08ee423ff8812cd7d7a73f66a869df7aad5a6e96da6e81161a045327906c51c4112ad1a28c3dedf2f67489aa0d030c6d36ee3da11452f744389c8c90745024769055bba0edeb64ca58f738281fe127eaa53359d7da8 n101_40 prime101_40 (by decide +kernel)

private def n101_42 : ℕ := 0x3864f2d3fc6945682abea5c7ca1ede01c23659031bf2eec3b1fd99d73e83b453195f2a481187f47e738b5f516bd9f779426e7f7d8a7642ae3ed1729467bfbb970cc248e969f9520956ad03edefe18bff06f07b4e9df315a0e4fa910a3e651827872783033962ed8a99d7ed0b775a50e7dd5eeaaf74d96925dba06e4296ddf98384e4b3ca3dbb62f8968e7f5e645d6e2a5aeaaf46f3d12b

set_option maxRecDepth 100000 in
private theorem prime101_42 : Nat.Prime n101_42 :=
  sameXY _ 0x2f6d696780fd1d62ac34eaf7da74577f6753e4aa9cd6369ba5858cc454d815c57ffafeacd9adbc1685f9e67e3816e1bfbf2b57078b0e6912a588dd1f636f51138a7c36a32fb82901a0ed468b8a8520c0170c42978e720eab45bef6415d376541b31d9864ce2cb316bc8a5a7214106be913d1e2b056f4c6e6edf1a77090693f43cb8f6a3414c121846ec81ed6c9a5f1a902f44580cbbf9e 0x980264311beb1560b747d882602d983132f6c625816c750b28098c7ded5bda7d4927dac875664fcef8850a391f557d67227ae8945364a8cf8dda2a5546a8fb5d38a337ec4103d2f75270a6442595f98743dd2a75467a1edd5ad426c1b058cc6ea53ec30882decf64c3e8469521ee30937805afd70853b22ba27a8237c591e42c3830af0077811c687cb1732bb98afa58f3278f86fd873 n101_41 prime101_41 (by decide +kernel)

private def n101_43 : ℕ := 0xa1df424119f2ea890f315a3987d8b99d6c459f5f3ca93df71755bd2424206a08c643788cfcd20d7936077c88e56294a6befecb5188ff9345c5af90b29a0c07a3814f6ae87b7ef3c96e1a7dd755b53be44a4bd31afd8a9acd12c0d4785745f2a374ee2dae6174730e78f5d252bb424a2a766f45e3de27f2e5c1f0050569630f82cc19be3d884e3aa1a4cd7a752ac50879f7c1be517974b24fe1

set_option maxRecDepth 100000 in
private theorem prime101_43 : Nat.Prime n101_43 :=
  sameXY _ 0 0x93617d958e858d1cb76bb7588f49c6bc449c44885a2b054027ae91937e25df0ad183ebb2d733bb3d0b991fe5fcc235d861dd3ad1caafec440b1aa0100a9ae5266d28636a27282294af4a4c1ea7290998f8b5a99fe687407bb33b68b9317c1b1eee385aa560aff8ddb5a394fbf4f493876a2d574bfe06b5d695c5e09bcb086f079de4618afb72bf8bca4303e7aaf19d5c5eeea5b1f0dc0c4a57 n101_42 prime101_42 (by decide +kernel)

private def n101_44 : ℕ := 0xdf421f24b71611ec6f872838f5a11699e94f6cc74ef7db61277a477a02d3184e4a7329aa3e4c2ddbf63bdc7ddd959c7a94b86646206b60e64c0336d666ce6f1ce5998fe919b08da4c48969f9d5e35854dbdf3776cc8e9d39503851e82675ef0d419e8d8f13947ac6feab1d0c7df10f456217308ced07e6d6b172fab78547ef65e6c4222ef2c162d1302403dc073d829a0f947e2023642f9ee91c88cb

set_option maxRecDepth 100000 in
private theorem prime101_44 : Nat.Prime n101_44 :=
  sameXY _ 0x7728ede9301328b6a40cfca661ae3167071264efc24fcc40ec2ba0b0517c2f808a296dac296be86ae4cf0e9d8c17b876f4c833001dd0cd6b358107a0366723256cfdc1a9cee936e2ae57acf42a1849ae154a5dadfa8a2972c044963968f31fdce6387a98a2d2c0b1cc721533eb54333d7d4ad0642c5484d499aeb8ab814c3077fa5b8deac47dba97f249b0f514e945c5337eb4f9941cbf10966296a1 0x18db0af792a7a720d763224105fb3313b78bdc263ab544338adcc95ba1f297db7df2c0bf0c3a11f6c0885bbc0172e5854a05305ee24f7530e15adc00146f8a391080540669fa18a0ae9ea64c18651e9379167bd7258c5cfa639fdc953324594934f8f9e05aeb1520375bf98f486b40fe1e68ff561692f423856a673ddedc3f1a37d094673624dad5f912798ec89154c1b6ddd650c2cf33e929b2c5da n101_43 prime101_43 (by decide +kernel)

private def n101_45 : ℕ := 0x2ae5845bdded8d919dadc80a71b1e387b283f2b68b7c3f76bac5ce9bc16aef3b8aee009165d8430fb35fa06d6f032f00cd732e26995aa1ae3fbade1951e0c9f95d5d7156999f9c371883270cb0c89f3ccd43ec1052d9f7409a4c489f960b8d23a381e19954a7211756cb87b05b75682caafc4279d724bc11e31e5fb7570e4bc598f45cca5d0dce231b3ea284c3f725a9850cad2492f59809950dcd9f45d9

set_option maxRecDepth 100000 in
private theorem prime101_45 : Nat.Prime n101_45 :=
  sameXY _ 0x5720e9478a7641eea11d32c0469702073887587ea7a5f835e0ec6f416b9e5c070417a55f1ca95b8f8ed2f8271b057dc68b768a47e920cf522a97299401a4f3bcd54e6a638a28221147679eb3abfad9fa7f3a8565a308daacfd4d36eca97d5713b3052d5948812cd878661dd5244babb2161b4574984f70d017a123d590f57bbb39a4ee5d1ef1af2bb5078271f162cf2e29df5ccf0dc297d80c30c322532 0x81e29206c0d65c188c47e66e1055039408236dc805407b47219ff9b81ec71025f5f315e8ba6a84dc33df5d94ed4677b69171d409bf28af6a91d2eaad8dd856c3b7dc2dc21e9f187a917358a58b561bc2a2477fc1c8b1b46a35cd527479ebb17638aa27f56219166caa4486062c5d4af47b2b74f8b293ab9400213227c1ea726a260466a4401485954d14f16435926ae9d4c568ef0e114ed95c384cea63e n101_44 prime101_44 (by decide +kernel)

private def n101_46 : ℕ := 0x11e6918dfe3de33660b9a298d83a76a1ba82f2ecd4185de37b9fff07f3fc2fb373c952038c9cf9398d771ed4249e170974abe1556658ef95b4cb0ab216c076e68fc998258e68b876278a0c4fca26431f9a4f08200b8d26c403cd65b653059fb935e58e173c1b491f8f13bc90115779092481769c28e019feddd587998011b8f4ffe048b20f13d0b3fc5bf883e2f458f04bb39e17344a895d4af37763a93c75edf

set_option maxRecDepth 100000 in
private theorem prime101_46 : Nat.Prime n101_46 :=
  sameXY _ 0xb0a1ea0d81c8b410a4e04a208bc9b53085db1946709db82a2caf6228570e806b5d11a13e1aa9b405886070707be7b0e96756d0d94565e9af4b03dc9b2be5bd2151a524151b7a96290f12f64feb483076e382d33eb33547deb9986a642913bba6f6f1e72c7955766c2a2d4d138b249cc1396e501c68e9b05933077adaa278c5cac6d73c66aa240829911702e025fe487f2315e8381e89d4d9ea92546e919afce6 0x3f02e8ffcc799f87b0647e1230b503943cddfa686cf6b1e588a3778aa819494155805a42bfeba024e05cb0e680adb011f264d008b85f40bae3154d97a8b0a6685258d6fc0179e4d4276a57864c34949e46c1135d6b5a53a15f8912ff3d2f6c532116840a6c2438bb1acd673752653d9a58df090a4149d54ffe0ab6f5daefc8a7ba91f6bedb38b1fd460c82665dbbb780ccb78ab485191da273eb282a67f8c4da n101_45 prime101_45 (by decide +kernel)

theorem case101 : ∃ p : ℕ, p.Prime ∧ (101*(p^101-1)+1).Prime :=
  ⟨6247, by norm_num, prime101_46⟩

private def n103_0 : ℕ := 0x348d1c22f4a555c3ff19101bf01

set_option maxRecDepth 100000 in
private theorem prime103_0 : Nat.Prime n103_0 :=
  sameXY _ 0x1d52559fc6b81ac10a3d88b3a0b 0x12f88161ca11d6935fb23cf5ea9 81803402660161659233293 base81803402660161659233293 (by decide +kernel)

private def n103_1 : ℕ := 0x4fc71ff0c8e9669ce5d77353d73e3fc9

set_option maxRecDepth 100000 in
private theorem prime103_1 : Nat.Prime n103_1 :=
  sameXY _ 0x2829a0f58909ef0890e7c02f9729fef8 0x23e5ccb90c7a3aec59f9323cc8934c35 n103_0 prime103_0 (by decide +kernel)

private def n103_2 : ℕ := 0x81b785af42ad8118a115b4ea5ac1ce6e0c5

set_option maxRecDepth 100000 in
private theorem prime103_2 : Nat.Prime n103_2 :=
  sameXY _ 0x30724b7293f40554e4222bf10f490519761 0x74a192876e28d6c6a7f0b662f29773f4ead n103_1 prime103_1 (by decide +kernel)

private def n103_3 : ℕ := 0x2bd482abb807a01ed26cfd1f7ec33ce80cd25d

set_option maxRecDepth 100000 in
private theorem prime103_3 : Nat.Prime n103_3 :=
  sameXY _ 0x1df4e6d261d78275de42ee1ec78fcdd4ac7892 0x181ac41a6dc54f7e77a1b7a8e88e130ff97dc7 n103_2 prime103_2 (by decide +kernel)

private def n103_4 : ℕ := 0x75cb1f2d7e947e52d57f7e295bd76e52bbffba7

set_option maxRecDepth 100000 in
private theorem prime103_4 : Nat.Prime n103_4 :=
  sameXY _ 0 0x384bc00527428146232548c844ce026ae11d647 n103_3 prime103_3 (by decide +kernel)

private def n103_5 : ℕ := 0xc8a9bcd73d5d43825c386184fd25feb522b0a1190c5bb5cd0cca5cbfed

set_option maxRecDepth 100000 in
private theorem prime103_5 : Nat.Prime n103_5 :=
  sameXY _ 0 0x690b13977dc74a2693f89b2dd2b9e22ea1d6abed178f3742d5048a27a4 n103_4 prime103_4 (by decide +kernel)

private def n103_6 : ℕ := 0x259fd3685b817ca8714a9248ef77223c41a8161fde6ba1a49f131e91b0f

set_option maxRecDepth 100000 in
private theorem prime103_6 : Nat.Prime n103_6 :=
  sameXY _ 0 0x671ee013d1d8f9753d8b43178f03a9dd64c449d72af69f2c053a14f78 n103_5 prime103_5 (by decide +kernel)

private def n103_7 : ℕ := 0x531abcab7cee13767d8c1abaec0f3eca7e195d069e16fb492ac90c01a76b850c8df9

set_option maxRecDepth 100000 in
private theorem prime103_7 : Nat.Prime n103_7 :=
  sameXY _ 0 0x377edd4496e30af7ae18a8014f2a4bfc399b2e22da127088c9842d4d54252649e695 n103_6 prime103_6 (by decide +kernel)

private def n103_8 : ℕ := 0x13cd5ef4dcc4baa33bea625e8a3fa1f6400509c050b8797c029b49cdd885ab39f80177

set_option maxRecDepth 100000 in
private theorem prime103_8 : Nat.Prime n103_8 :=
  sameXY _ 0 0xc6f1ea02e102ae932eb16ecda3298b65523df18366b5ac7a359acc2478d19d692c31e n103_7 prime103_7 (by decide +kernel)

private def n103_9 : ℕ := 0x8853f602c5c40c5af9e3bbda95cad5d8da7bf0c3b7818cb135cf505124b7120a32b15f0fb7

set_option maxRecDepth 100000 in
private theorem prime103_9 : Nat.Prime n103_9 :=
  sameXY _ 0x7502995d669f71c279bf9d6e02a7a9ff23c1e0a1f200094c97e6241478faf40064f33c47d5 0x28c7b916d7ef0ba16ec452b16c384bbbb4908c6396d1a01063af6bf2dff6da7767bc32f9e0 n103_8 prime103_8 (by decide +kernel)

private def n103_10 : ℕ := 0x3dc97af36f7fae6e3cb4248eac244616df5b746c0c89f47031d4644d01047a85cb9a622af0569859db

set_option maxRecDepth 100000 in
private theorem prime103_10 : Nat.Prime n103_10 :=
  sameXY _ 0x196b1e055028c674b8512409a3afc5ca76385805e9bb502ed22db3a4a5e9b1dd4fa7abda89563ae9fc 0x31c2d96f10bc6a45f3496af81e54fe445bd340bd8736543ee910581feca2ffdaca87ecc29ecd8b965 n103_9 prime103_9 (by decide +kernel)

private def n103_11 : ℕ := 0x1138d435ac7d274e38dd2787b6476bff961e263bf6b0ebbe38bb477c837d099cd224ab5e1202383a0fb0c54da56a9e7f

set_option maxRecDepth 100000 in
private theorem prime103_11 : Nat.Prime n103_11 :=
  sameXY _ 0xf7402dcaccfcc710fcae84a71a4f72f9d576fa12077fc34dd93bd4c9679a79c12f8dc0a0114cfa3dfa6c0f52bcb2a28 0x1070dc7be8dd418ce9298917ae9579c9fb7a7ecd6324f6daf17de7c5960679a8f83d0a3456a0ea736cc55b59d1924803 n103_10 prime103_10 (by decide +kernel)

private def n103_12 : ℕ := 0x6e8d65036d274ff1bf76739fc56b59c695bfaa283ef3991cc3f88beb3b90901d7f538e46d4dffbdaf45b91c0ff3bb4d74e90882b

set_option maxRecDepth 100000 in
private theorem prime103_12 : Nat.Prime n103_12 :=
  sameXY _ 0x1af11a0e9dcc20b5505aa25d6260c23c7c53844fe472a1f0b8f20c51a30f4e199d9ec7ac2ee209edb7c4451561157b9bb165e67c 0x8b53364cda73adf6dac4117a3ae29bf3519ca415523be43a19ae4459d4e4c2aad76fdc6eb8ead06bf60d5611d5c7fd7c0cda550 n103_11 prime103_11 (by decide +kernel)

private def n103_13 : ℕ := 0x2176826c5a811f3dbfa11d9d8364af6b9101c4c4309601ff69fd71bc3d058d44c7c3fb0c1337c5d2b82c071e129324173ecf715c33e3

set_option maxRecDepth 100000 in
private theorem prime103_13 : Nat.Prime n103_13 :=
  sameXY _ 0x17b79cf8c29d78503cdf4ee33efcc2153d6ec0a7fd2c03d9bccc0c2bb7fa834fa3672f36d3ff1df3087708663deb9766580aa64a4cfb 0xcfb9ae9ad841f2e2dafa2d95e0392fb24c9daff5f69672de2ed3834cba1771ce03c2f8d0738640e3b9323eb57c7403ced554dba3b75 n103_12 prime103_12 (by decide +kernel)

private def n103_14 : ℕ := 0xbb977be5acdd1a4308e41525a335cfe5e3470a3054deeff2f70cec358b9c15b1ba6b067dce2be7d2dedae69c7a1e91dd139c883cc8ccaeb

set_option maxRecDepth 100000 in
private theorem prime103_14 : Nat.Prime n103_14 :=
  sameXY _ 0x51dab275833e147a5e3651a3c84a8083203bffd6ffafc347f05d0901ea337a3147e0352cb4023b1b2eadef45fcc4ab71a9da6bc616d687a 0x35b9e9db2eb4a6ba3c0e0115774f2c3e4837f70da83cfd5ca721b2d7218ebf130f2bb939719afbee941ff422ddbe8ca1dec7a95ec20c471 n103_13 prime103_13 (by decide +kernel)

private def n103_15 : ℕ := 0x2079c2056b5488e761de883f3388b55d32c010de0cf95637264fdf3667b2bd1ed9d2f42e33dedb33023a5069cb91246d4326112854ce70732677

set_option maxRecDepth 100000 in
private theorem prime103_15 : Nat.Prime n103_15 :=
  sameXY _ 0xfd7fb7a6cac5d172bbc6e39b41c9db74a28b3b837d75c3990526ee1b2285afa438f60174f190cda8bc20022ccb84da7ea47aef352b257284f14 0x3a62f22ce07adf3f05ccd7af55938cc1647a41be297d0a53be41bb55cf1c2e60f448db74340ffc7dfff0ae57af4c77e0ab2947e96783c6a4d1d n103_14 prime103_14 (by decide +kernel)

private def n103_16 : ℕ := 0x36cd7769251ea706752785eaa6f6b20d45a41c76b5e4c17d10a6c8abcecf3477e4b6f47e50c43ccb520e4b4f7ec747ed9507f53af73bbac4645c9

set_option maxRecDepth 100000 in
private theorem prime103_16 : Nat.Prime n103_16 :=
  sameXY _ 0 0x1d91eeb0f0a2a193993e23887445516c5f69bc04efe8c374ca45ac440d1450eb041186d9a72e10cb885dc0901c3ea16da11d1540fea5d18746b3f n103_15 prime103_15 (by decide +kernel)

private def n103_17 : ℕ := 0x190be7930df70255f38b10343e4ebf6010d4010241218c6e289c39b6858708c88e4a99be16da9a4f8e9646affd855dcffa308db63a0ddbb915916f5

set_option maxRecDepth 100000 in
private theorem prime103_17 : Nat.Prime n103_17 :=
  sameXY _ 0x11fe2936198cdb3c468b71cf882e86f7ca2bde876d88510f41d0ff5906bc5cd15545bb30b907f342606c84ae99aac90e1c12d8bd8af5c735c343231 0x181083b9236c577f18b293c516a87569e67590caf049b7159ca4b6abc568c94474a8630a422c9a396ebddc6c1e705b7dbd213e4be98a30141881205 n103_16 prime103_16 (by decide +kernel)

private def n103_18 : ℕ := 0x18b6b8d920de3b389204bd6c16f1344dad12e3b081bd73c8e5c493b8e2cf44f5961a3ccd8c7250324cc4cd8db8fbebf99f730230dca2e0ecac99079a0e2bbed3

set_option maxRecDepth 100000 in
private theorem prime103_18 : Nat.Prime n103_18 :=
  sameXY _ 0x67ad4951a2449cf4ae3b3862c0f5adc3515fc647b29c04cf9123b701e9e23b05148e27a697194a36897fbe74da5e376f36c9424c6b59042da452f3718b8e94f 0xbe10189ff0d54728432eb96f98685d5583b9385415281f1876f42f0e8abe123481743bf38c7a2354a4022da75b8ddea3d57c8011428a05abfefd17cd1b7a450 n103_17 prime103_17 (by decide +kernel)

private def n103_19 : ℕ := 0x10c1e8de9a7ebf7c0807cfd1e51889c14ce9b78e1badf86c48ff749d25fc7138c88e18d5e1668b15d126a3a6dd0043748771bb428c8693c588497e28b0aaee40a9f3ca9

set_option maxRecDepth 100000 in
private theorem prime103_19 : Nat.Prime n103_19 :=
  sameXY _ 0x8a603b60fea0f174a941378e35eb30bd96435fa57777469232cb3939057787133c8882b767b80790d3c09f6806a9e61cdde7cbd46cc883c16ebc6064a49ada3b525575 0x6329cf134c024b6eb44cce41e48f003cc64b6f5aaf18967e7fbdfaf74f7620e44234aa414dc0c0de51a0ed505cc0f4f9773393f8789e96bd8b3b523f111b6c5a913001 n103_18 prime103_18 (by decide +kernel)

private def n103_20 : ℕ := 0x417575a58b7f1bfc7f5e83cbe6e7da1b1470f5031c1f9266fd25df85dc621a45cf6b014b3941c4419941774cc3322022569e84687c6cd44c09dab6665bdbae42d77ee3e3b1

set_option maxRecDepth 100000 in
private theorem prime103_20 : Nat.Prime n103_20 :=
  sameXY _ 0x2237917793f220e6b8e330bfa51ccb2b4b13636d0fed75b4fc46a3b0582e58d0c65de04a180dbe3e5430f1db9a889e9138a67b075b123e724223f3fc298dcaa5e60003e59c 0x1a78d30b2897f05842b5f207aecd95d0a68b74c39de0fb01eec624ea16f657acd9565327229cc91c6c840a623e1fdc527845bc8e386433ad44fe11b865122ed7a57955290a n103_19 prime103_19 (by decide +kernel)

private def n103_21 : ℕ := 0x795fa6d1d1e8a5a9aa0801117f522b2ef236c48f5417a2f03d6dd737d8240466f43ec09d0fbe8c7de47241f640d224de2d520872373a163f4a383ed052997261852bb21afa4c8d52d

set_option maxRecDepth 100000 in
private theorem prime103_21 : Nat.Prime n103_21 :=
  sameXY _ 0x72ae9879b3516ed847bcfa9cdef55477104ef49d374efacf1a64214b0ef5ad3196843bde4df745812c0aaa46755987fb56d5ca50727db380b8334cf057ca27aa10c17b7b9da43bd1d 0x1d09066b347ff510d24260029167f529dfa0e3bcc7d4d28716b0ba2c49ab43ffeae9b9f68711a7747ce816cabe52f00c3e19b45f4375c879244db330ffb95a7efebe33a1fd93ca461 n103_20 prime103_20 (by decide +kernel)

private def n103_22 : ℕ := 0x195260ab038876e24a502b1d8f1193f07b8225305533ada339f7d4bbc77ead1f5cde20c210725daa2003417078dffc286058a5ee51a45e4dd8a3cfd9c73cef696696ccf1e09208dd37ade5

set_option maxRecDepth 100000 in
private theorem prime103_22 : Nat.Prime n103_22 :=
  sameXY _ 0x189b386f1092b8d9f69911aedc8f723c81dc4840cf59d891d33144dff67b6fd6ae9a6e81babf859775b4ee42c2a7711f84fa38dd731aeb1f16e028d51a266bbf36d2dc1481425c7c646f57 0x1857d4187b61417fe77eb1ce30dd0f3a86fff39d33eef48d34db029d9a0261cd1da4fda4f650f8184ec15149a4cac36449466796a330d126c1c3ed07d5953dd1a69d17472c6b6a3f0954d7 n103_21 prime103_21 (by decide +kernel)

theorem case103 : ∃ p : ℕ, p.Prime ∧ (103*(p^103-1)+1).Prime :=
  ⟨53, by norm_num, prime103_22⟩

private def n107_0 : ℕ := 0x1bfeb856b3210d0dd7b21db7f00aebb7

set_option maxRecDepth 100000 in
private theorem prime107_0 : Nat.Prime n107_0 :=
  sameXY _ 0 0x1977a43537a0818ea1a2d883330487cb 34988491544027490494017 base34988491544027490494017 (by decide +kernel)

private def n107_1 : ℕ := 0x5009d6b83b43989699de52c3441b9a31a214a734e7

set_option maxRecDepth 100000 in
private theorem prime107_1 : Nat.Prime n107_1 :=
  sameXY _ 0 0x3dfebb033fc8000594b2408e081a46c962ca69c0fe n107_0 prime107_0 (by decide +kernel)

private def n107_2 : ℕ := 0x20fd7414fd3d638a2cd5741b47e1ae166dc6d9fac4058a57a41

set_option maxRecDepth 100000 in
private theorem prime107_2 : Nat.Prime n107_2 :=
  sameXY _ 0 0x1049fc54b4454196faa7e41aca3ed3309ce84509a4c373aff27 n107_1 prime107_1 (by decide +kernel)

private def n107_3 : ℕ := 0x14864f6952f1625ea616a8a53d01ced3f2011291f4e49f7ac5c5723

set_option maxRecDepth 100000 in
private theorem prime107_3 : Nat.Prime n107_3 :=
  sameXY _ 0 0x119c36321317b04a0e60fbaa33fcf7a222e8feb5f19e72df1e7250a n107_2 prime107_2 (by decide +kernel)

private def n107_4 : ℕ := 0x2502998af1ad84dd0bba7cea09cf0fd46126668a19837babfc2c2bd6674aa49

set_option maxRecDepth 100000 in
private theorem prime107_4 : Nat.Prime n107_4 :=
  sameXY _ 0 0x1509b93064be2daa3b8d93162a0f28b4f7afe2df912af18a2ecfeb292f25124 n107_3 prime107_3 (by decide +kernel)

private def n107_5 : ℕ := 0x86dc672a3201bec1cf7abca8775a08b86cad133b89edadd62a5572ce09451ee0d4b

set_option maxRecDepth 100000 in
private theorem prime107_5 : Nat.Prime n107_5 :=
  sameXY _ 0x1bf2675e049d6e2af3613b6bdb3e7a6810507ffef483d755a9eccda48839410cbc8 0x85ef983b04f2d5fe3deb310ef6b9bfa74d5eaa2ada22577e671c5448160820c1fd8 n107_4 prime107_4 (by decide +kernel)

private def n107_6 : ℕ := 0xad5ea71bba8596337806ca36a0601137417e51ce3f3b7bff66b69a36a435d026590604ad

set_option maxRecDepth 100000 in
private theorem prime107_6 : Nat.Prime n107_6 :=
  sameXY _ 0x64b419d571eac630aa9597c8ad96c3e4dd644ef915fee32a5b4a61baf0db2de1b0feab31 0xa8de7d2e147aea7d769ea473edca28042ac560e84cdbdd77dadefa5dec836628f8525a31 n107_5 prime107_5 (by decide +kernel)

private def n107_7 : ℕ := 0x359029df9b7b06cf57373dd750edee1d3cc9a7b60b8765a6baa60c3be26bdda0450506cce31c79f

set_option maxRecDepth 100000 in
private theorem prime107_7 : Nat.Prime n107_7 :=
  sameXY _ 0x2a9577d6af3d1ad5452d464d5dd17cfb3afc94213fc9d1c52ebf601bb316de95089fac8261980ce 0x4b96f2254d3e6e900d30ffef8ae41c98fec6bd313c1ad7f39582becb119fbc59280ca553bce409 n107_6 prime107_6 (by decide +kernel)

private def n107_8 : ℕ := 0x241c090a9b9c272e4546e0b3a8b1f6773bdbde0ceedb0afcbdbddab3c0063f78640d8c6f63a1c3db7cd

set_option maxRecDepth 100000 in
private theorem prime107_8 : Nat.Prime n107_8 :=
  sameXY _ 0 0x67fc43590372971287c260c92ce3b5de08b7a0330fca682b5ced78f06b74cb37164934f60850dae582 n107_7 prime107_7 (by decide +kernel)

private def n107_9 : ℕ := 0x11fc1b2d41af0b8e234bcb4576bb199520a119e2be7b4fcaf26e2b04f9c57d274308cbc0f632a8b656dde6f01

set_option maxRecDepth 100000 in
private theorem prime107_9 : Nat.Prime n107_9 :=
  sameXY _ 0xa6fc4fe7eb55b7f18c501460051cbe9bd9360c9193c02e569b1542e410840d7b86d420e9e9efe7c20c31f6b6 0x4cba934f6d5f655795b94e03ae5c04c8a29b6a235cc82b4dd082611e4b9996910e0a5e4a3e996e20e542e22a n107_8 prime107_8 (by decide +kernel)

private def n107_10 : ℕ := 0x15634aeef47bb776300b2acf8721e1dce9941ba75731a7a0f2cb5563397f544dac8498cfea2352e9cbadcbae9a16ad

set_option maxRecDepth 100000 in
private theorem prime107_10 : Nat.Prime n107_10 :=
  sameXY _ 0 0x7f9a911971c030b115a3734cfccab01e81d021840b5fbbd12532b617e10c84345d266109ee34c1bd0f8dac32ba38c n107_9 prime107_9 (by decide +kernel)

private def n107_11 : ℕ := 0x6bd88ef47b1d6a4c608ff8bb3ccdb34901a3a24dfc459db54fec7fc8c3c21d7777959d590474db0ea9bc84d935f9d846bdb9a8d5bf9

set_option maxRecDepth 100000 in
private theorem prime107_11 : Nat.Prime n107_11 :=
  sameXY _ 0 0x415ad2c980e9a24b5270fc7c3d582907a4395c259a891aec243b2d0314cc1d3e21b300b167b2476b9faa0a5686c4fa0d6d84c083b84 n107_10 prime107_10 (by decide +kernel)

private def n107_12 : ℕ := 0x1fe7bc40edfcf457fe8c299a264a7f76033a307aafe73dc6c78615bdc8a8e93a3498014dc7fb93b4a16e6dca35ef643de4fdebdd6b8f5e0365038711395

set_option maxRecDepth 100000 in
private theorem prime107_12 : Nat.Prime n107_12 :=
  sameXY _ 0x19111b3eccc6e1a20483c48471454be1987208d35f21787f257e94027349e349fbd6520b1323e27611030076ac091cbdcb94d7c06be78e8ab3e224fa74f 0x294bf58f4dc21f1ca035b8d8201acb57a31d6fe3c324da1f76dd61d93f9b162f58bb665def4580396494abe765b26d3c112802f62f12caa733a9533c46 n107_11 prime107_11 (by decide +kernel)

private def n107_13 : ℕ := 0x47919208a5d8ab1a62bde85208649c6a78bd473f3514765325108644f75ce51ea724f393ff03e77c0c1721debdf9d127107ba3321fca36316164151e667359

set_option maxRecDepth 100000 in
private theorem prime107_13 : Nat.Prime n107_13 :=
  sameXY _ 0x43955ad6447e0e657a9b89858829224943ef3ffad10724e62b063842f50e5b2fe3926c5528fad375ddeb241ab0fa5dc6a0a3c87fa1938f883e5e281de7873f 0x3563f3f80efb8c7608ba137151912cf2834ad54bb793b24a9c8e968c42ef93b027426b17f96371d97b60ffd2c0dbebea39e6e9c8641a29babd792736629fd4 n107_12 prime107_12 (by decide +kernel)

private def n107_14 : ℕ := 0xf456fc918635b828151c5b2810a77e038036353dcb37dbf7dc8a6a6774832638e1b1f07d201c05fdd1a691a6068149bfde864f1d85cd4bb4d7ffe44670d2b0bf

set_option maxRecDepth 100000 in
private theorem prime107_14 : Nat.Prime n107_14 :=
  sameXY _ 0x644f90deabe02f5c5ffab6342bb5e251039ac2c1f44acad8f57589f8c785f1779fea1e93399fb6f295c593f08a86e520d4e59dbf332433be1e6c7a589e21dbbb 0x90700aa77c1f9f11029dde24c29d4ed31fba9c0135934b73c3b790a1bdf0387cd6f0aa761b050ad836df06a4147903e89c3b828d502633895b273463c71ec2c6 n107_13 prime107_13 (by decide +kernel)

private def n107_15 : ℕ := 0x20b0a34a7834afe35cd30b321c3a689bf7e7409f8470392de94184bc57568bdd1edc6e40cb482a9899dc818725f36f47bd0135efa166b73c2b905044c316b055dbd

set_option maxRecDepth 100000 in
private theorem prime107_15 : Nat.Prime n107_15 :=
  sameXY _ 0x12067cd9f39c4634119f49268d6f5b62ccccd51265b172ab0ef6b99d7e94fe1e7cea48e66fea0aeb715fcf371a1ff69870a0b44fa82fd61e9a3c7a6f1bd5862ac3b 0x18a75900e3cf6fbb89717d4a8e590e76969cfe4996fa414a049a28b6b18396f81cee26a45f4bd0cc8ce221a9726a59abd38a6ba766a15509f6eabba40bfca28e749 n107_14 prime107_14 (by decide +kernel)

private def n107_16 : ℕ := 0x463550185c148581f127adb5693352b3da1a8f894566e1bb057abf330f88fd193d99c188ed74ee234c22d15291c39c7628dcb030edaf3730030a825eef25382da4834c392d1

set_option maxRecDepth 100000 in
private theorem prime107_16 : Nat.Prime n107_16 :=
  sameXY _ 0 0x20f51d7022c277d6f392d83b1e97e376ce69226be1113812e67302dfaa02a387fdda4149ad9096c8d578200dcdeaac65c8389c59c17b1ce154c1e99119d045d9f14b77f96a n107_15 prime107_15 (by decide +kernel)

private def n107_17 : ℕ := 0x1c2de5e5c6f53c95e78aacf88ff95971afca291c589b0b19d073043dbe7c3b95e1797674bdcbeda7eeb7c1dfdc27594488a806c93da909bf9c043f733c9881621fce75cb944579

set_option maxRecDepth 100000 in
private theorem prime107_17 : Nat.Prime n107_17 :=
  sameXY _ 0xe43760334ceb814928c05181c74c78378a7ffc5f361ab166d3443d1e58a47d71792d17a32ca1b8b2ff5d41b837c5dfa048cbdaa5b0d78b3c8c56d351b107910c760b110955f8b 0x157afed69b86e3e9921f2bb39c106657cdbc889d2505d0e2173d8b985ddb84635d35f9dc454cb9b8dc24cf955504411bb8037bbbbadc1a8635d45c4e4f67fa25fb8f3634794a0 n107_16 prime107_16 (by decide +kernel)

private def n107_18 : ℕ := 0xb01edcdc1b7cbaa8e722b91183d66f068aaf80f129c9056156ceda81e6887468c137245e837c51cd14641f843200c293e47a48680cd6ee2ed61d5d601238691fc4e65e86d2ddda1

set_option maxRecDepth 100000 in
private theorem prime107_18 : Nat.Prime n107_18 :=
  sameXY _ 0x8b24562b158902e0358b0993d9cec7cfe10404e5f76c70eaa6cf42e85bffe88bab1df19b0ed3eabced45dac6aaf5417dbe8189a7deab59be28bb0ce32f0a62a459ff9a3e5fcf194 0x1582fbdb068e127ebbcb1c2d84c163861a94727475b392bb4e6cbf39d2e6a2a07feb1518df3e44a7db6aab2424f235a54c7cd1d8cfd2be83636d93b28aa1df9c711f3a1f9eaa5c0 n107_17 prime107_17 (by decide +kernel)

private def n107_19 : ℕ := 0x12bb284940c461f21aa50762c6df7c4ad81bee5ca60bab1c7c357be934be9f316c1c97543771caae7f77675775ac0067fdf8cf0329d7964538751a78134e14b35f5017b39666a85a1e9

set_option maxRecDepth 100000 in
private theorem prime107_19 : Nat.Prime n107_19 :=
  sameXY _ 0x7c42f661c66aae9d17774b3412362dbc92382f423556c019cf328f20d5410602e8289c3bfcdf237171d28c113058781e0003b8cdf60d99ddc603c2b6fdb53f374a08ddafa51b0044ea 0x2a5832c889e831534cc3e167c40b490707241ccf6517b6d0e44ceace57837b2894a21c3b2686b233561e8a7c9d8838bb2e8f75f54b7ddbc5c0c2089e1abd5f536b528ebdce810dd196 n107_18 prime107_18 (by decide +kernel)

private def n107_20 : ℕ := 0x3a88dde4ea65b2149343b714ad7a6469e35748e186e476b904272338c4d3b17a71d958e72e256b53aaf0f7735ffb7de3c6af1750de1a559679acac94dea8461e6ba4eec2d836576e4e9b

set_option maxRecDepth 100000 in
private theorem prime107_20 : Nat.Prime n107_20 :=
  sameXY _ 0xf0e2b647b9d1e439f13f1e1f8d4fd631dd418534a9aefd89441057ba3323f550cbcd635e47a8400b8314142f4ca87dc79b7a4efb57bae9de2d0668e7389c4c14beb8f0aabfd1b03cf19 0x274ff1429036382efa00d65cc9a8135f625dcf72963cdf046f203078c30cfdf5398633f62ea9c141c3de1f9674d3d9ef10d6d9d45e1445be9099caa94b0e33701e66ecf01bbdd7ecfa1e n107_19 prime107_19 (by decide +kernel)

private def n107_21 : ℕ := 0x130a7b7d799e7a274018e798bc5b1871a8f9b834c0ad9b69e8ebe53980ce8a44b4597e908319ed5ea91dabd7d4cb7b16fcb2e6f6d10913bd6b6c4595ca1e378ba28709d27f2cbfce82e0d53ae7d

set_option maxRecDepth 100000 in
private theorem prime107_21 : Nat.Prime n107_21 :=
  sameXY _ 0 0x459f90d2e10d5a30184856c3763d654b1fa33b0c2d715ccb1a2203af0d051556c4f31eaba2a2519de837a0d7d2cb03c1e516d8ad5a1c7a051c8b973172ea0bc5d43c4e81869081fe4645f476aa n107_20 prime107_20 (by decide +kernel)

private def n107_22 : ℕ := 0x376085a7e0abe2d8de8fcef52fe5dfde1b386e2220aa9b0fed13a067ce782ad5e3b515fc39a29fa6c47d69167f7ab2067a471b480f32b709d26ba17f68c37117361508404a242f33bc9e516504854b6e6100f

set_option maxRecDepth 100000 in
private theorem prime107_22 : Nat.Prime n107_22 :=
  sameXY _ 0x112c8af30a4c43342b092b36576db8dff6fb0ca24a32d09e2970c35233b176e04ebb3c8a13a11b48a4d8757ce7bf33511024662d68752e517623d8467bfbb2c937a86d4f8eb9e7277a21a00b10660c9234a5c 0x5adae17ae3be26d50d6d41e3ceef5490ff9064a0b6b22791b27476e63a3fbd7835ba0ce8a3446814cb4063e22d79d5e23b6b4426b26ee61e1188ae366861fc6f2ff3462037e7ce46533975aa568d4ff746f2 n107_21 prime107_21 (by decide +kernel)

private def n107_23 : ℕ := 0x25eeaa8e1ef72ebd828bd19afc01c0d4774153692ab84972a1c277aba0004f9b4d18a31626324a11551fc65396dc5e9d050b38cb0379cd05a8c5fe12ee4931c54af3fbd166e99a8d122895399f3ae706a8cd628ed83d

set_option maxRecDepth 100000 in
private theorem prime107_23 : Nat.Prime n107_23 :=
  sameXY _ 0xa2b5a5a08df6347e4c774be101b9515a6db08b4d089afb923295239016aa6be6991e133cdeb8d86d580959b35499c6b8f32d9afcb160cf1b6c8a318e978da5a0de6dc63e145e11ae97e99be9334c114fa57f0128585 0x858a1776bab368fae32af7b76769ef03c64417bd8cfed94cd6ff771a79a3809e8b8d446da2c100192f6906172a04fab6d7141cdae533cca8f0302a552f1bffa7ba75c4e727eccfe184795274714bc039531f11b3734 n107_22 prime107_22 (by decide +kernel)

private def n107_24 : ℕ := 0x19ee2697272af8f38c3d9448f24532d13d85a804e433fa355c93efce5260366b29b3d77c241c60a1d930b88b18c2f8f719b0f581336d5e5b81f43c9a999f4658c59c17254a93bde4cbc8f1c525d578e71b652956b2173f

set_option maxRecDepth 100000 in
private theorem prime107_24 : Nat.Prime n107_24 :=
  sameXY _ 0x18b43a54ed77f84b4398f98cc4e66e270edc448e112d86bacb148732230ab7c1d0c7fd8cd89776dc090b0b711e86d6e526e7047a01c9262080c2c2649c89e7c618e69d9ca2d83ff3f3dc05ba1275c5c0122bbcdf7ec3f7 0x23a46074ca1a3b2a736211da04b6688f4fd1a19d3583124b593aa21dc968eb6dc2698dcf2d73d748ce0501e0b2b06f9ec350f2472dd3283c78186c74c1e625db53ae6b604575933f4d678257f469103e850f28a36c656 n107_23 prime107_23 (by decide +kernel)

private def n107_25 : ℕ := 0x262b9cb9f8ba011e06244a9c9304a95c9b86cf5fdaf2ef33ef5bf21530ee995373dda80403a10fdf7fa35608c2a9c744314f2469c9ed69e2798d89c1de4d1d14d9fb72571813be5e9ef42b9280645ddc86510c2b6742102daf534291

set_option maxRecDepth 100000 in
private theorem prime107_25 : Nat.Prime n107_25 :=
  sameXY _ 0xe9d287cc09f3d90187eb5395e74f3d8fd8f266d8ad6f8458a09745ae487b8453bac0a356fe966acca88bc9c7332c79341a0a783a82ade952cdaee456d24d9fd025e1ed725b084bfe882aa7989e56cfad6e7526f8411132447610845 0x631fa1999e96cc3dc8ea72f12884d4d6e4697ccc8f97cf2025558f81305b3197298ce96cf4d2e8c79d6f3170cca9585f8b2e4968d14ab6d9ba86185373ea6249a6723b7560bb1953ac4990998e9658fc791509f0efe99852fb4740b n107_24 prime107_24 (by decide +kernel)

private def n107_26 : ℕ := 0x14472b42cc22d097f34347a32e1a79f9329f9e2aec510f139728d89b41fec174558dc14221ed906ebbcec5b4a76a3921c2e81ab8aed0b4bfedca22ee5e53b0c7cfc3c62b079e1c8777018d865c727160286f464088aee6d9b57333db19

set_option maxRecDepth 100000 in
private theorem prime107_26 : Nat.Prime n107_26 :=
  sameXY _ 0x886b3c08aa2b04bbf986a6a33cdd16926c7f6b78136a238f564045e769d882c06624971f7899145ebde9ddf82976c04f33369fdabf8641a8aa5fda0a602e92228a8babbc44482d12b264b49b39d71e65281de69332e99f15ff324711b 0xb29f8d64061c52a1fb55bfdadc59096f08d02be41470f79ff2cd7eab30179cea2160f8a2d6991dc19ce742537b3c378fe4bab4a47d08d1268db553f596445ac2a1449df557f7ebcd82225aa1b0ec2692e0eba944a385589b9a9c8d9e7 n107_25 prime107_25 (by decide +kernel)

private def n107_27 : ℕ := 0x744aa4f872f1288169f43734b0c596c03d71a2f1e87e5c9639411f3561d91d2f492391ef62d285ed0acd2f90a69a0cc0f7641962e4d4b197c2c1fee70fe20e5a07146c1c343a3f8b22faff3b4eb085cca6eece4babfec261d66715ef2cbe1

set_option maxRecDepth 100000 in
private theorem prime107_27 : Nat.Prime n107_27 :=
  sameXY _ 0x6449fbb539ba395520f17f3bc171c451469cd7452ab5f2026db1958179008a910c7cdf40048c8d1e1c283f4020dd92fb7f2a5f1f690b09fc523f529bf033e9a9c766df0fadf958b32dc6c8356142b0e7eb98d7d5e0cefb0daace26b420a4b 0x536be94f214ddbaa8e27814998bf79fd7469a4dd4ba2389a17345791083d0c12c092d682137bda8c6fe5092877a9ef5def89dc6c568d79bb3b6de47ed89b5e482425ca1fa7ca71621cac1608ce61438ef3ed3b82252501d9d4bfe81972f85 n107_26 prime107_26 (by decide +kernel)

private def n107_28 : ℕ := 0x535b3097b8f37337c81189ab53f647ad98e7f91cc6a7e8381e7551ae2738e128f799598ce68c6b9f4595ee0fc982dec8e6298aa5a1bc84ac1778a04a2b5e25bb8931995db803f13488e2916339699c42858f7106680ae9d984e8b3ff2da6062136e913fbd

set_option maxRecDepth 100000 in
private theorem prime107_28 : Nat.Prime n107_28 :=
  sameXY _ 0x37eac5662329eacca333b16b865c85adecef375dd2d04e29ce28351a81907232aa34b2c84053f60bbbad9906930704e1b349dc403b58b838d9efa9684ade28e7200e62cf6e38a5c887fee8fdc941e6f94cb58154e3c01b29b67e76b70ab6285f16961e102 0x2b1bdd8edf538d06129e51065c828d08e9a9938f3427defc21e089b5974813bd70ebac86dfc2e7df57cbbf6ee9eddca398471b39d6514f531bdbe6cb7044931add18800a140b531424dcf870ab763306f3190847437002e196e9b93656652e4b6f2c3746b n107_27 prime107_27 (by decide +kernel)

private def n107_29 : ℕ := 0x17c500db43bd6bdae80d0041daf13a70809a260934a5e13800af744aa92f3834ae9aba892dbe0ab06ad7c0e28076518749a1d69ac5510985c284bfad4f95ebfb816fff6a5e6e4eea24a7ed2ee40ff4a0f9f190ebc9c51252886cbae4ec9623f9024200bcc73

set_option maxRecDepth 100000 in
private theorem prime107_29 : Nat.Prime n107_29 :=
  sameXY _ 0xe31c4426d0095099f81b65080158424f2f93308004c2c09e3136b10db7966af62831ecda66d96d5a46382a5d21e225cc595c24b938527e08cee6ceb35b1c1d6d092085317fcabf86f049834fc635e975da4cef700f378cab3bbec813e3d91228acaf36246a 0x17bfc7906e66e51e300ecea262062255320ef391a182d709ba26d62b11aa59b8d44bb7d0819c8e4f6508f6d0f128651d87202b3ba7e77f5e0509efb9a6b79e91b7258fb1716b8695ad27e1fc16fb3b869756c8df0c6dc5ade332ae5fe9aaf59ff3aa044bac7 n107_28 prime107_28 (by decide +kernel)

private def n107_30 : ℕ := 0xa301427892352b489ee725b5d047c4ed6522821568c323c25283b5b8598036b00b8237346c37d7479a6fbc66227b5245c7d715219c0a8ca243625b54b16682a48ca886cde3697e576a5054bb2a1cd31fa667545e8abbd668469c2375b25f76b5f3098464c532e9e56b4f

set_option maxRecDepth 100000 in
private theorem prime107_30 : Nat.Prime n107_30 :=
  sameXY _ 0x18a3ad2740c20382d33d99740dff759e893ac6016fc73bc1886d6964f6bf1414bd54a6843d97a97795ad59ad9b765318c3414dbb674147db0c57964405fa75edfdee60384c1bf04ea95dc7702100e3add990891f4eaf2440a0164947884a84c2db3680c6e4b863c1403b 0x6c8c806c93aa24e6b0dd1285153c8ab2e1d405174a6b4b691062a9eaa6f5b935567fa46658c9870ec3909f6a542c6f6876786158531e94740631346aac4289ea60e71f6a433d56ff504a53cc6991d24601f4df5ebe4219c802d4411843451f16c51284d1e370347d7b02 n107_29 prime107_29 (by decide +kernel)

private def n107_31 : ℕ := 0x5d99b92b3bf487dab33ebaa7669936145112d0b24b280d889561a158db649f67169bc5b31a24109e1dae292ea5ccd03e11c081224c924bc9e14db6772525c0457d5ae00c7041fdbf8e6045d550db2f857778a4c35d038d7d044a42f5b15d2e3aa7b9ba27884991150c495b

set_option maxRecDepth 100000 in
private theorem prime107_31 : Nat.Prime n107_31 :=
  sameXY _ 0x849857a6916103b0482b54662039acbd05ae14893d18080deddf7da5a39ea7bddb0d4ad820057705785f57168cecfe5fce48b9d589d939b21228ebf6c0f7d435d2aa3ae40073ad3bd60d3e685e9abe5e5f44ad1ea80b0875fb4e6f975720f3991ee96353ba28656450da9 0x49f550de2733bd6ed4e43a5fb561db423cfaab5d3806155c083179406d4dfdf0176dd965766a9b7a74319efe4baa1331eb353fda7aafd570204bafa34b95c711ead7c044af36d0015a87262ec120d98396b4eb9da036dcbe3b8def44e11c0e16339ba6215fb441d5be2e8a n107_30 prime107_30 (by decide +kernel)

private def n107_32 : ℕ := 0x449c1e4078cd710f446c20aa573abf5e2250533dce33d998826537ad09de2e5c552b649db07c2b236eaced351744d083abad61f9b382ef0654bb6a4908a66b539f2ea82c64a115470bf486147dbec13fb1c779844842762974222d6a8c3294671f9a754b7cf8cff10afdd3e19951fb

set_option maxRecDepth 100000 in
private theorem prime107_32 : Nat.Prime n107_32 :=
  sameXY _ 0xfa186bb62c07f2616524fbfc8ccdf516bdfad44043859fde51f0b48df39d389a6e7c202eaf0170da029712fc8de9ef6e6bc22a513f48f4db4bb6af16c637959d7aaa883920b27c253d737d17bad781aba888ffe9d52d754a820194738f1d9d51214cfbd797fef7a1ac1266d849ad2 0x9ad1137ba6ca5673beb1edebe018fd0662c971c02f9a49ee6a7b612a16bc55c3540959f9e504269ca4c5c02acaaff86c620b48fc340e2d4cb5645e6ed4d56fbffe3d88aa4efab2684e2167039c8bfcde6fe3e2d13f3422ea08a23fb7fa9bb6b04a34f96bc0da970cc4ffa635a1d53 n107_31 prime107_31 (by decide +kernel)

private def n107_33 : ℕ := 0x6f2dd36d8d413893336a0f36c775ec96342e95c38922393c885cb0a6609b8eb412eb5efd1f3a558f5c9a2c2a2602bcbb3db3e761b709ce00119707a09972f3d65003b1aa6ef5b20f109a9b2a2cd16c9fbd4cbbb4b36937bfe921fbe20c8fa8cf0bf2f6dff6f83402f1843db7f9b57d63a4d

set_option maxRecDepth 100000 in
private theorem prime107_33 : Nat.Prime n107_33 :=
  sameXY _ 0x679206ad86845d1d92d24831e1a83b83e00a411da423379cb636e716fd9ca4a81ad75e5cfc7c51a1be0f84d28abae7769787d8fe781edfc53296f79fd8a9dc0c0f63e4ff1ac04b3ab2ba3a5aac058aed7338c82cc1255b9aba82aae545d7c00338f542216fd2ce041acb3a186e450f62c50 0x557b8b99e984fafbc8d2fc8c83df28d31aa051a252a8b3a06b425b8c694930f144eb1a9a374a8bf6e51b64d0937cd33c5bfd54fd95367f187d9c6cd35eda0696d791bf2b7e96182284d9248cdaf00aa17c1aea81268168f25f5d4e107f0be6e57e3ca81c137ddafee1b27af0922e3ba69d2 n107_32 prime107_32 (by decide +kernel)

private def n107_34 : ℕ := 0x542d0579ab80837025df229b10d1c2c3046bcdbc626380eefa3b927045b882920b2b8383db8ccbdfb9e3cba45cd59649b1124594e9c39cbf2a108265f713669ea4bb617f07793732b95f2a286026a83be2338ced7d03a6fd59a0844c77c41f8f0ae0d687c50b4a32c9bd371e5a8bba53e3a8e0d7

set_option maxRecDepth 100000 in
private theorem prime107_34 : Nat.Prime n107_34 :=
  sameXY _ 0x1b8fd36296f0bb6d2148fb2cc74b3cbaa053efccddac1d04d378272ba70fa3ec824ee62a322180e41fb437309a8c2c300d4632099dfd647dd7cab2dbab66e224bd20ebd5aee66f0ec0b5bbd9ae869ae480722cafcc2ad94245e01d6e2f61cef3df166381b37431577fa62689f286ff5e6f9a0001 0x108099e9618064eaa4c07181e866ce9c7b68f58c89300e9865da9741d188d0dd625aa5a381b09c09d7a83302a73a256783cb0b18fb1b1309e78d1c605f6f29cf1b871d148a8c59df592096b1b063f83c687d3462661dd15ea5f14833c25f76b7270da7b4f9f9e39a69df23c6b1dd11422fd204ad n107_33 prime107_33 (by decide +kernel)

private def n107_35 : ℕ := 0x1505c225000a094734792af1b36cb20267f431166a052bf822199722b0c384ae04ead4272f18054728d6abe33de439e671792b3e09fd22324f53e4f66f78d694a908217203e20d15ca1944ff5cbe44d190fc9c1324f59ce9b6275bdf6c32e00734de608ec44abceb81460ef253e30c3c59793d3ba65c795d7

set_option maxRecDepth 100000 in
private theorem prime107_35 : Nat.Prime n107_35 :=
  sameXY _ 0 0x9c6f0ee602cbfa9da43a0d02e0bb6f4d742ed62ad126dbf7b8a704a578c0a2011915382816063117132577014615d92ad79db93a721d8dda94e3e04e793dab967df54d4e0547ff6d5e6deea2b386430e891be2f1b90c7f53fbd6fdc4777817c9086e0203968e3c1485a15b6705cd79e0985bca6046de6c12 n107_34 prime107_34 (by decide +kernel)

private def n107_36 : ℕ := 0x1aaa05f018dbeac6ff423207f0dfc4cb1120cb5986547ba60ce4ca17c71839f78df2c6daabd1791442c06183b56c8aeffd138418c3f07fa55489a825b19538fdb3d5a18abda47d381e4e6fc84424e72d0b486f90a15e196f0d6bef7be4163bcd3ffc1fd4c05e43fd1ce433790873def0f83fbb84830944e17ab12d

set_option maxRecDepth 100000 in
private theorem prime107_36 : Nat.Prime n107_36 :=
  sameXY _ 0x197df4399aa37fa1bf0a11e940278fa78b1c8b5c8e7a0fdcfc3f924808545e2a24e924fa0acb6c969949efc489dbca930f447c3c58170e5992862bebf351fcf551356ba2e7d44ff59984310b8297372ab6ec693d492974fe73db25afe292266d0f5f128e52ae747ae726372ebe0fcb5e60e6337ada7aa70c8434d7 0x10517e3a3fee284c8b90f5bf12b7be2ed732b5bbd66ca6001b116389665e929a4b4ed6399fbe0975d3ed3638a89e8886a5c987b7d32e99189d29bbe2ab65848de6730fad0eba2d2e936825fe99b7297b3e76de078de41ed5eb5d045833e827e8f5c8e9c7c9f601a01f1bcb385a8fba292c53b3af3a83ccb50d7b0e n107_35 prime107_35 (by decide +kernel)

private def n107_37 : ℕ := 0xdc6559148d79c094d5df2589a2f9969e799310cffa524e088293166c89a43f22314ab3a7742f6ccb77be2604a7952c67a7d54fdcb38fdf128ec1d1d78fd7451d7d5ee0b99e39a9b4f373d9833f363fc7bc67000116ba047fe1e0fe522b7939ab40ebf7e1ecf8669b908208b64ee2dfbf97e654b6649c665a9ce66739

set_option maxRecDepth 100000 in
private theorem prime107_37 : Nat.Prime n107_37 :=
  sameXY _ 0x86068e9b570223bd75b8a738292d6c120f30d3a9d67b29e576957a2aad0b779fbdace65c14a9e5cfe0960ddb9ed01765ef0d60d051b8d6c960ce85e708fdf2dbbf6c83ab8cd23df8970d97c1dc123808d4e01b738a7fa596c3fe42625c5f7ee8253702c93542047e617abf1a7d579063ae77e7ff05496c0f90e7c7a1 0x190ac14daadf3ec90890a8898d9a376047d015d5d6a95b77ec263f683b73928d91a4b04a1dae0700bf4b6c62eaf0955a17aa9317cda0094de6b0981664aafaaf62c749fb9860053712e356f163b245822c1d0d441d051bd218e4b2d7028071980950299035977e08ef3fb1f5095d7ef0c001cc1179abb12e22493809 n107_36 prime107_36 (by decide +kernel)

private def n107_38 : ℕ := 0x37c213dd571ac15ca76b883b261f2cbeefb9d8ccddd03a85df28be384d827188e2806a1b6940cf8229b737164575994fe951d34851dd71eb6de5c0da8cfff2ec451a9da004270024273c3456d223fd7854c46eb04102e6dd4658581d84404ec8e62ae5b172f4a9416b583c72d484dea721b6e37ee8099a4656f5366696c7

set_option maxRecDepth 100000 in
private theorem prime107_38 : Nat.Prime n107_38 :=
  sameXY _ 0x13266bee76a1a55f8f038275720971051957308a70294e3f05bf72582578b5d1c397aece135e097e06c81930a5b87f415e3abb6c0a819f8f7141d758eb53b89c4e1710309f9d2038f897bfe6806fdbb292d3f05aa78333411d6e0216f28fc1a0127ad13baef74ffdc02c5d5c12ba827e52dc5008158666a29afdd43b5937 0xc0881517ae9efa711700d868c36b3ddd400443eee0d1f2217a9d7d13b4ef2bf0a2afa9e7947b94a41bb4a2401b76ac76b1211af6934f02f2e18905e4cebf3cb9b80a993c10fdc1be6ba6b936e677eaefe71a099695fdabc7ba493bda66ed878b7f50214c8d1ff18b5027072c7d4dea0b857ae9bbe8bfda123326b6a5430 n107_37 prime107_37 (by decide +kernel)

private def n107_39 : ℕ := 0x1ca156af79fc571e8ea7d3038b3e1207a3e66614598463f5a5637ffa1fa2d9d2ccdd8efaa665a99c3dbe464188f41e39d1b8912d9bebbf75286d06bc22be1df70ccfc2a49c5ff3c98278120c4d828834c03bffa91e9a1c81ad105603011d11130e1f363fe730264129c5814c1d727f2bbe968c0a614c44be895b6800a024379bb3

set_option maxRecDepth 100000 in
private theorem prime107_39 : Nat.Prime n107_39 :=
  sameXY _ 0x1008886fa11a85125bef390f56f50e7a87be0c3cb2da8e7bf301fec36d10977f7c5c2decf5dfe8bdc3cec15a2c139b86cfe2a161f572933370f048ad2e6f816f083d88ac672c318b78928aa067582014c4d08be52e21b3245f60c6c757038ac891e02d9d2a26e33827f32ce49bf3577546ccef7de49f29a26b39098988568bc383 0x4505aa68e7f3cc02cac1c1d4769b8158b62ba92e112119317a8a68e43545b39f4d78150d61a1f53eb9a9514157445c0044618822300eba73a634eb07d2546b335808ee32e4c1de3bcb5b8ea825fd764ea794be512eb66747688b107fac31b96fcc76721ad42adba63fe2c7bf63b72123cff9c93a4234569655fafa7f5b5be0524 n107_38 prime107_38 (by decide +kernel)

private def n107_40 : ℕ := 0x18f457f05e9103673053231a1cc38ff30cc9778548ae36a841b1a3b1e0c70f5f8e7434f9543ca83fa088f2786b00d6c0615da0fa02e111167bc65758c740395a2efb1dbe4c3529649c62bd000a40e03c16c0a98faf803b507c820c100d0491ce4e629662efe6cacff415b43508cd028f54f7f6eb87168c9cb843dfb53d4d4912259b2a1

set_option maxRecDepth 100000 in
private theorem prime107_40 : Nat.Prime n107_40 :=
  sameXY _ 0x14801d7496e1ae9726cb7ab3831281a19837f98e8c0a5c7174ad9fe683a6815b0310db6a2c00147d1fa1ef62fe599cf9be6f5ce8c451d00b1051f7755ae7e36c323d3ecca0655a7a62c59170cd85411e3e53ff8a509120b980a3f748c8700273da3155a2cd0d13a41e58f8163e42b78ddbc7ad55c0d03341ec6178b39d1ffb64267e680 0x6166ba88e32eee6b610669daa0234be6ae7bc025d35b4d738f17293c8899da45b7a296d7a99e3dc2d54ecd1c3f8e8ab5d000c1e5340203dacca0b47ed21a783191a4a9334293bf877eac17c7c7e3d24014d7e5d608d71d03f7cb5703a8aac0c8f6f04d784b6e427837731ed4f2af1452e0fd40ae1562cadde0aa42ee069c1a3ffa08f1 n107_39 prime107_39 (by decide +kernel)

private def n107_41 : ℕ := 0x1dd80ebbda33956a002bc786b32d4526c586187f6b9616ea75063c6638a7bd11daa2d3e7679f1c80ec5f683e5cdea5fe70965f8c832c303e4dbf4a83b3c6c233f30bfe57a557e1ffcc2a03c41898283e81c5c2156f0be2995eb706ad2712c65c64d1939421c200b62d7ad43880b5a76a49b310c1421809774eb9648029b1b6396d2b0f4ec723c67fd

set_option maxRecDepth 100000 in
private theorem prime107_41 : Nat.Prime n107_41 :=
  sameXY _ 0x10adeb87cae36506c5958bea6a9f0f7cfcf4564d8fff24408af84e622195b42820472f31d6216a26de76fe75282e179d1c20599f6ee0f8735407151641b08da51eeeb82ac0c84833c3bd598d914f583b611ee4f2a90800683f1e974c65cae300cb0917b590deaa62cf6a31db825fd687059ce5490b9274e1260cc97dacb54202c2bc07fc79b03cc00 0x1b1a03eddddeaf5d1b863ad4dfffa39df2d63c7cd8319385067dbd20f5de5f7409e7a10506c28166fb699c45198122fd5f26ee9bd8aef3f6b3d49d983b3bdc0fae75c6019c21716759ca8e846b638dd9ff2c3ed622f792677ad69ec0c23922b3cadea2b3b5d76e1f4b61b41ee7ccc718d41f35c6bd20c8cd355762164219f58050eba6669e7be21c2 n107_40 prime107_40 (by decide +kernel)

private def n107_42 : ℕ := 0x4698f6c8a68ff8cbde95dda6bfa262ca8fd071b53603f51981ab52bddd69408da9418b2cd6146f0ab0becd44fade45a697a16d46b2d3db36e651961f047d85acd599104cc230e3a83d9908868d5adedc248ffd69e8972c44697323d1fbca6f450d76eda344bb4b92d02e414bbb74431ef5aeb0deca147a157d47394097dacec30bb5f97b60973193ba13028309

set_option maxRecDepth 100000 in
private theorem prime107_42 : Nat.Prime n107_42 :=
  sameXY _ 0 0x347d6677214831071895a157c5358276ada6688bfa29f12a0f9cc5ef5082f8f50053ab6826648d4ed3530faabfa19e34e4d3e7e71b913a7b3ef8a2f3855ffd16a3bd3b994c7a5952a118f9954f1aa466eeaeab2687639e53a80deebd02ae7bcade2eb3794b9d1778e1b583e5382a46c9349e8bcbf55f7056e23167a4f49190aedb7ab25cb1c910db0e76a646a9 n107_41 prime107_41 (by decide +kernel)

private def n107_43 : ℕ := 0x314f06f7b86fa29620762f9d7dcd436bb205310b8ddb0cc7f633104c6e604e13b3861c6483074b5b7352fbda9f1a066271407c2cee73f17066edca8618a4332e3e7960738f0b6d66768e51e73d96c87b4ebc762bec153a2484f4cf04092fc089f0980bf2dbbc10e284b2a7539a46d3f239707ad1f57bc471195efe080706a1f32db3a3735dd7f99afc58dfbec1ba8e1c9

set_option maxRecDepth 100000 in
private theorem prime107_43 : Nat.Prime n107_43 :=
  sameXY _ 0x78920b41e07282bdfd4623901e0712e66a77df414fc7a7f85d45cf9afea5812e436b6a20a76b7f44c26f7dbc8ca8a4ffe43fa87ee965de1e5aa4ffa54e59ded3544d5c47fa6ad32a1f47b9d1f302b175cef18d6656c141c0e6f5e40a735f9667471788d55e1ddf122914c91906e3fbf432fb1f34cb36b9fcbb9c4cbb16f65927995aaa06e6c0c74311043bd8a731fa44 0x2ae6376a03f88a7e8e267b1b61e4e2f940935c4a79b45bff18cd69d077785d71815b86e583376e3c99590c2e70b70aa0c8d3b558f80dca4c5c392a1c75f01cfb636f3c27593ae9cd926dce80bb59e15cfbd37738d1404c9a112ff48295fede1ca04290c0c9842c87e9d7bd1c2707cc7d2b3a5a21be803b714c28ac95e844121ae5ebb772363ae0d20fcfe30bb63b64878 n107_42 prime107_42 (by decide +kernel)

private def n107_44 : ℕ := 0xbb1184efc028c2f0f28e760e4217246ae968db7654acd38925c8858f8548becc2c0b8f9262799420a4b4fa760b960db5878475915f3b069fb407119309cf014c70cb1737ae967cb88dd661646325bb501806e41295088bb35804e8372099793cf420ef328cadf92dccd8f255934528b59479f73ca3796c2daea4fdc4ebfbcfc95ad54145e8142eab16b79b1f06ec4c1bf27191a50a8d

set_option maxRecDepth 100000 in
private theorem prime107_44 : Nat.Prime n107_44 :=
  sameXY _ 0x625c4576ae66c93c2f829c25af9075bb9d06fa69b73f7aa550c9ebd38f7e245df111405fe2d659e0122e443c9fbc2805fce7ffea3c4afe6b97b84ea944d5a6e47d681abd3637b69b853c0f8baf191dd11852f4d3655b178ae22689d34271f56067f35b8444ea94c443398ed69890f392a85aa5867b2c33f5b3951fa4a325ce045a2d453dd9a59ebd022d2184a93da7be6c00f6c9e04a 0x893c5c97a593649669e0c00baa4ea7f0f27a3c55c930a94c2304ad173a955a7dfa752705660cf8629502d9ce8683a116157721d859cb664f5058289289798b772da507b577f72f1ea0bd7cfa7ef9a3124c1e0d7d2fae1902663ac31c8c6a30cc9f83f26538ef74ee2b74cf6cdd94344c572a96ea3e35e4bb4c4400358932cd1ec215c4d7c1ed789748a4a5ed1ec6fc6432eacda1d2 n107_43 prime107_43 (by decide +kernel)

private def n107_45 : ℕ := 0x7d4f5ece85ae6b0088dd1ab18477d3ea99a5e6415bea44d5fd97842680eaab27d221286bb874663abe34b3bfb7dcc1fd2bc3969675a7374897bf9243c7435085a2981a23350488e19f11bae83bc40b7e402f4b56be3620e7562efd018b6240e5c5e7fd943958da2702acd19eada0577f2e1d092d5e87c1237a47a223348fd441d7ba692858b67ee790813333908e2d1f8de90274f71d6f40e0b

set_option maxRecDepth 100000 in
private theorem prime107_45 : Nat.Prime n107_45 :=
  sameXY _ 0x22296c01a95c6d022e2ba99bc22e08819281fed7b912867446db646baae39cae3331313548ac8fb0023da709366aaafcc995a893a810bb7de97317ef82447622c247a8f44350184093e7cf5f83d864c566464e7c4945e19515a29bc12d598bcfcb91e12ab64231bb74b215191e349966d5bf70479f01d03263a47af00010d75514210c318324ed83bc3a334672038491753a966aa2c720e961f 0x34bfc16f7f5a625e14d869cc6f555fe54f754dbd641aca83e6185379f24bc65773b2b93d802c63c490e2652e96282fcbd396c5a06a8fd05f9e0456a45c14877eec9093547f72f437dc5c770206cb344dbaf3f86ceec501e9eba28cf9e990fc2ea2aff7ba0e7a90f49350d51347bc5c71ee06800f45411b726efb346fda515d1e63db95546700656d0ebb067a3a2c31cbab53be141bac98ff810 n107_44 prime107_44 (by decide +kernel)

private def n107_46 : ℕ := 0x15fcae4a6449d9fba39d261a0bc0a99b73a64d607e0c36d08e3fca82591733a248bb644630acbf766e4072b30c8cce036c5e3bb29eb2a21024ea9949a91470e858b01d17e1db9f48cd5a6a21c036bdbfad82e378e7b5db6d5a4aec572a687209bdbdfa27a093a0e45f6e3579e7b7982cbbde90e08277c1c317385ba56a0b25de9c28dfc026ab6ec90ece75ff92fe204f9581584b406b0ce02f89e02629b058bd

set_option maxRecDepth 100000 in
private theorem prime107_46 : Nat.Prime n107_46 :=
  sameXY _ 0xe27a0b81e2aa39f8b0e7d5e5caba2536189ac2ce078ed3fb80c3809d1a1713510c7a80030a878eff9368c075f8d28f49376358c21941fd4562d0e16fefd111da9cba7706ee5318a28948bce9f5a4539b87e1508e4280ca0eb902f75ab7ea3daef933ab8069ba74ae0471c7cf1f83ebe521365cbd66c93ea4f97630b2ec009defc50f6e5ac0bd07ac7d17b6d1a1ab826750d74723bd25f9ef26d2ed8dc8cb996 0x4e0a178f6363b389549f1cb53186bdeed567b04b12aa2d275c44d201bfa20194b2998616821bf008d67f81b4540daaf20fdd5d3d570e10fbf7370012490dfbc870661cee5b002df7287d3465f7094e497199210cedd74a97c37cdca97f49d2af9810164d13e87e6a4866038968177d2ca1e784ee1cea8ce1ef49ba01c92a6e935926ab205b036c563be300d05ab5ec0f8ee00f6cc0b92093ab1ca1d777e459e n107_45 prime107_45 (by decide +kernel)

private def n107_47 : ℕ := 0xf1db7d324f2c5dd007c0a31e814749adf82553256a865af61cbdb399d3ff37f9200d4f04176c3a16bcc4edb18a0cda25a80c90acd1acf6b19614962a43e0d9fbcf914006b46fd820d2e28f73425a273e139494511a03b1b074a3076aad7b6923609a2c7841a94ec49be3ec3431565d4d55645c9b1087a3e85d6d2b9316b9f6bfe8d6aefca3461a5497b5efa189a95b0ecb6da4111aec679c351dd014d7d370c1

set_option maxRecDepth 100000 in
private theorem prime107_47 : Nat.Prime n107_47 :=
  sameXY _ 0x827537e4963ecca807483b5e1572935b617827df54c32b5dbb13b0541358e8441154572fbf52add1c0635b17710562a76517548cc0255c0736745a70ff233212e100443e0679756728b152dcbcd0b9cb97c698c21039851ef3cfe0d0ee75213f8718ca50b619f54852f992ee99d5a7be914a54bd74d6766d217915ced6e90dc6beffb6e5631190b33d2dbc7254feb7c1957f0dbc33a0826d4633304a0b855939 0xb011e0de2e3f062f8d160efcdf32a7c0f74dffcc724ea44523561a1409a1c025dc0fe9b66e74a83dcb8f43eaa7d9c2b3a4e549db8bd38cf42d4cd787e2d09e3b6999e3802f48bf6dfcdeed0955c3f8da287ea0349b0fcdfa96b7dd395934e189daaa0ce9d3e97cee4ddfdb682e0b1f175c1fdbfe4de8c8e2085e72403e8bcded78a9705b8fc98e1009ade7954379e54c89b428f8f436a333c153b5a3c17b762e n107_46 prime107_46 (by decide +kernel)

private def n107_48 : ℕ := 0x1282f4cae07f4ad9fbde7100e09e77318d83de8ea44f19468318dba33eb57aff2bea8f091c1416a34ae577f1fb0f6c2e6dec7b109159e488599544886cad9179887ffe411ac7e244be7939462234ac41303042896d7911f20fcf21ecd394ba70c795dc566e3f6e7e65340cfde731e8b369c126e346b6b3f6b960cd88a4c6acce1cbca722ca8f988613557e05f17580611d3505530248485bafb4f703de610ccf0fdb09b

set_option maxRecDepth 100000 in
private theorem prime107_48 : Nat.Prime n107_48 :=
  sameXY _ 0x119ac847ca3f8463a967137335a3cae27ab98389feb198b81e5008728e35bada6e7346e9a10eb1700d4cbb7850b4b3bba447c2bdf9f731c4e091cdff5e5bcd2464f14e6580d658718cfb2293ca14697ae68949d665a2cb90a8b659abb95486c89d79bed32559d50d3ed6fae619095eb183ea6d5e9908a045388d7518dd4706fca7ba6a077281b8cf62c077c8f930eef630fb9a5530b37ec1fb38887df7b364a22563eb7 0x1192a17c7c05ae8d4b85e862c1aa75c17787842e1b412ec15112f400ed626c8781d6697a5c0e195b37ff3602953d2ec3ad63959401604b39876a7328fa40178009f2e0d3dc226469b7c92eb047353f1132b43740b3fedfbc46b09cba4cbb662ef652739d5acdd642f7023a678464cacdab234e0fd67931ea014b3c20cbbba91f4bbe8c11f5d895b20f90a1c3a97827a1b6bb3adc2475134360e8c150bf0e33c2c43479a n107_47 prime107_47 (by decide +kernel)

private def n107_49 : ℕ := 0x7dae0e219f6c64f243ce32e6b89fc9a582c46d191fd8804e6e677d54f84c4b710bfb256fb57c80424eeabcc754b7b12558401534878e05ee79f127d7f795265ff6ccd7f5e808130a200ba209d0952b803c1fd3affdf4f11d7db3549c0c63fde74d25a372b2676bd47fbf35ac328c66a5813f5f4bf3a3563572da486163bb096d74ac64770b753e6b175ca7acbb5f8eee5bc9774335fbee12e75b10fe00de71525f3e3a9479a7

set_option maxRecDepth 100000 in
private theorem prime107_49 : Nat.Prime n107_49 :=
  sameXY _ 0x4066c02b2334b255459fe4dbb58b7486e8dfd81176af9d1f41747187c682836ab743fa2117e9a35ede8ff480e71835abe73cee85f8a6146b5371da267c07c3df7e35e87bf03c483360f5bfcb68b5b1b571462cbd4f818fa84d4fbf6382115362297be87d91f1f4e0effa6115f381b278969b7ad5295f266992739ea1638389317b5c335f74065816170880da97161bfa4d944c04eada1d84c472bb8ca06793d2e134c5181ff1 0x59bb0de2e8287857717bcaa80a972fa32096a75929554ec30d05940c7382cffb49828b94700520578b300f60361fea1cb3ebd687674dfe6520c06ae48b6a043cf0092fd41d1c027bfdea7904c0b1df6115e7a8d5f2034de894ff053bcfc58b8cc179d81a452d43e570b35d06b147d6f4d17fba0a61bac6c9fecf7f20cf4683b4e5506758a7d28b7a6b2341f4e60f491d7bd2d47c0f564f13317d879f38bf0c69713c0465a287 n107_48 prime107_48 (by decide +kernel)

private def n107_50 : ℕ := 0x293d1ca3084f911f7e3fa8b3b4946e2a4ee873cc3e730a19bc39f51fe17908c117ee6848a78cda15c1e505f167cc462040f506f53c7a99f240032112dd3cf0977cfb36dcb022a63f5283d12b3870f24613ba71761221f4b3b93c7cd580934fac1819b5edd62573a3baca4ae4fd46377617c9534a3a79a26ca3ef36d3a186d8df4fec591c6bd1bc8b8074dd03753f8854ef1a3786bf5d0038483e7a5eb664deacb13c3056f682001

set_option maxRecDepth 100000 in
private theorem prime107_50 : Nat.Prime n107_50 :=
  sameXY _ 0x292facbfd9ab2801c8c3d5760a6dce99b6dd8d6c5aab6efa40fc4f8e02e5d1252b8c171e03b04648575d6be76c87a721d4360c204dc9ed154712304f613ba82837d93020ad7fba6ed23fa557f6bf13945a74c1f028659dfc5f627eaa85ebaaada32b70b9fe40751dcfb790ab5a1837311d6705866e1f1dc194f586fa66aac873dd3ba94eaefe761c68b85f70ef09989a5b02975232586691d13e38b8f2fc9e361f18ce62543c41f 0x1edc9dc404fa1fcdb8dbea8f38924bfe38f0acc68189778ff9be11e17d9a921a5a3c3dca9a69d73e341e9f9f6f61d60a45736aade4ee28c5104c862b5d6db1694681d0637eb924c873765dc650a2b41e6f29ba47a06cdb87dad8fa64c278faa613a1217e100b265b23d133796c3adf275af41f57d090a1a888216a2cccf6b51c31f2f39b9276b5564e68e112351eb4cfc3f8731cff18c6ab92eb7630a76bf692385059ee6546a79 n107_49 prime107_49 (by decide +kernel)

private def n107_51 : ℕ := 0x3e00beddc09d667ea139ee8819270d70cf39fc4cca66a7aa0088f4a2ebdc7b7ccea19cf664824ca284283f17862b565ddc19077c3ab7253a281522f3d04b788ff7b215757bd50349a71a6dfdf0fd411223c76efd1298152931dad4f8965754316500972810ef35a6706fa2926000d54fc60029f6d54c922539e4b42fe214a40d7beae634cafcbd29eaafd01312aaf847317973215fe53f2d920f61d1161b789f1b30429752ab7896847e50e84b9d

set_option maxRecDepth 100000 in
private theorem prime107_51 : Nat.Prime n107_51 :=
  sameXY _ 0x34e874b9bde098b87465f7dca6a84f1a2e82686ea32703525c12c38542743316c97a718b898b5f98e4213389914992329e05d3a818cb73f4b50e2b4516a6d1de2d667cb0c759adf238bb04644746b849e3dfa1cd35ce242979bb3ba8137260339d49c06ee7be2460cddf9626609975d3175bac011ab429e8e9901a79b210fd896028c6f5fe4b5310f4d04b7f3911bd53fa8530f5843686b97d415653688c435f2f5a342804d50de55288c1a7b60d 0x3628f8f3cee3db67a227432c6e321d90c21856ae0f7e29e67e1af26c55324e0d427802991deec56f664d3a4f04a378ebb61418597b361d11e1ab2b155e41ef15348a10e5b74467ca4f12fbf516662c4bec906c8dbd64972f53df159a5346b06466b87fa7b2cd8c4be67249cd89ecbccf08cdf7ce1f757718ef6b716c9b08958d6c06a705c4fac8291c8b651f640a4209738a4ba6ca9ec9d6201448ab9d431180875d973f77348163215bbf2500ab n107_50 prime107_50 (by decide +kernel)

theorem case107 : ∃ p : ℕ, p.Prime ∧ (107*(p^107-1)+1).Prime :=
  ⟨7789, by norm_num, prime107_51⟩

private def n109_0 : ℕ := 0x8038ac8cb5f35c56b9bad0bcfd7e7

set_option maxRecDepth 100000 in
private theorem prime109_0 : Nat.Prime n109_0 :=
  sameXY _ 0 0x7a4ea41ea29fa82f690a45d49ffdb 2858566637334353167 base2858566637334353167 (by decide +kernel)

private def n109_1 : ℕ := 0x114b4cdf644a3e7544983da4806e3c943ad

set_option maxRecDepth 100000 in
private theorem prime109_1 : Nat.Prime n109_1 :=
  sameXY _ 0x9d00a9ed103f5a9e26051f890530658a56 0x11081071f0d6aa3be3e225f0f1aeee125e7 n109_0 prime109_0 (by decide +kernel)

private def n109_2 : ℕ := 0x171ecfb0781cbc98ca6fd47fa2863e2741f1a5d6b

set_option maxRecDepth 100000 in
private theorem prime109_2 : Nat.Prime n109_2 :=
  sameXY _ 0x150c5b08f8d9490f85835c051be12cf0c4f4aea55 0x1000a3e5e0a738b3943200f9551378c2531f95d2f n109_1 prime109_1 (by decide +kernel)

private def n109_3 : ℕ := 0x2e3d9f60f039793194dfc467d6e35edde65c053fb

set_option maxRecDepth 100000 in
private theorem prime109_3 : Nat.Prime n109_3 :=
  sameXY _ 0x29d0f1c8673bc7ca7fa175860fb57c7ae90ca663b 0x20fc51ee92a2f26831cdd7a4eb08751c014adfa34 n109_2 prime109_2 (by decide +kernel)

private def n109_4 : ℕ := 0xf1aecbf72510245308dfdb89dc3ea5bc6266660e9832b

set_option maxRecDepth 100000 in
private theorem prime109_4 : Nat.Prime n109_4 :=
  sameXY _ 0 0xea15134a7d2651de23470848b93747c686d611159da6a n109_3 prime109_3 (by decide +kernel)

private def n109_5 : ℕ := 0x17b572b83d9dc6603945ddcc33f600c37456868139d073609

set_option maxRecDepth 100000 in
private theorem prime109_5 : Nat.Prime n109_5 :=
  sameXY _ 0 0xbcadecdc0d4f722f1cf90b3da0f309445d481a7aa653897e n109_4 prime109_4 (by decide +kernel)

private def n109_6 : ℕ := 0x9e7e52360b3d57a09a8cb90c48f90b0fbc29072076f5bbd9277145

set_option maxRecDepth 100000 in
private theorem prime109_6 : Nat.Prime n109_6 :=
  sameXY _ 0 0x2d5278b6dcfefe6b169079c71f394c1d6c7b45e8451a418c71e396 n109_5 prime109_5 (by decide +kernel)

private def n109_7 : ℕ := 0x4522a40658f91af82b4a403beed8b61ec33ffe6211b9bc0e4e75f7e473

set_option maxRecDepth 100000 in
private theorem prime109_7 : Nat.Prime n109_7 :=
  sameXY _ 0 0x3e6286ea1f6e9cc13eeef5ffeefafa8a72b25f06b6f065f1c500011ad1 n109_6 prime109_6 (by decide +kernel)

private def n109_8 : ℕ := 0x17e836c331aafa966894c1e2b593bc8b28bfeb5ea4dc0131bdb92dc0fd925d3

set_option maxRecDepth 100000 in
private theorem prime109_8 : Nat.Prime n109_8 :=
  sameXY _ 0 0x889432a762cfe5bb878814dfe8c889da54a511b0f0b5eb99c9e7e3a10b5e5f n109_7 prime109_7 (by decide +kernel)

private def n109_9 : ℕ := 0xc9992b8a6be7f72054f030e6b79a462d6d73129943ecd56fdd4e51a6a435952bef8b

set_option maxRecDepth 100000 in
private theorem prime109_9 : Nat.Prime n109_9 :=
  sameXY _ 0 0x6e40d17e636444b4882195c6a8e041c05a53c33af4b0760eb304dfe2e75b1c22c8a4 n109_8 prime109_8 (by decide +kernel)

private def n109_10 : ℕ := 0x56d88cfc4a3c2f3a8fffa6a214e81dd03008f1ec14a5fa71cfb4df19923ab881cbf8233433fa6b5

set_option maxRecDepth 100000 in
private theorem prime109_10 : Nat.Prime n109_10 :=
  sameXY _ 0x4028d0cabf8fde1e0efebde5027dc89226dbe064ca96344490baa2734081e6c6c75edae8c1afc5e 0x173e066a2265c9ffb055dc39aa324cab33961d074e883729dcf431d93bf13a7f155918981baf88d n109_9 prime109_9 (by decide +kernel)

private def n109_11 : ℕ := 0x1d60712018a417abb4a57f99f11c2558d25bfb5fee244d186d284a45fa044f5e7d1c4a8dea22c048f6075b7

set_option maxRecDepth 100000 in
private theorem prime109_11 : Nat.Prime n109_11 :=
  sameXY _ 0 0x1c0c4ebfb16235058acc20b61593566c32c39b6b61a22d840181fccb39c6d4d97594c6b2c27a42ef487bed1 n109_10 prime109_10 (by decide +kernel)

private def n109_12 : ℕ := 0x6ed0bcbbc2f37e0a86000bc703b4dc217e0559cd6ea2823bf2257e26d31baaffd74784458ff5d776cac2c12a55

set_option maxRecDepth 100000 in
private theorem prime109_12 : Nat.Prime n109_12 :=
  sameXY _ 0 0x48c57f30a07cd45bf15d6120eb67417a63a3296bd8526bca72a962d8861368a8a985c86b621157775ef5939779 n109_11 prime109_11 (by decide +kernel)

private def n109_13 : ℕ := 0x56931372b04e3a7838b009337ae54bfa2a742e287e6ef67d7b29dabd3c4a47093b95e5adce98b375ec3c73a1f995

set_option maxRecDepth 100000 in
private theorem prime109_13 : Nat.Prime n109_13 :=
  sameXY _ 0x22bca1e3c11a4e0f103c225e0b75ad648d9a7f8ab3dc4d2e8dc8a1222794f2e715b1047a5283db0cc44c062fbcd3 0x4d115427ab7af6b1fb326047e254e0558be62e83ae8fdf41c6b342be3d0555dfdddea21328f28ed04f41f15e4da9 n109_12 prime109_12 (by decide +kernel)

private def n109_14 : ℕ := 0xe61e3ce087ba5f100f8580e4f2f83c9c3a1a01b4a85887741b690dde6ef4de5edd4767ed1c172d9e2241e56afa63b033

set_option maxRecDepth 100000 in
private theorem prime109_14 : Nat.Prime n109_14 :=
  sameXY _ 0xc036d1a67a9324905dadb498a89244f2d2edf6cebc7af09d837ae0b8b0b0c71fe211f1feb2a9fcc89be21504ff1c4051 0x81ca4995d514a807eec54afe2c5128a71ad26ad7ed22b20c92e27a86bb8d5a1671ebd95ac388a5b47df6ee6a6d7e011c n109_13 prime109_13 (by decide +kernel)

theorem case109 : ∃ p : ℕ, p.Prime ∧ (109*(p^109-1)+1).Prime :=
  ⟨11, by norm_num, prime109_14⟩

private theorem base4799 : Nat.Prime 4799 := by norm_num

private theorem base2 : Nat.Prime 2 := by norm_num

private theorem base49448897 : Nat.Prime 49448897 := PocklingtonBlocks.pk _ 3 26 [(4799, 1), (2, 6)] ⟨base4799, base2, trivial⟩ (by decide +kernel)

private theorem base3955911761 : Nat.Prime 3955911761 := PocklingtonBlocks.pk _ 2 32 [(49448897, 1)] ⟨base49448897, trivial⟩ (by decide +kernel)

private theorem base73 : Nat.Prime 73 := by norm_num

private theorem base1579 : Nat.Prime 1579 := by norm_num

private theorem base387066587 : Nat.Prime 387066587 := PocklingtonBlocks.pk _ 2 29 [(73, 2), (1579, 1)] ⟨base73, base1579, trivial⟩ (by decide +kernel)

private theorem base7472148858467215516361683 : Nat.Prime 7472148858467215516361683 := PocklingtonBlocks.pk _ 2 83 [(3955911761, 1), (387066587, 1)] ⟨base3955911761, base387066587, trivial⟩ (by decide +kernel)

private theorem base487 : Nat.Prime 487 := by norm_num

private theorem base83 : Nat.Prime 83 := by norm_num

private theorem base396125801 : Nat.Prime 396125801 := PocklingtonBlocks.pk _ 2 29 [(487, 1), (83, 1)] ⟨base487, base83, trivial⟩ (by decide +kernel)

private theorem base6869 : Nat.Prime 6869 := by norm_num

private theorem base18546301 : Nat.Prime 18546301 := PocklingtonBlocks.pk _ 2 25 [(6869, 1)] ⟨base6869, trivial⟩ (by decide +kernel)

private theorem base3284256222635237104639454113 : Nat.Prime 3284256222635237104639454113 := PocklingtonBlocks.pk _ 2 92 [(396125801, 1), (18546301, 1)] ⟨base396125801, base18546301, trivial⟩ (by decide +kernel)

private theorem base32603 : Nat.Prime 32603 := by norm_num

private theorem base8802811 : Nat.Prime 8802811 := PocklingtonBlocks.pk _ 2 24 [(32603, 1)] ⟨base32603, trivial⟩ (by decide +kernel)

private theorem base913731781801 : Nat.Prime 913731781801 := PocklingtonBlocks.pk _ 2 40 [(8802811, 1)] ⟨base8802811, trivial⟩ (by decide +kernel)

private theorem base53453 : Nat.Prime 53453 := by norm_num

private theorem base27277 : Nat.Prime 27277 := by norm_num

private theorem base186628797569 : Nat.Prime 186628797569 := PocklingtonBlocks.pk _ 2 38 [(53453, 1), (27277, 1)] ⟨base53453, base27277, trivial⟩ (by decide +kernel)

private theorem base19745172916907181532509948973 : Nat.Prime 19745172916907181532509948973 := PocklingtonBlocks.pk _ 2 94 [(913731781801, 1), (186628797569, 1)] ⟨base913731781801, base186628797569, trivial⟩ (by decide +kernel)

private theorem base30577 : Nat.Prime 30577 := by norm_num

private theorem base4586551 : Nat.Prime 4586551 := PocklingtonBlocks.pk _ 2 23 [(30577, 1)] ⟨base30577, trivial⟩ (by decide +kernel)

private theorem base238500653 : Nat.Prime 238500653 := PocklingtonBlocks.pk _ 2 28 [(4586551, 1)] ⟨base4586551, trivial⟩ (by decide +kernel)

private theorem base477001307 : Nat.Prime 477001307 := PocklingtonBlocks.pk _ 2 29 [(238500653, 1)] ⟨base238500653, trivial⟩ (by decide +kernel)

private theorem base235638645659 : Nat.Prime 235638645659 := PocklingtonBlocks.pk _ 2 38 [(477001307, 1)] ⟨base477001307, trivial⟩ (by decide +kernel)

private theorem base106412527270439129 : Nat.Prime 106412527270439129 := PocklingtonBlocks.pk _ 2 57 [(235638645659, 1)] ⟨base235638645659, trivial⟩ (by decide +kernel)

private theorem base6488670066682622316694499 : Nat.Prime 6488670066682622316694499 := PocklingtonBlocks.pk _ 2 83 [(106412527270439129, 1)] ⟨base106412527270439129, trivial⟩ (by decide +kernel)

private theorem base2126233362130828411223720210317 : Nat.Prime 2126233362130828411223720210317 := PocklingtonBlocks.pk _ 2 101 [(6488670066682622316694499, 1)] ⟨base6488670066682622316694499, trivial⟩ (by decide +kernel)

private theorem base7001 : Nat.Prime 7001 := by norm_num

private theorem base462067 : Nat.Prime 462067 := PocklingtonBlocks.pk _ 2 19 [(7001, 1)] ⟨base7001, trivial⟩ (by decide +kernel)

private theorem base136819886969 : Nat.Prime 136819886969 := PocklingtonBlocks.pk _ 2 37 [(462067, 1)] ⟨base462067, trivial⟩ (by decide +kernel)

private theorem base5039 : Nat.Prime 5039 := by norm_num

private theorem base239 : Nat.Prime 239 := by norm_num

private theorem base325166671 : Nat.Prime 325166671 := PocklingtonBlocks.pk _ 2 29 [(5039, 1), (239, 1)] ⟨base5039, base239, trivial⟩ (by decide +kernel)

private theorem base6627876947716264373371711661263 : Nat.Prime 6627876947716264373371711661263 := PocklingtonBlocks.pk _ 2 103 [(136819886969, 1), (325166671, 1)] ⟨base136819886969, base325166671, trivial⟩ (by decide +kernel)

private def n111_0 : ℕ := 0x25078d8639b59008fc424557c46c19eb

set_option maxRecDepth 100000 in
private theorem prime111_0 : Nat.Prime n111_0 :=
  sameXY _ 0x8fdddd8ab23a35bee2630a5dd524cf0 0x13cf7e13f0bbd700013930cdc630d1cb 2126233362130828411223720210317 base2126233362130828411223720210317 (by decide +kernel)

private def n111_1 : ℕ := 0x1c6c8ceebef6c20ca1b71228399b7f370897b

set_option maxRecDepth 100000 in
private theorem prime111_1 : Nat.Prime n111_1 :=
  sameXY _ 0 0x11dc4671b36968c8fce28cac699339f5147e0 n111_0 prime111_0 (by decide +kernel)

private def n111_2 : ℕ := 0xfd85e776fcc748926c0cc9f3cbc241522486328369

set_option maxRecDepth 100000 in
private theorem prime111_2 : Nat.Prime n111_2 :=
  sameXY _ 0 0x6b04b5b97753e804f2e09dbb0c5238f9205b28ba39 n111_1 prime111_1 (by decide +kernel)

private def n111_3 : ℕ := 0x655312d4b1a1e394a918127b5e3abcb291622e7c0f1cc65

set_option maxRecDepth 100000 in
private theorem prime111_3 : Nat.Prime n111_3 :=
  sameXY _ 0x56e2ccf4d72de906fa64f3b15615ebf01eae7041c0079a2 0x2f47b1da4cfa041cbea9106f876e6e5990190fc0dc40221 n111_2 prime111_2 (by decide +kernel)

private def n111_4 : ℕ := 0xecc421b37fa7f45341f97947044187e24bbffcf3f85daf006ea78e37f

set_option maxRecDepth 100000 in
private theorem prime111_4 : Nat.Prime n111_4 :=
  sameXY _ 0 0xeb51b96af7710db9acfb6987c16a927512e9c113396a551023b173f17 n111_3 prime111_3 (by decide +kernel)

private def n111_5 : ℕ := 0x12023c0337e3ed9aac2ae26c39901f062c65cd60b2afddd68c48b25339bbff

set_option maxRecDepth 100000 in
private theorem prime111_5 : Nat.Prime n111_5 :=
  sameXY _ 0 0x121c25850267d1008f104094fe21eedd857eaf517d953382bc209f53cc641 n111_4 prime111_4 (by decide +kernel)

private def n111_6 : ℕ := 0x15b27cfdf96a3dfd9ae2282e8d99abf58d2f87eef9d37efb43bc184b3ea57d53bb7e1b

set_option maxRecDepth 100000 in
private theorem prime111_6 : Nat.Prime n111_6 :=
  sameXY _ 0 0x155e86861218d2140a7efcc366c24637f7d19234f5c9ef096fd59011c00dec97ce2ea2 n111_5 prime111_5 (by decide +kernel)

private def n111_7 : ℕ := 0x12026b1405dd828cd3fae927e8f23b1c92b567767b7dc419da74d108a3999e8994946d0b52b53

set_option maxRecDepth 100000 in
private theorem prime111_7 : Nat.Prime n111_7 :=
  sameXY _ 0 0x8991984084b301adb949294aa087a7ec85fb7c246cb605079fb5c7493bb2c63b9044db20cf65 n111_6 prime111_6 (by decide +kernel)

private def n111_8 : ℕ := 0xc96c7f639ccaf6e041daa91b9107b7a4c9d1104509749228960d7cf47cca18a90743577e3246e1089b7

set_option maxRecDepth 100000 in
private theorem prime111_8 : Nat.Prime n111_8 :=
  sameXY _ 0 0xc2aca6409468ed30898e42ef5c16ea7ca4e757c024345b8578591791e4779e0ef8d5abb61d70114868 n111_7 prime111_7 (by decide +kernel)

private def n111_9 : ℕ := 0x2d8f024568eccf774c17a5ecbe24ee62b7c8af966c881efd5d600bcac5d9aad6ed0fa03cce2cdc0dbd34adc85fe8eb

set_option maxRecDepth 100000 in
private theorem prime111_9 : Nat.Prime n111_9 :=
  sameXY _ 0 0x14e24b9dcbb5504b44f61bf937c7553ec0bf95002f16468418e56163dddf9edfc306c8fc458b05b6b941757742d0c n111_8 prime111_8 (by decide +kernel)

private def n111_10 : ℕ := 0x736d8cc06649ec5d5bdab0514ca9644ae084fe67116b872c6af801749d395bc4f1f288a423941eaa51f8f1ab7f6ab857abe5

set_option maxRecDepth 100000 in
private theorem prime111_10 : Nat.Prime n111_10 :=
  sameXY _ 0 0x59dbe50aa3f863ee874b6f3cec5f8a5dd3d5438aa9983404990e48bb396f3913c2f73bca335147c7132dd0c04eb75684b530 n111_9 prime111_9 (by decide +kernel)

private def n111_11 : ℕ := 0x5537e0ea0b849380ecd0742c05990f0b47c22fd217dc62cbcaf48130fb43665adbd9a0bf268a3616bab62168d901f58cf7e83dd

set_option maxRecDepth 100000 in
private theorem prime111_11 : Nat.Prime n111_11 :=
  sameXY _ 0 0x173c23ea94d3c7216deca38c9fdb194b43a6adf83f5f3ff11ead6b9cf790d69f874085813e09dfeee5f0a182880262d5de3f3bc n111_10 prime111_10 (by decide +kernel)

private def n111_12 : ℕ := 0x30b2847054a383703f1af9fd11a40cafaa0482610acdb4dcfbe421766dc9980a2c01155366622aea26026d99202d80bc81c87401f07dd248d79

set_option maxRecDepth 100000 in
private theorem prime111_12 : Nat.Prime n111_12 :=
  sameXY _ 0x2cbfdba2b3e2f7c76a098a62b4729e2bd762230d8fc82e71c3a57a5c292084729aa15eb9ea282f2dcc320dc823da1f9f2c260ac758c182c0953 0x16b7a85fb97fd372eda35d134963f8379482c41bea9e52acd537492bdc5bb74dea9738a4c7ea6dd39e30fa50344378870560cf4f67cef663192 n111_11 prime111_11 (by decide +kernel)

private def n111_13 : ℕ := 0x1e6f92c634e632262770dc3e2b0687edca42d17ca6c0910a1d6e94ea054e27a387694242988874b94e14baa85308db6a1a6ddc91e1dc9d606dd9

set_option maxRecDepth 100000 in
private theorem prime111_13 : Nat.Prime n111_13 :=
  sameXY _ 0x170b16dde6e34f03dea9064c77d8ba6f417ef4760701fb48833cf2a5ed2d08c9a385c262927b0678934d2c0c7afe3621af0aa20ec53d96cd4faf 0x29be88ec58af44aea85f20050a4630925ccb60eb9ea78496bfb95e23498a9f75a5d68f2f0e3a307dd5a5a768f253beb6e216794edba051cab22 n111_12 prime111_12 (by decide +kernel)

private def n111_14 : ℕ := 0x11c57d2195dc4aef5423f0eae81edc87a78c6168b3d5c75ef8e838861309b55b3d1fa84d9040842ea88333549645fba988d78da1710faaf5785b980745

set_option maxRecDepth 100000 in
private theorem prime111_14 : Nat.Prime n111_14 :=
  sameXY _ 0xbf6a12ee86be4fd93a74d7aa131e3f96c8d85ecb415dfad6a1fc7c24d40762bf33ed7277eaab27000438cb381f9e2d94149a6aed5ae617a6c8928ffb3 0x10f69402fc9becd265df62985901e6c564a6e340cf3924b6f405bcf25dbbc82dc304fe6554f32b07c54b65ea3e8cdffeebda617d4fe20194dfb1eb6636 n111_13 prime111_13 (by decide +kernel)

private def n111_15 : ℕ := 0x156eeeaa417d6f6024ba58cf4f7338789b528e7b06e41433cab2122bb375f59e438461d96c942f0c066422d789c5087a03cc6a253cd506d2d4378c98b7f3b

set_option maxRecDepth 100000 in
private theorem prime111_15 : Nat.Prime n111_15 :=
  sameXY _ 0x12b211123cc3b5cac6ea51eb3d74c0eb02b9ce8c18573fc9fd791595563a017e4caa0a50b909b3d8cd1a5c74afb1c3676523385fe0cf35b1f41d802402cfd 0xadfc2387849720fd079131f91b0c521236c2e2089127796b0e45b64403afb77d1fea79099100a2356eb9c4c2f706df6679abc1db680386f15ec4c98b304 n111_14 prime111_14 (by decide +kernel)

private def n111_16 : ℕ := 0x6e43b1d1e2ea4df99cf2aae283bbc184770fb6feea735bee71c6177ad23dd89c697f0d0fb3553e2824f05047a4c0b5c5ad59064a8275540b6b2a402a4ebe33d

set_option maxRecDepth 100000 in
private theorem prime111_16 : Nat.Prime n111_16 :=
  sameXY _ 0 0x43e983aceacdf922cd32c7eff1623da5ab198c9993023e1366ad3aff523d92bce2dad02e3e47925bf04d4fbb9391b3904d60ee7e1ff65fca291976c99080749 n111_15 prime111_15 (by decide +kernel)

private def n111_17 : ℕ := 0x1b90ec7478ba937e673caab8a0eef0611dc3edbfba9cd6fb9c7185deb48f7627b95631940384e3f9f1beed3b27260a778ae47f70dbb259f841149687da7c65e3

set_option maxRecDepth 100000 in
private theorem prime111_17 : Nat.Prime n111_17 :=
  sameXY _ 0xe21337170fdb601ed0b00b3f0a50d26c95d22dc38cc746ff2f811c87245a192094090c86755550a44a14321f5a380d9fc8385a73d07b85eee33ea8dad9ea722 0x2ce80c2eb060f8c5ba8f3417af80f397261cc65baf3b3784567eb76ee241d46f6c2857ea2e2620e010bcce4d749b64ea4268592eb33c650d63a0070e633bc95 n111_16 prime111_16 (by decide +kernel)

private def n111_18 : ℕ := 0x93535a56f133848b4f70e7a1a790ef00685e9bac7f242db77610f3aaabdc52d6e3ff8f0aaa14353a8daf62ed6f0553617b766c4bcf0810c6798c99453c4fb21c9b2d0bb9e91f

set_option maxRecDepth 100000 in
private theorem prime111_18 : Nat.Prime n111_18 :=
  sameXY _ 0x3c58f046beac76917e7622f8e06a932f54b71f2f79fd1457d82780ddfbc54c928851e1fdf7727b48153ab788040c4de863f49fed0cf3cd262505ecff8d47450256b244cb2813 0x7463e9ecb6cda2cf956b2a268be390b40461d26bffc98dbd007809964533af20895b90488ceabea82a059a30f2a9579d9200a409e54439365a87d704108099f74f1787840db2 n111_17 prime111_17 (by decide +kernel)

private def n111_19 : ℕ := 0x10df12a2b64d87e920b3bc22b076db83a17cc06c623d0b1a3cac4b31e52200cb9415f74c7c756e2d20526eb0476ce2d3ecb14015f1a74e53b550105c7353ec9b81840091359e495969

set_option maxRecDepth 100000 in
private theorem prime111_19 : Nat.Prime n111_19 :=
  sameXY _ 0 0xd20d143c92aa2763fd4f4c29156ea5a156745bc8ba710eb1a69d57e9b6728f94e7f15c5399d2471f20f2b11985c0987ff63d8a29fd96e2874731ba35b7083b199acfb8126a7bbe95a n111_18 prime111_18 (by decide +kernel)

private def n111_20 : ℕ := 0x7f96fcee82aa53d3074f3ec65682dc13753f6f33a6eda3f66ad6f8a954d126038fe61e327143c85edb7781cf967ba11bdfc486d5299400974cdf34603bebbc1652e33a0ca31c606720f

set_option maxRecDepth 100000 in
private theorem prime111_20 : Nat.Prime n111_20 :=
  sameXY _ 0 0x7192740edf41592a260fdb6acca49440bcd281041c17e4fec763ec2ee41e4b4f1a61e9b04d2503c133b6de264d7c809570114307d6a12d774f6041e3cd6d265bd5bf6e85adf1146aaa3 n111_19 prime111_19 (by decide +kernel)

private def n111_21 : ℕ := 0x205b5b872eecdfa28a575224f7db96d0e6a0c12deca2efd67c97340a8fc92212ef953afc0941e0b58b9cd8fde1fec3e5533ca410a8b0aaef2ea6ae1b1eb95dc00a660f43976b1c0dd042d0d741

set_option maxRecDepth 100000 in
private theorem prime111_21 : Nat.Prime n111_21 :=
  sameXY _ 0 0x15ec68d23369654553efecd11382d7e962d91d559cc4ec273e09ba1f6d069fda35a6847217bec3f375c689a5de6d48c56b976ae37efdeff9831a5a3031512fce56834f8479881cfaf104e0891e n111_20 prime111_20 (by decide +kernel)

private def n111_22 : ℕ := 0x2146f4b99f3a8c5ee1d69df315084db307b003ac8305f238ce5260fd7cb012930975b19184654858de8690db4ba959347d4996e425d1edc336357af75d0d340369a0a99c198d6780997bf1e2f3c0e5

set_option maxRecDepth 100000 in
private theorem prime111_22 : Nat.Prime n111_22 :=
  sameXY _ 0x100ada0565bb116bb57cee949c608db6231a6a0177d2406ff091c2fa0a3dd185e850006cef6067f098b7edb06fa33f4847fd45b1fcde355b6647713f174b7631f109523c0d8eaa1122c23022edaa3d 0xac433fd5214a65a2967ac2b1b2e46fa1b81701975d0a183a0d5a59a263558c28c1ab12806a4d50d8307760c771610375c86b47b3cc89084478e341502fb17efaf7763970fee55a40c8990517583a8 n111_21 prime111_21 (by decide +kernel)

private def n111_23 : ℕ := 0x432e0eecfbc362814c4c14be4be5d35bfcf5066ab442710f4e05ae6dbd48347f7688e9899517b81e04980684d58130c52c2d09556aa5f212c5eab80988555343d827b31c0019ceef1e90467d381fd0021

set_option maxRecDepth 100000 in
private theorem prime111_23 : Nat.Prime n111_23 :=
  sameXY _ 0x966740ba6e6ce2fa2cd6e09657182b710b892351ab6b2e8f9d0283009aaefb247211facb75528ad865932961b5322dfc2b072ecd7979f4459b5f89c17363418366c38fb6a7e85feb5a60b0452177949a 0x3433b529ae892fa04309f4e6fa74574eed3adbb97bef892a4006a4dfb28066b5015b53d91d1227eb9dda1b9b182f1176703833c537da036e892fdf843cb2b14d6b5c0d272f4694223c7d11740e67816d8 n111_22 prime111_22 (by decide +kernel)

private def n111_24 : ℕ := 0x146e73f5c4860464421854e59f050a82c865ac7b227ccf3bd73ec0f73dc0616fbea923b367a00b338a0d4eaf2a606be0df2f235a9c94d335d1921a0821c96060f9a103514426fd46f3571896f22d3712af4516e139

set_option maxRecDepth 100000 in
private theorem prime111_24 : Nat.Prime n111_24 :=
  sameXY _ 0 0x94597b4b6f4faa05d529e1ed429015d872e23188a9b3a26e83127e70f6bbc07eb7eebcefa2ebde962c653abd005a72222bb44577b99128a79580d4b9ed895f3b3ac1a0f10448c54f8ce12411850ff0fdf347a11d4 n111_23 prime111_23 (by decide +kernel)

private def n111_25 : ℕ := 0x6dac5ef0c96046b9ae08f2d26ac005d21af97326311d85e14cafdb5d92610cf8ae30f40e51bee433910f4f4e9ea4b86e7d09482719cd6bb921748b876f565a228a26bd51f184f1298b681a3ecb63a154dfd607f06a2bcda9

set_option maxRecDepth 100000 in
private theorem prime111_25 : Nat.Prime n111_25 :=
  sameXY _ 0x17bbddaccb2cacfed96794d368fb482d82272905e590b1c75582061235876b8a2eb858de1f7f8646907e31509b310a72033add6e7c556e61756df0d5b3625a8a12478f4b984982406853410703e0da86a1efbba8ea3ff851 0x33e65bb6cd9e6a51ef0ef93a1c81064db2a5d94b6f8580c3fb70e33e53a3a3e96332acd52accde8b0200845f8a7508bc26529c4e15dae44418d1216f470e04e741e2ca87e56bd61c6d93b1534a1bc7748ed012e301be6f20 n111_24 prime111_24 (by decide +kernel)

private def n111_26 : ℕ := 0x120cb4b4f6173a59ac66ad1cee77bd921cee9d25d3eb1bc2c407301cec837bf74c265b8de0db3976ebb04e705676429e9b5e2896758d14d044940a84b7519e172f587f19ecf85dc5a2ece26c6a71a15754c54980cdf9e2b0a7e1609f

set_option maxRecDepth 100000 in
private theorem prime111_26 : Nat.Prime n111_26 :=
  sameXY _ 0x1798fce1481c335cb905d5659ffbe8dd80383ceaf9d4784ec25bbe484952b895e32ee9989ba379826c6515f521cf14194ab04d997000a75403f379df60e894e34a1fc517a52b57d519e2c16d9e6795d0d722c399ae7989a730b6aa 0xeffad54a01bb667917d506b2f0cb0f129b31c80ffc59d862ce3b06fdde709a2d5c18d7067cc5dfe307f1a5ae43e12e195742c465f0a0b56ae6b37cb8d7dcbc311d6753ba62add962708e57e99a332518a5e7c85b54d3353c1d58765 n111_25 prime111_25 (by decide +kernel)

private def n111_27 : ℕ := 0x2ff215bd080943ec871aaebc8fb77c44e14fdad9e55c305a1c903aeef8c6a4b96f1c8ce710283cb533012fdfda3fbb78172ea39651cda8c898868989a1168ea1017d9db97211464cbab5f3feb274a0dd66ea0928c75c3977ec66afb271cf1

set_option maxRecDepth 100000 in
private theorem prime111_27 : Nat.Prime n111_27 :=
  sameXY _ 0 0xff38ea3aa84f338754fedd9df956f2615f3dfe0ca92118ab4f5fb82a215e3c55618b2b1d61946c53b828ab610c487dd42ef730569249ac717eae229f64104d885dbc208bd2a5cedab2cefbf8d7c071ad1842d8c701b8fe87b23384462b7c n111_26 prime111_26 (by decide +kernel)

private def n111_28 : ℕ := 0x1d7eb4199514dff63a5bf604a13f4ba5ddf1227ae4fa81eda1aad63c1fdf062804997f005b77b815a4867e7e420702e6cc31e752763478bd8fcd8ae60c965b9ffbd48a088f095f306d18e5521c993fd0356daf41b190732ac4c979fcff60467276af7d3

set_option maxRecDepth 100000 in
private theorem prime111_28 : Nat.Prime n111_28 :=
  sameXY _ 0x1df3cb082ec074521db2563b5219679ea3b83dd635b5b1b26924c2b2851ffa082754daa20fd9938774d44b48e8ee6d0d8918ddeb822057cc1bc003d84fce30f9f5de7e54a36de73ce9ed3cd35fd7cc8679889f825f58fb7e2bf17e50863e89c1f62a3b 0x1e0caefa119cc5092be1941648a5ecb68b92e4e5a6e0f5cf3ba16d1488b96ec5211e8e614c6ee6a4445a8167d929f51ce546a387c6b3fef455b86a72600000d93988204a416a97d9a389d348cbc6a50998006ae95c11c0216af80ec38df93bd2a3bc5f n111_27 prime111_27 (by decide +kernel)

private def n111_29 : ℕ := 0xf4420e69fa6b707c8e5fd95db2b4e87a9cc91b14bbb6cf1642636e8b49f1c8b1ceec664e518161f99f2aba225378327f5bfc1433256d777a0cbcfde92efc47c5c7969cb0dee237922ea5f419ae48f196c9afcb1da4f54487da7cd77f3e09a7e64097525ec14947d3afa3

set_option maxRecDepth 100000 in
private theorem prime111_29 : Nat.Prime n111_29 :=
  sameXY _ 0x380c2e742c27d4864cd9a6bcbc8b10d7f678efcccbf2ba5962ff8f2881839e1770325d3c4df13c8eb96a04001de27255c0e8b9914e1bb9be0d75c3683fbfb54c23a72f1cca58fd04a64759b4c24404fd5d56b2ff8fcdc0c9f5d5a63e34fdb8298d381d364c047ac6bb03 0xf0d44fb4575c743b5dbd7fa901311301d76a81c739b173004ac9fd5a444e40184bdd1d889ac97a276f9fc56523ab57cc089e2508454968c045bf57df3b235eefec2a1ef68ca56cf28d0628fafdefd7963d7d9b545268fad968c15014057af20392e91a13be74b81a9dc7 n111_28 prime111_28 (by decide +kernel)

private def n111_30 : ℕ := 0x1ab92217b437b524808b9885f2472ed73a1b38887ab176140d6f64de192d05d7040579095d86c9ba115beab13565cc76530e4a2dc07e694ecd6cf30a71f5f0e72d8093fea47c3853c4a11e62ee05819aed3f0725e7734f71636bd301881340c05979ba2ff057595039199dbd7

set_option maxRecDepth 100000 in
private theorem prime111_30 : Nat.Prime n111_30 :=
  sameXY _ 0xd042ce1360fa8bd3c85bd99c56acea266b2aeb647b939d62af30c4b406120e2fb99c930c42d54c60ca7755b97c89c5136375bf5f3211aaf739cc395df8db6bb2127fafd5d0348db9ac342ae95da492ee75866d7e049ed806123174b1376248a4c2da1999dc8cfbf842ebd9 0xeb7e1d4b9f502ef106621b3822a69237055fcd5a169d81cb303dc688074a2666e1005d6b8e99e0be4245037a32cd3009f09422716c3c8f7d44defc439268d03f1c6ca2fb9bb6572f394f9e92048ad849bcffce72ba3074ec8e7972a44af556a73088e6955ff4296234aab187 n111_29 prime111_29 (by decide +kernel)

private def n111_31 : ℕ := 0x75246a22484df25bf23beca7a8f968a4150632e0c354c8ca06a4bcf853fc0c0977f0bd81bdaa496752f81bd8ad422d34ee3433ca6e3e2279692fdb8ca08c5219d3ab89ed8b9bc0237811cd82cca70ca2be68d7c944449e81fdc63f42148e1929518d01b23820473c77f310866003

set_option maxRecDepth 100000 in
private theorem prime111_31 : Nat.Prime n111_31 :=
  sameXY _ 0x131a9c4b4be27d5f8154a8ea06b0b4e619309d2de008a972ffdc5662bd6263d0398511500cdee55bbc4487eddf3ea3b67d37ec4151760c916a956c061ac31dbaf3ec15a5c1854ac318df21d69dd93a01134c8625e58a330ee862223785711d9c5a39243fae1ca397ebfae4323e96 0x5878dcb34be82d4339ae8d049ddc100e44eebe0c278e7c58dcb697b29bd03d566776b5e7807623636d6d31c641eead832c259c7d2bc825742e23d15d4ec331515000a17b8ba1fe97ec09215cd16291e72106b2bd4b07fd5251dce0ef7e39c66f3b3c2f4d1b9ee56b35d997ae5b1f n111_30 prime111_30 (by decide +kernel)

private def n111_32 : ℕ := 0x49c4771b88a3b9b39d355d1c250c54a54d6e8e5b4cabc9edb59223da2cbe5c7a80d7efafee457417e5f68e79f84bf1b06d71e670ba482609f420149ed3febe688f2e64d6f899722779b38702d8e4325174eacd565dcf7ac4dd7e9a8fd136d170dadca0b9c96fe7ff7c7daf38d543247d8e35

set_option maxRecDepth 100000 in
private theorem prime111_32 : Nat.Prime n111_32 :=
  sameXY _ 0xd3c426450a1d84474615ca703cde2b62f9081aa3c9051de325812ef35bf0b2a8c06b07362c28d2812f6fc7cc84128f0a45e28f5a8ce71f504160965e4e6b1079cf44d91a6eb065575695a33ff6959dcfdacac39e0e9f4ff3e90c32d85d97c50b509f240bfe6cb9c7e4ae2343de13f34ab24 0x98cbeea615aaeca084df1c4b3209d1a4813c9d312119b23b2801c2bdb0b735cf08c60fba7c0f6bec1e017035d096a6b9e64645fabacb142d462a5cc6bae6cdbe25a34a80bf8d471a4aaf711981134f0fae24fb59db925a9f939a2cc60eadfe8189dc6b2d45f3834f8f2171195e30c21a05a n111_31 prime111_31 (by decide +kernel)

private def n111_33 : ℕ := 0x1527e8e709e166b2a00e9efc529def0214662e5ea502ab3ec9600bfb0b721124c42c2d934d55d8abc6478c9a79c4748835abeb8b2b810faa0cb3026522c7f64363116b8ea1e0783f8ab14a7085bf2062c311495643ce01ef17e9243b72cb7e639cb0fdf2a33796fa040621bc73d423ed4d80eadfab5224525bd3

set_option maxRecDepth 100000 in
private theorem prime111_33 : Nat.Prime n111_33 :=
  sameXY _ 0 0xacc5c839f770ea0fbe33765adf0a170e1f17d85be49e9e2b5af96115fed5d8a25c205b09f0bfcee3487b3ab25640278d3a8bc520efc83d6edd017e62e80c7b3eeade0e87af7c3f7e59f206dfd79fe7d2de7b53177a95f1b7a7a123a55afe803c3df38b109d33de8c56d77c670ca0185d2b1d650d3030ece61b2 n111_32 prime111_32 (by decide +kernel)

private def n111_34 : ℕ := 0x8b3c1df625fb9ef871f7519be3b5745b369c9ed2d04ab25aa96f81aa14432eda6cd5c2feb16783be0f1e74959ada3e31675acc7ba3e26ca50583c7ee8784f55d9c16fc94e4a2ab35da053590819a961cd384e61c0d457aa5af71bbdf05c97b9a5e38d0636d3b5bb483e676d8824b2e93cea651da36d99cb8c728c580fd12305e065

set_option maxRecDepth 100000 in
private theorem prime111_34 : Nat.Prime n111_34 :=
  sameXY _ 0x7294a746f4d3beab576cb560a1199fe830153d17762735031da39b4daa45257c8dcb99f5eae0636ccba096b17ebde873bfdb29541b8e67bb97a3b1a0db453f907fefc36f229a0169a3ba6c88847d321db986ff527670abd705c048460ece177251221e1a250551a5ff7bcdac8bef70e0232ee2076b0b933939eb6f0b87ebbb391c0 0x7296af6796f6ec10058cb846087b028609a319500de68a8ff346c0d17b300c67600bafa748173eb0e6c6e89e08b9488fb4a43574a223171d1421fc9d6287acc07f5be116013accc42ae493480a2c46033e440c27e1001289d1aa686d5d1c690411c4e30176db4b586db426ec682449fe62ad5b638dc6aba73ccbfd07f15f82cd374 n111_33 prime111_33 (by decide +kernel)

private def n111_35 : ℕ := 0x112633286df226aa0daefa9d616e3d4240a399a212508a1812a9cfb73b10ee6f1a9add59a25975c2f75f589326771c9c73181ff9d32eb6e716076eaa4ae026e52684457f1fde3389ecff50f31ae2478bf12dc6a7728c2e8effa057a19bd62a0a97189b8f8f75bdb97442954e6a4b8f7134dd1bb5bdf8666046ca3aa08dc5d5b9fa2a71f54d

set_option maxRecDepth 100000 in
private theorem prime111_35 : Nat.Prime n111_35 :=
  sameXY _ 0 0x40afca83a0754616e869f22048212c2c573230cdd2abc040654b5501b256265b99176177ef19daf7c88ba49dda34b614643cef07b34efe3d41b449b52d09b0116c4b23d330975bcecc76d596a6aa4c2f0b87293acc90c89ea1d732804dec7f698efba4da889a390f922dcb77e997464db4f6b6cef00b9ca178f4ef1652847f7c82ed674d7 n111_34 prime111_34 (by decide +kernel)

private def n111_36 : ℕ := 0xd004d10ba1faf2d0f19af00c76acf329a4cd4b142ac62b0cdab47a79d8cd82d06eb41ab6885ebc6f0de89beb685b92cdd99dd48cfb0c9a02045658566dd8ee8cd3800fa8d7aa17d4f3e6c56da15214099baf564a95e89933cab8d2ba2e85b3c0788be199e49c259dc17e4a3db37331b0838f6ca2ed6a6c9581748a319fab757008dba9f7d0c24573ef7

set_option maxRecDepth 100000 in
private theorem prime111_36 : Nat.Prime n111_36 :=
  sameXY _ 0x9bb64259afc4d4148673277408c0fdc806a4f003b92ba9a724b7858626a10dff6438a72f6354970a494914276d577fd5e0fb996c8a5757eed8a2734ac872f49deac12298237788d459208dd6e587cf7cfaf27a5b976ac47f806089b0fd84303ec86e9a3313533c10ff4cdc997ca81611d6212dc2cb1240c188cafaaa883f01834f67408faacd5666303 0xa881bad5acd7ee720edc01cbbaa88c3a5854cd0e812cf66dbcb292e8e9a236349028736df0ca920f684d0ab8f57242d9f643c81d9d9a66869f67999b4281a6be6a757e3994db10448a3e232611ecc81c4b3422b56b19b2942c3be75b236c0c32c04b6bf52d6a9f7f6c09f48a0a5b3b1e901a67ad595da5584a670147ab2162c11e77aa5d684fc5748c7 n111_35 prime111_35 (by decide +kernel)

private def n111_37 : ℕ := 0x41a4bfa160567f6c942ba05ececbada2ba6fb65350a4886dda722c5a0febc3dc1f8482ae44797f43612b13d027076c5e1dc1d777976bc85aa5ccc7fb913447c156a2dcfe8512312621e1d3db13ab4a86751baa5ed80993830ff1efa277f7d499d6454e4a1d4388a63cc47533309280847f9312d55b0ee6eac9656af15171be13a1656e2de9924a46d4244043c4923ae9

set_option maxRecDepth 100000 in
private theorem prime111_37 : Nat.Prime n111_37 :=
  sameXY _ 0x6d9c49fa8a8815c96bf23c7e3049958075a7191291a2723d9fa92a185d7f90ea4b2c01d596cc8071b119106484d992cb652a24bffce5fa00eaeba2ba719de499ef1278c699da6116ad854577e93b2e3b8941b94b09a3d74c19610303a4e258fbd6430893744a4b72902942dfd6781aa501b2d6c60d61c67f393594e9a3355723d61a9b5bbedf6fc56a92a4dde24389e 0x527be118fc6180a133903450675ba98ec66ee2320b9b2576154a3ab478faf4056ff455a8dfa3f7c96a1c0a7fefc56a81c80d8a8fe515afa3658dcdbf97228d28f3cecff87f287fc0ce53f6fd2431b021adc022204939d64630d5e1ad117166c1878b2ab3bc7248d1eabc1283425f6574ed4785780e50437f4dadfa6b3e397356d5c3cf79593ff81e8e0fe0d5f560be2 n111_36 prime111_36 (by decide +kernel)

private def n111_38 : ℕ := 0x24ecabcac630a7ad13588a35545291ab88ded68edd5c8cbdcae038f2a8f49e2bd1ba898206845795e6a83b2515f42cf4f0bd0933452ca0b2fd43307d81ad685cc0bb9c4f2ada3ba578e6ecb856d97933426606bc2a2e443386e9889ee6f49d153e45a8734ceb82df8d4885655cb2444f39eb6325a397d4ce23071b4547d97672166577db3789737a0af89595994b166619

set_option maxRecDepth 100000 in
private theorem prime111_38 : Nat.Prime n111_38 :=
  sameXY _ 0xa1077428fa4b9db0a3b8d342cfbb61b707977a951bbccb36a7907ad6e4f0ab5e326895f2d07c1ac6071005f6079094173e95b11275595fd524a12ac5c700e5671fa8b832d0718d7c2094c29fba8389265d7889519425e1e55769eaf30f7f85a0b18c7f5c7a513208dfec986308cd53757b394447bb556da389820a8b5e9c0a8dfd30bd0afe7629ddf72c7676ffba9bc71 0xc4806e39f402aa560489ed4da010bd6249e763a0e0c90285dac592cca1370ac01ab8df12f9e5bb3e3a5edbe501b1efab3d79ee4149be6d1bc47ac98e544cbcaafc0863e5538ce26ff1f957ad843ba056ccef04e2034c6fc62793e81cc265c6693697befbea6ed2de52e7dcc102e164ef41c004c556205f32438c5ae68db6ae458294c1c0ba307fbb50a2eacbd9a0b6ceb n111_37 prime111_37 (by decide +kernel)

private def n111_39 : ℕ := 0x1aef14ee47a591f1eda35aa5c7113fbec48524174b28bc0f0993c2b82484f91f48724a011cd1113b8124fceee4e1d95a3d99728dd27c6ddad97ffe66ff6b1146deaba564090afa47ab161a5c485e08bb91c7aa11b7554c14d30264cc3796720053c631dc09389f254c91129a11e9e3c303bb1d7708222c3a12517cdbc61d8a1635256b7d5e899d6af94d41944803f8f27a188af

set_option maxRecDepth 100000 in
private theorem prime111_39 : Nat.Prime n111_39 :=
  sameXY _ 0x15d43417c54542b89adcc0c37232cd6ecfacdb83425d1279c04541d3e5e3e03a07bc82e148cbfa5359421478c6dc76a1bb789964b7b3b884e7f01b497d533b6a981cd5fbc94b5e240719acaf25d87fd7537c2bdfd02740d8e107bbb60f60d9d4d723524e6d5ea5e0482f0072b64fc010eee42902bcf5ddc75e82ff41378753ace0e8e286a96dc033a9b56923bd857f011f69bb8 0x275275ea6181b19d381b6beb67762f754be3c6b71b8a6804bf5ea68f282bc72659aaa7371749adfd7f4a1f60fdb3adcd89aed6e39f8c836751c4f045bf9c604fc0ad1808d6f29804b9779211820d6d50402dc372e6e9d728d59892c99244f2e21881d2da46fc72364b73302b9d2fb3d264338186846c7b321811b2492d5f3ef07407bbc8a6b55068f22f94000ffa0e668265 n111_38 prime111_38 (by decide +kernel)

private def n111_40 : ℕ := 0xcd5eff98e24e78d4b3fd93300de3860e9a7733319d1699f2a906acbc1675eb8e886774487bba2365b8ba089d913a195015b2097964f4c5a4ba6ff3d15b9063bc61dccd1ac4f3b4627889c3c215ef185fda30516441edfd225bedd54a92dbd3d89befcc4f025ea98d0b8dd8d95810a407e25184960110d9875d00043b53d8269acca80af1a2c8bde20365a94e1105ecc93df947a5

set_option maxRecDepth 100000 in
private theorem prime111_40 : Nat.Prime n111_40 :=
  sameXY _ 0xb4891ff08c3a893c7b43c203be84ddd1571b50e244f3a5e2af46848c978c58766fca857cc25cfa8fdba52d7b71afe22b311475843a3d21d55cc9a9b96ad3c105b5cb8214d1d457665c4c0db1be787bd19d92090e828f5955278f8190a8bc8110fbe149909b22b47bd7774979cd31163c773bcf118ca20c1ae665d9a41fa7340fcb4fc42f91d5d26f0935e78da7e42da5c61edd07 0xc68e8d8fc1bd706b6282073e4e80ae7352c94e0be95c3ad62f647ce30dc7efa330035046d74d6989c2e83adaa09d57d5dd1f6350635529b4fa402e1f475ab474ec0aa28278f52b6b988b6f72dbedd02d61a0a710d1f5bc87b16b5e907d5f56c0184db9b27fa1c6135a74c690fc7150b3765fa28a84d08cba1ae471338d9123c61742f352ff3527435e327610f00b87b553265783 n111_39 prime111_39 (by decide +kernel)

private def n111_41 : ℕ := 0x765eaa179127b49ab081be2ea9714c4b38bd860caf877fd921b5eddd247e153595d488c0aaf807d8e8199169392d5988ed912e7fecd5284e72c8f8aa81e357cc1af3b06356d66acee5737f90880881811b589195b7c5e6a68b15d187eec8d2859eb285d94b3440aa6304a0d6c4a4621d956dfa5c658797d03c0c19c90885b083643a557cb44a551f7deaf5eeaaf350cb02509ab6ae799

set_option maxRecDepth 100000 in
private theorem prime111_41 : Nat.Prime n111_41 :=
  sameXY _ 0x1c7fdba4e227869c51d690532e88535af464bbb92ad306f2c8f55e25e89b32b3d2b25ff3354e6b9fcdbaad6dd65110ef909340db69eb5377223e522644f6b04d8dfa56757241dfbe0bbf4e952a6ab89caea9651c9ba5dfae6d893d02f800eabfa88469f872ded5f3377e5dd971704117c17747dce9735639d3815ab32c7573760731219dd230f224a966275560b673aec6d0e626155c8 0x60ef454855d590ba52a62fa26f062c483336cac98bd35e98fe5f25dd3b07142123797831578eea0a207b8f9330ef4d36e5f6ba0a64c85f7af20b7bd0213585606748cebac4ae6a165b964d385aa096448cc806871c7f5ecb5ffb1d97ab208981acb21f6d8d6de9680d2616f67d51a2ac57cf1cb64e3c06702e9832b50d01018873ea3c4195c1b22f248cf8c5dbe0729a65354e2dd858b n111_40 prime111_40 (by decide +kernel)

theorem case111 : ∃ p : ℕ, p.Prime ∧ (111*(p^111-1)+1).Prime :=
  ⟨1753, by norm_num, prime111_41⟩

private def n113_0 : ℕ := 0xeb930a1a141bafbeb3ab0eccd21

set_option maxRecDepth 100000 in
private theorem prime113_0 : Nat.Prime n113_0 :=
  sameXY _ 0 0x60fba40bc5a182a8d317af7ede 19745172916907181532509948973 base19745172916907181532509948973 (by decide +kernel)

private def n113_1 : ℕ := 0x4528eee5af7a93d5be2156f7db0996600c1

set_option maxRecDepth 100000 in
private theorem prime113_1 : Nat.Prime n113_1 :=
  sameXY _ 0xa9a207618757ecc53bb773b70a7ba430a 0x3ad07a1057769dd4447abaee20596527ba3 n113_0 prime113_0 (by decide +kernel)

private def n113_2 : ℕ := 0x1a67d0f4d16df1e92cf93da6dcb4b325d6d9aad05

set_option maxRecDepth 100000 in
private theorem prime113_2 : Nat.Prime n113_2 :=
  sameXY _ 0x373ed0d31a6e06c94643c21a2b7f47942080ca13 0x59c001657f77821bb8ee2fd72748018930e42409 n113_1 prime113_1 (by decide +kernel)

private def n113_3 : ℕ := 0x44cc7d6ddda9754a882d61dd18a3912973748875a47

set_option maxRecDepth 100000 in
private theorem prime113_3 : Nat.Prime n113_3 :=
  sameXY _ 0x11412e3f3d66cde6b2e059ae9fddbecde2c8697c0d1 0x170331f3f4319e2927a926cdbde862f69c8925ba830 n113_2 prime113_2 (by decide +kernel)

private def n113_4 : ℕ := 0x11331f5b776a5d52a20b587ca3f66512b6fc284c97221

set_option maxRecDepth 100000 in
private theorem prime113_4 : Nat.Prime n113_4 :=
  sameXY _ 0 0xa784baac55e4aaa01cddb2b6330a78f7b126e8ee1a61 n113_3 prime113_3 (by decide +kernel)

private def n113_5 : ℕ := 0x127db3a3ae95a676339e4279f77f619641f85bdcd8e7afb2ab0979bc09

set_option maxRecDepth 100000 in
private theorem prime113_5 : Nat.Prime n113_5 :=
  sameXY _ 0x5ac51d72343a709729bb5aca071b43895a2406b997b637775b77885 0x399b8abd78d2fa0ebf014f37bf1c34f5a2def2d60c0f294cb85e0a5c4 n113_4 prime113_4 (by decide +kernel)

private def n113_6 : ℕ := 0x301be33c3fdd82134fd4245c6b98fde0c631b49a439402fc509d6e9d015de5

set_option maxRecDepth 100000 in
private theorem prime113_6 : Nat.Prime n113_6 :=
  sameXY _ 0x115a2540230f7b299e68b82a03340859884601f0e5ef81607a771e5e68cff0 0xa6fe182d66cd88a47f851865fc4e732c1b0083443e2000552ea6baa729734 n113_5 prime113_5 (by decide +kernel)

private def n113_7 : ℕ := 0x14af22c7c4d901619d9f27efe4464e4a60a1759adffe7582a50ac6c66aa55dba4b43

set_option maxRecDepth 100000 in
private theorem prime113_7 : Nat.Prime n113_7 :=
  sameXY _ 0x14438edec410b6d585466d4b78bf4041314b0c20f1eb5533fc0c48af23707f933a19 0x85af48dab5352c2b0103fbaa1c37a742ac1fd06284f38181056755f525360af693a n113_6 prime113_6 (by decide +kernel)

private def n113_8 : ℕ := 0x9983d622a8fa96407dd93c687239cd10053aa1fe8e265bfeba997a8eecdcc115700d8f

set_option maxRecDepth 100000 in
private theorem prime113_8 : Nat.Prime n113_8 :=
  sameXY _ 0 0x55cef274a1e808fce4c8cc12f54aa36f533013cafb37c36efb36ef10903eebde61540d n113_7 prime113_7 (by decide +kernel)

private def n113_9 : ℕ := 0x16d1d50bde4887c957a8dfc41b39ee8ee558b94c7031f4d0761c3c0460fccde1be3cca16c57579

set_option maxRecDepth 100000 in
private theorem prime113_9 : Nat.Prime n113_9 :=
  sameXY _ 0 0x7aeec042c46d7e39a83410837a138481097f297559e4f08f7e56bc65ec02a93c457ebc8910590 n113_8 prime113_8 (by decide +kernel)

private def n113_10 : ℕ := 0xaf3409369f21de885a871204270949161ddcb2acc8c274fd72acbacd16241b79633047611105723d7

set_option maxRecDepth 100000 in
private theorem prime113_10 : Nat.Prime n113_10 :=
  sameXY _ 0x4cb05afda9d6f1512858a2f357f8903b1f6d6e5ed4eb0ba3ce345873969bb4d604fec91b250cdca8d 0x6b27464dd4995b1bbf1087af94c256805ab33b74362e0a742f8b79533b0f1f7e03d3740b0145a5302 n113_9 prime113_9 (by decide +kernel)

private def n113_11 : ℕ := 0x2be08245398b55130b30b05b2585c2c2886fe4e33ad2acf62d26572c850872c410ab6436d6b964d3e8146497

set_option maxRecDepth 100000 in
private theorem prime113_11 : Nat.Prime n113_11 :=
  sameXY _ 0xa81f02eed0e7702f73460fb8e94c98dbec808fb6f852a11ffd1f812a430fb792b717fa555e13bbe5bb4da72 0x13b053bbb83eb322a917f40d846c34dc846982157cc725823f58e013bcafd54419a90755e0ae0bbeb9d7e460 n113_10 prime113_10 (by decide +kernel)

private def n113_12 : ℕ := 0x38bfaf8693b95d2ab8d123788ba946ad814dbdac149b5cadfe432e8b3bc99eae84016fbc72c362f8880dafbff1c735

set_option maxRecDepth 100000 in
private theorem prime113_12 : Nat.Prime n113_12 :=
  sameXY _ 0 0x1c822785655ad3e0d71d76e24c639277aa2cdd311c1bd9d71a88cbbbe51aa49843e35b57a2e7822cacc094a4136ede n113_11 prime113_11 (by decide +kernel)

private def n113_13 : ℕ := 0x87df8fb21f14ea5e28769946009fe17daf1dd2f8116cc5848432b00629eb716090c6fd8358250b48c757dc74ddf3526250d

set_option maxRecDepth 100000 in
private theorem prime113_13 : Nat.Prime n113_13 :=
  sameXY _ 0x40cc0267ef401dd2cffa2ca03919f4b7444e1894f598daa5d90a86603e9f3b854614f4e575a42287bacf3dca364524f8ddf 0x50401a213f7ef16171bcdab9384b83199e2685f06b3ae227f09f0c08b5331c331d856048b2c61e7e0bd092f077e22c7d383 n113_12 prime113_12 (by decide +kernel)

private def n113_14 : ℕ := 0x247059edc7432852f8a6bf5eb4a0a095686fb5f1284f4d5008031e47c585fe3b7dfe20f7cd5b81dcdc5d42b8ab1e5cb3996dda49

set_option maxRecDepth 100000 in
private theorem prime113_14 : Nat.Prime n113_14 :=
  sameXY _ 0x6911003beae241e44ba262eaa5ab07adabc309bced397f28572034f02b86f7cde260aef1864959e20283bded9d1249d325cc27d 0x209b235662d47993d6dd6b1434634a109ea9f5716a043a4c0e4af3eb1f0fe9c63c4d3ccf09f709c5884feb4f661e00d5b19bf809 n113_13 prime113_13 (by decide +kernel)

private def n113_15 : ℕ := 0x19f0fc05871b8f751184b5bd2c175a525d998746eef274ca39b437adbbe4071aa2634b18f32bc28433d12154d52690ce322442a63049

set_option maxRecDepth 100000 in
private theorem prime113_15 : Nat.Prime n113_15 :=
  sameXY _ 0x3b178427aa67a33447c274cf3f0d2a8ac65118deef938381caf1083245c6e48da88b86a030b58bbe5d61db9803aa03567b34e2e591 0x154e05c07fc8a0f1ba359fd64242a51d26b5167a1d4742eacef0a65c51631d259d894fc423e4bcc7ab36e9fbea286769ff8126621d07 n113_14 prime113_14 (by decide +kernel)

private def n113_16 : ℕ := 0x945b6c0029ec1704e1438eade1517eb0c6e027032342f277cb10fe23184d1927df3f963bd4ab897b40a00757f18dcdbf4a8b98506b3260573

set_option maxRecDepth 100000 in
private theorem prime113_16 : Nat.Prime n113_16 :=
  sameXY _ 0 0x2a334a5decb98868c432ec6ed75bc33ca2947791f972097cbb446a26df8f5e58f97846f19f7c3a75721f7d375962130157913d8e41e4f827c n113_15 prime113_15 (by decide +kernel)

private def n113_17 : ℕ := 0x945b6c0029ec1704e1438eade1517eb0c6e027032342f277cb10fe232315655a3112b51812de3b6eea6a06b01b181f7972e29153b91ea9d4b5

set_option maxRecDepth 100000 in
private theorem prime113_17 : Nat.Prime n113_17 :=
  sameXY _ 0x515235085c28193c023c09b6e23c3207ee82ce32ef17d51e6467e1551a390a83215401a79197760d3390ca1d5a62f0321ab6a9c40e9ba59855 0x250edf1b4338ef7faf4c500070ca24644a94afca13e621a08bae7a32d74e2706ca22a64641393a223cf3976664ffe963189b78a5fd4df85b64 n113_16 prime113_16 (by decide +kernel)

private def n113_18 : ℕ := 0x5cb923801a338e630cca392cacd2ef2e7c4c1861f609d78adeea9ed5f3de68b723f0d138d5dedd3bf1df32ba6857f96874d22d66b7b7406085d

set_option maxRecDepth 100000 in
private theorem prime113_18 : Nat.Prime n113_18 :=
  sameXY _ 0x18eaf7a0e38035c97b6c5e90aaaf1e32c96f3654691abdacc117e8300efe8abb52448dfb5a49538fa02982472f8b775ce11a5c50ca72857a991 0x1d9d55adb76723dd8befa6060ffbbeec99b9e545977f5dbb67b0cc7145b5bbda3c9dfa8d2ecfb84740bc81b7ea162f382053ba9d1dd8bbd0c58 n113_17 prime113_17 (by decide +kernel)

private def n113_19 : ℕ := 0x200e34eded06e1763e039ff5b1e80ce638827458ab4581690b4e394cf026e93bb508de59f43232937405bbc1c7678484011c416e9503e4038575676f

set_option maxRecDepth 100000 in
private theorem prime113_19 : Nat.Prime n113_19 :=
  sameXY _ 0x2a814b7e554c2c037fa336a34c4d4d08153b50c7b489d8be0530853ee4a3a4b9021fa0c612733e568f5aa73d4cea8961b8b2b7482eb46d20f1b0a3d 0xa06475841574c3970a001c7d17cf9c2290b73873d39ce7ac38f41c305aa8b1b2e2b068a84145239cf127d8dd816ce3d7f73a675682ef639d066cfe6 n113_18 prime113_18 (by decide +kernel)

private def n113_20 : ℕ := 0x73c40789299ec448a9bc3d0f947d2e28477b45039b59f32b85bda283b83fc385ccefd8a86f32e4e282b2189f5fa85d18b34fd364fdcb5e3a35b50857964b6a6227e79

set_option maxRecDepth 100000 in
private theorem prime113_20 : Nat.Prime n113_20 :=
  sameXY _ 0x25e00c8642712446b8cdc33f641949417994c61f6b4fbba3e0b298b4868fdc6fc9a132c0761cc9dce1b014a709f28c80f2af470cf43c1ecbb54843fc5651f89b97e2d 0x39bf04953067d0bba818aa55030bf9117f84686250532d24048c91ef1dbac36642b298bf88c4f77e1991eaff04a6325bd27b39a4d7449ef2c08f3c8fb7674e464ae1d n113_19 prime113_19 (by decide +kernel)

private def n113_21 : ℕ := 0x8db7c225dbe575e1531bd56ea316b26e7d5bdd06bb2a7d2f925843aa1621c1cdd673acbdfcd096784b1301cdca004455629752bef9a403196ef5fb844c37b0e3548ef14693b95

set_option maxRecDepth 100000 in
private theorem prime113_21 : Nat.Prime n113_21 :=
  sameXY _ 0 0x6ccf3c33f65ad67f401cf11f468c5b6acd6863fb2abe78be1160d63e3e64e113b30460a6a69a11a1b77d0d1d67c222d2bf977ec9e2e17d20d812a5f3fbd9d360b2a09d169dbc1 n113_20 prime113_20 (by decide +kernel)

private def n113_22 : ℕ := 0x5fa655c6197e843fcd471f6e989498c3e61827d4f57643ddbce4f6f586a4f891a7ff1cc7ca44deb332138891be39b9217c05c26bdcd1f9e82267b3876fed6d97a4bd11d04bd6a2ac8e0c8d

set_option maxRecDepth 100000 in
private theorem prime113_22 : Nat.Prime n113_22 :=
  sameXY _ 0 0x53f10708da0fe55f62491fb5a5805ac877690025c73c171297ab7556894d96de582d590fe139019b52a5571637ecabb967c9c8a74035b08b7c0cd025a7781e8274ef064fb25e360ac408ff n113_21 prime113_21 (by decide +kernel)

private def n113_23 : ℕ := 0x17e99571865fa10ff351c7dba6252630f98609f53d5d90f76f393dbd61a93e2469ffc731f293a6daf85f54fc78124d718bec2c660c0bee95c7379852fba9aa5381a571866aa21b6f61bde13

set_option maxRecDepth 100000 in
private theorem prime113_23 : Nat.Prime n113_23 :=
  sameXY _ 0x2013df5c149a8e36f5050632f3c676aa3fe49b4ccaeb038e489ffa936b4780847c2ef7492ac324c42d7d5e6467093f5aeee7a628e95e17c0aa751330649dc13607e2abd90c47b65948d154 0xadf3a7f28358b0d170cd61fcd07a2b77b5f07fe1fd12b3f439fff2207b38d9ee9e0412dc38c466e894e133ef674379c9004b1fe2520687403a8c9168781a742e8b25fa3d1b59bc8d06547e n113_22 prime113_22 (by decide +kernel)

private def n113_24 : ℕ := 0x69c50430fa71b77e387b4ef4674d30452ec79fc68ef03f7e1606d75c8eec3b824adb97fd8784957427eac027e37d9770004a0c3202b334eb7e9ad80072ec95bb581f9e3b12ecb261ada65e7e905b

set_option maxRecDepth 100000 in
private theorem prime113_24 : Nat.Prime n113_24 :=
  sameXY _ 0x293238c23d24ab298c9851c4cf71aea261f37fee255af6816c19ad956343c2adc8c79503beb0900f7e6e01e8cf5ce23b43bf8bd5439e86c6abb655ac9d1d5451dbb3fa6959e41b49b2291fcc5bf5 0x5747472c1a1ad0d3f1f9e948d2b40dde9abf24cf7d81e5c111ee2a1b6ce809002421b59026457161049ff8b7e1675b5d927a1d843dd70fe32f99042cdf983b2a9bd7489ae9cada8626e91bdf6b96 n113_23 prime113_23 (by decide +kernel)

private def n113_25 : ℕ := 0x1a71410c3e9c6ddf8e1ed3bd19d34c114bb1e7f1a3bc0fdf8581b5d723bb0ee092b6e5ff61e125847480abf6af3af98056e315fa60e7d485fe763462906ba62ee7fe7fa8b21a5d908231fd688b2e7

set_option maxRecDepth 100000 in
private theorem prime113_25 : Nat.Prime n113_25 :=
  sameXY _ 0xffd8722fec54432e2e22a66bfb46b8583edc2cfeb942a71e04a451710ad67046880e4f5631f90285e155c274549f04ca31b79a1e90259fc12ec9ad9fa8a7ccc840d2620db06a0c11ddf46ffc3f77 0x12152afc60dd0fe5c9bb27b12172821ace3e7b450619275c9d64d9b564ff8830214f318746cb7867fb97b69bda9b1fb281220f1d72f5f5fed209d033e6cc21fbce1e4cad6ebb2b745b85dfd553668 n113_24 prime113_24 (by decide +kernel)

private def n113_26 : ℕ := 0x3b470b76570be53f3c359362d738f17275d49e9a6eb1c30570e63b887e9582e5e8660bb175881d7ea89cb02e2db926d3206bb9a6d9ada42caf2337fc534cc04136b98ca455dea6f73a4310a1eea81410d

set_option maxRecDepth 100000 in
private theorem prime113_26 : Nat.Prime n113_26 :=
  sameXY _ 0x21163b53365e3423a755dacc2de11fec174413ecc58fbd82652c3d0499272d91ebcb7b26b3b91d7049fbd5e91f8fcb3119a33c51b63a3968554a409cbc3e14c064be1753a38a4a15671abfa6e3dc1493c 0x25eeb1fb6631986ab6e60a43339d77ff00efd84da4bc68a8471968b0ea949dfd608b991f416b899d023e88a91ca9db560345eee8deb210ac6eeeac34f9652a42b4e9144e67b0237d1aeeae212dba8ff20 n113_25 prime113_25 (by decide +kernel)

private def n113_27 : ℕ := 0x1a222976845d147033f9d75e3871a3e97efccafce83445ec37eed09728fc2aae22dfd97a1629ec791f91bd571bd0e7d417a806c60968667b43c2e9e893e78c21933ecc6acead1daa512f47e4e02c89f7982a77287

set_option maxRecDepth 100000 in
private theorem prime113_27 : Nat.Prime n113_27 :=
  sameXY _ 0 0x20fbcd1e0b8b8ee6cd8b5233a3af7ca78c9839aeed290e66c447536d62b2aae418c2784ca79c28c4cc2834bca008216d774443a97891e3915603e286f437fd7f2e994ab03030ed1f05f33c37998b7eca6b78295 n113_26 prime113_26 (by decide +kernel)

private def n113_28 : ℕ := 0x344452ed08ba28e067f3aebc70e347d2fdf995f9d0688bd86fdda12e51f8555c45bfb2f42c53d8f23f236f7fcb750c9bf6f8698f2384f51cbd4f49737c26061fd0d23aa04e0f11452441d3881b7a8403519bd65be5

set_option maxRecDepth 100000 in
private theorem prime113_28 : Nat.Prime n113_28 :=
  sameXY _ 0x1a8fc42922e6edc7012a1f07d871f466d67ce4831443dbb8d805818f1d08e0b97b04d2a0a01d72422375fa091ae34fa807f6334d0b7ffe19c9c041264ddb331f5070ebbe939ad2753e1649834df61994c0f22b472 0x105bea8ff7c51a01810cac5bfb6ba52d2aec83ffce18c6660f29ed225c97f39cdff9b5663dbc7479efa32258fc2c352b762a3663aec6a172260ca228b5f41238cda87621fd034cbef567a91f9b0693c5dec2f6db1a n113_27 prime113_27 (by decide +kernel)

private def n113_29 : ℕ := 0x20f1f5eeed79e6812cae464376db0beabdcc5e7368869264c01fcfb8cda9c77da71ba779f6321b61b9028517bbe2c70c5ff09a5b0ea038a3889238e399f71ca9b1008889bb14bf2b19cbe4a6115a932231d7f75c2aaf47a48f8f5

set_option maxRecDepth 100000 in
private theorem prime113_29 : Nat.Prime n113_29 :=
  sameXY _ 0x1e7be2190170a443cd27d1fe086104d7a0ee0a12b94d61042ee0640826dba10c01539a0a069ff3b29d5e0d8defab898ce85397f5cec3e59db24ffb441ffd65dc89a75c6f3ba268622add6ab89d8a3bb20c318a69787bffc229b7e 0x1bba03b7524dd209e039f7972e7b111e3e3ad4d40b80f0bf2c80fa66fb3f5044e38c8550b406552d76e6fac9394f696568e6a736dbe7bf4b68e1064dbfb7cb953beea64eac9d5069ca268253cc7b385040e0c8efc43ce40c50de6 n113_28 prime113_28 (by decide +kernel)

private def n113_30 : ℕ := 0x4db0d680acbb10d568dec59c7ab53e21ec1a7f9136c5ee59a908e14779c6fdf73dc97aadb5babddc8465b0b8ffd11f25cd5acb389f6491a09211410e09b4b5a89a91f8b4ddf9451625ae2b26bcd779d79edb0c2199a34f081563063f5d3f983

set_option maxRecDepth 100000 in
private theorem prime113_30 : Nat.Prime n113_30 :=
  sameXY _ 0 0xd7c38b9aa85d58f6be54f14454eea989bb83e309f049d01139a2d0ba4acc6be8aea01f168ce14820444d9c40045b11ba73e7e72fe75a00311ce36cb53ae98ced465caee9a0055abfce02ee33b4de37cf37b211e20bb75277995a6bcfe60c07 n113_29 prime113_29 (by decide +kernel)

private def n113_31 : ℕ := 0x8eb1d17f14d922a5672a23c1f57eefcd1636a49fdcf302d4caf3b6c4ab74a78515da84b849e77bb04446c609cec0560a69cbd710f400b7f456054b1c2f4370d193a0f43e88e225852f32a703e63d67fd4250713a54bbec52370715e65b0413170b7f

set_option maxRecDepth 100000 in
private theorem prime113_31 : Nat.Prime n113_31 :=
  sameXY _ 0x2ced7a3137d8b185c9b4969e4b71dbf4ac7b1a6804e780cf4679b7bad82e72bb4e85b0d73d5d644d3a3b464cba5e109e8abc44d5eda3c754c93e4589c7b03866b11655adb165cb92910f95eed6fad8b40cc094d7b8a236e642a5d05fae2e9fefb2b2 0x427bedf0aea147806f593b3482ddbbed0f335679f1880e0beb799b50d343381e91d381dc9de498ae303fc7ca5aabc3cfa54b8b049a1ce74bf69070af10fe1b78eeb46223dc9f2d32b73487e2a30217d89f71230ea73342870127fb6991012ebf1a09 n113_30 prime113_30 (by decide +kernel)

private def n113_32 : ℕ := 0x1b50091952fd8fa1a8bf10d81ffd4be641407582994a838abad8a5fba4d15410792ed36746254eacbd118be7e092d077fe4a766985d8ef8d0e35e6e2da7901b763fd89e5a1bed36b7009c34e5f65352cd9389409b7c2d1519ee9df9fa797b52d552d8d

set_option maxRecDepth 100000 in
private theorem prime113_32 : Nat.Prime n113_32 :=
  sameXY _ 0x417f459e2a44b0fad740ff8d33d434c37045900a4c66106e2b5beb7ba599e2363fa2f33af8dfed339868ca81171c1866884e130dd3614b33440572606f5b9d62933907e02c474e605603064d82c56356345c77c0d91ab71ffc1988ad58f9a95d00f41 0x17771f369c4cad57931e6322fe89b4c6ad638ad5498a5ea371cc4656cc545d215736df6328cae7bca9dd289d743529ebcbe1ec2f2a1a39fe30629111943f6ab023dd32434b942cf2e2d8f5793436dfb0cb9aad421b14573a9ba059457e6d92735f59bb n113_31 prime113_31 (by decide +kernel)

private def n113_33 : ℕ := 0x6d4024654bf63e86a2fc43607ff52f990501d60a652a0e2aeb6297ee93455041e4bb4d9d18953ab2f4462f9f824b41dff9223c72abcc2b9fbe94385c2a082761de1f488d4b24d1f93a99b0c8a1792c2dd8bcade57f4d5143ef660a6bf2ca337b9ef949

set_option maxRecDepth 100000 in
private theorem prime113_33 : Nat.Prime n113_33 :=
  sameXY _ 0x47182b014fefcedb8fd473fcae6850815289cbd57a6ac571946e3e4dd8db89c7e4d643dec7c9a16afe170bb9b23b89dad58eeafc92cec3dd59354d9f1e912b766488673c004207831c2f61948e8adaccbb9cb9e982ff9573ab5c72dd9078bd4d1ac6a2 0xb7813afec62d17dbe8738e0b2f86563498fe0182fb59007d529dbaf470e4f8661c1b8089c1da9520fd27bb9bc4918d8546b2d7cf8a1efdf2f42118c8a9cd1a4b2d59a4d8ac124ca174c8e0ce9a19da3109ca85d594fa5b3a62a5bdbf46bf5aa547963 n113_32 prime113_32 (by decide +kernel)

private def n113_34 : ℕ := 0xc7f6b69da7d8e4d14db0d912503434ee833a2c5366c9c98e6e74a5359b6d8db59b37133ed94ea3402b39b68a63eadec2816e48c37fa1168ed08fd6bec8f53adc986aadc0c55aece63049e5e5f8bb12a13cb53752ed9dc190d8bf1a600d14aa19fbe9abde3

set_option maxRecDepth 100000 in
private theorem prime113_34 : Nat.Prime n113_34 :=
  sameXY _ 0xbe98d681d7df6320a511dd261c337c18fddee5b602bf0dcdb6bc2e0b111684e08372a698d452820834c03ab25761dca1d691f653ddd66bae3a9cb2106ad47b84ded4286816f29ed6a913b9419a74523b520b093bbf6243d30ba6c7d404f5337ac534eb1f1 0x5144b2719be330f3b6cd9663e0dfddf6ff808dca8700d7b22b6b3abf67e885fa4c25345908ada2070c743a46231bdd3b1df6c7abde9f32f8fecccaffd19e11cb4fa76ada277e9a8e5c48c47d5f0e3de0374a24bb165b1dfd233d779d2f3c8cbe9f3851aa4 n113_33 prime113_33 (by decide +kernel)

private def n113_35 : ℕ := 0x1ac9fa9b25785d40c583f04eb8fef4ba1ce943d68e0660310626fb0aaee5124b93f5d0e60b60bdd7777e66786ae054fd2af812274a0da8c85968842dc37f34df40f8c420656074d9c02bb3287a30936380bb350d048ceb08f1b04c68588a03408171acf8dc60aff57b

set_option maxRecDepth 100000 in
private theorem prime113_35 : Nat.Prime n113_35 :=
  sameXY _ 0x199b0c1a3e76783130e949444e562b05e5c68545f852503446f2952eb19e201a6ad42523aeb7aa15875480fae94f22c8dee59c43a0e1861bfc93a5d1a89f8e547dccfbbabf37653762c0754f5a801a57bf368e2d6987af00a6f39799c6fa9248953abde749589972f7 0x187c4548da46a70ad36eeda837ac090d9d579f0902d259437f427ddee528614b3de75d0fbd44e7b699129ee941dc0555d3c3beb9c8a86c7eb239ffed43e3c43f54af57b943d5ce4376760b9f4f409d134f2fc6d81dd23db63e16f0af2e877bf57332ef04a5915e37b8 n113_34 prime113_34 (by decide +kernel)

private def n113_36 : ℕ := 0x25ba0d91afa43488272ddccc7ff0b18be7c0758205a66ff707a4fedcf994a38ade0da57a4fca1cbc80ca08a93a063a2b5d2336c71bd163812ee4a7cb20c17c5ed408847e8e3bbb426ff1d189f41886f47734a21a50d55d8bf2f5630259b10453b92e08c791af29f5b3d85d08d

set_option maxRecDepth 100000 in
private theorem prime113_36 : Nat.Prime n113_36 :=
  sameXY _ 0x1b1e33e326493b75d5ae13153fb4b487829ab0506974035ce3bcead2860dae83f2e2635156ab0b0c83ec9586a03267281e02a1bcaf70c5f553b1ccba929bf3b510ef9ba8c99ca85ff5687c87425d9d57d0f42c270a8d4cd0bdf19e6c403ed7030f16af65670f73b1d1202e2ca 0xeb8bfb1e941e3cb272cde7e618dfece6c75052376b65c1a1e75137d10ca27bb874030b74e23e2daeb03115c1eafae55b9a5b24bea979abba0e212e0e8e449e9d848abe0118be484e37c0d7f7094c6f56d128b4f45c31b0f2be42bb208bc9b18c2cbf0d4231281bc985eed55c n113_35 prime113_35 (by decide +kernel)

private def n113_37 : ℕ := 0x3f8cb5003511cf61ba708c071a46e96311ce411343d7da6658d63fa01da4ec30c4e3b7e7c39d8e94fd8fd6e1f91229fd3e68a2eaeca3292c1be06765895712f7e80a61ccf442ede6eb54819bd2d721a0c855c6bd84ab01076e93737b3ce31126347de3467e7149aebf03d9ce1a1fce3003

set_option maxRecDepth 100000 in
private theorem prime113_37 : Nat.Prime n113_37 :=
  sameXY _ 0x56af3badf6322917d0fa2c6cae5ba07ba7e57a966652c3018dcb005a43c85b070f800d3754120383fa69fa37475bda27890b524a32c7e7061c801a49c624e93378ade01a4e9a4d29556b0d82419197080350c940dd88e62a3bf3f0f710738fc9bec3f85cc45fa81064c208fa14b676bb1 0x16c7a0369428f0019ff0c0c8bc2122a835fc0d5ee743bf80ee89faa943cd41ed860144cdd4bff879fe2695c57876b7040b083d6579c91673195e355d1e672c15704d56f58808e3e2531284ac3b39860d697d029c80f01ba90967081c9ecd1f41fbb8a45e03767a293d8b5a851dced54650 n113_36 prime113_36 (by decide +kernel)

private def n113_38 : ℕ := 0x134730851eaac5eba3cf80121b48ecfa30808e8b5bc23d934d909e6e01e0153e116aebd286a4b83f49c47d6109746dc7ac12863d04f972c9a34b8f7f4dfbd69cef88cc6519026edf37fedaffa5515d971ad036d342063014a26fd0a7d0e91f31468528c622b010ce79aa54f73f5b4a66af4f89b2eb

set_option maxRecDepth 100000 in
private theorem prime113_38 : Nat.Prime n113_38 :=
  sameXY _ 0xa4bf784dcd39093d99c8b718da17f3b4acad9227b01fdcfd0ef19666f8a2dc18b9defca195a0902ca215fe51c5270b47ea149e61b280f25a58359d8da52a91d7d8dacf8d063e7e94bd81ee279fa10654fadd1839619ae86a9e7d61522eb8119939f9aae530662ce322d82fb3fa0bf9578e9b74f52 0x1e18c4be9e3bab1c61b0dff62df041d5252f8d43683ff4032e1f27e96342d9c38dbf2991da686bda71771cf431d9a4867cb2b17fd9e60a7e4fe780a65a45b2a0f68c96e49a3db9200f98d9d86dd2078e3c6603f7f11e227683ff6df80223b0b5a5a6ca3376bab13ffdd6d2c75f7f7ad25396f44fa n113_37 prime113_37 (by decide +kernel)

private def n113_39 : ℕ := 0x2d80c84635a295a97166860abce6e15988fb70746f5539d6efd499f327ed2a23c09c9f1faa4e4be361de08f04a91101e8be6b95986fdc9306faf1963d516bd583102181da6f6f948ea7eafb8f43ee0657a2724e6db3ae48302d07e8bd3df40287f0084ee39a3e4a4013697049e0865ea616a929e73a17

set_option maxRecDepth 100000 in
private theorem prime113_39 : Nat.Prime n113_39 :=
  sameXY _ 0x8dcf87f17f88e966d1abc239beb308c8d036f6ea6d7b1546e0c3984d4d4ecadac7040b7170c71d4375f86d283b10d52365f22dec80ac09c195923e557d8e15438cd482a8c4a969e322e5b9509dba8070b570318f1710705824d6cab3ee6da614740db84e62e1d339a89f76f9a84deac90e70887a6725 0xb32efcee1f3f6f1168b2748e5b6be6d50898f12db095f1f9979b0f82897ee7c80a098db4a6e47b191666ec01d6da4d995bb0b725441fa0f261ac8bf2eb5f455d5a440009f71f575dbca4a816d854e4c04fe8bda0b4a2023795ef5a52570f45d467ddd24eed52bea345504bfd81c26a880e071d452abe n113_38 prime113_38 (by decide +kernel)

private def n113_40 : ℕ := 0x717b66d37ac4a0369bfa3977959641b9215116aae68bd6c20f882ceb8cfb9c5a09b064eab82b50acfa12ad92187a87238352a4fc73d7dabd558c94904204dde030ee4df0e39a45abf0b03bf64a2f406f9a2449acbc4104d091b64ed382290265ce33ba11d02af2531f881574215adb07f6c9a4a2f017f916beda5

set_option maxRecDepth 100000 in
private theorem prime113_40 : Nat.Prime n113_40 :=
  sameXY _ 0x4e7c9fb9b17a4435101c22d28c81a4baee542a8bd3a1ee363bae947411aa51436749af2781c3711d5aceb92e2daaa8e40c71c8fa72366f77c2d298a62a38ef07bdbd607301a6d02f1e51cace2c13d696e0603bc4a2fa6c25b10af09eb179df9f31dfb9fadb55dfba68a33a30d0ac61eb3fb7d0c0b807605e439fc 0x505885447ee8047ec12189dc562aa8bb464ff3d7dba89478aa2e5a4e8fe954ac87bb8ea7cdaf8b6b4e24f7f352ebd7b78bb9af8c7decd64440dab5aebde67571fcf34e9baf64158ffc9bcaae7b14022a1c561d867c6d29aaa54def739b9077a9c97904401f19dd6e127620b6a85d02dae952609d60f124968461e n113_39 prime113_39 (by decide +kernel)

private def n113_41 : ℕ := 0x980c56c5597d72a92afc42ff396c520f0ba3a55efae55cbe02cf742f99e51e7ca2fb57367cc20917c30f068ebecc2b1094f3bb0e3f363613ad9f5b0d4877363c4f2f845f6460a2aa651291ac35e6f6ffa4e38101f20eace589263ec383fa70e4aa6c668e90f22f8c616350e5dc234942bd0f9090c6907ca04de584b

set_option maxRecDepth 100000 in
private theorem prime113_41 : Nat.Prime n113_41 :=
  sameXY _ 0x3973b9c802f108619cf4e133bfbb3c5cb80477c240b73f108bbfe7b41aea133dd823ea684e684d59108cc1ce1912eb17e2b2f0684d4a2988633597b04a5603a4180c88d41697b417c664e526c4278ba70abaf2c80794674665c4455d106c3e0723fe09cb32041a17c2f39005e8272ac9c713f40418d819138504695 0x74bf25a827b24908fce06271a79aff941e624be6aced7580632517d897165b13564ee83079e7fad08ccf81503022d78fea6dd5014ab15ba92360df4dce7578df0c16bb9926cab18e709e64a7bf52aed0868346e5b2a38521c36246ce34a57a551d7350f88b18c5b463eeb8fb9640ed51b8c44ed7919f6cc673819ba n113_40 prime113_40 (by decide +kernel)

private def n113_42 : ℕ := 0x5e723ec1ecbcc379f0789ebe813561e2ff59a425f59e4c2c92ec23b5f41d34198337e617bd5c66028d195adfd04c51458f9562b8beeab7bcc1d40bec8ff4223b7b4b3d33502c4e67add4209851b7fda0fc68de29ed1a1e2445719d65c4eda897eea9d36f4e57cb2ab2456d4c2a96a44fbeeffc878da838857a3ccde895ae6ff45eb

set_option maxRecDepth 100000 in
private theorem prime113_42 : Nat.Prime n113_42 :=
  sameXY _ 0x5c1c51dbfd0207696a4a2b9e1db690a526d11b4f345601a7fe63ce4c1d7e1380d418ba0c42023c403bdb6b19e69a236eed24caa4a21b3fb0a09ae01e03d7012e54eb05a5d26baf8363b285824c9bb5811b8705a6e9c4d9d4c95e78abb0b43499c5e3fc48917fdb4ab0c810ecdc9de66bf6e992104327a1bf21ecd4d8c2f5f594578 0x178d25a79cc8bad26580fde8e805f9a8eedc8d3bb9c9de675219dc292e8505fd927d3e10fafff9e180f482da5faccb30e0eada519b50bad8864fd802a3277cf8384018c09912c0400e8ff115ad77fb652b96f9a1812bb73b17a46f79bf5c3fc74da71a280b55db59f9ab310e517850ca47de343a5155a82f6facc6a2bd653a23b70 n113_41 prime113_41 (by decide +kernel)

private def n113_43 : ℕ := 0x17fc16dcf85f4a66f0b80b060b43e375c8f9f8a5da4afea69768275cd730cd209b347fcbce1dd181b26eab0b4bf7e0c46f4184324d108b71e634acdb70037e484f2dc68880083d4f247ae8da0acaf8728d727879890c8dad4a901b30943990c3b6b89f5dc2d76b2791d1d1b45d058fea225a8faf52f6e71537274743c59e69d0cd348b94f7

set_option maxRecDepth 100000 in
private theorem prime113_43 : Nat.Prime n113_43 :=
  sameXY _ 0x13dca6c9f2f48dced9a5b98c6b51298ba8f786935a0f26282600762dbb5e208221fc2da0b3a625f4052f0b68c26fed6d4db8ad7fbb41630d364dee047e14afad7bf4ed492bd8328e0b09e0b67f201af1ce49e7e79b100b0decdd39e1cd18a522793d28266a814ffcd26af609e7bb13fb935aad79ebddec645db6017ff67705e229817daabb 0x14287de351251d099bb89ec04872bb3b386402b9aabee86b3f3518273015d0c67a9c7c6ce600e67ee211ee0a6f9d004be91b610aab6f6879816f8d6095f747881e858c7d2021d6aa004d31e98073ddde983f2cb3de07936df1ce6e6fda58705c81488a47070d9463f6ecf3ed524ec3450c0a6c28feb3679d789a5223d73ccbb38c7cc27b12 n113_42 prime113_42 (by decide +kernel)

private def n113_44 : ℕ := 0x191be7ef5403c1e3c400ab8a53cb121f4e65b04da086829666810935314716be227af5c95bc73753c6cbdb0fd3877f4da4789664a8ad51fb3cff24f5b943a833b2e3eb36913250ff0efd48cf68766d9c40293b91294348a4ba0d15d48b8990ab42495de7dce28be97ea41ecd3ccf011c1a906823209ffb14c55f461770e17f9715c10fb6ec69

set_option maxRecDepth 100000 in
private theorem prime113_44 : Nat.Prime n113_44 :=
  sameXY _ 0x4bee93481d097fa3863e893b0701b89fdefebc8b4038794558035902d689a6b6b719b9ba42e1cb7cd3f5ee8005ecccd7ec385a05a596b3779438f83806ca4c4bfd3d97e1750e62865161a1e60ec5b08008b46f17473824dc9a8fc674794be12db281bec879abf263cc841e1ad6ce64387521a914b06099c1a897283050ce737f4c7e9388adb 0x6604e1008dd785d59221ec2f7e077ecb7b13eaa6e2f405a3e1bea948c7cc3ffc257b9963f130b5fe5198769e4e20beb1a220141d85d60c3144ad485867b6a4e655389d50858a0f7ba1eab6c03f071e77ce85593230d743f5741aca31e4cca80c5d4a3bb48cf1b1ba31ab9f16f13cc5ae75cb1b40e4af4676a517b7d30cbfda5e2c56a0286ed n113_43 prime113_43 (by decide +kernel)

private def n113_45 : ℕ := 0x1eec2f4fac54b8d99219b681fcc3d91d66a0b10aa8b0d95d8cc49a64c673f92ed8271396eae77857dc257d0426889907f0bccb305ee083a40f6184ce9f38d5baebb7ab33c1226f92bfed1292dfa5ec6a392d348b490ed75f6910ef42631bf86aa88aff3aee76a3a5ccb09246c46cf377af22dcc258cca0de9181197740182913bacd0b709d120156b

set_option maxRecDepth 100000 in
private theorem prime113_45 : Nat.Prime n113_45 :=
  sameXY _ 0x1297871364f9f9fac1faa1e4bbf6440ec5b9cd376a70273acfd594107d5ddc3a1a887ffd1d4ac86a3da6e84f16af400de0341dcde130d953d18024cd66f0ef9d5986a2f73d68533f2c8dee5acadb2d98364449e23b9e0793e9d4e59baa02297132d934a324e4e3b3b78236d2ffa57bafaf2c499d13dcc6c55cf557443738d9c7362411a1abe6633c5 0xe2db49250c7e5ae2411e08c335a35c4b2c521a542a4a12d6c90002b821d755771b0a234ba34d7d3eeaa8d642ea36901c7902f5a7e51c445cc26b8cab510742a2b98b813911b5287ca7b89d7a6ded7304b467f7a7d62d5a9768b83b5512c3f4f16e7016ba6c06b5b33b63b0e7953645d3de0bbd62806a645948ded6829cd9c5f99d1d0c21109bbe83 n113_44 prime113_44 (by decide +kernel)

private def n113_46 : ℕ := 0xcfabacbbd217fa6b2a6f2ef078c647dab37aacfad565afc9839f59e149c65b37d9246e4f491302f40d36c3d61fc8ddba937fe794992d4c138c4bab28a2ce715f93893c8352f22829f08125ab6ab30edb8f30a8f01d3165f74e28dad0f8d35b5dbe002e5ce355f1a373ba7cca894f912568f5a46c3aec91cc21cdd5691172768d9ce9df931c0654219391

set_option maxRecDepth 100000 in
private theorem prime113_46 : Nat.Prime n113_46 :=
  sameXY _ 0x6b2bd0e3dc2fec5e52132171165ccdfacc951936798eacb7f9aeaeb0f4e4d3d47f7bd401e76c2ed56ba1d1e395ab98cdeb22c57cdcad8d8a14b87c2c73ae42332d02b62a86c28ea837b7afb8611dd491663e12b31913ccb804359f4da4c9e4e6ab20213c4db8cae4014eaf6a494a1b903b877927c182272ff96ef1cba52aaf4b98a9a755a14326f3c237 0x70b51737b66a0dae2b75b0ace293404384670e3a90c75ceb289cbaf5135b96dd001ea9c7860c018f7a1ed8326c4090c6453f96496ecd3dce3ff2f6bf823cc1e88056cb30bd27dd280bf13b83f82ca838d69585d684d7344ae56088742f112d3c9ffb24b39080ab5f0d7d335f4767d9b3bb67ab9a234d0b8d741b2457ce2d0bbde5bf2fe71dbe73016ebe n113_45 prime113_45 (by decide +kernel)

private def n113_47 : ℕ := 0x2f0a581107b7ab7c276794b961a25886fbb610006c511c52152601e4b7cd3408be1f3f489291b33cce7328c993d0e037c93994bdc2adef40d435958f4062aee10d374205c656ecbaeb9734a17f08673480f136f92356698c82b3f4b3a9b28e60106342d2e511edbff8ce5f13e4cef2b02d5896857ee068b6a91bde13d58f63ac8bd92f8ad96af0ae59e6207ec53a185

set_option maxRecDepth 100000 in
private theorem prime113_47 : Nat.Prime n113_47 :=
  sameXY _ 0x12ae7c5d0df1772abd23de7bc97911b2a06e51239c9ef1709b84b2a137c3dbea73ee8115a196d7296f201c10b2a763b4847d0a928a63139e9bf832c44288e535b372f0926768ea3ba084eeda315b9e63afcc184334df4b1b18dc5c1fc54e98dd5104a029aaf68fa326bf3184ae5953470c43a4649c7f421c4458c9cd6abcede8943f2d5a16aad9f88fe3888219dc285 0x258a0bf7595ae55e7f522d4db8e0c88e7627b12d553b1170e15abf77ff2779dc3e6d42541490e3a5149c9626824460778b79ba5ccb545170189edb83db3394f569d1ec32f1289e7355b8b9c2a4b762d4494c57f3985b9f3427b01919ee605ec8cf33d680cad95f7da3f18dad0a33cecc4b2620e7a894ccf11799a33f3d4c584075dc94003739eaa257f67f286451338 n113_46 prime113_46 (by decide +kernel)

private def n113_48 : ℕ := 0x8192ce1aa45d1ae2105bf105cf2ca8ba11a6a4ff4d2039279c79f209eb15fdf2e34d43aae7e97e520fa9c1095158df19b78d7afa3b9bfd09b0e564fab66297c43b2c47720693e2de64f5b9998d6662f9bfa13202cdc4001aac37a4e4fc7ac980a2318c01df566654e63cbed00f3d87c05bc7b7989bee6d96820ee790734bc89b46ca82f369718e98641dbec1667d62fa1d6cbb

set_option maxRecDepth 100000 in
private theorem prime113_48 : Nat.Prime n113_48 :=
  sameXY _ 0x4b8a3978fd946919af54dd0fc015e56bcacdaad13c437b7110f62dbca47e90f943bb72b737d46005fed4776e9d7e04936186a5d3f997ca080bbb5d43669fe1baa908494d43258adfd91b3e3c98fd909c1681f135ddcbee963e9fa35d130d2043dbedf96199d3c22cc1c2fed491e71d0f5148d33812864664d4739d99a8f70e540473dcd7404dbbe55f86268f327a271a638b74 0x1083ff3bb36e0be1373190cc3bdaccf42b177451ba92d7cac9055d7f244c1ff999af73dff7aca8c20b4154ba876141741f7b59b6d3be6ee2e7f47b38b52d0fa3fd42127ff01f10e60b4b8cd506d87c16278d3c302e59c1e27615afdbd577da6df68385bd10c688143924475a4be4459addc81b9ac702ed14f835d2e1305c01df3368ec4a2505b15acfc4a3c536acd5853aca17 n113_47 prime113_47 (by decide +kernel)

private def n113_49 : ℕ := 0x7979a138fa174933ef5631f57239de2e708c3aaf584e359522b252e94c649e13b5186f70396ae66ceeaf24f8bc4351281c14a34a97e23d3915d70eab0afc6e47f77982fae62aa4b07eaaee4e3c2b1781d9399b418971e3930e728f5e7f7df02843dd2093a0f5efdcba19ab60f275621f6bb826b4b6111e358d4fc856707179885608f41bd790004e2cd35e3c58281574afdaf57

set_option maxRecDepth 100000 in
private theorem prime113_49 : Nat.Prime n113_49 :=
  sameXY _ 0x76ac41952ac2a56470a71381d54c32fba479b295ad334c96b16bedae10674954fba5bc887172d88ca162fdfdf4370cd6f0c2bb2cdbcca308122cfeaa8de955dbd7d36f25d5b1b51126f9339ec9d8c1290c7b2011615ce60d9a4ce479d100b50cdffa6d97c81842bf8d9e547a1da995b45eb52015f42e2cfd7d0156dc4883a607eb82c4817857bf75f6b957b8b592efed4a1e455 0xe3a1cfe8ac61f3b509fe7150174af480a4bb766542f1d03e866617ba6a3385e3095dfb412be3b3e5d1e13a106609fadd2c8cb22756b518ff4cb7e0b6e091b2870ac28b667a60a10f7495ee79bc9dfb533877c5c2c5576c8d0e7caa6a5a62092da40fc9c9740d014cbdc51c4cbb4e49aeda5659495ec70a080a76a20edfba7f3bf8018ea11726a2fd1fdfc92983fe9568373c80 n113_48 prime113_48 (by decide +kernel)

private def n113_50 : ℕ := 0x25f60261ce2746e03acaef9cb3b2156e832bd256cb9870be9ad7b9e8e7df71662897a2d311f168020a96bb8dbad5095c88c673074f76b321d6d33495736ee2767d55f8ee67ed53772795eabe72d0e8c20bd8afca0abd1b12d886d66e87116af258c059bf3f9812dd3ea2b35fc1d30a663057d23c2030f0270a7b6cae327561fdbd0cab41d1ace538ea41fec16cb996528d1e8d41

set_option maxRecDepth 100000 in
private theorem prime113_50 : Nat.Prime n113_50 :=
  sameXY _ 0x73716a81b53cc54e49eb8bc1fd5e4f9f5091d8a5d16644b7db9528bdfbce3ab36962d9e5283e1a3c66ba4c3dee85241284a4ee4a815f5cd9396b7b6f4f968da407315e3901fe4f3b85ba8e91886146477c5762e05fc5ee3ddddbd9bbc26e9c0ecb7e0830a423a7dabb6215f0386f30f39e854429cc2e91a290c7cfd2237d1571205f5ba38d0d9864f82adaba32ad14646e13248 0x1c7a1b71b8f7b51fe87fb635890308ec2020a877c9bac110cf69c0c01e090f81cee845752a388a67476ec4e862c74c3eb62512e14a0ece7f0e1e62aa00bed6c59a4b2a2514db4732531e369ac1a8c7231b984d7eb4b2583fd03dbed56d95a8e9174842b38fa033451897cf76c7b840bf39cce846dfe753beb9bff7dc87d7a987270d160875916d4ba9626dd155b825186475c2b6 n113_49 prime113_49 (by decide +kernel)

private def n113_51 : ℕ := 0x41bcfc6e3eec077b41a84f58ab6989d0890bc0fca29f7a3172a5122d475dfb0ccc1dd0e3473a914180d3d111817fababba9a26f0c2448ac634d599a3a4800822c6e206bc1eb64c3d698cbaf6d7c35095578282409ab31b7ef39dc3b4002dbfaba1a73e1321aec69e97b5f1cb81a6e75883705fb6b69dbfa4649595e0483c46b354587c5d111406f07acba6bd982118d9ab4cc53c5baf8b

set_option maxRecDepth 100000 in
private theorem prime113_51 : Nat.Prime n113_51 :=
  sameXY _ 0 0x125d9b4cd08a5ba499b805b2788b367a7cdd862a59c2a959eb0e72eadc92e49a76542a4991f852265a16b95a82afa00eecd4ff9aee05a5489a5c874b062961810e6d371b252350c532d6a749dcb3abd3e3ff5d0b205d03da9da57fd7183027c96ad5b1f091b4a575a2cd3599f7b636e2f810e921360d8d7007cb670ad4e7f019cb1ed6681d50cdbbf0c70da008f664879dd6b48849c506 n113_50 prime113_50 (by decide +kernel)

private def n113_52 : ℕ := 0xea314348c028daa719e79aabe2a7faf6e839df8403582350286c10c14e3ece5d972a3829adc0a5795af298ce5d56d393c8c52ab9b4142e621c38f356fa081cfbe48537fe2d696f9ac8055a0e39bb78e2e03e279bdf9805822d6a9c59b78ca6933a4fac218b4f2178dadd63f93657142702d487088ef07685ef03b90431d9bbdc93ecdb2b7a8155d8d93548b0660aa28320b5d3d8e10c9f29

set_option maxRecDepth 100000 in
private theorem prime113_52 : Nat.Prime n113_52 :=
  sameXY _ 0xb6bc47ebd7a440feba942276564d1fe978b6f6b31717641d3c59b2429a4f92b6270a1f9ced83a5b48d901be43175997b2cef9b8bc47f9c947e6b3fadf6487c17af0ebea4facf61828c2d196bfe26d8ea18f31c56338817866ea045552ad821465bd2cb4dd2ecd4f4625be553e84b9fd48243b3730f0270cdb10b2a74eadec7216f164942ecb8e7931ae923dcb3f11a3f2218533334909f3a 0xe09599f335a489a3939305b933b739308628948b0bd6d206b516c0163bdf6d7ce41c54f6f680b89e4a428a53aa664c96a528990a91cf7e88378a2b9c45d0876cf04c7baf53e6a9f7b9c5f29c9347309ccbcb0fdd9fa88e6b245040f2b17dd34ff7072b6222f03ba2fbe54571a2ff15c6fed67fbb9f78358d63dfff401b57960a2bd0fbd14989c37a9e53601ebd71d1bfd0d2f0df20eea536 n113_51 prime113_51 (by decide +kernel)

private def n113_53 : ℕ := 0x26bb4952d7568bf88c1d4cd1c5331318ed205cf549d1b8d73906e47af9fca0ae551933e2cccf21f2079890a78bf4353a857692bc18913022dff8f0298646dca583e91e83392a7f4cdedf6840b04f2addf14c427be336c5456b10364e9dc8c1dae1157f7e414fb42602b140129d414f11dedd68b47495b28ba1a2dff10b4ad0adcc9504ba928dee493883fc67fb3c70d0bebb27d0577fa226189d4ad

set_option maxRecDepth 100000 in
private theorem prime113_53 : Nat.Prime n113_53 :=
  sameXY _ 0x16b4bcc9a86d361eefb886723cce68ad7c72979f4b9bad3c90f755b84cfddfc4213d1797eda5c0fcc35ac8c97fe06e0abbf13aa1b5ed7b8bb17cf7cb3ddb50eaff643b5edd125210313248fcd85d4a98762e16b33edf6921624d440cbb2f1bf1238a3485fdf9d09e5d492447afa7fc937b5ebbecbf461903071319fa0952eaa1fe24e0df7f75d54e484c8deb639783d021cb8982d8d51123d18c236 0x11f1eb15887bab31eb9a8a06093fa2a9dab13b3acca6e4d6047fa10288019d5a925981c374d325d1ab747ac3236130bc75ea45bbbfb217301ca9f7f33f26662eadf612dd446f4a803168d917b5ddd65775cc86ff084d0f331977c0e491e4a956a990d2ba77708566524b1299511315686cae0e72ea4cae8b0564c5a1125bc91dbe6bd1213b262a7da57084a771828b719a22557bd45d779d1a496a1 n113_52 prime113_52 (by decide +kernel)

private def n113_54 : ℕ := 0x66f5a7828f3ee9d31cdfb594b4b1a17d47d324a23df40a0da71af7acffb6576462b8a5e0e61032c62fc6f9f1df4a604b0ea7520a38707ef00271070072c7207c8eec1e31f27e180ed253facc6796adc997037a8b7325a20a0fab9b3710dfa8010a68bf2114dd39cda10ae720f69124673de03e0438b77fc93a5efd31fec5ffe1f58bcc4a65e210608f3c0ca2f54f43b50bc90003a19f95ca514980b3bba7389b

set_option maxRecDepth 100000 in
private theorem prime113_54 : Nat.Prime n113_54 :=
  sameXY _ 0x5d24bca085a6e42a605878a1f8830f399b90d3b6759d3725c1f2bf38bc1192f48b11e509e5df54606607326d4c3caeb90b1e6f9f666325ee5fbda9ba441ecd3bdd539421d711b7584e4590b92212683ea1721702049606a06206e6230959f1df5635ab924169684ef913463279587c10d02181e5262b56c79baa56fb8110fd1e29dd7a021f83ee6ffd645d90f174313a57dc2a6089b850acff5fe84a5c92fccc 0xa72db36dbf2d44410c2c3d66f544f33f3c24d9d7ca4eb3cbf68cfe421612e6cef759231ff08783c8c922ce296fe013d561ee7858f383fbd42411db8fe578ee25d066b3653d6919284c17c72dc36d6fc8f14086c8833b5b030ca2c1093c9bffe7ead465021132873a4ff162c4e8b1cfa804d6147f1d0597e3843e3a21e9cd1ee468f19408c8431c452e0acc2244e8630e53442c3f67dba3a4ac7005d3a74e629 n113_53 prime113_53 (by decide +kernel)

private def n113_55 : ℕ := 0x982b4703af798117ffe1499db0200be615947bfe75f2b57029529417267fb56d034e103f173c329f5dcf924a748fc77ff62cca8a2b927ce2bbf8708c0646ad6fd44523fd4235dd6af3e61b74d9b078402608d6c8a5576e45a2794eded04ad8fc158a8ba414fa5721c7f6b805b22dc88e969e08844880e3b1943640f867ee7a746f1d08eba019c31b2baf7a81c0bc2a5e2c1f923296091dd36267c183cca91ee7cb74cb73413

set_option maxRecDepth 100000 in
private theorem prime113_55 : Nat.Prime n113_55 :=
  sameXY _ 0x61814b15fe3c009eba0072c2e793bf69e58d33bafac9f5afd05c5aea19525fc225e90b567230d8a06b25fcd37af812d14083fcc0823e8df94575b6c71fd9bf3fee4a7ae5575fcb0a5a30a03782fa17b2b1036a15f1fcd032370288acecad939bf5da156061aba066e7968cdb30478a81a0fb015a852050e61f77cce889dec7f50b193569da74875e47d47571cc7609000516d989afc3b76672103aba793e2dfc5387d111f36 0x9443681a8e7b6eb37d5071722b0110e91d7db26de8ac2e82ed12b49929a3f444075d900f860f90cbbdfb6c633076b02991dd66b1d878ebc466bdfe81a412d54465c9c9a761bd35a3209fee0d597044de9a441ac89ae7f5133885d488ef0a1431d2d62d10f72d8dbadd2ae3745eab156527a081afa844f945db7185edd495405b8c19c0df15a61f88873e08be7a763610ecf606e3152ca35c9df711aaa6083aec2ea482eb11d n113_54 prime113_54 (by decide +kernel)

private def n113_56 : ℕ := 0x178cc3c3f1b3a422abe349354a76efd92264d448b32d1c80decdeb3e14242436d4d06ad25af18f13945a57dd5ead439a4341de49c1bef19dab9d10908da0abbbe1363c686f92e51c8ad73043a58d958f64f0527b7455e338c5623e7753dec44d1ef1e866adbc146368a30573487ffd3f4237940bcafe7d3b41cc3ac543e94ac2fc3eab47d99d265a909cbdfef4bcbb54db08a8ada6f85e3aebdd94700bf9e1883d449d621aac902fd3

set_option maxRecDepth 100000 in
private theorem prime113_56 : Nat.Prime n113_56 :=
  sameXY _ 0 0x12c734ce9c1d62372a61062e76259ab6f5a7337d57868aceab050cbf463881868a822a103c00e229097f32cddf89026e3ea88f3b925f212399df6ef2a2c2a03201963bfe3603c738271a57828bd1ee6df6f57008869b42059c1ae96400a1a5fe7e1bc4ed7c120b1870615de9780b85f845ec8a1b421453c73c1e66f2a80ff5e378ec079093ff0208b39ab2eed160978013ed5c242b0c8ea4e63ab788928edd679c803dc990df4cc93a n113_55 prime113_55 (by decide +kernel)

private def n113_57 : ℕ := 0x39781878f2b74b53ddb56b77488b06a41952607dd719d87c0ec6017e41da89991d6f6e23fe7a0b6f562467542c8295fd62d219b0c2484cfcb44566d1ebb4e94f921536905c9c29b784983e39fb13194a799f10201ef0f9a4bc42c974746fdf3cadd419aec418f9d81ef38523c20b03f3b0233ba523e16a562236f35472d0df45ace4371e67356decd79afe9418eeeefa29e2f6c2e653ed5cf426d16ca8979a24226c0f183ac69ea5207dcc4c1b

set_option maxRecDepth 100000 in
private theorem prime113_57 : Nat.Prime n113_57 :=
  sameXY _ 0 0x2ca8a3c3dacae55a13b83c7c687b2d0a16c6bf5e5b2fee92126a395c79ee1baf6f85f4dc3fac6e20fa14f179ee5a598c9c21fbbc27b53909d99623b1d937c2a02caee68e9fa0a92d677a91cbbe13ceb046a4d637ba03d366fedd701a85ae73e31af5467a9375d1d96c3751ea5f40c4dd0a49ed706964a129ccbee7cbc4ed65bde7184b1df40a54e309683eec6d8b1a6061f4fb5c5c120b2a25f534dd50a572565e6d182a26148e11d68fc21d75 n113_56 prime113_56 (by decide +kernel)

theorem case113 : ∃ p : ℕ, p.Prime ∧ (113*(p^113-1)+1).Prime :=
  ⟨4603, by norm_num, prime113_57⟩

private def n115_0 : ℕ := 0x1f839c5ab1f7af03d3ca102e71f6000a92e9

set_option maxRecDepth 100000 in
private theorem prime115_0 : Nat.Prime n115_0 :=
  sameXY _ 0 0x14eb104c8ba2935ff5b4f9f362fd5efdd06e 6627876947716264373371711661263 base6627876947716264373371711661263 (by decide +kernel)

private def n115_1 : ℕ := 0x40a9b5082bf872b4fa74caea95a01ef1c8d78a19a10b

set_option maxRecDepth 100000 in
private theorem prime115_1 : Nat.Prime n115_1 :=
  sameXY _ 0 0x18dd44bef8ec49eacdc8af337845f807c2ccc46266d1 n115_0 prime115_0 (by decide +kernel)

private def n115_2 : ℕ := 0x17bc8bd50cec0653510409507b2e238a03772572ac247f629

set_option maxRecDepth 100000 in
private theorem prime115_2 : Nat.Prime n115_2 :=
  sameXY _ 0x19089b7fdd05debdb1377d9653ac5da04cc104ca7013173a 0x450a6a698077414c3e6de56131bd50eeecf09423052dcb39 n115_1 prime115_1 (by decide +kernel)

private def n115_3 : ℕ := 0x14c739f6aa3cfee48047f4c84db11745d91126a45824cdba02b4cb

set_option maxRecDepth 100000 in
private theorem prime115_3 : Nat.Prime n115_3 :=
  sameXY _ 0 0x582cfc235c377d03403168e893ac974e2feb19a5daf2bae228ce8 n115_2 prime115_2 (by decide +kernel)

private def n115_4 : ℕ := 0x244ae455d4504f3bf3a09117a851c002ae4a97f110d34ffc808f98bbbed6dfcd

set_option maxRecDepth 100000 in
private theorem prime115_4 : Nat.Prime n115_4 :=
  sameXY _ 0 0x26958842fb8ede79e4999bcae0b6bf1711e3e6094bc77b71709ba89bce160cf n115_3 prime115_3 (by decide +kernel)

private def n115_5 : ℕ := 0x11664302a7d1fd47b8b5d127886a41cd6c35fd499e0a2c66e642d187fdf2e5df48ee644b

set_option maxRecDepth 100000 in
private theorem prime115_5 : Nat.Prime n115_5 :=
  sameXY _ 0x98707222b2f88998f400702bed4e5506de8511d3e54b70bf38a57df37e47f484e41b89d 0x684a94353faad55e65268929c00c8906ab1c7b0ad7e0211fd703fd4bf36f2ca3e9f3505 n115_4 prime115_4 (by decide +kernel)

private def n115_6 : ℕ := 0x45aa8a3a3e136ddce6d2986948c7cd0998bea00f87166b9bb9fcfd0be603f7656292694c9d623

set_option maxRecDepth 100000 in
private theorem prime115_6 : Nat.Prime n115_6 :=
  sameXY _ 0x25ebcd8033a7a6ef348981ee9776be31e871636174fef4cae0a8c43c0fa9fdd59e4dbf89f6739 0x11dae7ac0e1fe4d3cf497b4968cb543bb5e0847400817ba1ee0c03c96d6e3067fc9fd2d22bfcb n115_5 prime115_5 (by decide +kernel)

private def n115_7 : ℕ := 0x22dafc1a75d0ce8676883b7b2506dee89e28d7aaf1c69289ba63473202be09e7963727439eade23d3

set_option maxRecDepth 100000 in
private theorem prime115_7 : Nat.Prime n115_7 :=
  sameXY _ 0x6e6eacf5e02ff712d55b5ea274590b1f583f5042f66c2626b304029c130db1e68069375bcd85d72a 0x36cc0e90c55fbf3be5e76658e84a17cbc216dcc7da103a5f22d7070a795312bced902c4f7259149 n115_6 prime115_6 (by decide +kernel)

private def n115_8 : ℕ := 0x2c92ca245669e61b33d477109a79a94eb9417acc3a45a713387cf97e293c4a7a3c0dd076081c27c35e1b

set_option maxRecDepth 100000 in
private theorem prime115_8 : Nat.Prime n115_8 :=
  sameXY _ 0x2265e81ec7bad1c1115b26fd68cf2b45c678c67fb4782e831475793a136964ea3728a3cb2f48d47a68ba 0x21fe7b687c7fe6713d5e9c1e88f8fe3bb541e2b9858f8b42a7e9f2959b5e7180d42646e77bc8a724ff69 n115_7 prime115_7 (by decide +kernel)

private def n115_9 : ℕ := 0x1338268876d56c2a0ca9428b5008b56424f7344de0d032d05afe8bf3baaaf3afc3e2c0a358666052fd579864349

set_option maxRecDepth 100000 in
private theorem prime115_9 : Nat.Prime n115_9 :=
  sameXY _ 0 0xd273c202fc10c368a022891502c6e3721de0cf54ec08f6cbffca8d865207352fcdeb868737a6597f3bab33ceee n115_8 prime115_8 (by decide +kernel)

private def n115_10 : ℕ := 0x781ef0d4e6b5e406cf21dfe6b4366db1e70906e6bd153db17a0eebade4fbe70676b1400d3cb9db3526ee82d531eb

set_option maxRecDepth 100000 in
private theorem prime115_10 : Nat.Prime n115_10 :=
  sameXY _ 0 0x2a73cc2558439f6173a1931f4a01b0ee52f2651b59cda43cb138859f65b34ee4d158e91e401da6dd6534f39206c2 n115_9 prime115_9 (by decide +kernel)

private def n115_11 : ℕ := 0xeade929120d7bad7e957595d39d2588342d5ce829549908e52dc7dbe37a4840c78c44b3f7bb765ce0486b334f6efbb8c4fe095

set_option maxRecDepth 100000 in
private theorem prime115_11 : Nat.Prime n115_11 :=
  sameXY _ 0 0x169fc703d87d7b26f5a21646107903ec910e01eb7112b442efb8630ec05dd0d41fe8cb485bd9c2300f96173a771534e95b04f1 n115_10 prime115_10 (by decide +kernel)

private def n115_12 : ℕ := 0x2494f2e475fd566bfcdbfea3b2a6eef2cebde2572e5402ff862f43b11238e8d0b1cc21d9ba92aa54914c9f5e3170e3546631a338a357d

set_option maxRecDepth 100000 in
private theorem prime115_12 : Nat.Prime n115_12 :=
  sameXY _ 0 0xfee2488262be741f778554b8ace059156298430640635bca273a99235250b0d1779cbfccd91bb9a18198e9ebc2609ea863e9fba40a36 n115_11 prime115_11 (by decide +kernel)

private def n115_13 : ℕ := 0xe2ebf2b12be77c15dc84a78f7033823a2a71e004cb6122990c5d2fe9989307e39073d99a187287968aa1e683812b9ea3b4ed7a29516d71d

set_option maxRecDepth 100000 in
private theorem prime115_13 : Nat.Prime n115_13 :=
  sameXY _ 0x69aa9dbdf5ee586d1b83eefb9a1fa1aca51f98fb31c530c8a3451941fe8379f520a7be36f660f6feec19a72bd15f9b80677b55b5cd6eca4 0x94b4f40da5e0f28707060e6b2dd5e819fce689610bebdcb053b02dbf4810bc8ec12cf7410619dbf33bdc04ab2c19b4308c003bdd6313e1 n115_12 prime115_12 (by decide +kernel)

private def n115_14 : ℕ := 0xa439abfa727b1e103e404cd7d1be76fe2259bb94d844032eed2facbdbd342e5943d7d2b4f94b1401b1158b6dc21c09d597e248faeb4f91b467f

set_option maxRecDepth 100000 in
private theorem prime115_14 : Nat.Prime n115_14 :=
  sameXY _ 0x5a62d212ca06a19033391d85335f945d36fdf894a5c79582eebed4c4d902455db686ca6f8266672b30f5b825152cc53b6d75a39ac1a392dd23f 0x3aa4c6f7308fc9083f9b74b13bf79caee5b11a22fef7217f1b45552af09e6ace2377e2a452b6557b3c0c9a1773b05dd05225a80644a24b63479 n115_13 prime115_13 (by decide +kernel)

private def n115_15 : ℕ := 0x11ea4b769d7e4235bdbbecde3842a7b7030d7beae75794b9ff519505e430e3cae32f7cbd33874c0c7875fe99f4a8fcf426fa54ead316b9f19599c848db9f

set_option maxRecDepth 100000 in
private theorem prime115_15 : Nat.Prime n115_15 :=
  sameXY _ 0x5a80082a43ad8b872b4676b9ce22b31b3b2250bffc3ae88762834739e5512ff89c6d89112019f051a9598d95b98839c4def57b754a8cb2be5ad72754a31 0x87c3e4b71e7f96a59c5b198aeae928fed49c740c2d4dae30f0f48fc2d11f398b12778f338186619ca1840023fa3bdbde18476342ab296a3f344a600072b n115_14 prime115_14 (by decide +kernel)

private def n115_16 : ℕ := 0xe8e5d505ff695cbaa28b0748db62844b27af4aedbf728d71f724914c967b92ec85d75ee49a39415c574258d8b724e3235d8f6bbc32a52eb0e9562212181f

set_option maxRecDepth 100000 in
private theorem prime115_16 : Nat.Prime n115_16 :=
  sameXY _ 0 0x1f3c42d1eeb7d5dec65954ed9b911520e5cb30f0d184c4796c64e455e48a13b58f03f25c7a9e7c1545a3dd35e31e228ad051232d8adf82781a3d8aa177fd n115_15 prime115_15 (by decide +kernel)

private def n115_17 : ℕ := 0x2ba0136ba0645afc2b1ab0f8e1539bb03ad4f9dc3db9a7111d048af0b3e2099c7550f522b4f2035f8a2347c95c05eca611ffda9309fe5122e29b9a8cafaaea8c3ae1c1

set_option maxRecDepth 100000 in
private theorem prime115_17 : Nat.Prime n115_17 :=
  sameXY _ 0x55cae732db0b0f48517c444313e27723b9189d2beda10b796f8c8d59716a31d19c35ef6b7043f137b9630d339a511d45f7694a38c9e004267d9fec1479a2b57bf4ee6 0xf8afd1b1ccaec4072483f7c8ad50296889ddb086028a3be282c9c79b498328db5bf633c8f7b2ada294739ca24cc7bfd13d67069e4da6ee3b4db07d336542edb1745c n115_16 prime115_16 (by decide +kernel)

private def n115_18 : ℕ := 0x1843db3901d1342324cfb13e87d7790c3f2a16db73899a436579a7f60ef6953c602fe6b10542f62c670c9d620f98f903a6e9b9824578d33ffcdfa75c7a19d2a4cd5eece937407fc66f

set_option maxRecDepth 100000 in
private theorem prime115_18 : Nat.Prime n115_18 :=
  sameXY _ 0x32abf01271103bb8a1afc9dd140601ffb3a5914423643ba4579e92d47b955dd3ec589c77318c76a4f0d074b34267c0d8c8516c775ed39332ed37ab90ad6a54ff8aca6c2c0bff79545 0x31bada5daabed627d28930f7dea94c91b2d0851099a67b7499b73e07e6d055c38e9d88ad7adb433afe74657d5e2fcdb971629dd4c285166336d3836a40d7db73e5f6989a14682af75 n115_17 prime115_17 (by decide +kernel)

private def n115_19 : ℕ := 0x687419af65d28e6f48760cfb2cc18b12b7e72e64ab5a560e1ed1b10534697669e60e330e04a6b9188b761205801b8e21ac2b608f58afb805c0cdd1bc4b9c1604749b489667167e1b95cb

set_option maxRecDepth 100000 in
private theorem prime115_19 : Nat.Prime n115_19 :=
  sameXY _ 0x3a934175ddb3ddadba2a857e5c0f1c1173d4e1b68c82e1a71e5341c4a6c2c6f3316d214ac985c797686f19edfb1829b5f42712aeec9566e1251b88fd2a3aa3a767764409ffea4f5c1fd5 0x48f240ce691187f60818975e489a41a5b2a6d1b554fe51faec5af2356304a37ac3c8dccae365f73ca4a6e986070d95e0895941354a427cfbe8375fe3f4ba1ae87e16a386d01219f2a465 n115_18 prime115_18 (by decide +kernel)

private def n115_20 : ℕ := 0x39f94f856eb20ec19c1ac9b20fb5c94e2270bb514bb79c58782c142871463bad4d561650447ed4fb2ae4c713bdce2fe0c8eeb0a4e24f83edd84255b1144a0a7a66b9898bbacddb4bff326215185

set_option maxRecDepth 100000 in
private theorem prime115_20 : Nat.Prime n115_20 :=
  sameXY _ 0x2aaf96104ab48965b5ab42e7ae30251aea98b7f5663e6e8df0d4990a5c4454524c5816e806770f626ba613d9cd080461dbd1bba0fd5d778a19bd2da3485a544e48a89e1390fcfceb94d3b7a2c2a 0xf97af0c5b8c4f5ea232e9f5f51e2a84442ae8cf2388441e8e8888a00f7d15b7f0dd2a4355e1d8229c4502b410b47dacc3fa6be17aee974c04df65b1b238bcc19d731e08668dbbed4c6e20c7268 n115_19 prime115_19 (by decide +kernel)

private def n115_21 : ℕ := 0x3043f37469bbeded0c9683f0cd8b696b09cbb59a8ec0b1086e8eceb714c90b330244bd2450f665c2c0689c6d74691d74ee7774e84e3504480fc013d71a8fde0a728d6e97ccb8d7417ab2716d65f2760658b1

set_option maxRecDepth 100000 in
private theorem prime115_21 : Nat.Prime n115_21 :=
  sameXY _ 0x21401f9f037e7b3b8222b8e4e5324df970ee6bd5caf649cb63d218ab3ce8dfb498b31dce178450125b9704eca94937b50dec5a70d7f9e557127c980eeea0b1471826d7c7b955993882fe7eeca5a595beef07 0x15d892962bf3858917295ace56ca1933599b0eed6263581cea132a3d5415f266bafa754bc71eecc8cbf9f457d09e2d79a8ed20a211a9e0de607e937a992091f6e16fa59cdce99120a4709292e52a66b8806a n115_20 prime115_20 (by decide +kernel)

private def n115_22 : ℕ := 0x14df22633349185f261586863da26d521d786b441a032b8e196f193c03a9002bcad7219a9852ccf93b9c1cef898e5fd99afef955ea887fb5c64ee5314a06f18b7f842969b7599be9096e46c432e48826b5107e61

set_option maxRecDepth 100000 in
private theorem prime115_22 : Nat.Prime n115_22 :=
  sameXY _ 0xdb2da977711df709505bc45077fd155db529cec0552978d95f40b7ec7147c15d39804cd0f7209297f289a2fc8a823029e2995620b378cf5df3b4d843b680e125e400093445d44621312e6620e273d214816ccb4 0x86a2f6b3a5fbdd5d9fb34c8efcf7bab2f0bbed87025c448e2ddad49177772aaf311038aea389a7d27f155fa17b6d5713ffb08d9487ec0ebb48aed66a3c86d3442915ce52b7c8b835717b0097e3552a07a490ae6 n115_21 prime115_21 (by decide +kernel)

private def n115_23 : ℕ := 0x378aca427c3a441b3418c83cbb847d6ac4ecb372fa38efa7e52ee5e6f4bd7bb48988fe2ca5da57f63de131d2f0164ab29608f1102b0840006ee9a8188d04c93630fb21e28d0ca3553c930b353cae0bb32a02191b10d

set_option maxRecDepth 100000 in
private theorem prime115_23 : Nat.Prime n115_23 :=
  sameXY _ 0x3f16534378f5c3810685b86dea6367d28ca9fde88cdb4f1780de2b772557fc83e3aa9d505a9c1671fd34fb84569b74eb80fbc68a35f3e049a0b038e527811bb139a36dfe69e8584ec99160488262f909bd82b15e0b 0x199cdeb320148fde7f2318e2b414a6041c3975e196e17ebe1342299d6f35c3f3553426fc9013e13a2ac6d4337fa6ac166f1cea420f77950332de99de9651a08ec5e32fa5f318e57895b0b5bd85953461e9decc81272 n115_22 prime115_22 (by decide +kernel)

private def n115_24 : ℕ := 0x5a4188ac09deaeac34a84562b0b74bcd8000a39ad69c8570d46c35974db3e9055f7e9d088d82cef0248df1548c6394a20ef05acfffe71c4d2a4d47125413d5cef801cf4311bc722ee44b5ff18a62e63ebb7420b0e331

set_option maxRecDepth 100000 in
private theorem prime115_24 : Nat.Prime n115_24 :=
  sameXY _ 0x505b3cac3eac28418fcdcc26e342de9b8c39e8b43c7a46025b5ddb4194dade545a870d64426cc7ff39de3d14eca37cfda830f7721d3cb8701951fd360ab9ea214bfa5893efe08d1086cfeb2086bbe42c63f94edd10dd 0x4ab79b8adf854904c6efd4b817869705cbd00b00662937e4aee38072f188a21f0afd8d5709e6ccbd6c1c7b830beb7d2ae3e59e6b3deb53e7e6b8581e765cca2e537ddfd2b299754ed121c1e05e846cde0d344c3c16ea n115_23 prime115_23 (by decide +kernel)

private def n115_25 : ℕ := 0x7c19d2723314f76ccbae2452546d51d27b0dfeb781e625b33bcf4074c9cf68d083c22cdf602ed9cbbc1879e5e56dc35a09558aee77a71c67e1fd41bf9c60e78e9c9652bb7544d66231ff5fabbe7560790c84cd5aa116bfe03a743

set_option maxRecDepth 100000 in
private theorem prime115_25 : Nat.Prime n115_25 :=
  sameXY _ 0x13c7f38eefaf130a4894d876d5254b6a302400c5e42dcd94eab945ea3c2239757efd6408829a8dbaff973241e8120d7b34b4f45c24108429d734e774629b49d6a00c3fd4ba9bd57d461db63ffa4e2611f848e1a11f1fd413270a4 0x4ec4e56abae47b6829e421163ce5b0ca006464cd0664ec3e89004eeee61a26241a6ead02804473467e7dc7d3aadda36aa07b60a35a835c8bbad548cbac9d815d3bffde48822da244609ceed560912a6873ff730d93f09b5d3ca0a n115_24 prime115_24 (by decide +kernel)

private def n115_26 : ℕ := 0x21bcac2a086464ecb73bc421a1c3a30166514b025f531e832e4dc2d53bc3ee70c170be3c38a6e4498c5e2b5c236a6c0ad2c62b31e6723a3305968083da922285930e53e866f8b6d46e0cad44259c2dec81323445fba06978df9a0cb81f6b625

set_option maxRecDepth 100000 in
private theorem prime115_26 : Nat.Prime n115_26 :=
  sameXY _ 0xa21d459f19087b55e632d54a5f8cd967219c98b72508da98fd4de1f59444f036510f5b915977ba6bb26a4d2751ffd0f74407104dfa8e27105f7bfd7b85c1612b93b6846a8ba94aebc09869fa1736dc08c4a5162b885c27d0cb0d507b742ff 0x12297880798007127c28f84881bea745d3cde15474b6b00590a5031ab689fbb72ed0ac096874cf284b7c98529ae84b9af98930caf2de51d19901faa423c324e6e686144a70fa59cbaf7113393b8b3b506792823ed34dad43bd2f636c29b3ffc n115_25 prime115_25 (by decide +kernel)

private def n115_27 : ℕ := 0x1cbee23150668a7e319fcc7d27f4d143914e04096578b25f85d401a1ef8c5189d2d230170fc533432ab9bcb1e1ad0d4eb2ed17df0e690082e957fd48af037f1cb230a38d297ed8a1e44e30888a254b30e6f28fa97523ec0ede57fb122bbb532d1d

set_option maxRecDepth 100000 in
private theorem prime115_27 : Nat.Prime n115_27 :=
  sameXY _ 0x7a135cebeab6563daa828a03a7df9f84e1f9d3084d5c28adb62549aa3cea840c93231b9f605c485789c800b14879d1645cbedbfec88cd727f8a4b6cce10fff077265bacc21455e00e80bffc772fa97467e0418c8d1780b868a5b8dcc4333990dd 0xe6aab228f4015b3a42dfddc6f04dea3a0b534b78995548003636281885cb1e7481b935850b03bece6487b94afefee690414554c0eb31ee9378422d52735adc5031ce9927042f7747d87342102cddcc32ec801acdb35328878bd6e3b01b3cb8391 n115_26 prime115_26 (by decide +kernel)

private def n115_28 : ℕ := 0x155ce0e03187422f1bce2cd4597caada6927a22d4e66ac30a5f457c88492c2936fe501f1ba4c893ddee9dd534b9b839281eaacc206428a70401f3a3f8fa89779702d8924c38934baff06ce6f4571b33fba971b74b81166a3bbca9e79e876ad087dd38069

set_option maxRecDepth 100000 in
private theorem prime115_28 : Nat.Prime n115_28 :=
  sameXY _ 0xa999cfe9a2cdfbd7c32cb53389a5b312b253df05ca3c1b9f3bd943c53b817545c42f212b7875d813aacafb9a0dfde98b325ff23a5d7f99e048ded1ee030ade365e3227469d432c33491a91652f5baee7e210e2371089e427fcfb8349c99bb73a0092eb5 0x135283023256913985df8146f0b6d54e4deccdc49eb692dccacc936f5ec08e6d589f392a3e5b82ccc05ce3d07ac5cc528095b27e541875b3270dbdb297c776a44e44432c7eb5793156b2cdaf88937e8ca696de603c98e5af98dea5fd36b8192df9a3763b n115_27 prime115_27 (by decide +kernel)

private def n115_29 : ℕ := 0x958a26215ab2cf49c2a339ce7268abf8e0156f3d24ceb55489ae667ba00352080f430d9c1817c0b118650d47114099018d6a65da9261d055bc3eeed1500a4070fd259513451abc7d80cc38f209217fc13226eb5dd1f78bd9e748183247bf01c4453683df1

set_option maxRecDepth 100000 in
private theorem prime115_29 : Nat.Prime n115_29 :=
  sameXY _ 0x7c2ae7fd0f58ff0ff450f4c1aa2ec444b9447e67ac159f3507b22d7439f777a2d52d2ea08eab9e93ccc15692c68548f507053359f1d2e6f7ad044f3f8a11b4f61d14095ff131bd52f16f0e3c208adb30f25951673585b6a17d7ed15b85b54166ad9af7f32 0x59205926d95c25b023376782beaaed68da8866396af2165be9f2a279ab728936eeece7f76d8f679e1e3e7e18168e92b5fa5e31cd777ac87243495b0124cf2942284e38d844bcbfa74116f5d533167e9899b035ab320ccdff9ed39391addb5ab8e5980e1a6 n115_28 prime115_28 (by decide +kernel)

private def n115_30 : ℕ := 0x1749fb08966c7c52394dec81fdbf7b05d7327892284c28fb8f9df316016b5a61d133f9e5eafccd7e789807538d10e4e02ed485a28d1a50dae99a272f60464f9ce2c26cdb299a4edb7afcfcd6ebe0968e2b219fdc3ff89af7a8c9abe30ff0cacc241b3518a98a79

set_option maxRecDepth 100000 in
private theorem prime115_30 : Nat.Prime n115_30 :=
  sameXY _ 0x12486cd2127976369936e5d770c9c79a96b761022ccfa83ac61d458af38e7783ca0f5659d99863c5942554d3c9af6789eb11a61b30233e8262eaf99db062f3bea3d5ecd5c14ea4f11e48f626ce772b6aa72901857017de0c164d468dd4d4989b0ec8d1af40efa8 0xce40e5826f85596dee26a1fefa6649557ee6d4c7be5ce16eb8cdef5142327562834111afecba2c137e5e9ae46381d67c373d73db04fa94486350a692a3c71e51703d73c224b47d966e82debff092020ad678e3ac2f6a494ca5d1d68d21a7fc96339afedfb33a4 n115_29 prime115_29 (by decide +kernel)

private def n115_31 : ℕ := 0x5d27ec2259b1f148e537b207f6fdec175cc9e248a130a3ee3e77cc5805ad698744cfe797abf335f9e2601d4e34439380bb52169d7758cced2325a8239a9d7ff65a9f5a5c5f8d635c554ef2611678b591187733f9f4edccb0dd11c08f335a71a60f8d6f1f6661fb

set_option maxRecDepth 100000 in
private theorem prime115_31 : Nat.Prime n115_31 :=
  sameXY _ 0x3d809cb263f552f3d860f40448c9b67403c9aff530a0f3c62f316cf349079f8b1341aceeba5cae20aa5c3e19b272b63df876bd006ee240d78f0440f5bddff03da2ab29649d00ca870db2328a14df0656045bf74fba6141dd89aa57457bf25ea0296197f2d33b3b 0x36a33e81e593d5e693200bcac0c83ab181a9d92cf7ecae0e0351ae7669ca2f7813b2b7c8d79c0367788279087e43ebf96984a7d71a3c394a1aec50b07a148011bfe29589d142a1b6b068d72b21aec5ba4e6b36d8a6c3084ee15a13a66966f0c3fe92b0d449844b n115_30 prime115_30 (by decide +kernel)

private def n115_32 : ℕ := 0x46a4a03f6488c27b4962a64fae3b3aa30f6b504b17cc44b050fb14c3d7fe2b00861cb11db273253488bce6f927fe26c1250d160a5085e3a7d50673de233e44a9d011189497bac2c21b1d4fd0d4fce54aeed7e75643a334f8b84eed5617a3f680b57a45eb5c7eda8863

set_option maxRecDepth 100000 in
private theorem prime115_32 : Nat.Prime n115_32 :=
  sameXY _ 0x2b4c06be2fb189ad00e88529de9f3a2bd70785c92547467d69271e4fa27c24cfd6f9df5de3d3073a0fc4ea68b3ed53d6ab25cc35ff69b88ba4f55c2315003bc3e34bf3b122a09cadf80d80ff55586e71b02dad340fb33ccdfc3b2775d68b5cc4f8180f5a9de89025f0 0x444ecc791c791f450a8c7e94a8ecdd7a2f702c0ac484999c8733abb717b3653c82a74401ac9061998ba9e70d77a1ddd7321eded60f197eb5973724ff4b45d04092450e3a0cb93a2874a3fe16124d8573509c61f31828ad5f9d1bd26891e87922f69d5b3d7273a67642 n115_31 prime115_31 (by decide +kernel)

private def n115_33 : ℕ := 0x10267ae73a990e955f926ccbd6464f914d6609698087a55a6ac72ec93d3ddae6c029c82bcdf152139b45acf8eda8a3e990a2f93f55628e4165f4d0f278146176d0e452acddb010ff4df7a804b43c1b2dbb9362b15f8f04efb445e40ab26db2034bd9c83bab7d441fac32f6b0fbcb89

set_option maxRecDepth 100000 in
private theorem prime115_33 : Nat.Prime n115_33 :=
  sameXY _ 0x18b25ec0c5b42c0ae5e791b74c9ef151187bd073e04ba139a8efbf1a4935fdb74a4b3e3452cf482943c67be78c7dcffc512c33785c0074b7730dd208fa27e93e910f3d8c27bc515e709e7874c66b7c48d49936d262dc99dae2e9cca0eac7d9adfe840d2b52792f5be99d0b21416a8 0x7354f2f730ae1ac474074d7109cb6447d7b63083e8d445482b534491f13f2f27599169bea1913fe5a93589461125e6411045ac9227fee814b9414037d60156bdbce50f8f6b5b19ec5d53d424084dab483f4bd93d732c1c4beb11730f1d60463f279fc545b967fb4e375f4477184e8 n115_32 prime115_32 (by decide +kernel)

private def n115_34 : ℕ := 0xa7293c1a5024a52ee5b3d4c636c7fcf8821d137ea474dae08d0cabfb21f83ab5d4e764e78e02d5c051a0064e7c9eb9ce0f4aa8b17b2405ba9f0278a452dfde4758267cdc6f3cd0130f718d0402c5ebfe14da2f8cc2f306ea6635478396c07abd3316f343174ded7c6aaa549efb6a60e89bd

set_option maxRecDepth 100000 in
private theorem prime115_34 : Nat.Prime n115_34 :=
  sameXY _ 0x40950381e60a72beee038b9fe45f2ac0ef9736943acc35d56122e798d79e6aba1f783142ecd60c0fb584648aadc3440bcb5c9b6a010954171b79a63a1bc4ffc5354dc8c4ca83b4c2f39e62a04c01beb513dfc721b415dcb5e7418f2ac825f89e239fd104db38a1de4b69cd533b58fb5931a 0x500a2f1ecb6c1e951d6a5865ed5a1a833650f24482fbca8b9c83d217d2e5b7f590f15ca5e862851d3e0a643ebac1ed69d2388bf8d4fdeaf5c5ad5f0305007c1e84f0e9114cebd3f40a2ccb299daeb0b29a385d74721bc3cb7b88be32bb6a5958d0e6979f5f177fbf0aa717ec16870d5c637 n115_33 prime115_33 (by decide +kernel)

private def n115_35 : ℕ := 0x5c32ebcfaaee730295a136b745bd30782598fd3b8c1150b4d9a48069cc8e2c02f03b4abc19284a531c365adffb63366f305830a2dc756a03dcf4177303a731093f17c902be1a993f9cb56c6aa6e0f56444d9028fe94e46f1a51daf9cbf8c966613142f7aed60295008092eea7bee6afbcc8e389cf

set_option maxRecDepth 100000 in
private theorem prime115_35 : Nat.Prime n115_35 :=
  sameXY _ 0 0x25ee53230c1c3cde4a355d80b7ab9fbc1cbbd15a1224568cc9ce5e81bd272859ca2a727f24d1c78cececc47377705c50d6b00347e8272d631aa0aeea7c8f7471180ec6f20e8848e817690b321bf38855c89b21ed42269671740820cf9c5f79f8a528275df156313708e9bbae8b8bf2514aca5da8a n115_34 prime115_34 (by decide +kernel)

private def n115_36 : ℕ := 0x136272d2385cc49d82b4168ca074fa59be43089097bcd79ad5e3594f8bf3d28d01ab9419696f4199dda1b3e452005e243eae9c3cca49353133aaba65bd06979d998588dbf30bc9748f2c4c757ed252c6a2b2f3c5e9391cb02c9597f4d158aba93d9d40f46d25c095dc564687e278cedb10c8da802e28c7f

set_option maxRecDepth 100000 in
private theorem prime115_36 : Nat.Prime n115_36 :=
  sameXY _ 0xf082b2b4eddc6025b140e270b9c6e3e49df01fc2e9bd16dc56b318505efd5699242d6a20a7ea277acbcdf743e2e054d29265c704e90ea764a6dfeb88c58d4922822e39aebc1901cb4893599cca29d12104831cc63feb344c99765dd1206af98d0c207a6f22385384197a756fd0e5604fe4e85bab6c6eb0 0x1060d62f6ba54389ff4e08b31e5b8c649644d81eb15b3f4825590c5f34c2b695717f42d91c77d192d68584b0fd7360f2acae1e87edef5bbe78a1b0b6293323e2e5a66c82d91e1c8733469ec36e05feb9acb2b3dd0524e1b93fa31cf2c6c2daaa2eb94e50efb06707eff8519bc3f356cad05890d8f740fcf n115_35 prime115_35 (by decide +kernel)

private def n115_37 : ℕ := 0xd45251a69158198d3b9c86fc4d81461ef7f639cfbe00698beebe2e3b48ea9e30764b522656d69a894f8f2660d22c0724fe908749d7a9da9ee9ea01a1eec47219f9e0bf9ab02d98918e01daa5a70b95cf78e0f4f07c7e25430e4d9ffab984b29957a12d1127c96f78e7503f3adb75dbb806bc1549c24d81b43

set_option maxRecDepth 100000 in
private theorem prime115_37 : Nat.Prime n115_37 :=
  sameXY _ 0x500f784c695823e54e9be0c9a3b328fc2272071fd4e38905603ce090f7692b51f6fdcc6cb6e58cd95e4ac86110e3f99637504a23605b7e32f33d0c74946f4f10e0462cbc1c2bacdcf525fa5c3aa5fb99da874eb1e3b4e44c780a32a18e748eb4368803bbbf69507bb2c18c587121393280c051db559532186 0x269370efa04c2fbc866b766ebbbd27587fcbb78b56f7bbf071f0ea8c35f4ed32fb1811b6b09b63db0d72a2982144e95365ecc6210e07ecf313d87bb27f3610f1a33c22075e01d7938f23beb0c8f7f0d1f5b3f3254d182c32da9a492914b73e2dbe4af004281899305a6463e3c7d753951abfdb21f79236cf0 n115_36 prime115_36 (by decide +kernel)

private def n115_38 : ℕ := 0x6e00f45e27459098cc1c823a4528bac9b0965b06b98d5b8136a12be9869f08c23e80ba9a85dbbe23878d0e6d1b7325f5412874f89e3105fbb41a374cf947da6e1a486b232be180056e0631e86f75df743fa3911cacfff5655787f774adc5c5071d217c759ab56ff6b7b3d7bb6fe865f379fb96f4527feec734f7f86c3

set_option maxRecDepth 100000 in
private theorem prime115_38 : Nat.Prime n115_38 :=
  sameXY _ 0x4914e40f21ea3a147559cb0aa2c21df5e5b096b1b4f06faa9886e7bb1b8f4e029096f0b63c9eceaa88156c2d731499f2b7bd95e7c5fdf32b22af74b6dec842dbc8e17fe082966eef8ea43144f2efcf31073f3d1719413826de2a046152a8091f7231afb0488749f4c2bf78401e5315b251ed012e1c5f55d04f3280e14 0x2ea175e22519ccd510cde0222881ac256795a5c9a53e9c856ea7178438298c346cbbba57150919274abc8f878e26f39e4bf1ba2b8e6313c68b19d3b51a0bd57561b73de7e4a6fa5c74180b42e68a5279a90b09134f206f2da80f6b4eab49265f46b869eb8051a89a5f106589da80f9023b845b5021f16d413b4652914 n115_37 prime115_37 (by decide +kernel)

private def n115_39 : ℕ := 0xdc01e8bc4e8b2131983904748a517593612cb60d731ab7026d4257d30d3e11847d0175350bb77c470f1a1cda36e64bea8250e9f13c620bf768346e99f28f3eac9e6560a038e95a82a35207090ef175af51236888b419fa9c742ab9af8c2185f5049e6ee50805e11b2b179248f3004df35478fc03813d6f683527eb7b3

set_option maxRecDepth 100000 in
private theorem prime115_39 : Nat.Prime n115_39 :=
  sameXY _ 0x89daceb31369e859116ff083b1e0aab8aac7aff10000ebe3e61564613d4bd43a12cbed8eb964ae1d8b41d12b28bfbb5a4305943d8e794316d9d8e0a86d15c6c141c35b25af3e6eb17c192a5fd8194e4051771116f8c90921c24c08171711ce8aa3dedce9da0e2595a8c36b8ce522baec169a6a2f17152f61fda03751d 0x311d066f53a980303f329b62660d35e88276b1d0d557e2311470e48bb01a5c36537c22984e249ae0d71799a80c15006ab72a3589ad46359c1390ce8049f88697b410d40eb790d2f0c89e98aa7f5d4b0a7100be8293a92d11836dfa96eb4fc1a218a0f9256ee2ce257f12096db87590e5b3d5bb4eb7d8bce96f3573868 n115_38 prime115_38 (by decide +kernel)

private def n115_40 : ℕ := 0x16c185c9a23aa96604d7c015dc194aa85b075f06f88e128afd19b0b2a6691b23be51fc9330d576993fb9e442b5b13128b19dda8999d3fea4958f787eb37cca308c28dc4ad660a9605e3c9888c2d994c4184f35634285b70a84ca9e14bc4530fae6188b1188595aebc331b3830164087481c5cdae9a39a4366c2ce0993bbdf3d79e0d

set_option maxRecDepth 100000 in
private theorem prime115_40 : Nat.Prime n115_40 :=
  sameXY _ 0xb83413f9c3ee613d475c301f55f8358486c792d2d9f93bd492c305072f56e56df5ef10c2e5612ccfb561ca13cee7194c91e018abbcfb4d899071e5d228e02d0f10fec0d9dbd0de0382e9a25cf2b91e503aca448cd9245deec714e5da6e6451aa3e1eeac4b2e9fef0ff570f5fcdd9ff7d66977fda2f7c0b1c6cf4881fc04fc8f2161 0x1315efdfcf682725b09c385250b90e0aa78fae679a3c717c603e87f855b78904f569a768fa00992b86581a53dfeb35ca5baf9c744ea9797e4ce5c3e91bdb4f1389c264f97f15a3d8c8b27ad0b09c6ea0d82247308a3ce6b67171bd717067e4131e6fef02d96c76a43c3943649614f408e58a4f657a18a388a3a3d033a7ee5e140f49 n115_39 prime115_39 (by decide +kernel)

private def n115_41 : ℕ := 0x8648181ba6239393d5c0b442057ad2801bfa36b6f86ccdc259e3fc9d8b8a2e90e2e7b51c085bd02947dffe580058abaa7f5925dc36503f4b66d2be822d4da11dc4fdd846b923ee80404cd1b5ded20cf0d464cda657cc484819333b6ae4ccfcb2da3e6b34fddc1f8bfa4a4bbbcd7449cd2411bcf95f65b7a41a16c086ad7fcbe6664f0f02817

set_option maxRecDepth 100000 in
private theorem prime115_41 : Nat.Prime n115_41 :=
  sameXY _ 0x3f585a5c642ae49ecab54776757a7b5140eff68b636fabd8c100c80ffb33d84719eb7e7ccaf46ccc688e3c86c3b5241f3add1c2203aa59a777cfb0ed6eebca308647407338ebaf16929b84905337668bbd94c1f69f17fd633a4e32c66f58e0fcaab8cf93a0a15d0ee6a159477fbc93f1dc2ad5d74b05c5d5863a8d05d1f5801dd08a29f9c79 0x6c20845c87a5d2a1dd51224e288f9c830e8a1b14d78cbc859e81d9dd4677bf005e9a0d19b7588709b5d91597ebbbb627efba1e8745f26027f50fb5611def5f2ff3512389d2c1b002279a1aa74f0d968c5e942228f301c89986ded3464536283e12d01f7d1614dfca523393381ff4b21210ba03447a65d80613411004e943167e7b65aff3d45 n115_40 prime115_40 (by decide +kernel)

private def n115_42 : ℕ := 0xf1102f1d6ed124d664b1c6e60e7f0dffe7f2c88990acd1518f5906752c055c83a2aaae1cf1bb86bd2c1e4c7624694f61b5bec5486bdb217e4579bda0407bd7afd2009f30d1642bbb9a85b563f45eb4c662062e75d25919da41453d17a9383786b1763e46439d4a8722c3341f8ac916812db4b874399b29b14e2f8abf7aa3165da620896d7286ae55a59208d81

set_option maxRecDepth 100000 in
private theorem prime115_42 : Nat.Prime n115_42 :=
  sameXY _ 0xe2b58569b68f08f7c3f06bcea0b30a6323f45721fdd952eaa39ce6c570c65a8de67b7be8e4bab44b73eb2e0aea1d58468e7fc78441711a8a314fddc03543b15761ec3de2df510f340243e8f9c0e8e936e61bf83921ff6a6f1556e07fe77077acfff6b4f55acb8509611236e5da9661840e35ebd9e5e01206ade6ddfd6c9a9bc8c058c0d3346f13259af078c44 0x9d55864cbe05c9050e273abda658761c1d29344f6e7f3f2ef1421710358081fc3a8fcad2d2d9004d46ed51061630521a397a6dad8a6a893b688f224168b0de7dbc80fceda42844254341e5694156bfd299f2acbda1ae5c46dd2e066da4c4ff50e1a4afa7c8af2b0257a04e0bb0f8ef1af032f2e46a1a592b46db287098d1131726dcb2ca7ec198e87e3fe05c8 n115_41 prime115_41 (by decide +kernel)

private def n115_43 : ℕ := 0x232e80394a189bd1de527a46baa6fad67c5d64b4842659bd38c5428f551a810f49db2c00c34741d73f26a4c198bac2cce308d94dac962b428c42973cc99336f395dc755b9d5a30128da7b7691d860c508328cf9c2d36f3661c9a2a791f16e0f85a87acaf95e00960a8a0c03de36b263971256f3264c6257b34c4ffdba17be35d7f7e042d7f131bf14be601fb09962d

set_option maxRecDepth 100000 in
private theorem prime115_43 : Nat.Prime n115_43 :=
  sameXY _ 0x1f135047d5fe4a20e499490efe6ec9d75def1d7c5f1f2e5d105bc96c259650ede972493e5cddee365c89101f77a19b082be986faefd320416ca552bdd3d0f6f2f71aba916f41d34a5331bcc2cb3ee93229b645654f3fbc6ecbe11d955399500df0d1547c860c7223fe549dfb1c480f467dda73bc3b707994b86394dfc3bc20761172b900437bc4a40050f51dfe2d51 0xf0aa578ae969cde1e0b923734b7be83440b7622209431dc98a0444b80cdb773d2b6524f1c98c8545c95ff0f551f671410d46c024fb2c90d5b62051a22447b102e46e04256dd6dd5ba2cd22ce65ffadfc365e9bbfb133d02e85791ffe655c74e7947b54fb0cb1ae38f29794d0d5695144a41ef340d8f86d2b219c64e5c529081f720b74df5fa3ccebc199d9c990d07 n115_42 prime115_42 (by decide +kernel)

private def n115_44 : ℕ := 0x6f977eb5b7060e3dad2d9bd85809a3a052783b6c9329a4a43011af1ea1f0115c7e432f926b6604d6bc4e9296107061e1e02011425f6c513714e337b4cf5ef24c9f57443e971a107988ddcfc0f1e1dd7371451749529fe7f5fe4823142dc4d087b39271e00a99dd5bd3cefaa6fa13ce314632515d8985b3701f3b5c5e8016dba150555994234ce6f917031105ef43a82d

set_option maxRecDepth 100000 in
private theorem prime115_44 : Nat.Prime n115_44 :=
  sameXY _ 0x6a4c3ad682ac5f536e112cc6a5112f81bfd21ad2c53a94d447cced4dc3f7920985338f1185a5f2cab8df446be8b60958a63f4c8d2c7057be1dc7fc5d26b0249ba01fe72c2836991eb663542ad89fe68f84e60abd97d299567ddfc12dd8aee94596ce51443dd2149a04d0f21d0378dff999214875fbbdd0487199576e1dc767330a3bd8fbdf1b320ea48361464695f557 0x1f0b8b30d8a1fc63207d9ba6cf1d41273b06d8f66c558e702fbade57077409aea8b7fff5d9c21c9b5e77e54e5d2761891c98f3ce87c9d5f81f69493df335cf98ba849e4261bfa79016a6720abbe9fdd9481372c80702ffdb248f1ddde34b0e2fcc2cd326cfadec2777dcab8828d3bea52aa6743ca792f46ebf8758813e716ce789063fa886f9844d19b12343f0433fc4 n115_43 prime115_43 (by decide +kernel)

private def n115_45 : ℕ := 0x18077f28e1092dd107ea722ef5f5135be5c223cbc1305793dad9ced5789ed1bd0ab0379e676057cabd4c6b50904a3313c362e7b76acc32fcfc5f6d5ecf2751ecbfcfaa91fa497ccc2dab119bab4c5a513739fb04eb7dd5e5a8971dd55be0222dbd60f79202dd5f04c314aa81d7379673f8c7018372f6feb895fb6057d40de80efa0fcfc1d3d28424f81d812972520a401c1

set_option maxRecDepth 100000 in
private theorem prime115_45 : Nat.Prime n115_45 :=
  sameXY _ 0x72f7c654ada287660fc31edd00355303eeef8ecbc642510c1e42742605fc89fd75b6cf7ec13667ebc97ad8ba152c49d8656192df98a68561a4fae36fac54ab28f7c1b3fab5d9c24ea4f610dcf07969354bfaaa77555df3f08c74cc849616e2d46e7aec19122de64d8e5477d99749d31aa7d2f9184ab2df31be40a07e2318acb3eed97d139fc999f0807049662e2b0f5f4 0xeea68f5ce3e1b9d61cc542508efd0d1fa608bb7536d903730515313baa415b69109a7a105af5a515b0a38b41735ea236cd374dafb4bf37c205fd25cd85addf1a647f3100a21314bf85498befc6530a1ec58879a5df3486abcda6a3ad27caa7947e479c5453229d208213c8a160e046eec45571605675822e6a78f8930453a6422247361596c9b630ec62664f122efcf06a n115_44 prime115_44 (by decide +kernel)

private def n115_46 : ℕ := 0x3ee9b9b2b4e50183e5414a003e59f7f78fc8b66a4b67a3ccbfd8252f91994ab41fde9c5d40555940856778f752818db7b41714d15741a534b709754e39802252a8987148703df691a36fa1ad534756d09b3453c604dcd806c04cddb64172064f4aca46b8ce4435c37646b8235bac1c6aba3017f55d21bcd3eeb452913168c2a31fc1b3c6866aa51ab7ca7c4fe928123a76b5ba351fea23

set_option maxRecDepth 100000 in
private theorem prime115_46 : Nat.Prime n115_46 :=
  sameXY _ 0xc18208dee4651484aeb8cc952a67c200be707e8e3ca14f81c132f31a42be594bd6e11cceb40404895d4b811010246df736747487c539680dcfce74b8238955f7073a85f3e2580c52c2b86830e8a9ea1cd5097596b24b7c7fe392eed52655be308f5a27b8026f1d8d4c3751fd1ab6ac51e78f47fd39ae5f0755902a4b52cd7688bf2dbe30c62bdb0f74162cd0e756dbe276e07a5983309 0xd807de56e98927a67d439e7dfdebd6804ceaa5af64f8b8b0502c775a56a5d08f54e77ba83b58f7d75bcff5e29d9c317e9cc4f097a0a9ce6dfb63f68618ea1442e349273ac00710e04c313f5912510ff12dde455afb523f13cf32f17879c7b944e2ecf39728bc5c1db048726bfee5b5cab3ca6da2d44cbfe14f2687cfb9785e3df7796187c090c9fce6c24169b95de84af5816285097fd n115_45 prime115_45 (by decide +kernel)

private def n115_47 : ℕ := 0x613fd984358f5def9988841b9061a24534ca09b91ebf1c3aa72c64bb1fd82c719ea363444549ee0eb4368a048e1132c84ee90db5f8190117144f26cc02f2090e358c645c314047fbefdab6b29f93194968d1416b7d234df65a4c497dc6bd2b113b30716b1a3a0bb9be958691f132a5ca0ec5dd87ab3765f3068ff95977ca2ea269e270c89a3219807584e8a67575d2297640c7039ae43ffbd5

set_option maxRecDepth 100000 in
private theorem prime115_47 : Nat.Prime n115_47 :=
  sameXY _ 0x5a23ee641296611a2baf2c35143f48ea2bfbf7f28de2b69c73551db07e0c6d1af432a12c122fcd2fd497d82c88d93d5291945262e7d3f604715a701f918db653641832b29a64002a4565670e9fcfa4ab89dd35851b5f4fd22e5fa6a8c8563ce0be9165f957d4803561bb83317a139979d797512ff1e1156fc904dfb33d759c93a32abc5e1faebad295705cffe5b37d91397651d66807e6dcb 0x5f97d61c2d3f08730ad620b54c9c558a5399f26379101269b7f81ff4ea084a3f6b73c74d72633535e2f44e38e16b681909d8002f94f1fa332391792aa320c2c2781a0f6ac39be51ea8e3c54f81a3e880b7d5bfdb38bac5d8be5ed8c2c24162cadd298ae8d8e9a61d1a0619b997d02a6ac3fe29440cc2bdf01af1e0169e0c700b5ccd97fdfee6b4c2250aaa8c6a46832640ae846fd0b0426b74 n115_46 prime115_46 (by decide +kernel)

private def n115_48 : ℕ := 0x9f5550259837697cebbf72e0e0e57400b7a56ad2016fda1f5378edbd276d767eba123df8f78ec675b0398fe3f49175d4ad331634610f3110b538a0b337c15cfe54479fb93e1ac6530c0bcc0eaca16cebd88775913a542e4a1783b5555fc7da32b803fc8fc9e5bd5dfaef20ea9fed25922ccd3bfb4d85efa9798581141d8ea0a4b34d9a02bb3b335b3c1c659dcb7bf34cb8342458d1b763467b05905d

set_option maxRecDepth 100000 in
private theorem prime115_48 : Nat.Prime n115_48 :=
  sameXY _ 0x574f45d848f92de798dd59f7a4f339dc9970294f16301e63894ac2f2004ec3aab698cf920467d7578b07bb4ec4323ab2c490502dc484334531079eeda3c19e03b193db8cbf210918a704e40af3e482ddfb158ff7887bfa3fb5195eade5e47a7f7fa7adf25f1e7ad2d448f0e8856e039a793c444da7ff0209b32dd1ab193815c29c2f3ba7590241bb0825c818ea2e3641bc02e0009e532d680a716532 0x4cdb994dd1e123ad8174228870f96169474a8085b980e9e2bfb3aa0c1db14464363a74964bf8ab8c92461a05bb28bad7fae16ba0cf459526aec69fec93a4155ac674d33195ac7834343ffa0ec6d912e9c8124889a6547e10f2181a3b02e03b706ed38f99c3bd6efa2845396199f47c2e40ebcbf713d212a385338347557b5152996bbf5ec6e1ab058f93362f95890f24672a0bf16a3bbd74bff39ca6 n115_47 prime115_47 (by decide +kernel)

private def n115_49 : ℕ := 0x641d51aaf0148d83b04a3922f587f10d55fe26d2ad4ed12d468ab68cc43698ce426b802f3a9bd87b59ac21d5a640acf6d6256ea256f33de3779d9c9e735445d225fc688ec774d1f2a3ee34410de0aa6358ffe03e1ff476d65bbac7da04f9e4ca5d4b82e65e42f7fe9edaccd9c432c9984d1f49e7b55773cdcb0fb7789f65eb363bfeb090c145bd1d0fbee9ec56fc5672aaf654bfaa8e1b7b5e2576d9b9d34bbf217

set_option maxRecDepth 100000 in
private theorem prime115_49 : Nat.Prime n115_49 :=
  sameXY _ 0x99f70f7f02fa051992ef5f2955f3557efe49fcd8b3eeb6240b6982558363e2581a188b677ebe0aa224775baff58f312ba4871afc34873dfc50a2ba07d327e2165488c2243e6edcd07b9acc311d618a7a05d9d5ab91a8073b6cca353353fadc4730385b14e364f54e42cb482bb5aa9b219b557588f9f5a3200c648fd209207f8721d8d200fdce81417d2116a1176363a5196514d368633f68ebe3431d3283270cc2 0x64c98531ec9ed3f0c3680e8641fc56681a7ff1f9fc9cfc1c75d22e83c72577e3359a39893f7db80cadb9b0891566326219ed86216949508515ae216db054f503ee144a5be32f3494c368c2f22cb2d161bb62e6cb89b39749a0f1eacf33ed87c18514412522da8d988d7535ee1bc903380b6016354bc11fa5b9f5ee2e4a062cffa1ae1613329e2d8a27b6cfba4a659788f459a1306b2eb59d0c5ac31ed451d839d6 n115_48 prime115_48 (by decide +kernel)

private def n115_50 : ℕ := 0x1d9b7ef0fbb72f040efa8a4ed5815976d1f36cf097dc762aca0ba999a80eb6af870ae9510f9edaece62260a34e56425ad14f82cc7ad378486935d4b368c2bf14448779f6a20edd6f083083f47163f619c8908cdedb29101da335865348e1153b8d3d6d1dbe9e0325d81539b16f3473888eb9e47222777a706146ad293d8375f0fc5adda3a9649ec302352f118cfc3f7b3c43a64269b5a782e77dbc51c2828c8655232a45

set_option maxRecDepth 100000 in
private theorem prime115_50 : Nat.Prime n115_50 :=
  sameXY _ 0x19c4ea16dc999cececefaa82afa99d56490010f647e96c903537bbd0022d651a83b6253e79cd9347bcf88946ad4ce10e2407e23b9bb2539020256bfa6b06c7a28de13691971a6cf77ebee147ca8fafb2faffc1a7ec68465e3ea42cb2df24144b26706db19428cbab54bbc5d4ba99b17f2515325ec9756cf80b32f22a8d28db7ac4ccee49f303cf0c6ea808333251e8c0e97f04e0e2ddd6c362c292e87cad4ba654957845 0x13f369cc2e7ca5c4a3e4c260dd9beb5ea8eec81a436543b178f993fad6e73e143c9b891264d7a67410cf548a73cc489b84297001be80327915b94998b3113ad4a6fc74e08d09e2ef9431c928293dc254df2afc508e323aa2abe51647ad1205df175628f2ccf4a835b00b9e09e3990bd7a4f4768c522d40636409989a58025940351fe58c099da02173c88d2627f2516ba96074323ab29a17bb103a0f4ab22176ba20cae9 n115_49 prime115_49 (by decide +kernel)

private def n115_51 : ℕ := 0x6ca439b687c556b7266e794df213d8a5adb8f7f87d5d686256cef75ee1d9ad7ce8c89bce000f6957531c99167c4d290f7b177ff60d9ac3d7c47f14f22b22ca6180ce161a6cfc07ab91cef5d20fab4a64f021dac5068ed42a5077165b972f0e49a94484fc6c41590286bf82425d8b401d42e171af64ffb723c559d4a7c20668116c60e0bee5338ade357ed4595831c2a352bcb22aea540e8c1a3ddd70b485e1f70f94ed501d57

set_option maxRecDepth 100000 in
private theorem prime115_51 : Nat.Prime n115_51 :=
  sameXY _ 0x103983057fdfe649320fd6188d9c45528bb0f92eb93f69da11f6979bc32a84e47c347741139fb6fd68be70c0f0b092f5f05e1307c9949fee7bba34a2352de9e58ca43c45a845e92fe3229a52424e2aca8a0c9c1dbbd05aacf886e241ab66a6e0b62139df3700aa3478dd4d9b8134941dbc61ae8bd51fa0b8e8f30b527dfd2fe8feafbbf32d86d4054eaa7bc4580261c74bf1ab5c8ec7e24ca73633e340b73b7774cf6e25c57 0x1378ece3e90f6e56de18a49a17abb312fb5433ae23f7ae7fdfc7083834ce16e96fa883de7b69004d331eb86a6438e0bbf03decb9f212ec271a58ac7e697f7003505cae8ea4283d249f5df55ee25b442908456f5414dd865113bab61f8b01d393e89c6873ac35c080460355eb2b8e9ccb99985e655a9c8f48f0f33391a653dd5cb94152dc6a58c81940d9c7db22be29201fd650989a7d3186292d545b9720c4c7710b1db10a4e n115_50 prime115_50 (by decide +kernel)

private def n115_52 : ℕ := 0x3a755e0df78e6f690cedf1c5b1022dd3263a476df57502eaea35dd9b4e06e119f641f1d618884aeebcf8a35fd96284d8147be51aa5d206e159fb61854eb5f865f70ee464b8249d2091b51cc5c7ee6b47d0363776783ed3d1f1f6e75b55678e05bdcc5d572ea0ec77fd098ddad83b9b65b6f0f2864524c1b08e5657d4a77af1a8c0660615839be23b34f53a375801bd61c43725d41e1b2fa9866aabb10a082a660aa147c03a34c69

set_option maxRecDepth 100000 in
private theorem prime115_52 : Nat.Prime n115_52 :=
  sameXY _ 0xe89aaf9671c1fb1b539406275ee83af642a911df8c563bf8842cba3404560e392989af89ed115661c9ae7743faf5e07a7bdbde469f83a00cc01659e614bdc3492b6f1602220144abb01e3400a8d0bb81a52ed9d9229202d77c0192b94c42995f066c902d1376423c6d851c4c3c1879f2adb0f144bebd222b924dc228a7e78b12fbc4e6600919c2f2e85ca1885135355755275118c50f9ea8b8e860469e9b2989f831d42fac3570 0x3670c3b50047819d9f6fe36ba312f77ef59e6fbc6f96ec35dfe29c98040b0e579d6236941605d7ce5db448ef2126d1c93e654142de119c488dba1b32567b6843656e9d401a10c8d053070c53e1ac8222b4785fd980d29fe5fb40fa01ae8bdec021d7089202b831b1191f86e9bf59200ed9bdc9a1feed15adccf229dd7ce53fa3e2ea804ca4d96677f705d890739acd2bbfef0c31e33eea26823ea63ab9e30ec8aca920af7ca6ac6 n115_51 prime115_51 (by decide +kernel)

theorem case115 : ∃ p : ℕ, p.Prime ∧ (115*(p^115-1)+1).Prime :=
  ⟨3049, by norm_num, prime115_52⟩

private def n118_0 : ℕ := 0x4b1bd981ee09ad011a65b9912957a7c451aae1

set_option maxRecDepth 100000 in
private theorem prime118_0 : Nat.Prime n118_0 :=
  sameXY _ 0 0x4762320196eb4d7326aebc169d80f59a8cd8a5 3284256222635237104639454113 base3284256222635237104639454113 (by decide +kernel)

private def n118_1 : ℕ := 0x9e0b48ed0b0e321e3b3885a99bc55db1b4d868ea51

set_option maxRecDepth 100000 in
private theorem prime118_1 : Nat.Prime n118_1 :=
  sameXY _ 0 0x37d23edb125bd9b846f6968a59fe92906413ff2629 n118_0 prime118_0 (by decide +kernel)

private def n118_2 : ℕ := 0x63eb2e10028ebea028446a17d0c2b42a5e7ad9ab83e5667

set_option maxRecDepth 100000 in
private theorem prime118_2 : Nat.Prime n118_2 :=
  sameXY _ 0 0x5d4fc8e25a08c5ea0ca16bcec45ce3c25f97d1ef9df94f6 n118_1 prime118_1 (by decide +kernel)

private def n118_3 : ℕ := 0x12bc18a3007ac3be078cd3e4c008f8a17076cfcc02d33799

set_option maxRecDepth 100000 in
private theorem prime118_3 : Nat.Prime n118_3 :=
  sameXY _ 0 0x1105e7956b1972da955a11b1bfe17bdcaa9599186522bdd n118_2 prime118_2 (by decide +kernel)

private def n118_4 : ℕ := 0x39d1aa20264f6365a141b436b905782bbe297b2dbc543be207ff7e534b158f87d

set_option maxRecDepth 100000 in
private theorem prime118_4 : Nat.Prime n118_4 :=
  sameXY _ 0 0x19eb85a245e09255bceb56ecb363f014c6c3df0198aa1f1d03a68cdd0031ffe1e n118_3 prime118_3 (by decide +kernel)

private def n118_5 : ℕ := 0x4a3527e8e32b44021fc6e3db7bd7150ba34f0adcc1b130575cf9ec9c34d724ecbd2b

set_option maxRecDepth 100000 in
private theorem prime118_5 : Nat.Prime n118_5 :=
  sameXY _ 0 0x117cf65b54a472832bd46566bef2e8671af01f9652c678fed932f01deefc5b101499 n118_4 prime118_4 (by decide +kernel)

private def n118_6 : ℕ := 0x10ddf5023f2265853b9904ea7335f318952f4fd08b0ee26a1b57f7bbfd497b631be7545

set_option maxRecDepth 100000 in
private theorem prime118_6 : Nat.Prime n118_6 :=
  sameXY _ 0 0x1c32dc004e681d542eb911da35479b9231888fc06a9838baa9188531b84b98a6ede244 n118_5 prime118_5 (by decide +kernel)

private def n118_7 : ℕ := 0x86efa811f9132c29dcc8275399af98c4a97a8e2f8259b7e5164c5a92d608fb65ba9ad3f

set_option maxRecDepth 100000 in
private theorem prime118_7 : Nat.Prime n118_7 :=
  sameXY _ 0x2dce6e1ee6ef5e131c0abf2c316e3d9db58a0d3c6dae4f4369e6a2a9a76a7331ddab00b 0xa38aa7bf29394c0fe3a539c09f36748f7659072e2833867e3ba3edd358bb97bd7ba316 n118_6 prime118_6 (by decide +kernel)

private def n118_8 : ℕ := 0x3450b5cfc65acafa03b0256fbf745a6d04a363dbb4b240692d1d1a26dc2d45de20321602c401

set_option maxRecDepth 100000 in
private theorem prime118_8 : Nat.Prime n118_8 :=
  sameXY _ 0 0xf8930f5772f05b71a65fb4d4d775f894e4d732b5c1b3b5cb19b9892273cc149b8749769711a n118_7 prime118_7 (by decide +kernel)

private def n118_9 : ℕ := 0x576f4caed46a35d89bea34bf5ce5f39190169d98d0fc50a2802eb496f2b6b06e4d6e025daeec00977

set_option maxRecDepth 100000 in
private theorem prime118_9 : Nat.Prime n118_9 :=
  sameXY _ 0x4e40cf2e2da0b659f412b05ced810e7a3c58dec470c78c75cc0b6ae4287ae3e9cb4ca8d86a37cb30f 0x49780bfa1eea35412153691058a285b45bc8a3f40f9f68e302b3007ad87d22bddc5c174ccf4b53510 n118_8 prime118_8 (by decide +kernel)

private def n118_10 : ℕ := 0x5a93344220dbb961303dbd5dd75a56d1c3b1298850b5f92418b935354f991d639e63d7c5ee456d90930fcb

set_option maxRecDepth 100000 in
private theorem prime118_10 : Nat.Prime n118_10 :=
  sameXY _ 0x44b299a0f84e0fe3b4a909bf98a854d286b3a6b66586b0ab680ceacacdeac2dc2d4a03d7b0a4eaaee2eb2e 0x189018fa9b3d59297d3a7aef3872b050d77649997a259bc06c34abd7c3e04a2876af91e4e2ad932d2a0bfd n118_9 prime118_9 (by decide +kernel)

private def n118_11 : ℕ := 0x129784d414527feee1a02471cf60a659f759464671ae09f80c02b5350a9d8ab514e8966eaf7ffd8a101b9e8368e155bc9

set_option maxRecDepth 100000 in
private theorem prime118_11 : Nat.Prime n118_11 :=
  sameXY _ 0x55487cec6c5e09a390131ce2ead755f3f2de640992f600fe0eae63551ad9f9982ae6ab4d86c5e8a6be104133a08b6af0 0x4ab7161a8abd7ef1371272203bed4d1447adaf192035e3edfeba1be195f26b217ced7cd8c162c3e34b1257383610d147 n118_10 prime118_10 (by decide +kernel)

private def n118_12 : ℕ := 0x16570aa1563c285d583ad3caebd526b8898dea82759683785c02e6a940e8607386ca339402e75d44b828bb8c30e3f19cf5516585491d6277

set_option maxRecDepth 100000 in
private theorem prime118_12 : Nat.Prime n118_12 :=
  sameXY _ 0 0x64f18654845f02c28f641f2da90b2e2a42f44e73cb5b648abacdfd8c630f1b5bac08a3fc2388f6097cfe3c47be737692eadb2d90a90396 n118_11 prime118_11 (by decide +kernel)

private def n118_13 : ℕ := 0x39118a08cbfee57a696bcb8e4d0cbadd8bbfde5ed6ac687df55289b0955ac321428c5b91ad3dc4ff6baeeaa176e3c4992d0a5f869da5f7744b9f72c3

set_option maxRecDepth 100000 in
private theorem prime118_13 : Nat.Prime n118_13 :=
  sameXY _ 0 0x32188e8a409e15d48cd176791bca1d2b59b471d9959320f06428869b555dd2525a15a7caef6172784e3dd8cf345b7ee9cdf8cdd0df2b6c2df594c53a n118_12 prime118_12 (by decide +kernel)

private def n118_14 : ℕ := 0x12a7ebcfc02fe3a474566d1b14d019564c9f4901a0cd7c68ad226b62e9d31aa07e8eac0fcd8740bb53d4ea88f7ad5f55b5d69fa74dcc7848c5b92619849

set_option maxRecDepth 100000 in
private theorem prime118_14 : Nat.Prime n118_14 :=
  sameXY _ 0 0xcbc20eb7b08ed5a6a29920ecb23cb0fd989c16e4395f5d2e9895522cbc46680c0f100e1a8f85be849475701dfe89384fe4a079ccf49b53b63feb6f97c1 n118_13 prime118_13 (by decide +kernel)

private def n118_15 : ℕ := 0xba8f361d81dee46c8b60430ed020fd5efe38da104806dc16c35831dd223f0ac62766e57134482082213562a58496e4c50aa6d2de3437b454af2a1d7bcf5

set_option maxRecDepth 100000 in
private theorem prime118_15 : Nat.Prime n118_15 :=
  sameXY _ 0xaa74846eabc4838c449bd1a089bfd0c0e9d08ec1dfc6e405754b038daa03e708127714c2308d475d81465940c284e112a241e8101486474affcc037981f 0x7afd89343a88b255b938ad20007cdd4d17ea5e0ab999b8260529ff39728fb2e9f4f4bc2ad809c7588369521dbf684c47555ef4590a1c4ef31234232a48d n118_14 prime118_14 (by decide +kernel)

private def n118_16 : ℕ := 0x38f219a7e9d78308b801461166b701b102fc20df9d3b5ed00e5b8b674b4efdfba87d1f3e8b53169e4321cf2d9532f2839379aa5648fe7806a871fc5906edd8cdf

set_option maxRecDepth 100000 in
private theorem prime118_16 : Nat.Prime n118_16 :=
  sameXY _ 0x1d454b9b8ca71b80eb8fc02ab35ce31d9ef1eecc930035586ad475293eacc8c046a8e36f1710d9b6f4130f25c4dfa9f075865777d8ccd181d949105114e8a5aee 0x90e09b2581ea66a6376ab36288cde9dc527d262a8b54bf76dbb7bca757221bee76e74f789545a18fd6906b358eb94304f60e3ad76c27f740a2923c46297649a4 n118_15 prime118_15 (by decide +kernel)

private def n118_17 : ℕ := 0x371c4c54408e510fb0133b8f57279be30ea380d0686a3501d9e518293721b24c4b876cb2371389eae855b1c6a1dbdca25bff841ca626b31ac5c9d70e563c2c288c09

set_option maxRecDepth 100000 in
private theorem prime118_17 : Nat.Prime n118_17 :=
  sameXY _ 0x334edd61fbb1ecfca6ce9fc54b6a797b543dd56205404906791f97b16ae2ddae94f9abf48bb3002df38f3d1ab48cc7d5617b31f64b65f78ae1b7e345759a06f048d4 0xa837c5f968322fa89d7e50b4947a9d9b435bf83797fc94a5c479a359fde6aca053fb5ab6194dd7337f9940666ae491f2e25caf6c30cd2217900131600e18e647506 n118_16 prime118_16 (by decide +kernel)

private def n118_18 : ℕ := 0x5d06107276e8d5244ab3604ad3d7cfbbe2ac4943d39eebef0228552334605f0968e3593ba720bb397c966e2d445913749cfd4b869669dafbad36c9d8e5118314720f922c09daeca3593d

set_option maxRecDepth 100000 in
private theorem prime118_18 : Nat.Prime n118_18 :=
  sameXY _ 0x15c36d3866f83a8f12e257bd18232a4a4822b0f8f26b5ad0dc3dbb23f7822e3c38788210694a60ee9203f7432b888c6e34f5be669b13595dd905444b08f43a79073933d6135aad352b4b 0x5030e3425fa905fcb3b9cdcc9998380ebd48d164aa435d93daa711adf4f553988c4a325dde1f187e941cda3608064a1e989ecd9998a0b63b827790352b523d8cab4518e29c89fc23430 n118_17 prime118_17 (by decide +kernel)

private def n118_19 : ℕ := 0x214293116d13ef7521d57285c10e417e2563a9920841ea4b4cbd7bb0be5214fad548897f9c1a0c648edeb2ed75592dd0d0ce7e5a790904e238305e42d2b82e8f19bac07a7e6682600ac84521

set_option maxRecDepth 100000 in
private theorem prime118_19 : Nat.Prime n118_19 :=
  sameXY _ 0x5e6b7b1103ca9c22a60bf88fb9790902d6947bd32e9b979bba25e2f2cc1a3815480068adcd016fc8dac5a5214259c3fadc176430a3b392e94ff143aee238a0ec3f79f114fdeac945f7e9061 0x2eb75ae70017c474a23ea7974cfacbdde9331f5b282c21be09873d4fe45b6439f2c657b421b84298de3c0b54380a280cb79b3cc2e7aa9247a47931c5c7af2a17f998c98bfe8703e601c4561 n118_18 prime118_18 (by decide +kernel)

private def n118_20 : ℕ := 0x1d3b834250de8575f2bc99a78ead878fdedc98095941eeec2e7289b6574624707574c0d92832da4f5311c2478ac92b9ac02748a4a63828d2ccc2de5b89f2a54a6bc440e787d01604d09c9035cd

set_option maxRecDepth 100000 in
private theorem prime118_20 : Nat.Prime n118_20 :=
  sameXY _ 0x843f48a3c049554ecf036d2363996ca0cab663bc67518649f76ffd0f0406a2bc7c62da387763cdafe968abd2f8086618f4d502c5984aa38583fe8c17573659029b9d5e9a1e58137f0981bc6 0x1943d948f2a70e1061170ae4ef10c7e0ecf47d5f52c74f610b284e781fb5fb963f0f06830e2570ef15ab113886dc97e66012ed11d77f187c38e32e36d23f95f2d41291044de4a59eaf4119e513 n118_19 prime118_19 (by decide +kernel)

private def n118_21 : ℕ := 0x8ed9d26d112f662f612fa2ddce39fd740e0ffaf5af2d328c26f9b6f60c7bc4118df98a652f7081b4db45cf571481a0a0dea70128d84231a59cc7263041e5a05c2c0061f55f8c7590264da295441b

set_option maxRecDepth 100000 in
private theorem prime118_21 : Nat.Prime n118_21 :=
  sameXY _ 0 0x868a0677a6295697252b8b8dc605edccaaf9fa7cb2698e1d008747aed24b3e740baa9a49d4765ac3cb2ad03fe61b5964364329ddfa447df4985c1059419bbacc1dbbb043fba588cfbc5023f01f7d n118_20 prime118_20 (by decide +kernel)

private def n118_22 : ℕ := 0x3a6618b7f1f3445275074921149f7176fa82b4ec81a7e666cf2bfc7598ccf5c0dc2e287d8b138aaa3f729b2cae326244e9eb66cae5be8c0efa8f0cb30b695825dc77392f9e353cf0e31a8bc31702f7d8f

set_option maxRecDepth 100000 in
private theorem prime118_22 : Nat.Prime n118_22 :=
  sameXY _ 0 0x1d3a3fba7e1c3cdfc4b4717f2329abb0a33bf01532712b15491935c6dbc6b7a4839919d9b832115e28921cf8e8b7d8b6de350f25d02a565e1b1216ee3ab3a3145ad896df52c51f48ab7375df75d3d3078 n118_21 prime118_21 (by decide +kernel)

private def n118_23 : ℕ := 0x15e64944fabb399eebe2bb6c67bbca8c9df103d8b09ef6668db07eac194cdc2852914f2f142753ffd78752a527d8b632f5759f79c9c8fc7d3e90de453bf615a13ae02071a6a564c76b587c0fd0faf12b40ef

set_option maxRecDepth 100000 in
private theorem prime118_23 : Nat.Prime n118_23 :=
  sameXY _ 0xdfd8509d99437c77288bcd9253e0dd3e0f22559ba5be38d76781ee901242d5ef6ccb761ebfad71a5d34ac6e6d96013fa5508802dab87cb8de4425de4bea9fa6c728e11f642af5e54e4e112d2422f9b61c3a 0x93d2067133c6a05ed94d98d39283f11b46a030caaa15113682fd274196bf7383a4dccdd60282e19b2a10e81188e1df195982010f8cb3ded0c69586e0151b5c6f4bec578f1f2067783399430cbabd8353600 n118_22 prime118_22 (by decide +kernel)

private def n118_24 : ℕ := 0xf0368f4492bd98154b4566ab2c048d45ef04ed0447ecb7ab7abb149533b09a678f46d5164e8fd565a3f165f22525b1c8dcbe585ab5068cfa2f93a6a53093e5dd6358787d73d3fa7e30004cc544ca4e89ee1f0253b657

set_option maxRecDepth 100000 in
private theorem prime118_24 : Nat.Prime n118_24 :=
  sameXY _ 0x1c613e67c5963446d1c543da0c7c169864b76d97da564c3adacb89bbf12d9d8cd765c4419e4c28cfa464a8ed1792918da014b7aa3dce392c8667b5543f4b24807cabec394e3765bf434260eb08b9c9d17cb1e2885504 0x3b6cb86214f42b2574c3470f0b5709ac8aa89bd57ca6da445db66f9ff7100c3ca789d8119aa038e2314bf5e2939743b5ccc880e8e9b030aae553e99125c0bf642688d5017800f052efa7b184f8c32fbd3fb76fd72f38 n118_23 prime118_23 (by decide +kernel)

private def n118_25 : ℕ := 0x28a4eea8199dd536b6918c5ed7b4d27fd5f5fc15a870717365a57e99859babaf937db638a7dc2f87ecad0d1e2c0a870722a4725bf6f5c2d131c238cd03d90ddaae58004e29685a377192c3b3400ad7642120599e0b928937f0f6f

set_option maxRecDepth 100000 in
private theorem prime118_25 : Nat.Prime n118_25 :=
  sameXY _ 0x19073248902fbc55f036c460e85f364548a717feb975989ddaa50200118241709e7aa9d6926cfe7b70342e3d1f8f5c4650cdc0418219e926802b1871c79bfff9b8dfc0eda940fe9a50240ed544534c311a2fff2e2fb75526c499 0x2737c5ffa6b75c5aac16df1ffc918163f026bc98d884025ff5a5f76e8230183910f5be5687e3769094910fc9a6a32918bb2c089066f9b59e54e895df4f8fa774bf2609c0ff76e44692fa475009d9d90019f323e992deac5753be6 n118_24 prime118_24 (by decide +kernel)

private def n118_26 : ℕ := 0x836250d7905685eb8dbee6151118faa30774e6873ebd2317e1f4de7fa36cb5d317dc80838dd928b0845907a6d448427229d9049dfae681ef0fd905e47b9055b5d5400410ce943a09c390bd7d1a99b2f2d5adb2020f3a63bf9fed339440f

set_option maxRecDepth 100000 in
private theorem prime118_26 : Nat.Prime n118_26 :=
  sameXY _ 0x27e1aed79602f2cd950782e5ed5746136476543e26a33e9ce35d202abf2277e606f82fab4cda113b88ebffcd15b8fce8c34631c0b9c5275c89b3b6045df674a7e85fffed82b9903e1a85683296687962634832eebce10cc0135ac69fc1d 0x902c75f58ecbfc6e1bbcd4e7e08cc14875ef141da9173374170c1eb4b3fd3f4d451248aaf768152e97dc9438c808a296ed2319ea1acbf20548b7a5d0047a34679a7d04d257c7d3915ad9827ac622921a237abf782b9660f91762a916a9 n118_25 prime118_25 (by decide +kernel)

private def n118_27 : ℕ := 0x23c4eda6e7c9adae72ddf9c9fe68bf75eb91e486182aad47e9b7a7c574d2e0da75325b7f8bc7b0041a72389c8059d7a9acb59dbcb0283423e5292a24a99ccd63d4b45a6af8147fa269c4056a852cecf85f9b7f5eff519be732de69ba7727b9747

set_option maxRecDepth 100000 in
private theorem prime118_27 : Nat.Prime n118_27 :=
  sameXY _ 0x17100dcef6b523ef2321678a226527f9750965b0ee608639a1b98e7358a5c5bea467f38fabdce5d8b8abaa08052527fdc2fc9a0d6344a1283cb8a888f25c370456a307f7b16b9dc873fef47d1b17c2fea5ae42a0498c796d6c3cf9bcb49547419 0x1efc69dc7249d908b391919f3bf82cf403934323fd95f95db7b11297877b1cad0f205668b67c36036e18f3fb47edc031755ecf892f2b0d7d721a21c020d23bee2e24005dfa08b28234addc63c2b7979cd51eb745345d849645820d364f6e04d15 n118_26 prime118_26 (by decide +kernel)

private def n118_28 : ℕ := 0xc4bb1b15fad53b3f77c4ddd6f7401d088fa268e184eab90b85721abe0287d4b18494f73d80ca48169174375cc1ee222551ebd499dbb92ce399e1ea4b072ef06c86c0bb48de6fbc02d2d91371952c7c7f6819ac3c2613bbfaf9999783524ac1ae8d

set_option maxRecDepth 100000 in
private theorem prime118_28 : Nat.Prime n118_28 :=
  sameXY _ 0x6ba058f11b89927f95a86c14f0512225578bed8260f4a01bb5bef14d3e6512923c2d2ecbaba51e743194941474dfced062a790c24ac98591e6d0038ef8ac1e731c43f762349be70d24762a184af0115eeb9ab93a252cc7d16c1412182d0ef4417c 0xb6be4e3244fcfb96f7f47f3775f63be84173ff9f578b9861d946698054a14c4d280b91aa9b1202c5183e520c3f5df979100e6495e000d86b2fc59923b020f6e36e5e2e909fedd2ae8817a51b85cab30432d163fd04d6892fd5d5e88ce22a0b8cce n118_27 prime118_27 (by decide +kernel)

private def n118_29 : ℕ := 0xac23b7b33b7a93d788cc421c185819677dae1bc5544d61ea14c3d7664236da1b54025855d0b0ff13bf45b07129b05de0a476b8b04cacd92eb01a7295d5315f767c236c801d760aa394a49b239cff9e9ebeb6c7dfda12a1762e2dc6fe12c9b9e447b

set_option maxRecDepth 100000 in
private theorem prime118_29 : Nat.Prime n118_29 :=
  sameXY _ 0x47802e52a0474b4cb9a0a1a622095f2c3c6af633cd5d9349d69fc573c4c3cebce3c4e299209bd63b7f85e9083f65ad523f929940e3d3a6dd90f448dda4a81574b41e88dc7e58af3b7f0a876f87425e6c2d2dd43c400f9fedd1f412229d93bd20bd1 0x1cb2ba89dfc972b4d59a9e8952387a8138e1476b426471ba6e8c4da5914cf87e9b051376be7bff9f5f92c0738be68a1795a11b07d6fce88293b101f240aec4225bbc29236d4f025ba4dd83754af73623fbab4619943ba31e87af3fad08c8b659334 n118_28 prime118_28 (by decide +kernel)

private def n118_30 : ℕ := 0x16941cbbf4703832b42ad6c7e31249c713060ed371ff88ca6d5b5c9491d40b2c11ef1d45e8768c0397fa1fd266d6e153566811cf3a2dea95110d01ea75a955dfd1e31ffb81929d617671a24545ba26e7de119275f1552b69984ffab7eae36646c01d681d4ad

set_option maxRecDepth 100000 in
private theorem prime118_30 : Nat.Prime n118_30 :=
  sameXY _ 0x15707c416b49da4d5a68ec8636db42109a97fc68726d78bf9f22b957142a1f34c742f4e62f0a4d264f9cb5c860d3021ffbed28db7000bf2c5a9c3bd964e15c8bd002c8f94141376652d591487ccedfe6afc736e41ac2875a4d4e909002d7119e0e24c041462 0x10bf0e0d2525d1e51e8b8f209e4a4375318b22585ad138a88d258ef405c8661ae577e78f6ad3defb2fb24543eaa52ecb6f1d90bee8c35efa3171ba844768461bfe9d7a8dfd6350db90a819badfcbb5bed5bf641c74cfae87f37cf1d82a62fb62d4470997b81 n118_29 prime118_29 (by decide +kernel)

private def n118_31 : ℕ := 0x105d4599fd46ab341e28e870408253fc60456071b8ea6f96a1eb7ceecbbc7153963f3b2e0478df733b9f8b4af98bfe505a385c1050f798d81530f0d96339541f73c254f7c60c9508c280d7ee8665d694e44e4fb1a5cd88a3120b3bc73c87e200cc7db862bbc8f7219d1d

set_option maxRecDepth 100000 in
private theorem prime118_31 : Nat.Prime n118_31 :=
  sameXY _ 0x475cf2997f61fe8a54409bef45c6ffdc61ec1b2b20a5b3a04167440d9cb8faf1faea4758ce10a111a6265fd9d152055be106875df4ace0f5178232433ae54093137499f592ca0cd93b7e606c49d057e007cf18c77558b65a949bc4a923093ca2c097430f1ae42bb1be9 0xcb30e076d4772471eee2941dec8652d7bcf22d8858f2fce386c8caff99e884c9a4f6f858860693b84495e7f53bb28d53024a3c7e1abdec01323bd868410e0709bb1776f5347dd5265ba889a239c04853a0ff6b32689798588d8e4d71d291c8a1f56e6d8763fd605c374 n118_30 prime118_30 (by decide +kernel)

private def n118_32 : ℕ := 0x56a9b3e52cab0c1295e8ac54d7e1323e7ee5e86cc144a8cc3da85733afbc0a38a5a304ac07770f7b05353f7021e73de2108a90adf889b3074f0e1db239ebd92881890d1cbd20a168a481f14bfb9e49f0e1a7616fa7391d3f64f861089884428542840516e968599c8f60d235

set_option maxRecDepth 100000 in
private theorem prime118_32 : Nat.Prime n118_32 :=
  sameXY _ 0x512580df3c448e9bf551be553ea0df6363e0eedf46b2a4ac7521c1032366f3b864ca2fe2dba9a2ba3016f59f9ca4ed21bde777d22f52aada1ff41152314155acb32121ec32220c56771a98ab223802c95bf5ed472d08e1c06ad800fcaed704c321c4a542c4af630c508daa93 0x1c6d73fa2570a630b2814f059fa2c1e022c9d6d43bde0beaaf51886dad2a6991cfadebdb99f0587738cbae0d9a265c96f58c04185b60641aa00cf55c95f6f6ae9dc41a3d09068cdcd5ae1acbde81da65c31ef50d01ab62533fea346fda0283f1159ed683480a04723e7bb00b n118_31 prime118_31 (by decide +kernel)

private def n118_33 : ℕ := 0x1f45ab1cc0c996f007a8b501b6f7f5e0f49de8a2302bdecb0e959026ad96b673014018fb2bd2151aafb876f2f8c453a8576c1f33e5f13c8ff89157e6512acb848b14d1f3c64f433c7ad2c3eac3a879c433458d1c809b686c0dd3fa5f319298915f06620f2f8fb63d514188c81fcf9f6555

set_option maxRecDepth 100000 in
private theorem prime118_33 : Nat.Prime n118_33 :=
  sameXY _ 0x12549402e008cc138f12e1f694c2a0749c530b96d72331470fdf17253387085c526f9e78e6cb00db0db7e01822967328517325b9505641aa5b7e7b265d24e3ba9d23891a9e127677148753b6d7809c06c7cf9432c05db9ca64ac4cced5cb27a47142d849329fb529e811dd7c08c4bcbc3d 0x141475eaba4ae4090585ccc3ff4428bbec00f85d0d02f6402dd4317e2e154657423d8c2da6808fe6950c8c4850fc2417199f5ff3cae0e3156b8a7826cbdd85f28b31cd3f85039d6c2bccbc512c9fcd5373024da67413e26b42abe550304ee964fd8e89d85cd3db7975a604c33f4259a0e7 n118_32 prime118_32 (by decide +kernel)

private def n118_34 : ℕ := 0x135e237b182ed5a5af29525ec46da288cad58860ab201a8cdfabbd5171560945daae2edcb6361d9ba9a44934a79524bd002925b4e20cdb295d13080cdf0de55175f85140efd3eec36dd04acb8bbd05a97893c95e70ee5339ea0a56cf5fb99940c3ec1297bf17e11b98ed83ad5765041cd282097

set_option maxRecDepth 100000 in
private theorem prime118_34 : Nat.Prime n118_34 :=
  sameXY _ 0x4924d79c9e7521707c3fcc7a31cf9df84e02bcb6454a35da68a699e60641c66768987f4e2f8dc089326b60a8ebd5491664bc045737bee72df0e76faa89fc5e864299a7bd5dbc1e729d0a9d8841c7e85342a962b5e4cd4a0897d4e5817001ebe3de47c332e1d0fc4614d73a592cc2fdb900b2df 0x7a84fca68370b2387a3ad83e91ac3e7303e8bdd018fca1bf8bb59e121c25c5c084dae811eb6c32c4c5935d063864d61227a488b719b0230b65e8dc5d891389cb1a1a9d17025253203add122ac0c9b5d537244f1262f1303f8bbb4a4f0a3ba9e383a346f9b1a3b750a702820ca25171a169441 n118_33 prime118_33 (by decide +kernel)

private def n118_35 : ℕ := 0x4d15ee694c3b06e1b51af10c7fff10bae501a64d8ddd54ea229566e0195e05c653f428beae0fa84aec9e657a98322b97d17fb6d0795e65ab92237cb11cdc02727f4188a695cfcba32b70b11c6245c185cdb13dd89621c2b91b9a85622212bdc92904d71243eecad9358a649e1ff7d3ba20ba2a8c03a2461

set_option maxRecDepth 100000 in
private theorem prime118_35 : Nat.Prime n118_35 :=
  sameXY _ 0x28e1179ada209909a489280766eda699d9a0419131de74f68d8ebdb9d0a72e94331d5067f6aaddf943e38c5256d622f8be0b212dccc4d364189c82833a2285f0943284e78fe498b88f0d043676f2b2ee44d4421bb7887ee29176e7f50b9f0710f7994ce546a2a83cf2db357fc65207e0d0189cd1d4be6d3 0x943facfeb1729b0fce61dbb67021ec0594319aba45949a4f451c7e387b4d0a629f97a9ec571e7542518827812f9453ac7624dcdc2cbb160fe6c24c508e7f52d256cc9cd9f82c06c530ac41a19c88074ba3b5d9fa567d38023b61032d9481be7b9c8f35795e5ab565c072f3b0db56189315ff8d2aa3a46 n118_34 prime118_34 (by decide +kernel)

private def n118_36 : ℕ := 0x592242eb8b6024a60e0c460747246b554afa974e9ef093c6b6bb26b351f502c762654af8f37e24c59a77eb30f069cafe0d031fe030c691a991fbbe974300dc56d8cc2e22c612d46830baebeb2b7508a837b95accf3e08b5ae4063c1cb42671c3d62c3257885fe73df1e32abfa42071d2561b58296a37e0c49cd

set_option maxRecDepth 100000 in
private theorem prime118_36 : Nat.Prime n118_36 :=
  sameXY _ 0x316997cd1d9f3ce873e59c0ff4b89c4427c215bf07f158033ee361ccfd68d7f01585622996cd55d94489b2992c30e37258ef120ed73e76aace2e69cd2406a6b65037ebe9f70b1af549cfc347ef444db784c537dc3e646d396a04e20e6ed7fa05ff49037dc42791683e8c4f522ed9c08b422a6eeba2b1de23fa8 0x284b5ba5623994f21ad0aef08c6d64027497a7811632d4d8144a5e9f13a1373932dbc4e9326c9521c20584468295918cc4e1496935a2b067d2bfe2b5f47064ed5b68d0489ae4c836069fde62cc55b5f2e4b8c103cbe98f78591ae19f2f4d028f55988f4c927043d05ddd74a3d24473d24e8f2f148e744853bcc n118_35 prime118_35 (by decide +kernel)

private def n118_37 : ℕ := 0xb24485d716c0494c1c188c0e8e48d6aa95f52e9d3de1278d6d764d66a3ea058ec4ca95f1e6fc498b34efd661e0d395fc1a063fc0618d235323f77d2e847ca04cf0d9d2e77e446275ef33f260c18bbd117e4a62e9430fa7374de28b685d02310e26e8eaf89f7f15d4f0dfd2eba0ae7cc5c3d0392e0d7d4ae941d

set_option maxRecDepth 100000 in
private theorem prime118_37 : Nat.Prime n118_37 :=
  sameXY _ 0xfda174e56f271a99c0bf03e44a9052a5e2ac25ccf59451f822dd76eddcc82058c835ce55be9a284d69469f17591518e5810ca15648a6ccab396cb07925dc32892ff2f15828ce18526e0c59c9b9017cec072925804a334e6f72d90d013805b0fccbbdb030b778d900c3d6264666f97c2feaa6fbe458b5e4e4c8 0x2157728c8c646b31028bf4eaf6a1093bdd12cfb8c1010b97c6a38bb927a03ef445d2808401c4a8fd1b7f4cd1133c9b3ae2623adc52170eb240f869caceda3ffc4fe5c186fe4ed4ea5631c384bacc7f3f737dc851cde52813e05874b9114a3fa201921dd37566da2bc86b5f21d81f428bd72e6136b4bab2c3698 n118_36 prime118_36 (by decide +kernel)

private def n118_38 : ℕ := 0xf369a9925dcd90e9410aa23911c0c4050df59978a735d24e4a5a81076bf694c654d93af29d437e1334e641b2d8b2c43649191050bfde27cdc9c8d5e82965b3a08b8ac52b0c2fdd432565fd36c853b3f1436c374a3889695fc201d901b0a395ad15595911a635fd29e8f7da986c0af8a66f6016c58353bbb24f46eb76771

set_option maxRecDepth 100000 in
private theorem prime118_38 : Nat.Prime n118_38 :=
  sameXY _ 0x2d1f2c1f5ff92d7ef35e0a8d3b7e0f2cfbcd89d107ba0b5688680a1fcfba2b89245ed4f4256c63292d0b7479d76b2df17986ee3cac08c4cddc7bb7d0b45378b88599672d8daa5ce6d04e35bd4dcc79e10427cb45fa77e353fb322b5fe3f03ab3d44e1f6ff395e4d74672bab6f969704ff265ba3edb22b1b3a553ff927d4 0x281094a87a5726790ed4f6fde282e1708f91167bf02817050c14f6dc08cf07f4db938865f10b126d1ba515c76b329c977f74063cac25897c9ebfaa39766c0292afd02db5520d34a430e346729c6dc15f5ecac8c92978c78680e4cbb193e093a873821fa318d0c63d059b457604e754e555afb510173594948e34577ec1f n118_37 prime118_37 (by decide +kernel)

private def n118_39 : ℕ := 0x1436df2841a0475c425418db7b58c27e3b0ff244e4d95b813e29bd642a8385751cda76a5cc20fdb39bb7b1daf624fc39605a5cce401817712701e60da8f0b8a399bf550cd912d9b6ca3520cbe5a10aeab2e77c46c446c8d2023dbe650485646f57210fd07a4bcd23d44b2f6d178911cc670a4073729e87e78f21262711b5b768a39

set_option maxRecDepth 100000 in
private theorem prime118_39 : Nat.Prime n118_39 :=
  sameXY _ 0x76941c41f613e5b61e58e7e414a34b49db48d7f6bc27a0bd2171656f8cb9afca6d1a0d757d2cfe0c008ebd3438f658e83326e529119086fbf47f758649199e651433d29c2c4b0664a9d22bc9a23247d12122fe47f909e19ec69af69e978fb176faae3718b54ceddbc9f8456fd455fe9eb82d5cf9ec87a06ef90c05e45e1a62254f 0x13dfb4597fa6f98652c5a079047c2434b1831be955de33ae9168a2266605734b86101e2eeff10a3ba8ab58341451873790fbecea83bcfc6c99995c8c91f73f852ebbf74e6532a90b447d6ecca7bbbf2e45f71f7a2252cfc1a289dd27017520adf72b107c67ada5c4d6d5a31311976fe6461f2ef4f2d985f66f043babada65f7dbae n118_38 prime118_38 (by decide +kernel)

private def n118_40 : ℕ := 0x9f8f9e4b7e039fb12f9c330a8beed18f9577a6c96ae5d5f43739e0b0749506b33df2640dcdfd24948a63fe903f9dc628ebeb704447be516d73eafa87f45924b4f0d34e02a3567dfaf66b9408e153e6bd6774cd8b26d809f031c5911b94006aecbeb37217d1bce700e93ece7967891d18c11609b8ceeb9d63ce0e7896cb1b68f5ae428279b

set_option maxRecDepth 100000 in
private theorem prime118_40 : Nat.Prime n118_40 :=
  sameXY _ 0x6ae3a943a061a2c5e624d1ed950f92683f99bfdd4706557ed847713b2cf8ba6d73f484b8387075b427f4b74a4a5a2827edaf2778714318ecaf9ac7e1abb08c2d74bfbec0ba17c048db5e37b061b20db4410679c8f7bc1500b7f2c78bcb8cfe04ab5035301a51bcfc52ecede0f53a6a830477d043c6457b31258ab2538ed28d81ee738044c 0x796da2662a414c3d892726a95b3f5d8dc6051b227975921af6e0a8c57cb6d6fe60a1913f9fe092ce8454c3d276c96ded824b5ecdc35986d172ffa1ca84129d6b86f4d0779940d326e45dfcc8bc1204ee70dbf74e8e7a2645d9a08258f6dbeb818566067a2ba59f4c20bfef8ed52572c2b7c171a2e1b7d4b106b2bdb8893290de560b6184f n118_39 prime118_39 (by decide +kernel)

private def n118_41 : ℕ := 0x202a5fc239c49904e1108c7571d2e5c84248ab748e4b1416c1851165705bb3417083e7effb048c400982445079a872a8f58ad0f98443281bf166eeb599a6296b35906fbbed6cf1ec39a8f119ae5c7a57e609a8d0525247aca3da395472c89223af0a8a4695cd3b6d720c5969155b3965884f832718bbceac4e62e679e209ae440341ea72e55dc79

set_option maxRecDepth 100000 in
private theorem prime118_41 : Nat.Prime n118_41 :=
  sameXY _ 0x1384c2b4270205da186831f844a5140f7d4335aec29e062275690345288e375337237c2c5ab253a390ecc414659f772f2d3cb67277faaf19657598a64cdabc0be08cac2a51311e81d9f53d76a5e1e981361ce8f9ba2e74bbf7a7e8e6a4c7d4ec8dc8b21c04dcc523d3e346f2ac16a67fd44617f2dfd0c93f2c1fb045fe73260f6a66d7f3723289b 0x26856689990f884ccd432c813391582d773616c6a3519efbeb3ec4a06f9057c9eb8573a200826d9319284496a31018c045611d2e44d66f7608e940af3e1acdec20c7fd95bf58a305e56d3d3650948821e4257304ee0709d3424bf3e4a5d74d8d9e0c2e951401928d28c789b786e87159c8abf6c459a3c39b1669b2e650e1cb89c1627d18db80f1 n118_40 prime118_40 (by decide +kernel)

private def n118_42 : ℕ := 0x369ff61f179a9edd0936da88730ce7b9d690e92c30a6005da524bb4b048fbaab61d40222cb89f92dc025f983aa9ad0b86efd7e63bd5d0c5d74358de2e6aeeed6d13709c0721e094273328f4139db3e833426b500362158321d12006824c182f1b106e406491e3ff8d413d470d73a123ea19d416a913c476b4eee4d85365b19e2d91e57d6ba6fbe7721

set_option maxRecDepth 100000 in
private theorem prime118_42 : Nat.Prime n118_42 :=
  sameXY _ 0x11ae2ffea9c81ab145b7d826867d8797a479e176556941f171aecfd6287922ea8dbfe4a709079289c483fad5ec29aab6f42b3e459d3b66cd58e207975ebbd3034a0b18bc7b1a42bcb822001a0902edda27feed08ee8a2686373fc550328494d65523292e34bbe99d571b951b777b097bb493dbb9bad45a3369ef9720b8304df0f3d56db1f6b5a258ae 0x15243a7252d2e1224361af618b405d8ed1523b3e7fc2ae69c02cbe8267caa2b7e03ccb24346f1a1237b5107daa3de608fd59d0a830b5f325abda6f70865fd1cd87868ae9a4a3d61197d2c25777efcf07d9437ab79831481c163e3b83ee645fe35abe62d9a095da357e956a3f53dc907a5c24681612842773539d56a52827534a1e1dca6b52b47b1ec1 n118_41 prime118_41 (by decide +kernel)

private def n118_43 : ℕ := 0x181ebde356a22c29c5b3929ac41d30ca14f858959d332ca5598daa1b6df19f02f0e067397133da60ed9a449edd73002d90323ab0f67b7817bbf22db8b2b03a4226bd777453e3ad58f16ccdafbc13abad027eb11a7b51b26d5652bb56e94f0ce535a8ec244cca045130d7a21b27cd022e30280011dd2b1879dacc12bb5515e9f1ea5d1af6120a2b475a4823

set_option maxRecDepth 100000 in
private theorem prime118_43 : Nat.Prime n118_43 :=
  sameXY _ 0x5b7c90139a76b2e0e9aeb3b8a4098a5723164197c5bd8076ddeedf9582f69c641164cf9179f7b026178435cc0805e042a3ae7aff7f0d4de45001a8a8ebb06d3a70a9ff85ad720c9393df901ba3dd511300cb074dcceb5827b23e06fc78a45c80442ab11290655bf58af0dc9a381776c8f7080c2fcae5a48f65892d12b5abe5b660a972ade5a7a6269997b 0x7fbeaa960359c840b1ba7129334e8f23f9a112b5d6ddfdd20e8f53d94c38f3dca0338aff6e9ac32fb99f1e458c19f7b78bb7d06ce197d80d69b510b3896b0c31902a99784a5f8f2c77d1755190566efd4f158bce63995cfd5cc73ce0d02864a24f34d91fb740a2d375bbdea4460843749858cee3984ae0f2535dac5b5bea19f7dc6e59d1b1fbe92eccfe9 n118_42 prime118_42 (by decide +kernel)

private def n118_44 : ℕ := 0x3886de0aa194272c9c901bfad9ec2aaaec3b682ecf9869d0a906d1aca0b5b78386f8ffeb908fe9b7c57fe7f258f9ca7617b95617c06249088bd57216846cc3c52eed094c77f83cba51176d8e5c4173d83217bce44679ee1af3d9b204dd30de90ca773ac0cc7300fb3bfb3f9220316a1b562819a9abea131e958eba63c0c168699936453e43f3906b22127172e67

set_option maxRecDepth 100000 in
private theorem prime118_44 : Nat.Prime n118_44 :=
  sameXY _ 0 0x363bbd1865e53cb8e382ba0cb56f5847e5a55a3cabd2870ebd671c9d3afa31d261ac34dc58ce2144a29b92a648068badc6b32770fb50fe3ab02007b7a2a06d5e4f8ed72fcb26e94cc1cabbf01ab00a5723c17a79f33391b889d96efbc48ec73bcc11b7a6860701f6f893a4f306a9be1b6b9a039796e089be7ab3273f97896c4c018b272bb06f2acb3c662f03ba n118_43 prime118_43 (by decide +kernel)

private def n118_45 : ℕ := 0x40475c77050a3af531fa9eaba8cc0357e19e44887e436a49d055f3eeda38b3074a1bfc8c15f34c85072ee5b8a6591de9ace5a0bf2fa880b2fb11b7fd9cf77e41c19da7cc8139910a6eebf7cb4479e739fc71036f56ac0afc114ab40a32958f12e8eb16ad74b339df88d4b138f2ced752538d04c3452db4fa89c2c29f0e8125bdb3afadd6175800ef6ca6b2e66b6e3a0b09091e7

set_option maxRecDepth 100000 in
private theorem prime118_45 : Nat.Prime n118_45 :=
  sameXY _ 0x223fc11af4657a3d309c63c427e73733cbcca8294d0ef2c24cd514fe490a1f0a6e332a2baf8b3b7e31e68adb36f468e301f603d57e091334f1d72a75d3fdb96696bfa895b4c9c6cab668a08bbba7f26cf7029d280ea4ea3bf8c8fd1745e21e8b247c232a61fc0cbf49d7bcde642e462bf2c3af65f0fcea599fa53d5f06f292d59acfdec575a14a67628dd1016ce5d5c910bd8a 0x117e505afbe4c5ba3c8713286e0143c8efd26af7ca3ee8bbf11f2bf37db2d65ca97bee435d82e5d6d1bc4e078aa786e0cbb8837a37b38a51f4cc9ab595f290436099315c803c092c52b52c0542dbdd89e9d42e6f5f0a0923df9489d0a5564e9da5f6239a2b5dcdbe5186e99ce71588f94e46cadfd3182a09f63235613f9ff45cb9d2f6d4f6b1cc0e37ffbe7fe10462aca21052b n118_44 prime118_44 (by decide +kernel)

private def n118_46 : ℕ := 0x2913a64c1036d28f0b76393480264ee9317635e946497c60bf68446a08807492921530506481364bc0e81175c2a022264170ae1c3b006eedf842e9bf0c0655c53cfeabc0672ab9c28e040ee6092c7e1640596aae63dd7479c41fbedb0120b668323c07b06bd9fb9269a30429c38a1edebcbe0ad2115e3de5b1e735038031b6397c64d88063fc7ff19e9a20526d71e1ac609e3dd2a441

set_option maxRecDepth 100000 in
private theorem prime118_46 : Nat.Prime n118_46 :=
  sameXY _ 0x119f0992cf82eac6d8a4d3858975e6268a1687eae5c09313744a0be02a7e431a2dcd93ee9123e54baf410e8b207229ad6b1b74428b357e596c1e01258f6d87ab558cc9567492317afeb3d6201581c4823a5aaf8b49600ffa2ede9e9d93e37ff36f23f14b1f8228a8ce606b4f446412452f492556c51a1a0045a8b3cf12201d315e357fcea44af0684688c1ca1824e10613367d89c71a 0xf12ed7aae3d0274b263b6d6624a9a2dc66b8d1e6e2eda432e5a6b63fdb4c26cd3b9d790ea4e93536aef2cbe9209aa340f2e02c1c5d07c646f8ed24565aa9e3f9708f50fee4aec65ded1b1eb612b21db407a8a414f618d91e0be1d34e38b8229ff86201b007edc2a08bf26193ff11bc63b45ea7cfb3a512e3fb960763e2c2059967165c86985e550d7f77aac314f32a70d66794a7125 n118_45 prime118_45 (by decide +kernel)

private def n118_47 : ℕ := 0x5d62c8cc3b5e36c88cb5f401bcba6048f204bab914e08b7db9b6776aedae739791a5f124b698fcbcd999f4500b2e7c151aa90dfa0eeb9b35ffff72dea2f59857970940714c8d6679a16bdf54b3008d51ade993bb50d36e09caade6e87c6174c585fdcd452efd84af74be13b5848bb878190acf2e6137dad2160b063162ac500cd1e78c387b26b55076da0e692f99744828dcbb15237f4201745

set_option maxRecDepth 100000 in
private theorem prime118_47 : Nat.Prime n118_47 :=
  sameXY _ 0x41a197310109c958529942d1ccc6a4ec224071cb71696a43904c5ad58b4e5292d1f0fdff2f14519ab4bf4932947c79244ff75e936ff03652a1ff4119e69e4acaf0024d0dc010dcaf50557f7e53bdcd685a003d0ec02fd29cea68c98391e5dbd4b7d7b2f8ebbbd394f8b1b3b5ec1c50829242694ebed7e502fc402a832383840f48c0b3a7134735a19b5a2ce3848da746df8a4bd28c097220cd0 0xf364bc0d97431f269967ba4d55c0043a7a1909e0e31843d891acdc5de2f88d9e68dc82d722934d6103afd44612d3cc9f889f23d16e046ec01702a94ac5d04641f8b8f47a55ff7d87b54db622f06b6e6aebc6a040db4245f05f6ab3e979cdc0722c2b3d1ae5157ab931fab297ddf5b2acea989d955f812c2c74a307ec828607d331389bc0e4dc5d85ed2af327ab4ccaa5153a828fb8b074cadb n118_46 prime118_46 (by decide +kernel)

private def n118_48 : ℕ := 0x68cdd5d35bfc7ac150124f48571ab600bd4418c1a81303ebe8046bc2cba0110fb0dfd841b0c06f5bbcc10c34389c7a16fb3c8b848af09fdf393d619d25a859a904abcd0766e68c6a2e8d7cd22123f09d01519207e94d799306625dcf9b993dd9bab055b66d51451d379cc065084270d152e3fb999a4c96f379e8fe9adc055b36575417083f4704877e5c1db18db9457dbf4c28474588cfbb4245e05

set_option maxRecDepth 100000 in
private theorem prime118_48 : Nat.Prime n118_48 :=
  sameXY _ 0x4574e651187cf7589748a63d04d5643223599ba7c507e85eec025ef95f9644b8c65c8794ba1c98bf73530cbc267888a450360d5f4ed4a1faba73e202904b7c64b76e2e47ec74d46ffec16478b53589f3bd910b1975be0eae3885debefcb56e4a9d77b6487c28b379959122a0456b159005f4d21b8ba91db73c733be727f533bc2d75b4aacb7dfe69e5df22ffbbbc2524ad5ce494af8c32e3e61a5ea 0x1a132ee6993a376187804ddec543d054e4281b28d27a073b6b63377cfb5144eec2d74fab06f78317e1440e56fd3f05fc0e825cb0683f8f06e07d1705c7c85a44ce44a1476549dc9890045e020c8842b63cdeaaf3fb6defcbe50c14d457bbbc01b111f60e6358a79f0ef86e1dce22cf9ac19ad892ef0d5c0613532f7c57eaac82de6cd48a91b01eded91b889302286fc5472b0facff8c74905deb06d n118_47 prime118_47 (by decide +kernel)

private def n118_49 : ℕ := 0x55273dbbbabd23bd110ee06ac6c5b3e099c7541d588f732fac83978e45720ddcbfb5dfb55f9c5a7a895cd9ea6dff2332ac21315bb0e381e55e81df4fae98c8d953cb9696039b521645d2f56abaec6c7015c4fbe54b4f760bc3fa0ff34e175a5705c8ce8b0aaec2fbbe7e751b53abd2dc4ff461f4632d017fa7190875ddbbba97c085b7a99abba2b5289beab92487bacc26e0c064d903bbdb98a6bc23

set_option maxRecDepth 100000 in
private theorem prime118_49 : Nat.Prime n118_49 :=
  sameXY _ 0x11fb2bdbdb6a2729273ba8ff8ba965b28e20baa0440796a012407cbdc2dac060828a225dc04d5830512ce62c182a7a21aecc01f5ecaf644916d8b8dac0c6fdc2b5ee2d49a99e78fa8b266e65ba90041fab58c198d078877f179e883411f2d13a64119360231a9e3a0fb0f01756522c9e7111b3be8201a89636e2315549b7d4e642a0cbc47197a8bcf9724667f3c712aab9b752412a579eee4ebb768 0x18884fb12db9f4d7f8673a0900db5e00fef14f159ed8c648ad9dac7dec177692928c62db3edcf0fc20783a6f25e5b7dfb7a3edad6db39214b3d5f145d55371c07f600d1427c425fa2807c391d9b3d7a8df45151df1390c72493ca91aa34f6fdbc311ff3c038f3e311d6f6173a69fadb569c65243072109eebf9bde4be0c0d47e386a99e7d2427835091d3bdb7fbd4465b526316ec9c5d816c7b2fe6c n118_48 prime118_48 (by decide +kernel)

private def n118_50 : ℕ := 0x4f3fc533f68a8682b520185b5f7d7ea7c71dc2084fab80f31e4d77cc28216566b16b03728c3b43348a56a9ce6cdeb281e8b1e42f955fbba3b7345e13e83db0ec423c38e51cdb4d253a7b94e69476838b99b6f65b3fffe99ceff21ed84df4ab7a0afd0f8c9b635ed4943d6e47f68942907ae64a9eacaf97c7db844fdda0812a3da2f695106955dafd6fc0dec336a131db68c6ffa1122d1062f507091bd6d

set_option maxRecDepth 100000 in
private theorem prime118_50 : Nat.Prime n118_50 :=
  sameXY _ 0x15122816f65a5b896d5190b9e2358c3f05bff4f0014f5cd90013761b268b6be47cdc8de9f67a53e03803af2129f163b47c8c1ccbff95c78e0083c878475d6fc1d9d40ecf0dd8da319c3604e3b37ca809e12bc3e1bfb86c02e717dda33be8703888600aaf40327029f3194d1e37afd0cd17778c8605414756f948b05b40fb39abf6a5aaf251e2c8d2b7d8d9bea77e92693f9710fba8f053f08a9d6307ad2 0x301c1628a858db650c521e0c4095316fc885aa2fb7aa54998cb8e9e7b4678f1735162c835c9c99d4f37a8fd604da88463d39c4aa4d0aad115f2c7b093c3e155b50118c6f548b248a6f4b7e4568e24e356da67b142a1079f6d66963377c4a315e10399c2007955a0d754f71e566747a9ce4e850afa059e9b4e2faabae4454ae99e68522932d9e36d3b6a597579cf67852f74b408bd99e59c3929f8eb0f1a n118_49 prime118_49 (by decide +kernel)

private def n118_51 : ℕ := 0xfa549101f436d9547a65e7162907754a75ac9b7cc0365f4f5cfe2edfd79ba12970e0b6d455ce2eb8e3b2d0ea8e68f9cc2ee5c2d88f0225a27bc2eba3788515d722f731ed35dd48acfe9e57d3b39245a2e6d0b453ab2fad0f5590a1772a07a2b571932e4e8b96ddca6d9ec47381bed07006a25bcd94cfadcab8e7ab65cc9927a83e8726000474d537cf01ab330b6383d7e9a6e1ca0cb54b84766ed0dd88e0bb77

set_option maxRecDepth 100000 in
private theorem prime118_51 : Nat.Prime n118_51 :=
  sameXY _ 0 0x2099fc43970639a16572c86c76859c166c1e8eeec4d6adacad2651cdbaaa2cff131217c59b909858c888b1ec393e743244e3a5aabf7ee072e16449162485ab7dfd464a6770e35500bfb1bffc40b25efc30ff49aa0e2fa8cdb3428d5a2d984b5b5e86c36938f6474ce774e83ee2826ca1ee044222a23536d53396396bc7aa72da3cf31973602b447f3cd339ad19d9db0691c5cc4a43778be50545e9b2b1cc77bd n118_50 prime118_50 (by decide +kernel)

private def n118_52 : ℕ := 0x17f517e0afdf3fcc95b6c09d9eed36b9a04304e17065341f1866537c6c2264ec774d817f52363b78b1ca9cfe72a10be80a7cfd25b9afb49a0cd8278d2508bc9716d8a84733a7ad748e5e2767c2af7faa19590c6d5bec1df2ba30e01a8217381547cd5559793c2612654d76701dfcbaa8edd72b946eb37242892ae7ffa9d356f7fb5b3f09764c11ea07132d07d77f2481752a224f363d8ecfd18b9b425ce84d71831

set_option maxRecDepth 100000 in
private theorem prime118_52 : Nat.Prime n118_52 :=
  sameXY _ 0x8ca918c47ad19bd8c247c14be6eb235db7f242e235f522f183e8653c5bf6bcbff933ae70038eda2aa4482ec74b3b75834e86a5ba6f906f9c0f4393d981f72b1244dc9776a382ee13a7e3c2e433681aeda2a0b1174b2519be71a5962f68d2e0692f27911159cf2d593691727c49a4630a0250928ab39f4893447d521ad822864ac398a7dfbc88d3b36fd7df74c7edf6ac6e9773682db9cacf921e034a389858b8ed 0xf2b5b53336f0a3fd37e0b03a695e249411851dc5a850b77fcadd0a8db487911b5b36d02f698f79a7c5109bb5818ca8bf98621ff43533b0ba32e961bce8ce1c27849d9bd44b3de57fecc8e15ae2ad6d70898d1f37d576df62cc965367ff268369a9be2b2c3f5a0523223e02cacfe3f29739719d9a1ab15143b7c7677c499a9dbd5ba9aee6e6fa0a3bde555d0fa9d28c1cc537f3806adc0696459ae41ae7320fb893 n118_51 prime118_51 (by decide +kernel)

theorem case118 : ∃ p : ℕ, p.Prime ∧ (118*(p^118-1)+1).Prime :=
  ⟨1861, by norm_num, prime118_52⟩

private def n119_0 : ℕ := 0x96ca96f576123e481229d34a3149a1481

set_option maxRecDepth 100000 in
private theorem prime119_0 : Nat.Prime n119_0 :=
  sameXY _ 0 0x45898b1b00aa3e25cfac43e0e07d3d8f2 7472148858467215516361683 base7472148858467215516361683 (by decide +kernel)

private def n119_1 : ℕ := 0x375ed5e5223a3ee307da5f795ab4b960331c34321

set_option maxRecDepth 100000 in
private theorem prime119_1 : Nat.Prime n119_1 :=
  sameXY _ 0 0x2f0bdb631010d9ac19f84c3915e7f30b170dccbf9 n119_0 prime119_0 (by decide +kernel)

private def n119_2 : ℕ := 0x1ce21e3f584cb611d976af598aeb2890bb972a151fe339

set_option maxRecDepth 100000 in
private theorem prime119_2 : Nat.Prime n119_2 :=
  sameXY _ 0x105fd116538d3d5db16138af405d3ba6a98af46938833 0x11b9d0c083f2e0b25681b94d95ee7607e758b7d0142123 n119_1 prime119_1 (by decide +kernel)

private def n119_3 : ℕ := 0x2e235d1c5066f4db9d94d50cf38321c11c56c318a9151e912ecbf5

set_option maxRecDepth 100000 in
private theorem prime119_3 : Nat.Prime n119_3 :=
  sameXY _ 0xff95bcd34e95376614858615cab3b81699caaf68c67c277ecf136 0x1fa924138ee46e041125ea948cc2688f1da7dd315bb809d0075a87 n119_2 prime119_2 (by decide +kernel)

private def n119_4 : ℕ := 0x53c5957ef8bbef75000dcb1493e33e920def8cf6bad994b1dc0813abd

set_option maxRecDepth 100000 in
private theorem prime119_4 : Nat.Prime n119_4 :=
  sameXY _ 0 0x1645fa49749d1957752059450d101c95cb336d9166669b1176ff8b8b3 n119_3 prime119_3 (by decide +kernel)

private def n119_5 : ℕ := 0x1cfe714c87dd538069dfef20ae56328bd1c967b62ece7d4e43afb0beca29ff9

set_option maxRecDepth 100000 in
private theorem prime119_5 : Nat.Prime n119_5 :=
  sameXY _ 0 0xd4b872deb23e936571bea331c061419a81dddfaa1e257879369b628d2f7c96 n119_4 prime119_4 (by decide +kernel)

private def n119_6 : ℕ := 0x29cac14f4fd6055c189bc7ae1b4a3edb6289c08e5387b23a3352685883dd487df

set_option maxRecDepth 100000 in
private theorem prime119_6 : Nat.Prime n119_6 :=
  sameXY _ 0x1bae125ed7e58159b6c6c89fb15f7b4db6a53b1389f6af57b55e84e4035dc9737 0x26f48e0923907fcbbfb08c458108447f562352dfa0ca991ad9e6726d1aaba5512 n119_5 prime119_5 (by decide +kernel)

private def n119_7 : ℕ := 0xefa30864dcc893d86712772deba24746d59dafcc6a1c765fca408f6fe954f8562c06bce7

set_option maxRecDepth 100000 in
private theorem prime119_7 : Nat.Prime n119_7 :=
  sameXY _ 0 0x28092e0cf2c3a43f1567dc98e93733915bf8f11540775a21a4a3a32ea199e2e0626083ad n119_6 prime119_6 (by decide +kernel)

private def n119_8 : ℕ := 0x1fdfe7ec7832e9a844f62106cf55a4e09b5f2795edaa4577c394a21aef8f56b279e26349a1a515

set_option maxRecDepth 100000 in
private theorem prime119_8 : Nat.Prime n119_8 :=
  sameXY _ 0xa3dc498f374985ff11eae9ad30030b3d983bebb73b988db8276fc70fcbf907886470e4693b5c5 0xbb6757f6b2231851af55316e079ff82a6b2e1480338092527b77a4dbe3be0954215a449ec4047 n119_7 prime119_7 (by decide +kernel)

private def n119_9 : ℕ := 0xd9a4db9aa4bba370f6e099827fb4c9cda4e5ba4bd3c7017899bb67da223aa2473cd4ae01a023305d61

set_option maxRecDepth 100000 in
private theorem prime119_9 : Nat.Prime n119_9 :=
  sameXY _ 0xc58114fb22aa46c949c6217eb4caddb6cd2a2fca280d0719e20023aa98ee2a2d018860249746ba779e 0x41bb85c9cfafd9dee3b6b45de185e0f1d2c1659546b246306fbeeb32c93265e696792fc592c101c25e n119_8 prime119_8 (by decide +kernel)

private def n119_10 : ℕ := 0x11f5ba9f22d7fbdcb25f48aae4c9cb27183b74ff81de8be8a17e84e4727f8f48b9f4cdf517c59e65f76e5

set_option maxRecDepth 100000 in
private theorem prime119_10 : Nat.Prime n119_10 :=
  sameXY _ 0x94d89fa4bb42c0981dc8f64dbddd3ce3e4c41b77fec73fbd2b8a4d2ac5f9dfa7afa552fa632f2201616b 0x7daaac03dc6ba6f4f38e17dde9541b7a0aa1652e9736d93c990a7a5b152e64f8fcaf0f0d9dd6f9ac3ad9 n119_9 prime119_9 (by decide +kernel)

private def n119_11 : ℕ := 0x302d1adda74344c67d28bfb9093d9c459a6c5d52f1a9c6d4d3f029103d86f68131e5ca4d8fcd9bf017c15b04b

set_option maxRecDepth 100000 in
private theorem prime119_11 : Nat.Prime n119_11 :=
  sameXY _ 0x2fb1a0683042d2745b5ca1bd1b7f64ed191757beaa29e3a810a50203ff748c8d0f16d0e81d1ffe53a02819a8e 0x2f44dc9be3e00784d7a7179d35a00c01e24548c465a048049c95b0f217d811ac6ef235a2844cb42e59d9ac4b9 n119_10 prime119_10 (by decide +kernel)

private def n119_12 : ℕ := 0xaacdea601a23deb6397d98bc67630f2c459e725f320b8dd33e095517a8c9a9eabe4fbc6d9be897b17a1f6f67b9da5

set_option maxRecDepth 100000 in
private theorem prime119_12 : Nat.Prime n119_12 :=
  sameXY _ 0x46d7865f3ed029ed82bfe8a2285d507411f7daaea5db6db9c6d1f023ec180ed0fc55ffb8945bd8c3f62661bc8f556 0x2c3c3838ab754791c25c374c4542d7a3d46f3b7a75b17d33ceefa35dda0dd7e6afe1f6ab21ea9f709eba6ca7db9d4 n119_11 prime119_11 (by decide +kernel)

private def n119_13 : ℕ := 0x54aace5bdf3523d7c8037803f427a4776c0a88a59c28a62f9f9586a830929f28e8fd9802bc5c0a985b926a24cf2c1b29f

set_option maxRecDepth 100000 in
private theorem prime119_13 : Nat.Prime n119_13 :=
  sameXY _ 0x333dbd8d55714c0c3251c8000007534e072d9e03ef52476c7835e22614c26f607f63fdd2157e3348d59ee96ff50e96df8 0x1254245705f88f168f7b1fbd176b373a65d712be45174a6ea1b86a1a25e425fe01c932b0dce7bbbaf1c05bc4b715ea61e n119_12 prime119_12 (by decide +kernel)

private def n119_14 : ℕ := 0x30bc27a0f4eeb814ebc22346768d2c4b3a9701a8a97b6cf0942be3217eedf9908d2d1437a12b33021e97b520bca9d32d7471e412fb

set_option maxRecDepth 100000 in
private theorem prime119_14 : Nat.Prime n119_14 :=
  sameXY _ 0x2f6373037ac7fe217a63b0c203ad66b12ee76b3c233d5e52aa8f3a6ae5c7974082d1bc0afaa7a9988e3b238bf13b2bc65caaeb4393 0x9a69000f161b2bf5ff3661dda8a6090ac92010d1fd53fd29d7d1501cb0a49fe64e18e8f992c91a544784f6c07e829ea5afe9724f1 n119_13 prime119_13 (by decide +kernel)

private def n119_15 : ℕ := 0x25500e573b86c4f00480a301f2c415e998db9d4521c27f68317199cdf14138023a604c8c7a855ce501b6825f18bada44e2387f1dac85

set_option maxRecDepth 100000 in
private theorem prime119_15 : Nat.Prime n119_15 :=
  sameXY _ 0x126a101a66f8a5fa0cb1afbd788f1ffcf34625f9c191ae7d9fcc0c24992c405775e3d7e75e10d3626d116933d8988f014ae14043aac4 0x2483546796ba4538f335e91114bb20495abc09ec7a81e1dc2d68d33b76f2000ca4d4541f1b8aa2a0a09077ffbc5e0b1401dd028cef68 n119_14 prime119_14 (by decide +kernel)

private def n119_16 : ℕ := 0x4cd7b9f6af26ae779970f456206293a9bce8339c4536a092060c238ba8be0eaa6e826d7a6cde231f2f4c5229739872677dea460b8cab7a18f9

set_option maxRecDepth 100000 in
private theorem prime119_16 : Nat.Prime n119_16 :=
  sameXY _ 0x2c598187e69be1bb1c97e9e7420e11b370b5738550981de2f0b102c1b2639a6039964a70aabc2c1e8a2e70f1eb01d8666e6c61cdd6c470da73 0x18b6e7afcc7e7a6e440ee74eb45be1a436a0d7369bfdc350419442b3b6f907246753820c277de4eb40c0f71e3ea6fc7db3727bc7ca9a301414 n119_15 prime119_15 (by decide +kernel)

private def n119_17 : ℕ := 0x3f3bfdcdd97e0acdf74a8d70e7c25e974badec88768cc5fe69edf9382b1bf51f5cf9421ed3697965d65c1116081e3e7182a379fd2d68948bd59d11

set_option maxRecDepth 100000 in
private theorem prime119_17 : Nat.Prime n119_17 :=
  sameXY _ 0x2f8d1f37f0b0d12c6e747b2b541a22dfae66edc514b28a1122862920b81d0334c8d56956d56598c49fbc921c5e33f3855323850be1f1bab301894a 0xee96dff3b86e6b65e54c3170d585a81f1178bc3cf04377006a3199301d01ab419a46764ea13676fbaa405ec0c2e3486e38c28c8f9bfe466f944da n119_16 prime119_16 (by decide +kernel)

private def n119_18 : ℕ := 0x13c2bf5053f763605d474c33486cbd8f47a659eaa50bfddf811a5de18d776206ae41c30dc25d5e5ae8f1409f171e80668f7e0f5cb9d0ccd3ddc7d57

set_option maxRecDepth 100000 in
private theorem prime119_18 : Nat.Prime n119_18 :=
  sameXY _ 0x10a24986899f0d4f293473c4f8d8dbf2e5171043c0017fdbc194eaf5c28928316b323c707aa86fd0fd5b82a49d33dd16a7fd2812f08c0864cfba2b2 0x106cf8e47576b4f2e0c4970f84dc503e1479f7e5fb215f331fda5b55452ac5ae450d55bfb29a27727c4fe6300d3ab23de6d1ee2d666254998e639c9 n119_17 prime119_17 (by decide +kernel)

private def n119_19 : ℕ := 0x3b483df0fbe62a2117d5e499d94638add6f30dbfef23f99e834f19a4a8645690c6d90ab36a04b65216e9bee029af3359798583363887caae3894771

set_option maxRecDepth 100000 in
private theorem prime119_19 : Nat.Prime n119_19 :=
  sameXY _ 0 0x13a4e19f402bea519aaa8d7b8fd45334affe5389e440159eb258684f77084c80d22340571bbb3793bcc31a64b3df724b78ea2fa45593d380890451f n119_18 prime119_18 (by decide +kernel)

private def n119_20 : ℕ := 0x13a44884e5d921680fba19b25760c251202779060727e5d211fab47d7adce52d81d2d326074b6925a5b9c257be389e8570a2c6362428104deae42f05574bded9

set_option maxRecDepth 100000 in
private theorem prime119_20 : Nat.Prime n119_20 :=
  sameXY _ 0x1f4c6d49b67572a3fe0dd40e025a31d973fa273d1ed02d8ee2f81215c58f6a944f020f552a541e58a6144bd2bd783716319835425daa453261b05c3129bac9f 0x133a9b4e773fa1da7339a1a8d02279d24d7635707cfb09ce477bf2ee582ed8cb9441eaa30269e9a6f2b18b6ca1fb60e538c753cd70c20b0ff8d45f528220393e n119_19 prime119_19 (by decide +kernel)

private def n119_21 : ℕ := 0x569e35e948d750e8b572aff7ce81eb8adf6af21c8c287ae52e5774576683060a78db9cd53b80fc16237577aa045565d143247d7dfbda4700267f10c9a75720ccd98d

set_option maxRecDepth 100000 in
private theorem prime119_21 : Nat.Prime n119_21 :=
  sameXY _ 0x37967b9684399eb6e040ec9a6f76c2273afd94c085dd80a1894a570f424829d7f59e4acbd3cd2c61116e0cbfc96a64b62fd535dbc13c40d8e557a8839e48f4dfb1bc 0x38d64ce3479dce6af1ebf40d852a2712a3582cf45200d7e30d7a1d542a89d6d75ee2213263691ee40eec428f58609eb4079210d81c20fc4350d24b4d339be24bb41d n119_20 prime119_20 (by decide +kernel)

private def n119_22 : ℕ := 0x17020651f759317dd03276bdd2da8290e358684f953ac0a4e04f3ae7373acd9ac8140329970644aafe833b9f66d2b1500b2144e76bd23ad3b23ee67a34347244fadf51

set_option maxRecDepth 100000 in
private theorem prime119_22 : Nat.Prime n119_22 :=
  sameXY _ 0xe69c63d30183da0739dd3a2c54f910d0ae07201e13a94b9c4c976677b3f5a87f9650120da9ffdec8718cd2000ea14acfc4077c76b27788fd06631619917e24e07afb 0x137140031f45c30ffd2058d9c5d1f7e44c421dcfa748b7d9fea91f21133ca97107ddf2ccecd38c49c1be1be8ea169b513bfbaf1ee24f8a23fd83b64b8e9ab04e2e83b8 n119_21 prime119_21 (by decide +kernel)

private def n119_23 : ℕ := 0x166c5d0768d7365010e65b2c4dd1df730bef83b27867754bdb13a1a7794f1cdb749d42f234cb6abaa881d03d2bd6ec8b69fe4373a9909504e8b7ce8181dfba1fbcddf073743d

set_option maxRecDepth 100000 in
private theorem prime119_23 : Nat.Prime n119_23 :=
  sameXY _ 0 0x1432cccf80b613070743d61cc0315b1ac4fe3cbcb3275114d6f21c9f309a566efa8cd387ae32ca8ca877ac87f84ea56b672e39b517c412f1010c3c8ca7a8a10ff2936ccd5346 n119_22 prime119_22 (by decide +kernel)

private def n119_24 : ℕ := 0x122850695919a4aee58a3a08890460d766c7dd439c466f8f81be5c7a7f7b85477b98c07559cadb2bdfcdd6abb7f26bb432005ec774c9fe435e17ba73cbf22cf7dc6a962264d8605658a5269eb

set_option maxRecDepth 100000 in
private theorem prime119_24 : Nat.Prime n119_24 :=
  sameXY _ 0 0x73cf6bce09d50da3d656d32b39b44378507531d79da2ef85acbcfe831ece86680497346fc3acdd8bd8b3844078f6d88be2026b80f1ee671eb06ad64b2d7612c3c154ccff6f675e2449df25b8 n119_23 prime119_23 (by decide +kernel)

private def n119_25 : ℕ := 0x60762b2fa9583ae1236e544d57e742785205c7772e3630aa61434b4ac540340bc09b7e6f6d0598c9428059c978660b952200acefeaa29e9505ee568719728bda6d0ac1b2de3a286934d05a4063

set_option maxRecDepth 100000 in
private theorem prime119_25 : Nat.Prime n119_25 :=
  sameXY _ 0x151b5a03e91c1f892e0756ea36d28f7e6e3a46463a64e39f1a980b1aefc0d6ff122b7b44df78015d5a5c62dcb58dab1890beb04da949ea73098e6c4a2e7f45447cecb37fdc9f9ae06fc62cf42 0x1e07b72f02ceebb0160a43cb3302c1a1bc428c01b9de389edfcea37af6e4e5632419264fce7d5b01da51a5320e5dd0d3e39dc9c2a0f8157e6927fce73ea1f010c5c6986aea704e7f9898f92d5e n119_24 prime119_24 (by decide +kernel)

private def n119_26 : ℕ := 0xed8ffd323b56356808abfcabc52e256091a00a075b2224bb636b5c8e3a32e9d5abf28f1690d8ac6b6fe2263c3fa8a32520d1e77f5b8c0928388713d90bdd70e93ec308e73e87d6d37d3baa0afb7c66c3ab5bf

set_option maxRecDepth 100000 in
private theorem prime119_26 : Nat.Prime n119_26 :=
  sameXY _ 0 0xe9f310b0b4e955fd09c1c93dc7fc8bd61da9cdb9a412f1380fcb7358b933c807dcb909b4e7261df648ec0777b82cf22ed7bd187de6a5181ce551f7947711b4a3bcc6c112840d50398e4b6d6a2af0b7dcbe24a n119_25 prime119_25 (by decide +kernel)

private def n119_27 : ℕ := 0x1363473075979d4a4420bc70af1510cfeca6746286d076b457d61bf3e13a4df14eeafa7d3e4a97c1d301b510b9801ef90b3aa365baf2a62884e01a0991fd9b96e217a78017bae16152fbfeaeb4d43461ad1e498fa9213b

set_option maxRecDepth 100000 in
private theorem prime119_27 : Nat.Prime n119_27 :=
  sameXY _ 0 0x115051fc8e0ef242c797f074f358b4911b296290526f930b08770690a2f07e6b5aa32884d76c241f05384b01b0eec622a1b447ac98f4d39bf842bf17ee5f992d79eb625b7d000648deae7a72ee1338aca2190beaaccc3e n119_26 prime119_26 (by decide +kernel)

private def n119_28 : ℕ := 0x61cf59a4f93e62042ab326aa7b46c650f661c0270f20aedad120aa04dac1a436e1a272b2d7c1509a54031cf60133807230a9463960cab5bed744784dd9e67a4a0ca2f583c8f0ac336185fc0a5a08bbbb23bda8bcac1c65499

set_option maxRecDepth 100000 in
private theorem prime119_28 : Nat.Prime n119_28 :=
  sameXY _ 0x3982d13133ff1ebdf1614756515b95526641cd2ed6f05bb2992646e3b8ebc6c1b3ae5363b34e820e61daed72000618fd941032e3305fe9a3c0622e76167e101d69ebedf9ba3673278619a3fc7275fcb11cd3771eadb333229 0x51c2fdba5611e7363fa0e3d46f2740b7632c0368021928d46792b4dcca1f4bcab2969470a4061a977dd269aeafa094dcf7c38a820442063c78713f68751c4b6a2f328f693ba2de6c01f23c675425e92b55e84fe49b2f4f13 n119_27 prime119_27 (by decide +kernel)

private def n119_29 : ℕ := 0xb147d27b03c111a78d64b614ff704772be912c46cb6b3cec9b0b3428cc7ef9a378f66fe4270e6217b845a47dfa5349ae22e82d6ae96500667603a364aa82a50e0da764cec8357834e1cf0377ebfe0579199e8537aebfa6cd85

set_option maxRecDepth 100000 in
private theorem prime119_29 : Nat.Prime n119_29 :=
  sameXY _ 0x4b0e6127239fba8823baca9569c811e485a285b4c9fd14adad6c322cfe7bc83aae888de09d519b7c40e9f63bcd6122369a31f5b07d0f428235bcc0cf2dc569fae27cdeedb1ce840f5c0b2be6c43f90104a0447a4d178d723e8 0xae798e8d3ff1344f0695b77eb9980f34f4b50ebf47c6d3455d029424a6182cf54e4d5eca02cc1439331e5ae2e983448a3eb15f64205461251c1ef7b6410d4023f6a7d37b3cf1f55f82f5348acced1b9550323c29fffd7d5857 n119_28 prime119_28 (by decide +kernel)

private def n119_30 : ℕ := 0x2bbc600529251982fdf9e08b9e248b2066d38094571f2cbfbf1ffb9630b333463c4f8c0aa142a4632a0dee5cb44b92c32cf513fde293d81ac0b5196a349445b5c765e5173757d46d4a03d82aa83884a40763635fa49a8753ea215b1

set_option maxRecDepth 100000 in
private theorem prime119_30 : Nat.Prime n119_30 :=
  sameXY _ 0x1f8155e431a31029f4a448660414a9466ba3060189f374c91d584a202909e823a9b6ddbca49f53796fdacbe8aabc9e5283063b24c32d81457505bd8c31dd354bb8e162efac6f2c5be6ee20a7aa383ddf66c52f6f7d8689d311bf652 0x2a8f35eed01a0858eac6a816b370040a47e53085d0778c45fb89c3c40ea77b3d38c322b1b78a4e972c9c1c1bcffd2f8cf1f75e1e5bac3b6734554d1c565756b5113140cf45ecf2900339936ab6de22e5c434902a61b21a093e4abc9 n119_29 prime119_29 (by decide +kernel)

private def n119_31 : ℕ := 0x8335200f7b6f4c88f9eda1a2da6da161347a81bd055d863f3d5ff2c2921999d2b4eea41fe3c7ed297e29cb161ce80276aa8937c02fe72ed900ce68bfd285554c117d194eb0b87ded74a123d0da7f8a5b243e4be701d867c9f79e5e1

set_option maxRecDepth 100000 in
private theorem prime119_31 : Nat.Prime n119_31 :=
  sameXY _ 0x5a1eab9d90a5b5f492277c52f9d55ad87181c710c3dac1c80c576eef4f6deb9701f78d0b3616576f6b066f9c31621f06f0c3f6a69fd1615ab2220cfc4e079a5b3095bf8ceebfb119eb52417715dceb696b2696c7082cb45e1780f60 0x5efd70afd8d35ecf0264f95d24ee722750b7cff43ff172a53caee1a3a41ee0e69903437def65585c8cce888fd6dd3d2ea48f54cff68f7951ca5dc37c393f8983af56b08ebf21ccc3363615ed3bf66b77c60b1c9e0d1a409f8cbd716 n119_30 prime119_30 (by decide +kernel)

private def n119_32 : ℕ := 0x43c7e8021d7b89db280ff62ab66b87c0cc959c00fd0b3d958ff13ea30b6c4788b371c2833d1a18243a05c032aa326a5c951450a30dd0c25542072ab94ade6d0aed36ee67b2b0ff0824bc8dd12d0e628b0aeee06b7d93f56a71492b61d115

set_option maxRecDepth 100000 in
private theorem prime119_32 : Nat.Prime n119_32 :=
  sameXY _ 0 0x20fd543acead9f55725e24eb24179a01f6e6f8877c6c0cfb5e51e17762f721cf07dcaa9f49a89469d60e3ca3bcdaa7aeb28d37a1defe106279580b9ca15809676994648bfa138c907f98fdc3e5108ad11114e98a20b1cbb15ffa78a1cf75 n119_31 prime119_31 (by decide +kernel)

private def n119_33 : ℕ := 0x267395b3c32da7125d581e0bf7003c40f58f1741e78cb26daa6a41228a68eb0ca29c16f267579f95fd12672a3de11dab4b8e16d0f8763a3feb88af06814824f4c469fb64c734726200c18c3b3cf974e3ce4ef4283416df40fdba4a4ed81690dd

set_option maxRecDepth 100000 in
private theorem prime119_33 : Nat.Prime n119_33 :=
  sameXY _ 0x23eb9e89e5de9828edb5d3cd24949d8e91cbe81f3393db64ecd281a71fad309c2b380768f1a8e20959ae89eb94cb9f0c1f41988e4551bb022f86bf5524a49ac5376eeb9166e3bffb67faeafa04020382d9942c0036cc5c677684c28969b1adcf 0xf796abd130c87d21fd3b1bd0f9c83dbf26fc2fecc9ac26a6940cd4bda8cdd1808fef3dd286174236e66a13bdab011551d35b0a59da3fa2edb6c00da142fa0e4dbd99502681dd870dc5021dcf8d87d6ce97519f78be6ef65d6e2b2a735cf13d8 n119_32 prime119_32 (by decide +kernel)

private def n119_34 : ℕ := 0x10d2917ea563f91808d68d253c101a5c6b6e9a2cd54d8e0ffa8e7c7f1c8de6d587244a0a0d3655d19eb80d227b127cfaf2f59f4f036723f5ffbd221456c5b73a7fc943f5d0815d656a8ac3cc165b7673558d6217ae79350cef46a694f2bece2e9

set_option maxRecDepth 100000 in
private theorem prime119_34 : Nat.Prime n119_34 :=
  sameXY _ 0 0x77b88c208ebb618ca843ab33bcba000262873c712951ff0d2af94ab00170133c259926444f0075cab2094ac406c13c3e5f4b95564623d2c9975728a14ad9922944cadeda375be8bc349feb40ad95e14e328625127bfd0dd8591fd388617312d8 n119_33 prime119_33 (by decide +kernel)

private def n119_35 : ℕ := 0x217e4cdf676820640330b2fa9f2a8b8bfb813003bd1aae14fe398a0ccfa8e2132755974d2d382b331e82af5ea38ada475e660e8f64a885680feaff4ccff5e71f50742219aa356dfc45e5feac7b50ef4c75e84c86586c2e6c1104a11ba98bed6aec12f

set_option maxRecDepth 100000 in
private theorem prime119_35 : Nat.Prime n119_35 :=
  sameXY _ 0xa78993105db11618e08b3d4d538bda506e705db613e3c0250bd51d6de2bb7727867b2e0d2b042c59f0cdd97853ccafe2ae25d731b2b1f8ce7c2b6042e5e486993a58343ce7ce99145f373ab32aa36779507dfc400379d96b8611ba2f61806251cb0 0x26f1ef6e66c0c2b797a4a128d6b66973fbc8806f1806231fa94bd32889f2fcb4c87607a2c50ff080718809826491566bf7a54fae8c54329570c67d6bfee223d07286a825e6be05577a2a263b1f99eee77c3ffb96e1192a67bb15125772243bd4b032 n119_34 prime119_34 (by decide +kernel)

private def n119_36 : ℕ := 0x32006e0efb4f3eb6f93b84f0be6aed6fa002bc32b7397d39b6dddb1ffd63c100b9b8098d6664c7d6d6b84a35c7ad8edf0841aaf3ae3d5e668905fc872357d58d6da56c0cc18159818f6d68ed4f2e40dab242450a35eafebe61fe7bc1275beba05fb24dc9d65f9

set_option maxRecDepth 100000 in
private theorem prime119_36 : Nat.Prime n119_36 :=
  sameXY _ 0xdf2edbb3e64562a3d1d16847a7ad7e502b7ac122ac37e53239b0b7ac96612ab02a48bf7b1e99c2c55b384bc83e8164784c8aa50ac19f424a2f27f11e02e72e41ef7e29ae8735bd589490252048dd62ef513a34d77c81430c0f0239e767734b9a3e96c8bdac0a 0x28ce81ba1691c893176a11749c82a09d63c3a1d7b3cd1a261192ed7563eaf3ee5fe3991b11619caf327d76eae5b6262b41cd2b46f3e9903a928a85979f411227145071c7c6c6e073990492f0673773ec266976bb9ec051a7437478d5463712e6189b8ef9cf455 n119_35 prime119_35 (by decide +kernel)

private def n119_37 : ℕ := 0x340c7ae8777bca04f7d22b69cfc1e1031405f45d3f922553d49c16d9ebede559295e7e0e23c78addf8b2b9b82ccbcc33866fa7916db93e5582785477dc1478f3c445367dd6f49417e4df8d3d99c4fbce9d91a2c22279209e2b9f1ee8af2d54034c0158a526fe3b4ae2d

set_option maxRecDepth 100000 in
private theorem prime119_37 : Nat.Prime n119_37 :=
  sameXY _ 0x3104afd8a1116c835ed412419c6ae6655e58f58e0d3ebb23e6c58ae92566b1de433e591077fef5e7561b2e7113ece88b9107549eb29fab8632f1f9626455758789bf535d6688672d99fa35415077c76e18abae1c330b309e060ffc5485bf89adfc27cc67382be6ed55f 0x39176dc075ee018a008b4f8f11df08aed60283bb17f40aff882d2e1bf26c6bb3682e820e442c05d9e188c3ea5a865b4e0b15e771d985f50b45940a9e56cf167bc7a1145f936a88c5538b1746257f7d215f2120cf9040424fe9ca8a501802f90f1c8f125c9b5749f292 n119_36 prime119_36 (by decide +kernel)

private def n119_38 : ℕ := 0x6460edbce3274b2ae1248505235bdf341c912e7e9eb0486bb6548cacf58f19c8f00e55f0734ee6e8e15f905f2827f82eefb88c933ef9de6f0ba90dee1b66f25dd3bdddb51d3cdd4e0331398e3f2fbaef48c4bc857c16d2a32b4283eb34473530deb6b2ce2e6a7774dfb9ddcc5499

set_option maxRecDepth 100000 in
private theorem prime119_38 : Nat.Prime n119_38 :=
  sameXY _ 0x85e7b0ca5d57085bd0091ce074457504f97b7fb3ae63310bb58328e3e91c3885de35bad3bc0a793462e0451057c6998dbd4a0a1705fcc46d7340873b00b0ebe032780c3628961fef11e8ebc67bf681dc959a0c72fcee4784b01bdf40042dff15b7c4ecf3a21307a4e117c888009 0x37d622f5cbc2cd6feb90c31027d5c621e5a8e29627912efd28679ab2d3dab7c2ff262311d846e7eb2ae2c75e6c34e5a42cea069c4aa762ff8feaed5b5845d828ab329b023c5980b887888bbce5deded7e2211401e42e840c124a9fa5d56969839629e70575a882647276b9508106 n119_37 prime119_37 (by decide +kernel)

private def n119_39 : ℕ := 0x1d776390584e8017edf12b28cf4c5e50ee6afcde062ee0939f61147f5e95e9593c32ed918f9d9662feb7084db4b9f90df55da6c34241100426e1f18ffda668997b33209d759c38a82e05dfe71a630d8f1540ce7cecc48f7ff2ca0007818e5f2ecd76989b5b9dfe1c0f7fa6cec76087eed3

set_option maxRecDepth 100000 in
private theorem prime119_39 : Nat.Prime n119_39 :=
  sameXY _ 0x122257001833db6bb2f7cd936f9cfcca30f944394c4eeb362ae2708be19f460746b68e0f280eef1c7972307f38f8b5579ef68bdc682cd86a60ebc25c5d0acc4c6c13782f5ce16707a54757404a4c3f8efe73b6d32fec6ce5a65ad97b300eb00f93664e689104edaa69545b15c23b7a50d1 0xee5e9908fe7169fd6bfd294f5801c6cfff170595a1282e09b632029305c056dc2fea0f7ecbff0b4cafd36ab7099beee3789a78420168234454ec900312d85fe01beb9dfc9a471ae87a1b0d2589415ac3cc61f0db676c9aade4da2367a7d6014776164bce55c737a7b27accc8af2db7d6c n119_38 prime119_38 (by decide +kernel)

private def n119_40 : ℕ := 0x16e700217bb29b6d194ef6f48b06b23a551ea5a3acbc454a9cdb1b47730af24afc5af147a7a89297d74b50732d5c9f840a5a17123929c3abca1308ef4fc132140b4201630ae8818a87086d41edee257acde7ef8ac30135e78fee7293b8a90bb06c50af12a1b0a38aaeb46c97b06ccd36f7599b

set_option maxRecDepth 100000 in
private theorem prime119_40 : Nat.Prime n119_40 :=
  sameXY _ 0x122d1b8357af6d567a5f4effc1c0bc812e738cd3bdf36ef2e682f2582d2553e312a04004cf15cdddaa51a1652bb7a91f20ec61564625a18a8a1d03ae7a589854769a5213d35e43f5b0070f7f81435c22589b8daa669e04c399463ea5d4f2659b714f57576218f588ab7d477cf06659e061b507 0x1a0075a90c883e73df4371a6bf6f6a837e3ab89afec9a1ef7c0e58a7674914c6da3954f3ac6295998a4f80ffec6314c88189fc625dac176e91b920f18be92c35eaea4b4ae5f0f34cf91e55aef491b2cb730d69873d00ef57d714ba49bc9cfbffd338daa4822e07054ed94788a1561e33e905d n119_39 prime119_39 (by decide +kernel)

private def n119_41 : ℕ := 0x333d518ae97fd93c565f6b039e0b3b4001f05115f0b63806ae6f35481aa2bd9544187751105a65f936edc03dafbcf9e2aa290f1e05643086985a0ebc8e4559ebc9cd772aa4243066d40cfa236f1a402d0f47f4264974f625d4a4483e537cc3b23334b9d4e611214ed6ea44eb12b51772d00325669

set_option maxRecDepth 100000 in
private theorem prime119_41 : Nat.Prime n119_41 :=
  sameXY _ 0x1e542c11ca06e1572a8d65ea7995f4ce880fd988b2e2b99ccdacca33bf47127de974c5c06d8980fb5606884b5c22402f54c9c32716f2dbfec288f555a5af8c16357a68195e2c943e998fe7a8a74d46e08a32ddfacbd487b9918808426992c26dafd4b3a3f53f683ac88a8db4d90edabacedace1e6 0x180c0c41d4a964c8eca3c094a845efd962e559389a8a5c2240cbe9214e1f598022b13fcf676c942b78d39b646ab775af302bd509e5202f521c683964226b27f119d42a7171631bfaf533463f1d4b6e7eb169ebcf68b707e17ac46070a7660ae2f7965654fa2306398b53284699d55b7df4cbe6e98 n119_40 prime119_40 (by decide +kernel)

private def n119_42 : ℕ := 0x1a0523688a92ec50a3dc7457d641b41680fc092d243c88736494790e9d86a445cc946c972a4de7c88de4bb9f533df6e51a68d9ad3ebce0a4595dbc57d33596cb90cd038522c719a7067552dfd87547f03ef0a6f5efeb17011bbcef89423a170d0f3c8b6cd399f9d4c3789a9341c431e60cb59166cb1

set_option maxRecDepth 100000 in
private theorem prime119_42 : Nat.Prime n119_42 :=
  sameXY _ 0xf05a5a3445fc01ea588d9246c13a46d25b9955eac1abfddb45059a535a0db8e3b7b465e3193680f1f7e2dc77f53b667f11c39c79686815437088369fdbce076d5770b07cf29c514b6f5523324bb95311db14e2212a622e11082281e364f4e21034f62abef1e27c89f7a710fc20df169c1c71092cbc 0x1782d66c77480c44a9e108d397d3b8a3e9afda043255fb921c8a022eb8255933d4d6083f9f53a7ad7f9dc79e799ff516f9c60868341419838bfdef246f238482df10aab81f2863629afc4c66660dd4d7c0c13cf7ef0240d3efac7c6bf5623cfc7c247423a142d994a3c8a736bca9f3552a21ce45832 n119_41 prime119_41 (by decide +kernel)

private def n119_43 : ℕ := 0x876dd88f3fea57f8c5f4ca75b256cf70b11694c59b6211e3aee2efbc45f5c33309ec747fefb063d62ffbb37d38e25dfabdfcd1d083c635b1b8f72b151e83fef7f7a4f3d3ea13101d38f53be005dbc77bf4b76a09df4ebd434c3bd6b1c4ace166dbc7da4912efaae668bd211c820b986b02612daa4b83e11bfb

set_option maxRecDepth 100000 in
private theorem prime119_43 : Nat.Prime n119_43 :=
  sameXY _ 0x5c1d0b329e7d42e18c2d7959698f34fe79db64db252efd162668e4d403aa3dfeab6ffeca84326c644bc1841ee62e3027e7578ec88ea6ab196af528d27aed009ed048f50de29612026877dd7b26ecba85121ce85a03e7fde1bb5768bfb01b6180abc03c4226ec62c656059f87c31c01aacd12e9c74e169b4172 0x2e0591bda1373793ae67deb27fd4d6a384b19eb986bdde563019e587ad7c2ad573f9168dc2fbfa55cef6ee77a6d2231bf59caffb8a4f73d88bab2e503cc4bde3daaf03f2f8fd9698f00a0eeae97f42b7e8f9b337667c7e340e702fdec7f2c46362f7dacc84c219c90639fb5dddab2415d4a5bdc83e5643e406 n119_42 prime119_42 (by decide +kernel)

private def n119_44 : ℕ := 0xd3236fae95975b3aa1cfd1bd74764071e3bfeafedc23773f3d5a1be1bb721bd5f975ca624b819f8e6347dcbc4cbb421a214b299337d44cb74f5094deb15d329de9b5cf216f71a0d5d0e7b51b85e36e77ae9112dabdc567f63d5afe20fa57de23dd746a616ee205345275ba6749dd14d93edaddab6e4b5bfb96c9ffd4a23

set_option maxRecDepth 100000 in
private theorem prime119_44 : Nat.Prime n119_44 :=
  sameXY _ 0x2a3e05b310772886211f78329eb045e0ec3856f6f448ca7cae87b013d87b501d162cd042ad1f68cf769ddbeee3bd5d215ae870fc355cf8f55d8bc626aa0759781235d91f3f273b5115f957df067be357bf1c8deb147416419cfc97b0a387ccad756637199309d1c19ac73c32951e0ba7e4c18f406dff2d8d5652c41cf0a 0xa901c517651d6d46874652d925f618de9bd5b8d03e8e2ab9a85b5ac91072da327775b464a619c9d8281414894fb46e88c5b45c9541c5da3a3b53082d1d899157b3ce66706eb090b265642790ccc2f9bb551788663a0bf6814075f6ed11375cb1bac3bf2a1e3714e925721e8a4afa0913fb7c59424dd3062152fd2b5088f n119_43 prime119_43 (by decide +kernel)

private def n119_45 : ℕ := 0xf1b4c109cc1f94dfcedcf80af2229f2660c8e3f461e259b2d52bf78b19a550fda3e367ff269013b7f08774214f971e5c09bd1b4818197912993c2f6c2eeac0c91e005385988d32c9c6c200ab21211d73c56339ceaae6e4f14a5c9a9c81d8f500253a0fa798009678e4bd0d8eaccc2be0b63dc0ca5ad24c8da4595fa03245a69

set_option maxRecDepth 100000 in
private theorem prime119_45 : Nat.Prime n119_45 :=
  sameXY _ 0xe35ee87874c3c83349e233d482fdbd15db4f6ac637ebb93a4d49e8c733f9ccb2b7c046c63ee201b6749cd786054db40c62e18c52b5c23fb3929ab10ddc7fe95222d07648029bc276b90aeacd976a58f55c855d75c89f3ac1eb50beb5a67829f25920fe5a0d3683bf9e5e31582e48d2d9b4824e48eb26a7024d61a7ee31e1705 0xf8adbc81858c9cdaf8c00146a17c58988f4111a9c051ba6336d4234f744bace86425d3d220f041b1789dc9aeb1825be96fda40e88b1868fa5baa8ac54715cdde5bf207fa8674bb8f3c2a8d68e192eb288034f763936461f02dfcc3fc3d397e247531471447f45227d528f51df4cfb630112d8a1c9f1cef34266a1f7299ccbc n119_44 prime119_44 (by decide +kernel)

private def n119_46 : ℕ := 0x3b2c2c321204cb463a7880894dff11ce3939ae2e57e695cd93c7df7e01ab44afd81b2ff9aac4cd93cbd6692217a812e2b03257a9ca465c6fd99b87ec100c606a3a36887d426c63b3d291f8e3cf17a6ac6d71c0b1f92f0d4b72de507570268cbbf19c7622ff9e4f3e37bf8e6f07b21bd28cc1311e8bfc78de3533b415b415fdcf20b

set_option maxRecDepth 100000 in
private theorem prime119_46 : Nat.Prime n119_46 :=
  sameXY _ 0x866595152baf708cdf11cf990c6d3743780a8a1a9721c2f75e0c150d965dae844ce16cc691aa45eebd7b19f2c59b0bd39c82e3baea6063874b13564876931346d4c92bbe31d55780828da895cba70cf38e1dded310d0fc2c935278cbf1c6268521f8e7b28e94cce3cd2b482b30b6303360015bccf2ee4317b6821ca7f7e6d7ed03 0xf95486fd31cab7557d962f434299e8473462fd7362e6b1061852e067223638666b0388ae8101219fba0ce085a3a3b3adf343fc8888f7721f919e2347d4499f3e8137397886de5cb8d0856320f88b8122e703346352ff2b28ae1c633171f085798625dec43aa30482f94f7e492e57532bd012b7ff40d448a2dbc7bd8da89bff7d8d n119_45 prime119_45 (by decide +kernel)

private def n119_47 : ℕ := 0x59df06dfcbfde7fb99ae24b889c5f63b0649eadbc2e0e6654b03012090e8ef425268cacd61ad077b0906958d178df52eeb3b75c49086fd44a0b08860381fcc2f567802317ff18af497842511299a64aad5cb09262c3adc04179856f8b6951aa756ccb9c5fdebf6c4c666df78b2f354f8785a00581337bdb0e19d5dd677f8645ae93ea1

set_option maxRecDepth 100000 in
private theorem prime119_47 : Nat.Prime n119_47 :=
  sameXY _ 0x3198f5910c75b93099f94b467b69febf4dc1d1f02b586edc1e2f55cee1c8b97adeeb37fee11000f22d255fc35921c289da596cea4aeadacdab47306bb78763df2b97746b00907c2842be267ee777680cc574c1a3d9a3f7e0de40e95294acffc9132d845a6d6cfd9525015e6f1f58951210b8e7780b349eba9176be34ac9902d6ee8ed3 0x32e7658457e321e18a222f034bf2fb41c8c9fa683f177f85b70d2a3df7daed21b33285a2d4fe119681cfb546736037b0d148cff5520bddd31d80fc8d2941afe3a0f081b357c420f36b0bbfac848941f53f575c2b20ed48310623687eb5fa7ec9fb7147642b3747716b0f358034e5a12702a7801bb43ff21cdf89bba52c574eacc032cc n119_46 prime119_46 (by decide +kernel)

private def n119_48 : ℕ := 0x3ffb06a4d2f98266de2839a460152e8b853a1f72f37c9c059ca6e38d6f29d454f72b1a60b6c96e93572ceff7b204cfcca6f714972fe419ce1b65ad167ff4a31cb34f0e5bd4c3e6a6deedc212e31df35b62f625ecb97939972689401e25a83819d41ad88f8af0b6fbe61422dc5f60b76dcb0b7df09636c59452493533acde4e7871a56c101

set_option maxRecDepth 100000 in
private theorem prime119_48 : Nat.Prime n119_48 :=
  sameXY _ 0x1a31b4754374dd48ddef97dacf2e9c7082c2900b053468717feae8b2c5f07189e427838d5a64fa257d4485bc42db298bd2357966f0e508a5fe39f8489cfe4086301f7e161e339ca3cb1284551b3632ddda2cace7b075936dc642ef7c3faf7ee8cf21a781bd06a30a4d1c7a978340d8563654d4615e37fef9fd7803da889e03dab32b8e68d 0x32d259dcb9c4bfc3146c0e39b106542525854da28ac987c128a01ed01155760b09cf7e906e8b5928eed5f242b2e6d01f4aea674328abea08010ce08562901897f09b560698d77d945869bdad2788b1bb3aabdd3ca97026c575b5fb14d2a93c018beab3cd9114dfd1c7b3167a96d16ef03a499aa95204611461dac354f1dfc80e22323b35d n119_47 prime119_47 (by decide +kernel)

private def n119_49 : ℕ := 0x37418048f42f418c4d79f9079f85bd1999464e59f56c008a39fe32ced5569de744d258fcf16e72d3e63a408ad0ed97333e7cac47b1c990c00401e1b209efe7c84cf4bd205feb62d8934975929313274dc9e720fd11afc596335195a1ee354d67263a645bf0042b02e3f1788d3d71deb522c3ae379aa00c663ed4f27d600cd1c86ddc227cc5a63d

set_option maxRecDepth 100000 in
private theorem prime119_49 : Nat.Prime n119_49 :=
  sameXY _ 0x2ef73b63aaff0a689b87fd0c117a2c771d497c2064064929d537c54cc17b4619f690aa176e98309669976a84c5364223d2e7ed5ea0a21906543a756f3fe8e105bbe122cfdc01a1216e8b9a5d55d57c41950199bb74edf9f2d74025ddd36e38010d611b5e65081d04357f8c84d42f16f7c34a5ba64af897c716dc2ec0623ac0ca4ecdf3171f3d48 0x2db58519cd97e9e409158f1dad70e53aae81cf171df2ef314db44635ed50426c12c3300fec84ee2f0fafc4b1c887ad76b96e63d25382e21054afe386c0e234bb4f41d520b83ec82c4f91c2d4f3eeaf042b734ef968e43c7f36bb6fc165adeb723e27e380572190e75889bc7975657657f37c1aa946ba578987f5c283d16641954cf6a571434754 n119_48 prime119_48 (by decide +kernel)

private def n119_50 : ℕ := 0x4a08c2e1bf2b50d2fbce6ca936bc305d4c5d32fa87d3b4b933b396131fd70d90dd35d53ae77afbd9e9780c79fdee5595a8b90ad40f3510f1455e85658b506f8d5f1be966a549ad3f22e6c66cbd965103fb6f7c96d9d7ecba4484ce2ddab0e52fa8b11959aef550dca714d58e432a4559ca1ba7621beb86c3d3ae28d07ca3cbd38804319173456a6cf

set_option maxRecDepth 100000 in
private theorem prime119_50 : Nat.Prime n119_50 :=
  sameXY _ 0x255fd04727ee3f0704d2ccb0227f25fa7bde848c72333f29f169d5de549a27683382e99f240dbfcae013d693afcb5109b48368072c86e20f459c44c6e8944280e2c8ec5646288cbe44133c8146de5c0885185a85dab6377117bb9ffb58dbe5c493f055e251a8a3314c69697d4ed2cab57fde32bbe36b189707add69fc689ab10cb75d310c80376a11 0x1ad0022835c295e2c69e1df2112624f4c4b5e1b39e5b2d37049e22c2a221a178a84a2eb1cca6371cc6839481d8594d6b4872d96e49d66d7a0692139c8c520901b27f846ebcb549dacc59b3f692898fd96eb43430f2672e0444af040f0a20ebb36d303127212ffb3ffd6a046eef0ab537fb020c99208ef1c1ba609c296a425b3cbf7041ef90f57128 n119_49 prime119_49 (by decide +kernel)

private def n119_51 : ℕ := 0x26fc7317be9a4054ca67a8ca6f79c37bf169880b5baca4c812d0cec45c214ffdcbed0c243fcb8c45b5689e99f18f14838a54494ac16e12c6fd6691410407c06e331883bd7482373b3e17527bc2a485893a7e732e2a2f94d1b4ed15bcb50a799c9523b7cb448e925245796cd538af369dd69212a73f2835d49203cc6a567afe51b6d8fbb9c2cde949bbe099

set_option maxRecDepth 100000 in
private theorem prime119_51 : Nat.Prime n119_51 :=
  sameXY _ 0x150e347a0e6071e31fc99562065ea926d22cfe7ab18942181833962763ba9c9447b7a3fd3accd3d914eb69a1aeef9fabcd394ed8dfe80b13e2c74e829482dd925b3c481e1e88f69139b99a8f1fbbf8c0e1f66dce2da935799a59747a7188cf77e822307886edb4cdffac88e41dd3159403946982fbdcb4da23b7d965ad7aa4facb362618ee1ebafbeacce1 0x19a29230497e33f778a19a4919ff09f0b60ece7bacaa8e54665f8b1997c690b781750e14457f9876ce03eff62d441de60836f117b046fc2ba9b8638e0079d04129ec84659ac6e9967d2db0199e4872d8e812c54d1ef2f2101a11f6e3b9c02c8a6dbd77d2388250da6876f741064704f2866adde54de144b6cc60e7f64cc5ffa9a27b4025d675bca53df856 n119_50 prime119_50 (by decide +kernel)

private def n119_52 : ℕ := 0xaf6723edf09128005e80c9a8b464418380218713a95266525945b8f842409a2f07eb3c0496e19e2d1e84d07a7c189ea255f2c9542372fa17150ed94201bea2dbc1d29482a8236804ece67966690ce41c7b441575bf4948df716b972d1b584807476d974b0b81c6c8250ad9da0493dfb8550cd3555d8a895a6a5c5b059c24ff21be54e4fcfbc42773609498a9609f

set_option maxRecDepth 100000 in
private theorem prime119_52 : Nat.Prime n119_52 :=
  sameXY _ 0x90c16e7af48c2df5638ec71baaf814883a125930c167ff334b1ac1fcc13d9730f8f42b5f02ea5417c18fa0bfeda4b017fae77823515501363b3ce87a42b4ef04f8655973fe26abab0287c80a8b7e7575a6a8cbffe803560b9e412cc3571898ca3764a6beecdfc078147cb272ab862c6bd0820a56526199aacc0926409e666c4d6af534b28b9de476d013ed1ff32e 0x9ecb8bb2a077d7b222588d2ee97a373cda61f2b84696e054a05f5d1d659f1ad85919b25d3864791325183f5bcc40499df54da87e490a9e6183b1f6753e97cdf4a18fc72ac48f1ff7c8abb964c8e729ed3dc14d8a583bc3f68001bc95cbd431b3ffe8b865adcb85650cb4f57d690e00369ec5ac1c4e5aa9698c11f97e0275a4286469f6d98843927895196d422be n119_51 prime119_51 (by decide +kernel)

private def n119_53 : ℕ := 0xd6d94f9a31d028d58dc173a2792fa2603508f14e75013a6da3b1bf3c74d4d5eb960ce284a6190cc9c7971245dbb37f051b53721b63a8d435986eef5d521794473a05f2211737d8687c0a6ab734a29d58c409c479e0056f5fb56403c90e6fc9d1cf809786a8bfc6d928eb797bb8b0dd938e4e875b49ea36e6dca9039b1e4bfcfff884df767d6db04b6efc9a3d3a11216a5

set_option maxRecDepth 100000 in
private theorem prime119_53 : Nat.Prime n119_53 :=
  sameXY _ 0x95b90d6b035f59bfdba966c189f5382e937d445d28a9860a240c172113f65fe175df39a2f37275a46f203beb4920ecf680201a031d63e313abd23b13b50db665f2d1003679ea42ebed9c26e391c1e4ff33af93d10f639baeb64ed644583141ce6ef07a6c947eeb4889e6be715294eb5f0850731c5e25271306922e50c4fd30e8589c220588b43456541469dc9b5669c57 0x60eaf9820abcbe8f3a733e47502d9a9304ec9a764efb64defe4ca69a298009f9373802324475f8c0d673a5ab9393c9a1bc36d8449d6f9876fc71d8299af10d16dbca819182d59b2e5e649480cbcc8b76b24137d4282201c136d20f23d1a1676fd08230b01ba61c7ba49aa83936af5a04172541b94b322d82a30cc8217c5dd83799bd2bfb023a1f55ff544e4ff12899743 n119_52 prime119_52 (by decide +kernel)

private def n119_54 : ℕ := 0x5dff12d375cb11dd6e04a2971504d70a1733e9925330898ff79dc3aa731d1d9711a5a31a08aaf598475217fe901e87923bf481ebfb99dcd772b088b8d3ea50df296299ee7a286eadb5fa05a49c355d9ca5a5c3e96171ec857402ac032015c6172beb74e468a7e46af1540ffadc61fd65c23a52ad213a2b3de14df5be4c31e72f247c12a2314fdec8969cc1b5db4b4f8fab

set_option maxRecDepth 100000 in
private theorem prime119_54 : Nat.Prime n119_54 :=
  sameXY _ 0x32bbc74066405a2474cd503659882cf34f97d804c39d905557aff1ab73f750469132d9ac79e99c928f68d511f232023d76072987a4d54e5107573726da6ddbf12c35b46fb33f059eb041c32012b00f657139a0f9d5fb94a607a1586a868823db4c96542ed708b76d766d17faee88e4eecb8ea656257a2168155757fc22b53c6a70f184d0dcfb2757fb5c8b1d7dad6aa73e 0xe28e53603093256f62700a7484e34065f496d438a8cef9838d1906fe6d65bb8b8f9d9679c538304e689aac11b4b40f1cefffb758942c3c5d5cb8cf95bb896a6f9eefcb122d73783a8aa72fd3bb23de26ed7755ce5f0c420b34ad06813383c90ab7d6a1db3ed17f15ab186c278e9db6512776dafe703cc6ea35d393c7053d4e97614a8f75a8e76ef9f2ee41aaee184259c n119_53 prime119_53 (by decide +kernel)

private def n119_55 : ℕ := 0x549159ef78d1acb526f056b53b257bacd1ba00610de438c6494aa9eab784a6d3b71c4cd319d6b023859626bacf3e03f964f7b9e810fa7086dc458acf0ba1ca1bf5cac525f8e04c74a66a234319d6b5f9019995fbd7c58fe141e23000858663b62c016243cad4585f45bb88c24e9b847d96a40ccb30350bba47237f3f63aee0e32c5e5e3f103c04c84121b91c44b7c8b747267c9523

set_option maxRecDepth 100000 in
private theorem prime119_55 : Nat.Prime n119_55 :=
  sameXY _ 0xa923615095f96601529543ddd4deac17048e618736545d58102ed70c25970c0ec7e1e53231bbeccfdddd65731994ef70433d214a993a88e17a53b275c75b99eeae0f40d321ba37646a5a552d1432e5b50f3ce53b2d9f827404a9de8fd2aa523ec317576c24b42dcac63b2514c7900ece8c08724524ddf57d80f5f6fdf366c18b0da814712e0f2eefefcd66cd761c537a7af11e0a 0x1af8f172be39dfedfbf7f4e539acacb02b34cd51d28d4429a3d574dae0aa8c86a69ca14d078389111fe8e1618771f431dd62141fcf5f896d8e403f731799f3a4f9d280d53981e685990065a822a22f7af594b5ccb4a0a85965b83c3fedcafdf9a735be51537004ab655f9f007b0bb5b373e4c41cb3588b30cebff25f4f7cccd42d27e0b6ff665c2e6ff7dce599e5bc0d2c43d6a335 n119_54 prime119_54 (by decide +kernel)

private def n119_56 : ℕ := 0xff4d12b3981ccc5da5a10fa184d356e08fce2117f791e4df86c20774ba9706ef531b307efa7f75ca438f78293bebea953271b40dcae9f36f8b95c62bd04a3831b8196dbf26b8e7a61740018d3665747164e6289ccd0f84d962fb499ad6622634ec4036499396459c3d44559f6889cab7828e725b2d06abf469b5196c172ae9dbaffb8f6f659274ced4fd994d8a0d90de2fbc5549fb316c18a3

set_option maxRecDepth 100000 in
private theorem prime119_56 : Nat.Prime n119_56 :=
  sameXY _ 0xb1add8b245ce82e9de188275e81e346193fc1df4e21e9267acd8ab2e1056f4972a25ec15400b1839c008580b45e774260a3afd0835b58b6429f3628d05517b1b50390355824f9df5062cc73e75f4d27c329eadc6a647740e641dca4a5558fe9f0965794ce3f574c4c8bff822dcf3cdcef9b184ce26d8548459ce11b47ae565d650022c1b1dadac38fd43758106ac9834597ecaa6452867e734 0xf0ee91d8eaa4bb52129e32eb834863f55d6f0d299dc844e6725ccc04c7f94d6f81681c62141e54299d4f56b883631207ee177d4f72756423a168726dbeca25d7aad9f72d03421b8196ae9b07e92bc63d53a938f540fdacd73247d0a7b6d06b0804bc2ee83631a4a66e49773f2e43dd98cef2ad6cd089890a222084c485e60f29ec94cd8fe9fd7b1326220a6bd372e6e59ce72a32dd26379766 n119_55 prime119_55 (by decide +kernel)

private def n119_57 : ℕ := 0xe7b6da9186f6e13f1dbff491136f15698c1cf09ac1f747079d0d91e6e28aeb700e405d2dbb4857af1dfe12aa02adf096be3ae15085b302ad3523258f0b89a0cd262c7a52bdfbd1e547b99c7883cd027bb2070e97f11fcae944ab59ec92ae5e8ba0afc86210b5b1d58f84e621ffc0f770d81fa51250712bfdadd6dfb8a2099bad01793c9c4ca5fb5d866f2d1f2143be34b4df2f16f4f9b4f04c6ec15

set_option maxRecDepth 100000 in
private theorem prime119_57 : Nat.Prime n119_57 :=
  sameXY _ 0 0x554848dafc20e9e9205528bed27abd4239e869497b6f813fcb5110af9b1c22f35b5be4355414d1c327bfec980c9739340bc266e8d77042538681d500bf97e225eac764f297083bfbf1d8e40e1a76e37517eee2ce3d0cfcb7b4aa0c16457444c637ecc709f314b8602c96a2279479ef852b462ab0899cb55609cfe1c48e80bea8685ee3e0192b198d47d2840796bc0bd616d9086b2ff1bda41ef80f3 n119_56 prime119_56 (by decide +kernel)

private def n119_58 : ℕ := 0x52120d511816105ef9d3aa364f619375512f13198bf8d1ae1b670da4397fa7764828416f5d8a185d1d11a106e7463c506a7b7bbf33b5e9dacd9bb3659e058f67ac505b477d42698893ccb3a70038eef2c00a097f0989e56770aa003fdbfedfac20f7f1e97f604fe87c2179de13c957a8e3dc16fb9079d9f1a0a49ebba752da45fc42222cbdaf37621c0ce57096af230a35525e298d9de863640d8db6d8dd4fad545f

set_option maxRecDepth 100000 in
private theorem prime119_58 : Nat.Prime n119_58 :=
  sameXY _ 0x1bee9c90c2f8f648632eb79689d64aa7db615d205aadc9edd58cc5d12b77b85cd7028d2e4a04aeb2e60459fd92ce349b54bd0917fae65d552728587b4698fa4f8d9fa624aecd4da924bd613d3adb81e81abebd99c68f0bffa6fcc22922eb6597bb552be84e00ddc97cd83eabf06c59ea22b61341b5fecfe68b18eb1ad42acceb8ce880236614950ea260c3e462da5f536b02321bfe3e481ff9689ac53d69ab1fcac0 0x560c1b099c73cc5addc07367642962a950bb23e54451f14712131ef33a7af711f54944297d10316daf652807ac615551a55d1f33be14c740a56da697b8014af3a90a0bf481a42c20835ef17595fe7ce18b0aef42714bf4704ee36e59657946cf0526710e1412350b591db88a897a2c471732934e40df8c59aedfec0091044cfbdbc7c85d0c65ffac0d376018959fde674e94bc3ac6b7e112472396ab8f2ae8fcb8d n119_57 prime119_57 (by decide +kernel)

private def n119_59 : ℕ := 0x2dc3d4935478f36762cf88dd345663a7fa917c8713b2cf608d37470c2494a561e0429ec104f7191ca42d03fafbf9052dd31f90e79038dfc575b53f8633e36a29dcd194a7510c59771ea35921040d0cff32decff52d500f7a4b2424217a2cfd5e645b4555c0a18788a65f28b20a24a80eaf937f2c4224a1f9c34f742c54bfcffe899edfad9dfab3503dae4a804abf3dead89825de45bcd242565083dd1f05ad8b90270e068908590d

set_option maxRecDepth 100000 in
private theorem prime119_59 : Nat.Prime n119_59 :=
  sameXY _ 0 0x227eb5ee6f54f03f1c5ea5e45b475b8a8709b36690875c450334e05b7ba5ef5ee26c9a7cdcb9bc7f959230cf737396b167348833d0c70341e0ad4dfa04246e39d5b13d4d76477a2ea8b3d181c1e342971815491cdef2b190bb4f82b9759df1d4c0c3bef9b936ebaaa26723f942cead847f76d9ea795dc1e44718bfea23d76fc6f1be142ed4f8a471d84e507ce7684953dfaa27804d309a35311ca6a43b6baa0b0321cd0ee0712653 n119_58 prime119_58 (by decide +kernel)

private def n119_60 : ℕ := 0x121b36df462818dccddd21fcca62745c0e0bdf1077c49a8d5ed29d26dcc5ec8859e16cfb43f705bc9abf980df9a211ed181d1966bc39e3aad8ccd82d01939ef28da08f2168126d44de40188da9d3f2b68e99a8e93acf57906415d42a880fdecf6eb6e5e84c145eee6245179ee3986c5bb436e0bb7f84f7a5b34db8bfc42e183a53364e7397572cd9131658dfc7d4ff4bdf3665bd0df1ec87ea68358c377a7d83c886c39c6836f4c6f8074bf

set_option maxRecDepth 100000 in
private theorem prime119_60 : Nat.Prime n119_60 :=
  sameXY _ 0x23fcd01fd06f437fef4d6281dc748c97df71373a82e88a11d7965f3952fd426d21492ae21ddbe0eb4b7f028d04d143d95b5cd3f216c36c7d083b01aa3c0700ceb7896b21def8b20e7223c49c37b6b7cabfd12cbf6a8d521bf2fbb1be5986c33e541cf37387c82f2f5ce8f38fd9dad423ce112ec81b40ca0de10aa034d25ac34df4f8b840d9755cb805ef7cdbbe23f502ad42adfec058994c948db8b9c03639d73970a1889ee40d343275e1 0x10971d289bd5a579a80c433ef809bedaf27399c1945a3adacb4467a3c41ed177d07e8908d88a6db309cffaad41ae6e1b656f6c67e5a37bfc5c6c773ce144bab1a01729c8cc65720ba4c09d30a0489bd3b798a47a07f5c4d0802ada363e3464ea90b2d01734fe5260c10eafcfab2fb4656e257f5891f78ab3c7a42adaa87c8f6cd5eb3c8f5658643a6ebdd56e75065c0e0687bb972300948104f7f91fbc6294fa6ed34c9e3b45e8d9a5d4519 n119_59 prime119_59 (by decide +kernel)

private def n119_61 : ℕ := 0x4b8e2edce6dc79179e94ca9e11cda6a64a949d0f73c73873fddebcecd4ab2ee13c52d66df474eec64f6768b891a637abce3172291a08a11d5f03d3b920be4e7f5abfe9345be157a27dbfc0cb29f8db9471d31898193ff253f89527f6291024c78a998f9484f4b8d55ae04944680643b9fff044a72156d5ce29140d1304a31a97861ca4ea7eeb4f496f0f978b46e46e1b0c46fc73e6442e64f198e2a0d8e4f05cce7c8be2a20c6a9e3465611010c0d7c9

set_option maxRecDepth 100000 in
private theorem prime119_61 : Nat.Prime n119_61 :=
  sameXY _ 0x3405cc8a3b30ea60673bab226d37fd4d5361d88f159079628facf055a86a012bc6abd0fa1afe41d00ec42984991e8bbcf450be4d2abce9ccbd8094386ab87db2ae3e8bb33448fcd957872ecdad8a1e3339bdd51bdc027f9354430e0d91d38de817a0fc3b500af6f16560f86879d7b564f261c77b593996360471c8ca4bd5d208796d87b19a7227150b74acdeb265d5f9c8a1e6bbeba9964fefc21399a98b05f9188e1a6f2138f05ea5fbbc0598bd8ce3 0x2a11ed4629c26555e51b4bf7988eebab25d0ed0dc7c0c2bfaebbc64046eb572b323ef4b078fd332c4982956276a06d2747cdac83a0ac24004e3a3aba637e95ee6e32594f700316445dbf4c392e1bbcdaa1dc06c30b1c6a7f8842adad4d7b2d0d411201c343e616cf4bd02ad0a964ea62b7d598d1cad9d5e7743a4fb22b57dfbb11cfdaab5b47931b47501d3ac9f9be32e4ac29ab7ec3d6281bfff415e8e1a357487a846ea819b32b1786b0a2d596ed41 n119_60 prime119_60 (by decide +kernel)

private def n119_62 : ℕ := 0xd47fe3cd494c14926e0279dc921264b3b1c1f9bb75a04ec63a02735a162173d979a8fb153f88df8dbf52d68719a37c9333eb1113993845229b3ac378ac173cc62f3bbfe34269c67901ab4e3b660be9918021b52bc703d98c10f0853d2a31c79c1683ad29ef5e86cdead8298208e428a8f1c41183a31f10fa0e94c0bcd162ab1bb7138cc2188095d70603e1a1bb73ccaf1cd3613f310eaf7b011306a66b1c2af1806c5101f5538ab13931c2950eb7bac41

set_option maxRecDepth 100000 in
private theorem prime119_62 : Nat.Prime n119_62 :=
  sameXY _ 0x54589eef529401e8b6a909813ddb370c4ebb5ab52714644efe087533f56f53e1fc69aff6d37bfb1c15cea09209a0c9a8d74807cf03dbe0560c9e31d9fca8f2bb8323398744ba11a786317c34deda24268cb5dd2263f4b63aa2c3ed4a3841d3dd9b047fc16d4210748fcc28c5a7f9004c2ffb8b1a4058df12fed14338543a64b8b174c4dfdf77683f100c66f3e661a64c924a664106b32fdd5b005d4fa77a4074a64089bb12fab9d8d9612a008b7aa9844 0x4acab50f2d4f431fdb72635b3281b7bfe874a4d410beccc6fbce75dc9d090e63d7642295d70af1729ceffd1a00af73ed8e21a7edb9b5ac56f20a62c648b7cf8f886151ba22734ddf2cc444ec1f60aa32210d7e626fd8b844a39e06a3efa37f47ea445adc68d924b8b19d5c642ffac5e5a7b73bdf55e192dfca2fe147b149635bb78ac5f23a83320e1491eeae57ccb5d5bdfec9e394a2f2635267c74a7fb0b18f9aac05756dfe140ec3c1b02a74260f12f n119_61 prime119_61 (by decide +kernel)

private def n119_63 : ℕ := 0xafb04a97c584ac7de29f906f115d60a58c33fdec09477142ddbdcecd440e293946589a331cb0e666700561a52f4db156aebf9da4c0687492351f82f456a520074134fde528f48657435618c0864df32c0383d65acd34ae02906ad07cdc10ec7f4b1cd5d78b8d4cbb757ff782d9ecfca77d694a0d66f169f915648b6e0f8bd9c54783a097cea4f5d0baee187c0629b416ac01a8b602fad9c2dc975cca4e0260b83fb6030685b63205f28545a0ef6b2f129bf891

set_option maxRecDepth 100000 in
private theorem prime119_63 : Nat.Prime n119_63 :=
  sameXY _ 0xd8c7076f5773272179dbed3f47a7a8a5fc6609048fac2a02739b7be0b6341f1b1e3dc154b35243aeb70f24f48295bf033af339e4f434560420463ca6b75a621e830f7f2f5b0cf62ab40483d03191c0ac5470df7adce7a419d4ec77181f7c08d7c3662b0083b5414847dde1d6ecaa5d5d78fce1a369af5c054c52b6200867132ead9b355afa2e3395c5a2775703aa991513dce981148a38a96a1a72adccc578f408688701bf39c8d02289d55f5161fb6cfa04c 0x885598b5858beacde4f826ec58f5daec64a0bc70bb06ac551a33e421c4ee576559de7f23c61e571dcf072df05c1863ce8aa79a6328366d2e53f1054077437a7c7ac16f9bc37ef6bf4919d1990eca3c1f03b92437d74f7e593fa2ec96a857f5f6ba235ab14ec204051a6466c3985913aaf35c30c07c2f0cf57425954a1e104edcaf1a9644f2ef3f89f411e1899fa4a6433b615cdb4afa21fa5d340da1c084fdedaaa94dc3bf4d9c9f2b3753c3fb78ee6d61472f n119_62 prime119_62 (by decide +kernel)

private def n119_64 : ℕ := 0x4145a2f67ae5d68594de000d03978d140122a0ea5d4286d83399b080cab4b2d8c35e92e9d53cc8d936c63fd2fa9f014e90543875616bceaf01b4810afee0c0f231fdcc03cf4338991388509a26e59dc3ee1e4ef72414fe55fbdf5f2b5917ee29a6532facde75831d98901ee4d8099dd0b4bdedc268dbda84371bdb88b6ce484f24296ec2e864687a58b1e86e80fac572f517744bbdc13ebaacdb6840d1b7ac2b8371c11ef5823c6561f5ca7079ab5b764daddd2b4b

set_option maxRecDepth 100000 in
private theorem prime119_64 : Nat.Prime n119_64 :=
  sameXY _ 0x3ecb1c99f27a3257b8c9ddc9843771451c2d8b2d5ed98128dbd25bdbe518243626a2f468d0ae49f7f10c34d13665242119eccd3cb0a24980f78a747fd87410fc95b97c48558f5ae5df5460ad254c6114445d9454b3fa525ad0adfad6431d5b91c910e56e7474df742eefc53f99d852330f41cd3b3d489be88893f062e62705f56f8af0626ea293709eef85bdb878f1a74b83efb89f01d7c3e9826d954cb85689d0ad80dc458d44fee1c5341f5ef3fbcb30ced733fc 0x50939a452f7e73a5adae06444587bba3b1629392050d7216b4f3365167b16f95dfe04d075640bda8bdae51815f94d8ba0c261747f941e85ee61aa94bee320e0e0f94a3e7330bb5170dff409294e3b1ca30f784e5feea07ff2f62f3208441120994fa60255b8b8307e816042379d9ee2ae07f987d65ece356012f1f5ca050c8e6e9e4bd0a15d453f3c1ac5d0669b578984bd28dec975ffb3bf6819ee187be7640e9b9fb3e8b7f4a894248340c807664fbed51dba93 n119_63 prime119_63 (by decide +kernel)

private def n119_65 : ℕ := 0x105168bd9eb975a16537800340e5e3450048a83a9750a1b60ce66c2032ad2cb630d7a4ba754f32364db18ff4bea7c053a4150e1d585af3abc06d2042bfb8303c8c7f7300f3d0ce2644e2142689b96770fb8793bdc9053f957ef7d69d4c3f5409791a8a9aada813f309ee74b3912d14d21efbe5495ec68b90100f292a581ae956015cf65596008d92d5bc040c4bedec9a9849ac12c431d5e9b65c994258dbe2d496e8927cf88cbc1124bca360b2e6b7718b1784a2663

set_option maxRecDepth 100000 in
private theorem prime119_65 : Nat.Prime n119_65 :=
  sameXY _ 0x8a7c521fce7f25d8bae4c0a498631b72cde7668d0e71c46c1bb8298ce0e018bfec0fa207842201cb438b73830b0b7525c7bc248d0ece4da61e64547066d1aa25c1f9df2731ab660c8d203c1c3833a14d74017c8e74df6629f12183f00118e41168eda86e5aab4692ab29c247620be1b0a62b8cc3689fc9221797362f23edb6c70b12fd9eef87e1a6bbc3ca762a54b5db556d22d9c54c4f01e341b5f84f889412d3629dffbdae678729d399d25b24307df6b3be8bae 0x103bc9cf6a692d9aabac75e77cb45a8f130457a1f52c3ca36a2e1d94edacb566c1910e8357830c070378b37545ca8ead58142678f8d8339d2d53086153ba29628d7f30238c6559b5881e177587cbf6b3859563c333a6b5762440f8bb4bc102d89834469ae1c75d72f14b71f6cb7e87578b14eff799df9b3de29e5e3418e4bb2516ccdf10b4a075202657f47927aec4a010190649a59cf53ec06718907778d625075de0fe3e2b9d24b1eb1ef188b455bf0997e2d0a8b n119_64 prime119_64 (by decide +kernel)

private def n119_66 : ℕ := 0x96881815ccb10d5ded4796fa15c723a09efd03d3c96a66340ae4d636c1b4bec5bf5d3523adc3e82ff5a8f7c06b8036b5afe3df865d910fb10cdd6886e869557e32a6469de7f37dd3bcd0d0c2673e5096ead676d594591615eb9b8301709ca0ab3c9af9f04d4d152fbba7a5cb6ef3435d81f21dc388867b8744310f37dc7f30336d7103ac16856fb3869ea199128adb0396d9d268c7cea63cbea1e77c3e7e03f61bc6df549c23c947282155be17f84ea926a493cd34cd1eba1eabed

set_option maxRecDepth 100000 in
private theorem prime119_66 : Nat.Prime n119_66 :=
  sameXY _ 0x41e545d7bf561e0ca83180dfeed37011d59375487edb9c241cc1fde45bf13920bc7e5c66de7712f76475e55ea30f35aaeb9c19a3d4060b283503b05fd12abbf773532b50134b2b38a779435ffbcd9a1d0bcc85b10b9ff6043d48c32396d2b3c3e9dde340879dce05cfaa221e3880dfe92053e243c7c37e06ac80a62e8b1b4f1499212da1a9fef2626c1324326fdd28fdd3c100dc3c56fe6cd25da224c231b5369ca23e068415d3825067bdcafa6416d17754c5982a0a06d30eb370 0x1ef8d8f3bcc0ef76358155898ff6796541533e2bc3d607d30b7dc2d69fa27b08228c88cdafe788fd8572ad9ec6ed068169892423e10b417896902ae226501390233c242d5543390267e2002f0a8db35860b02f3f8c6bd30908c69ebe0ca7f40376564d58cfae4a97516e2755bb8feb08b5921ae078c3298b0825a19081d768f3844b648b7fcdee2ba912ebdb93a68fcfc7c6591f7358fbb53d8847b6cdaff2674fb6170cdb2497c7083a9d7963f1d8b15588bcd330a073bffe4268 n119_65 prime119_65 (by decide +kernel)

theorem case119 : ∃ p : ℕ, p.Prime ∧ (119*(p^119-1)+1).Prime :=
  ⟨5821, by norm_num, prime119_66⟩

end NpnCandidates

namespace PrimePolynomialRange

theorem through120 {n : ℕ} (hl : 101 ≤ n) (hu : n ≤ 120) :
    ∃ p : ℕ, p.Prime ∧ (n * (p^n - 1) + 1).Prime := by
  interval_cases n
  · exact NpnCandidates.case101
  · exact NpnCertificates.case102
  · exact NpnCandidates.case103
  · exact NpnCertificates.case104
  · exact NpnCertificates.case105
  · exact NpnCertificates.case106
  · exact NpnCandidates.case107
  · exact NpnCertificates.case108
  · exact NpnCandidates.case109
  · exact NpnCertificates.case110
  · exact NpnCandidates.case111
  · exact NpnCertificates.case112
  · exact NpnCandidates.case113
  · exact NpnCertificates.case114
  · exact NpnCandidates.case115
  · exact NpnCertificates.case116
  · exact NpnCertificates.case117
  · exact NpnCandidates.case118
  · exact NpnCandidates.case119
  · exact NpnCertificates.case120

end PrimePolynomialRange

#print axioms PrimePolynomialRange.through120
