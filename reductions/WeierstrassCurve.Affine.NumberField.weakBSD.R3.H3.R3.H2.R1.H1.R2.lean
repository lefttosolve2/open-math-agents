import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1.H1.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the nonsquare mod-three descent count at analytic order one into three independent
arithmetic inputs:
- `H1`: Mordell-Weil finite generation of `E(K)` (`Module.Finite ℤ E.«Point»`), which
  identifies the mod-three torsion-free quotient index as `3 ^ finrank ℤ E.«Point»`.
- `H2`: algebraic rank parity at analytic order one (`Odd (Module.finrank ℤ E.«Point»)`).
- `H3`: positive square cardinality of `Sha(E/K)[3]`.

Together they force the descent product to have the form `3 * u ^ 2` with `u > 0`, which
cannot be a perfect square by elementary descent on `3`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H1_R2

private lemma no_three_mul_sq : ∀ u m : ℕ, 0 < u → 3 * (u * u) ≠ m * m := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro m hu hm
    have hp3 : Nat.«Prime» 3 := by decide
    have h3m2 : 3 ∣ m * m := ⟨u * u, hm.symm⟩
    have h3m : 3 ∣ m := (hp3.dvd_mul.«mp» h3m2).elim (fun h => h) (fun h => h)
    rcases h3m with ⟨m', rfl⟩
    have h1 : 3 * (u * u) = 3 * (3 * (m' * m')) := by
      calc 3 * (u * u) = (3 * m') * (3 * m') := hm
        _ = 3 * (3 * (m' * m')) := by ring
    have hu2 : u * u = 3 * (m' * m') := Nat.eq_of_mul_eq_mul_left (by decide) h1
    have h3u2 : 3 ∣ u * u := ⟨m' * m', hu2⟩
    have h3u : 3 ∣ u := (hp3.dvd_mul.«mp» h3u2).elim (fun h => h) (fun h => h)
    rcases h3u with ⟨u', rfl⟩
    have hu'pos : 0 < u' := by omega
    have hu'lt : u' < 3 * u' := by omega
    have h2 : 3 * (3 * (u' * u')) = 3 * (m' * m') := by
      calc 3 * (3 * (u' * u')) = (3 * u') * (3 * u') := by ring
        _ = 3 * (m' * m') := hu2
    have hnext : 3 * (u' * u') = m' * m' := Nat.eq_of_mul_eq_mul_left (by decide) h2
    exact ih u' hu'lt m' hu'pos hnext

/-- Mordell-Weil finite generation of the rational points group `E(K)`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.Finite ℤ E.«Point»

/-- Analytic order one at `s = 1` implies odd Mordell-Weil rank. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    Odd (Module.finrank ℤ E.«Point»)

/-- The three-torsion of `Sha(E/K)` has positive square cardinality. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    0 < Nat.card {x : E.tateShafarevich // (3 : ℕ) • x = 0} ∧
      IsSquare (Nat.card {x : E.tateShafarevich // (3 : ℕ) • x = 0})

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1.H1 := by
  intro hmw hpar hsha K _ _ _ E _ L hL hord
  dsimp only
  haveI : Module.Finite ℤ E.«Point» := hmw K E
  have hcard :=
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1.card_three_quotient E.«Point»
  dsimp only at hcard
  obtain ⟨k, hk⟩ := hpar K E L hL hord
  obtain ⟨hpos, ⟨s, hs⟩⟩ := hsha K E
  rw [hcard, hk, hs]
  rintro ⟨m, hm⟩
  have hs0 : 0 < s := by
    by_contra hle
    have hs_eq : s = 0 := by omega
    rw [hs_eq] at hs
    omega
  have hu0 : 0 < 3 ^ k * s := Nat.mul_pos (pow_pos (by decide) k) hs0
  have hpow : 3 ^ (2 * k + 1) = 3 * (3 ^ k * 3 ^ k) := by
    rw [pow_succ, two_mul, pow_add]
    ring
  have h3 : 3 * ((3 ^ k * s) * (3 ^ k * s)) = m * m := by
    calc 3 * ((3 ^ k * s) * (3 ^ k * s))
        = 3 * (3 ^ k * 3 ^ k) * (s * s) := by ring
      _ = 3 ^ (2 * k + 1) * (s * s) := by rw [← hpow]
      _ = m * m := hm
  exact no_three_mul_sq (3 ^ k * s) m hu0 h3

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H1_R2
