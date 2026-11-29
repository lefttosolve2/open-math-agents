import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1
import Mathlib

/-!
# Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R1

Reduction of step `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3` (hypothesis `H3` of the
reduction `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1`).

* `H1` is the analytic half: the Hecke L-function of a weight-two cusp form carrying the
  elliptic coefficients has a finite order of vanishing `a` at `s = 1` (the zeros of a
  non-identically-zero entire function are isolated).
* `H2` is the arithmetic half, the open core of BSD: the eventual growth of
  `#(E(ℚ)/2ⁿE(ℚ)) · #Sha(E)[2ⁿ]` is governed by that same exponent `a`.
* `main` reassembles the two: `H1` supplies `a` together with its vanishing conditions and
  `H2` supplies the growth for that `a`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∃ a : ℕ,
      (∀ j : ℕ, j < a → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) ∧
        iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ a : ℕ,
      ((∀ j : ℕ, j < a → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) ∧
          iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0) →
      ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
        Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) *
            Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} ≠ 0
          ∧
          Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ (n + 1)) : E.Point →+ E.Point).range) *
              Nat.card {x : E.tateShafarevich // (2 ^ (n + 1) : ℕ) • x = 0}
            = 2 ^ a *
              (Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) *
                Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0})

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.H3 := by
  intro h1 h2 E _inst1 N _inst2 f hcoeff
  obtain ⟨a, hvan, hnvan⟩ := @h1 E ‹_› N ‹_› f hcoeff
  exact ⟨a, hvan, hnvan, @h2 E ‹_› N ‹_› f hcoeff a ⟨hvan, hnvan⟩⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1
