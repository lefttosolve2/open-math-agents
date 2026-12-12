import OMAReductions.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1
import Mathlib

-- Equal-characteristic 0 balanced big Cohen-Macaulay modules: 4-stage reduction
-- Reference: google-deepmind/formal-papers (PaperLib.RingTheory.BigCohenMacaulay.EquicharZeroBcm)
-- Credit: @Oceanswave

/-!
# Equal-Characteristic 0 Balanced Big Cohen-Macaulay Modules: 4-Stage Reduction

We decompose `OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1.H2`
(Hochster 1975, Theorem 5.1) into four independent stages:

1. `H1`: Equal-characteristic `0` Cohen structure theorem for complete Noetherian local
   domains with residue field of characteristic `0`, yielding a system of parameters `x`,
   a field `K` of characteristic `0`, and a finite injective homomorphism
   `MvPowerSeries (Fin x.length) K ->+* B` mapping `X i` to `x[i]`.
2. `H2`: Equal-characteristic `0` to prime-characteristic descent for polynomial systems
   over formal power series rings (via Artin approximation and spread-out to a finite field).
3. `H3`: Hochster's modification-algebra encoding and characteristic-`p` obstruction:
   either `x` is regular on some `B`-algebra `C`, or there is a polynomial system over
   `ℤ[X₀, ..., X_{d-1}]` admitting a power-series solution over `K` with a distinguished
   nonzero coordinate that admits no such solution over any field of prime characteristic.
4. `H4`: The Bartijn-Strooker theorem, producing a balanced big Cohen-Macaulay `B`-module
   from any `B`-algebra `C` on which a system of parameters `x` is regular.
-/

namespace OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1_H2_R1

open IsLocalRing Module

/-- Equal-characteristic `0` Cohen structure theorem with a system of parameters. -/
def H1 : Prop :=
  ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [IsLocalRing B] [IsDomain B]
    [IsAdicComplete (maximalIdeal B) B],
    CharZero B → CharZero (ResidueField B) →
    ∃ (x : List B) (K : Type) (_ : Field K) (_ : CharZero K)
      (φ : MvPowerSeries (Fin x.length) K →+* B),
      IsSystemOfParameters B x ∧
      (∀ i : Fin x.length, φ (MvPowerSeries.X i) = x[i]) ∧
      Function.Injective φ ∧
      RingHom.Finite φ

/-- Descent of polynomial systems over formal power series from characteristic `0` to
positive prime characteristic (Artin approximation + Chevalley spread-out). -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (d m n : ℕ) (ν₀ : Fin n)
    (F : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin d) ℤ))
    (y : Fin n → MvPowerSeries (Fin d) k),
    (∀ i : Fin m,
      MvPolynomial.eval₂
        (MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.map (Int.castRingHom k)))
        y (F i) = 0) →
    y ν₀ ≠ 0 →
    ∃ (p : ℕ) (_ : p.Prime) (kp : Type) (_ : Field kp) (_ : CharP kp p)
      (yp : Fin n → MvPowerSeries (Fin d) kp),
      (∀ i : Fin m,
        MvPolynomial.eval₂
          (MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.map (Int.castRingHom kp)))
          yp (F i) = 0) ∧
      yp ν₀ ≠ 0

/-- Hochster's modification-algebra encoding and characteristic-`p` obstruction: either `x`
is regular on some `B`-algebra `C`, or there is a polynomial system over `ℤ[X]` with a
power-series solution over `K` (`y ν₀ ≠ 0`) that has no solution with `yp ν₀ ≠ 0` in any
prime characteristic. -/
def H3 : Prop :=
  ∀ (B : Type) [CommRing B] [IsDomain B] (x : List B) (K : Type) [Field K] [CharZero K]
    (φ : MvPowerSeries (Fin x.length) K →+* B),
    (∀ i : Fin x.length, φ (MvPowerSeries.X i) = x[i]) →
    Function.Injective φ →
    RingHom.Finite φ →
    (∃ (C : Type) (_ : CommRing C) (_ : Algebra B C),
      RingTheory.Sequence.IsRegular C x) ∨
    ∃ (d m n : ℕ) (ν₀ : Fin n)
      (F : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin d) ℤ))
      (y : Fin n → MvPowerSeries (Fin d) K),
      (∀ i : Fin m,
        MvPolynomial.eval₂
          (MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.map (Int.castRingHom K)))
          y (F i) = 0) ∧
      y ν₀ ≠ 0 ∧
      ∀ (p : ℕ) (_ : p.Prime) (kp : Type) [Field kp] [CharP kp p]
        (yp : Fin n → MvPowerSeries (Fin d) kp),
        (∀ i : Fin m,
          MvPolynomial.eval₂
            (MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.map (Int.castRingHom kp)))
            yp (F i) = 0) →
        yp ν₀ = 0

/-- Bartijn-Strooker theorem: if a system of parameters `x` of a Noetherian local ring `B`
is a regular sequence on a `B`-algebra `C`, then `B` admits a balanced big Cohen-Macaulay
module `W`. -/
def H4 : Prop :=
  ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    (C : Type) [CommRing C] [Algebra B C] (x : List B),
    IsSystemOfParameters B x →
    RingTheory.Sequence.IsRegular C x →
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module B W),
      IsBalancedBigCohenMacaulay B W

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 B _ _ _ _ _ hczB hczRes _
  obtain ⟨x, K, _, _, φ, hx, hφX, hφinj, hφfin⟩ := h1 B hczB hczRes
  rcases h3 B x K φ hφX hφinj hφfin with ⟨C, _, _, hreg⟩ | ⟨d, m, n, ν₀, F, y, hy, hynz, hno⟩
  · exact h4 B C x hx hreg
  · obtain ⟨p, hp, kp, _, _, yp, hyp, hypnz⟩ := h2 K d m n ν₀ F y hy hynz
    exact (hypnz (hno p hp kp yp hyp)).elim

end OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1_H2_R1
