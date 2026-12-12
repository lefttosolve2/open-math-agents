import OMAReductions.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1
import Mathlib

-- Equal-characteristic p balanced big Cohen-Macaulay modules: 3-stage reduction
-- Reference: google-deepmind/formal-papers (PaperLib.RingTheory.BigCohenMacaulay)
-- Credit: @Oceanswave

/-!
# Equal-Characteristic p Balanced Big Cohen-Macaulay Modules: 3-Stage Reduction

We decompose `OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1.H1`
(Hochster 1975, Theorem 4.2) into three independent stages:

1. `H1`: Equal-characteristic Cohen structure theorem for complete Noetherian local domains
   of prime characteristic `p`, yielding a system of parameters `x` and a finite injective
   ring homomorphism `MvPowerSeries (Fin x.length) K ->+* B` sending `X i` to `x[i]`.
2. `H2`: Hochster's modification-algebra and Frobenius non-collapse theorem, constructing a
   `B`-algebra `C` on which `x` is a regular sequence.
3. `H3`: The Bartijn-Strooker theorem, producing a balanced big Cohen-Macaulay `B`-module
   from any `B`-algebra `C` on which a system of parameters `x` is regular.
-/

namespace OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1_H1_R1

open IsLocalRing Module

/-- Equal-characteristic `p` Cohen structure theorem with a system of parameters: every
complete Noetherian local domain `B` of prime characteristic `p` admits a system of
parameters `x`, a field `K`, and a finite injective homomorphism
`MvPowerSeries (Fin x.length) K ->+* B` mapping `X i` to `x[i]`. -/
def H1 : Prop :=
  ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [IsLocalRing B] [IsDomain B]
    [IsAdicComplete (maximalIdeal B) B] (p : ℕ),
    p.Prime → CharP B p →
    ∃ (x : List B) (K : Type) (_ : Field K) (φ : MvPowerSeries (Fin x.length) K →+* B),
      IsSystemOfParameters B x ∧
      (∀ i : Fin x.length, φ (MvPowerSeries.X i) = x[i]) ∧
      Function.Injective φ ∧
      RingHom.Finite φ

/-- Hochster's modification-algebra and Frobenius theorem: given a domain `B` of prime
characteristic `p` and a finite injective homomorphism `MvPowerSeries (Fin x.length) K ->+* B`
mapping `X i` to `x[i]`, there exists a `B`-algebra `C` on which `x` is regular. -/
def H2 : Prop :=
  ∀ (B : Type) [CommRing B] [IsDomain B] (p : ℕ),
    p.Prime → CharP B p →
    ∀ (x : List B) (K : Type) [Field K] (φ : MvPowerSeries (Fin x.length) K →+* B),
      (∀ i : Fin x.length, φ (MvPowerSeries.X i) = x[i]) →
      Function.Injective φ →
      RingHom.Finite φ →
      ∃ (C : Type) (_ : CommRing C) (_ : Algebra B C),
        RingTheory.Sequence.IsRegular C x

/-- Bartijn-Strooker theorem: if a system of parameters `x` of a Noetherian local ring `B`
is a regular sequence on a `B`-algebra `C`, then `B` admits a balanced big Cohen-Macaulay
module `W`. -/
def H3 : Prop :=
  ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    (C : Type) [CommRing C] [Algebra B C] (x : List B),
    IsSystemOfParameters B x →
    RingTheory.Sequence.IsRegular C x →
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module B W),
      IsBalancedBigCohenMacaulay B W

theorem main : H1 → H2 → H3 →
    OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1.H1 := by
  intro h1 h2 h3 B _ _ _ _ _ p hp hchar _
  obtain ⟨x, K, _, φ, hx, hφX, hφinj, hφfin⟩ := h1 B p hp hchar
  obtain ⟨C, _, _, hreg⟩ := h2 B p hp hchar x K φ hφX hφinj hφfin
  exact h3 B C x hx hreg

end OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1_H1_R1
