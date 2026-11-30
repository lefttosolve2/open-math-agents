import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3
-- Credit: @meat-daemon-404

/-!
# Separation of continuation, 2-divisible Sha vanishing, and analytic-algebraic rank equality

Reduces `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3` to three independent components:

1. `H1` (Hasse-Weil continuation): every elliptic curve `E` over `ℚ` admits a meromorphic
   continuation `L` of its Hasse-Weil L-series.
2. `H2` (No nontrivial 2-divisible Sha[2]): no nonzero 2-torsion element of `E.tateShafarevich`
   is divisible by every power of 2.
3. `H3` (Analytic-algebraic rank equality): for any meromorphic continuation `L` of `E`,
   `meromorphicOrderAt L 1 = Module.finrank ℤ E.Point`.

In `main` we show unconditionally that `H2` forces the 2-divisible 2-torsion subgroup `V`
to be a singleton (`Nat.card V = 1`, hence `Nat.log 2 (Nat.card V) = 0`), collapsing the
combined order formula to `Module.finrank ℤ E.Point`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1

/-- Hasse-Weil meromorphic continuation over `ℚ`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

/-- Triviality of the infinitely 2-divisible part of `Sha[2]`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∀ x : E.tateShafarevich, (2 : ℕ) • x = 0 →
      (∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x) → x = 0

/-- Equality of analytic rank at `s = 1` and Mordell-Weil rank for any meromorphic continuation. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
      meromorphicOrderAt L 1 = (Module.finrank ℤ E.Point : WithTop ℤ)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2.H3 := by
  intro hcont hdiv hrank E hE
  obtain ⟨L, hL⟩ := @hcont E hE
  let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
  have hsub : Subsingleton V := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => by
    have ha0 : a = 0 := @hdiv E hE a ha.1 ha.2
    have hb0 : b = 0 := @hdiv E hE b hb.1 hb.2
    exact Subtype.ext (ha0.trans hb0.symm)⟩
  have hne : Nonempty V := ⟨⟨0, smul_zero 2, fun j => ⟨0, smul_zero (2 ^ j)⟩⟩⟩
  have hcard : Nat.card V = 1 := Nat.card_unique
  refine ⟨L, hL, ?_⟩
  have hlog : Nat.log 2 (Nat.card V) = 0 := by rw [hcard]; exact Nat.log_one_right 2
  have hord := @hrank E hE L hL
  change meromorphicOrderAt L 1 = ((Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) : ℕ) : WithTop ℤ)
  rw [hlog, add_zero]
  exact hord

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R1
