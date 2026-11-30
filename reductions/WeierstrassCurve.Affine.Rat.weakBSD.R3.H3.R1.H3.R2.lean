import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R1.H3.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R1.H3
-- Credit: @LiJiaHua1024

/-!
# Splitting the rank-one quotient-cardinality step via Mordell–Weil, Gross–Zagier, and Kolyvagin

Splits `WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R1.H3` into three independent
classical components:

* `H1`: Mordell–Weil finite generation of `E(ℚ)` (`Module.Finite ℤ E.Point`).
* `H2`: Gross–Zagier lower bound: a simple central zero `L(E, 1) = 0`, `L'(E, 1) ≠ 0`
  implies `1 ≤ Module.finrank ℤ E.Point`.
* `H3`: Kolyvagin upper bound: a simple central zero `L(E, 1) = 0`, `L'(E, 1) ≠ 0`
  implies `Module.finrank ℤ E.Point ≤ 1`.

In `main`, `card_quotient_nsmul_eq` from the parent reduction at modulus `m = 2`
converts `Module.finrank ℤ E.Point = 1` directly into the target sandwich
`2 * |E[2]| ≤ |E / 2E| < 4 * |E[2]|`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1_H3_R2

/-- Mordell–Weil theorem over `ℚ`: `E(ℚ)` is a finitely generated abelian group. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point

/-- Gross–Zagier lower bound: a simple central zero of the analytic Hasse–Weil
L-function forces algebraic rank at least `1`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L → L 1 = 0 → deriv L 1 ≠ 0 →
    1 ≤ Module.finrank ℤ E.Point

/-- Kolyvagin upper bound: a simple central zero of the analytic Hasse–Weil
L-function forces algebraic rank at most `1`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L → L 1 = 0 → deriv L 1 ≠ 0 →
    Module.finrank ℤ E.Point ≤ 1

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1.H3 := by
  intro hmw hgz hkol E _ L hL hval0 hder_ne
  haveI : Module.Finite ℤ E.Point := hmw E
  have hge : 1 ≤ Module.finrank ℤ E.Point := hgz E L hL hval0 hder_ne
  have hle : Module.finrank ℤ E.Point ≤ 1 := hkol E L hL hval0 hder_ne
  have hrank : Module.finrank ℤ E.Point = 1 := by omega
  have hm0 : (0 : ℕ) < 2 := by omega
  have hcard :
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom 2 : E.Point →+ E.Point).range) =
        2 ^ Module.finrank ℤ E.Point * Nat.card {P : E.Point // 2 • P = 0} :=
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1.card_quotient_nsmul_eq hm0
  have hfin_tor : Finite {P : E.Point // 2 • P = 0} := by
    have : Finite (Submodule.torsion ℤ E.Point) :=
      Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
    refine Finite.«of_injective»
      (f := fun P : {P : E.Point // 2 • P = 0} ↦
        (⟨P.1, by
          rw [Submodule.mem_torsion_iff]
          refine ⟨⟨(2 : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.«natCast_ne_zero».mpr hm0.«ne'»)⟩, ?_⟩
          change (2 : ℤ) • P.1 = 0
          rw [natCast_zsmul]
          exact P.2⟩ : Submodule.torsion ℤ E.Point))
      fun a b hab ↦ Subtype.ext (by simpa using congrArg (fun x : Submodule.torsion ℤ E.Point ↦ (x : E.Point)) hab)
  have hpos_tor : 0 < Nat.card {P : E.Point // 2 • P = 0} := by
    have : Nonempty {P : E.Point // 2 • P = 0} := ⟨⟨0, nsmul_zero 2⟩⟩
    exact Nat.card_pos
  refine ⟨2, by omega, ?_, ?_⟩
  · rw [hcard, hrank, pow_one]
    exact le_rfl
  · rw [hcard, hrank, pow_one]
    have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
    rw [h4]
    omega

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R1_H3_R2
