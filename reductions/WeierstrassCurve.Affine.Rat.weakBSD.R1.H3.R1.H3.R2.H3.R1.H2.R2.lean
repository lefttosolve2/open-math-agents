import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits the two-sided factor-three Mellin doubling-ratio window along `t -> 0+`
into two independent one-sided analytic bounds:
- `H1`: an eventual lower bound `(M : ℝ) ≤ 3 * R` near `0+` (corresponding to
  upper-bounding the 2-Selmer descent factor by the central vanishing rate).
- `H2`: a cofinal (frequent) upper bound `R ≤ 3 * (M : ℝ)` along arbitrarily
  small positive displacements (corresponding to lower-bounding the descent
  factor by the central vanishing rate).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1_H2_R2

open Complex Filter Topology

/-- Eventual lower bound on the Mellin doubling ratio near `0+`. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.«Point») 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.«Point») (2 ^ n)).«ker»
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).«ker» ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    let M := Nat.card (E.«Point» ⧸ U) * Nat.card V
    let A := mellin (fun y : ℝ ↦ f (UpperHalfPlane.ofComplex (I * y)))
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      let R := ‖A (1 + 2 * (t : ℂ)) / A (1 + (t : ℂ))‖
      (M : ℝ) ≤ 3 * R

/-- Cofinal upper bound on the Mellin doubling ratio along arbitrarily small positive displacements. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.«Point») 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.«Point») (2 ^ n)).«ker»
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).«ker» ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    let M := Nat.card (E.«Point» ⧸ U) * Nat.card V
    let A := mellin (fun y : ℝ ↦ f (UpperHalfPlane.ofComplex (I * y)))
    ∃ᶠ t : ℝ in 𝓝[>] 0,
      let R := ‖A (1 + 2 * (t : ℂ)) / A (1 + (t : ℂ))‖
      R ≤ 3 * (M : ℝ)

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1.H2 := by
  intro hlo hhi E _ N _ f hmatch
  exact Filter.Frequently.mono
    (Filter.Frequently.and_eventually (hhi E N f hmatch) (hlo E N f hmatch))
    fun _ ht => ⟨ht.2, ht.1⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1_H2_R2
