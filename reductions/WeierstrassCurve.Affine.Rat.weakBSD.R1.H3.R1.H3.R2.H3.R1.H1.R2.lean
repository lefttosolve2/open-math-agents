import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R1.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R1.H1
-- Credit: @LiJiaHua1024

/-!
Decomposes the 2-primary Selmer parity theorem into three separate components:
- `H1`: the Mordell-Weil 2-descent quotient `E(ℚ) / U` has cardinality a power of 2 (from Mordell-Weil).
- `H2`: the 2-torsion of the 2-divisible subgroup of `Sha(E/ℚ)` has cardinality a power of 2
  (from finiteness of the 2-Selmer group).
- `H3`: given these two 2-primary exponents `r₁` and `r₂`, the central vanishing order `a` of
  `L(f, s)` at `s = 1` satisfies `a % 2 = (r₁ + r₂) % 2` (Dokchitser-Dokchitser parity).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1_H1_R2

/-- The Mordell-Weil 2-descent quotient `E(ℚ) / (2E(ℚ) + E(ℚ)[2^∞])` has cardinality a power of 2. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).«ker»
    ∃ r₁ : ℕ, Nat.card (E.Point ⧸ U) = 2 ^ r₁

/-- The 2-torsion inside the 2-divisible subgroup of `Sha(E/ℚ)` has cardinality a power of 2. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).«ker» ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    ∃ r₂ : ℕ, Nat.card V = 2 ^ r₂

/-- Given the 2-primary Mordell-Weil and divisible-Sha exponents `r₁` and `r₂`, the analytic
vanishing order `a` at `s = 1` has the same parity as `r₁ + r₂`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.«qExpansion» 1 f).«coeff» n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).«ker»
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).«ker» ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    ∀ r₁ r₂ : ℕ,
      Nat.card (E.Point ⧸ U) = 2 ^ r₁ →
      Nat.card V = 2 ^ r₂ →
      ∀ a : ℕ, analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = a →
        a % 2 = (r₁ + r₂) % 2

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1.H1 := by
  intro h1 h2 h3 E _ N _ f hmatch U V M
  have h1' : ∃ r₁ : ℕ, Nat.card (E.Point ⧸ U) = 2 ^ r₁ := h1 E
  obtain ⟨r₁, hr₁⟩ := h1'
  have h2' : ∃ r₂ : ℕ, Nat.card V = 2 ^ r₂ := h2 E
  obtain ⟨r₂, hr₂⟩ := h2'
  refine ⟨r₁ + r₂, ?_, ?_⟩
  · change Nat.card (E.Point ⧸ U) * Nat.card V = 2 ^ (r₁ + r₂)
    rw [hr₁, hr₂, ← pow_add]
  · intro a ha
    exact h3 E N f hmatch r₁ r₂ hr₁ hr₂ a ha

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1_H1_R2
