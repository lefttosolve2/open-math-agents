import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H2.R1.H2.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R2.H2.R1.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits modularity of periodic weighted Gaussian theta series of modulus `m` (`0 < m`, `4 ∣ m`)
into three disjoint conductor regimes by 2-adic valuation and odd-factor structure:
- `H1`: `m = 4` (base level `N = 64` for the primitive `j = 1728` Gaussian lattice).
- `H2`: `4 < m` and `8 ∣ m` (higher 2-power twisting, `v_2(m) ≥ 3`).
- `H3`: `4 < m` and `¬ 8 ∣ m` (exact 2-valuation `v_2(m) = 2` with nontrivial odd modulus factor).
-/

open scoped BigOperators MatrixGroups CongruenceSubgroup

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H2_R1_H2_R1

/-- Base level `m = 4` (`N = 64`): modularity of the primitive weighted Gaussian theta series. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → 4 ∣ m → m = 4 → ∀ w : ZMod m → ZMod m → ℂ,
    (∀ d : ℤ, IsCoprime d (m : ℤ) → ∀ x y : ZMod m,
      w ((d : ZMod m) * x) ((d : ZMod m) * y) = (ZMod.χ₄ (d : ZMod 4) : ℂ) * w x y) →
    let b : ℕ → ℂ := fun n ↦ (1 / 4 : ℂ) * ∑' xy : ℤ × ℤ,
      if xy.1 ^ 2 + xy.2 ^ 2 = (n : ℤ) then
        w (xy.1 : ZMod m) (xy.2 : ZMod m) * ((xy.1 : ℂ) + Complex.I * (xy.2 : ℂ)) else 0
    ∃ f : CuspForm (CongruenceSubgroup.Gamma0 (4 * m ^ 2)) 2,
      ∀ τ : UpperHalfPlane,
        HasSum (fun n : ℕ ↦ b n • Function.Periodic.qParam 1 (τ : ℂ) ^ n) (f τ)

/-- Higher 2-power modulus (`4 < m`, `8 ∣ m`): modularity of wild 2-adic twisted Gaussian theta series. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → 4 ∣ m → 4 < m → 8 ∣ m → ∀ w : ZMod m → ZMod m → ℂ,
    (∀ d : ℤ, IsCoprime d (m : ℤ) → ∀ x y : ZMod m,
      w ((d : ZMod m) * x) ((d : ZMod m) * y) = (ZMod.χ₄ (d : ZMod 4) : ℂ) * w x y) →
    let b : ℕ → ℂ := fun n ↦ (1 / 4 : ℂ) * ∑' xy : ℤ × ℤ,
      if xy.1 ^ 2 + xy.2 ^ 2 = (n : ℤ) then
        w (xy.1 : ZMod m) (xy.2 : ZMod m) * ((xy.1 : ℂ) + Complex.I * (xy.2 : ℂ)) else 0
    ∃ f : CuspForm (CongruenceSubgroup.Gamma0 (4 * m ^ 2)) 2,
      ∀ τ : UpperHalfPlane,
        HasSum (fun n : ℕ ↦ b n • Function.Periodic.qParam 1 (τ : ℂ) ^ n) (f τ)

/-- Odd-twisted modulus (`4 < m`, `¬ 8 ∣ m`): modularity of Gaussian theta series with odd conductor factor. -/
def H3 : Prop := ∀ m : ℕ, 0 < m → 4 ∣ m → 4 < m → ¬ 8 ∣ m → ∀ w : ZMod m → ZMod m → ℂ,
    (∀ d : ℤ, IsCoprime d (m : ℤ) → ∀ x y : ZMod m,
      w ((d : ZMod m) * x) ((d : ZMod m) * y) = (ZMod.χ₄ (d : ZMod 4) : ℂ) * w x y) →
    let b : ℕ → ℂ := fun n ↦ (1 / 4 : ℂ) * ∑' xy : ℤ × ℤ,
      if xy.1 ^ 2 + xy.2 ^ 2 = (n : ℤ) then
        w (xy.1 : ZMod m) (xy.2 : ZMod m) * ((xy.1 : ℂ) + Complex.I * (xy.2 : ℂ)) else 0
    ∃ f : CuspForm (CongruenceSubgroup.Gamma0 (4 * m ^ 2)) 2,
      ∀ τ : UpperHalfPlane,
        HasSum (fun n : ℕ ↦ b n • Function.Periodic.qParam 1 (τ : ℂ) ^ n) (f τ)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 m hm h4 w hw
  by_cases hm4 : m = 4
  · exact h1 m hm h4 hm4 w hw
  · have hm_gt : 4 < m := by
      rcases h4 with ⟨k, rfl⟩
      omega
    by_cases h8 : 8 ∣ m
    · exact h2 m hm h4 hm_gt h8 w hw
    · exact h3 m hm h4 hm_gt h8 w hw

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R2_H2_R1_H2_R1_H2_R1
