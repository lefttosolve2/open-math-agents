import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2
import Mathlib

-- Reduction WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2_H1_R2
-- Credit: @LiJiaHua1024

/-!
Splits the asymptotic 2-primary Selmer growth `D (n + 1) * s (n + 1) = 2 ^ a * (D n * s n)`
for minimal short-Weierstrass models without rational 2-torsion into two independent inputs:
- `H1`: eventual 2-power Mordell-Weil quotient growth `D (n + 1) = 2 ^ a * D n` matching
  the analytic vanishing order `a`.
- `H2`: eventual stabilization `s (n + 1) = s n` of the `2 ^ n`-torsion subgroup of the
  Tate-Shafarevich group (equivalently finiteness of the 2-primary Tate-Shafarevich group).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2_H1_R2

/-- Eventual dyadic growth of the Mordell-Weil quotient matches the analytic vanishing order. -/
def H1 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    (∀ r : ℤ, r ^ 3 + A * r + B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, A, B⟩
    ∀ (N : ℕ) [NeZero N]
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2)
      (a : ℕ),
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)) →
      (∀ j : ℕ, j < a → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      let D : ℕ → ℕ := fun n ↦
        Nat.card (W.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : W.Point →+ W.Point).range)
      ∃ M, ∀ n, M ≤ n → D n ≠ 0 ∧ D (n + 1) = 2 ^ a * D n

/-- Eventual stabilization of the 2-primary torsion size in the Tate-Shafarevich group. -/
def H2 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    (∀ r : ℤ, r ^ 3 + A * r + B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, A, B⟩
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : W.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ M, ∀ n, M ≤ n → s n ≠ 0 ∧ s (n + 1) = s n

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2.H1 := by
  intro h1 h2 A B hΔ hmin h2tor W N _ f a hf hvan hne D s
  obtain ⟨M1, hM1⟩ := h1 A B hΔ hmin h2tor N f a hf hvan hne
  obtain ⟨M2, hM2⟩ := h2 A B hΔ hmin h2tor
  refine ⟨max M1 M2, fun n hn ↦ ?_⟩
  obtain ⟨hDn, hDsucc⟩ := hM1 n (le_trans (le_max_left M1 M2) hn)
  obtain ⟨hsn, hssucc⟩ := hM2 n (le_trans (le_max_right M1 M2) hn)
  refine ⟨mul_ne_zero hDn hsn, ?_⟩
  exact (congrArg₂ (· * ·) hDsucc hssucc).trans (mul_assoc _ _ _)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2_H1_R2
