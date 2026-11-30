import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1

/-!
The upper-bound certificate of the descent growth splits into two independent
statements about the same family of short equations.

At level zero the antecedent already exceeds the analytic size, and the count
of liftable order-two classes can only drop as the depth grows. The requested
inequality therefore needs exactly two things: some depth at which at most one
class still lifts, and a two-descent quotient no larger than the analytic
order. Either statement without the other leaves the count above the analytic
size forever: a core that never drops keeps every level above level zero, and
a quotient above the analytic order already exceeds it at every depth.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1_H3_R1

/-- The liftable core: at some finite depth, at most one order-two class of
Sha still admits lifts all the way to that depth. -/
def H1 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    let S := W.tateShafarevich
    let T := fun n : ℕ ↦ (nsmulAddMonoidHom (α := S) 2).ker ⊓
      (nsmulAddMonoidHom (α := S) (2^n)).range
    ∃ n : ℕ, Nat.card (T n) ≤ 1

/-- The two-descent quotient never exceeds the analytic order. -/
def H2 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    let q := Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range)
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d → q ≤ 2^d

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1.H3 := by
  intro h1 h2 A B hdisc hprim hroot W S q T L d hL hord hant
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Nat.card (T n) ≤ 1 := h1 A B hdisc hprim hroot
  have hq : q ≤ 2 ^ d := h2 A B hdisc hprim hroot L d hL hord
  refine ⟨n, ?_⟩
  calc q * Nat.card (T n) ≤ q * 1 := Nat.mul_le_mul le_rfl hn
    _ = q := Nat.mul_one q
    _ ≤ 2 ^ d := hq

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1_H3_R1
