import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3
-- Credit: @canneyi
--
-- The parent step is the arithmetic heart of the conjecture. For a weight-two cusp form f with the
-- coefficients of an elliptic curve E over ℚ, it asks for the order of vanishing a of L(f, s) at
-- s = 1 and says that the counts #(E(ℚ)/2ⁿE(ℚ)) · #Ш(E)[2ⁿ] eventually grow by exactly 2 ^ a.
-- This file separates the cases that are theorems from the case that is open.
--
-- First hypothesis: L(f, ·) is not the zero function. (True because the coefficient of index 1
--     is 1; kept as a step because it needs the Euler product of the registry L-series.)
-- Second hypothesis, analytic rank 0: if L(f, 1) ≠ 0, the counts are eventually constant.
--     A theorem: Kolyvagin (1989), which gives rank 0 and finite Ш(E); for curves with complex
--     multiplication the rank statement is Coates and Wiles (1977).
-- Third hypothesis, analytic rank 1: if L(f, 1) = 0 and L'(f, 1) ≠ 0, the counts eventually
--     double. A theorem: Gross and Zagier (1986) with Kolyvagin (1989), which give rank 1 and
--     finite Ш(E).
-- Fourth hypothesis, analytic rank at least 2: the same statement for a ≥ 2. Open. No curve of
--     analytic rank at least 2 is known to satisfy it.
--
-- Proof of the implication. L(f, ·) is entire. An entire function that is not the zero function
-- has a finite order of vanishing at every point, so there is a natural number a such that the
-- derivatives of order less than a vanish at 1 and the derivative of order a does not. The
-- hypothesis for a = 0, for a = 1 or for a ≥ 2 then gives the growth of the counts.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∃ z : ℂ, ModularForm.L (two_pos : (0 : ℤ) < 2) f z ≠ 0

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 →
    let D : ℕ → ℕ := fun n ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ M, ∀ n, M ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = D n * s n

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    let D : ℕ → ℕ := fun n ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ M, ∀ n, M ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 * (D n * s n)

def H4 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ a : ℕ, 2 ≤ a →
    (∀ j : ℕ, j < a → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
    iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    let D : ℕ → ℕ := fun n ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ M, ∀ n, M ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 ^ a * (D n * s n)

theorem exists_order_of_ne_zero {M : ℂ → ℂ} (hM : Differentiable ℂ M) {z : ℂ} (hz : M z ≠ 0) :
    ∃ a : ℕ, (∀ j : ℕ, j < a → iteratedDeriv j M 1 = 0) ∧ iteratedDeriv a M 1 ≠ 0 := by
  have hord : analyticOrderAt M 1 ≠ ⊤ := by
    intro htop
    have h0 := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero (1 : ℂ) fun w ↦ hM.analyticAt w).mp htop
    exact hz (congrFun h0 z)
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hord
  exact ⟨a, (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hM.analyticAt 1)).mp ha.symm⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 E hE N hN f hc
  have hdiff : Differentiable ℂ (ModularForm.L (two_pos : (0 : ℤ) < 2) f) :=
    CuspForm.differentiable_L _ f
  obtain ⟨z, hz⟩ := h1 E N f hc
  obtain ⟨a, hlow, hne⟩ := exists_order_of_ne_zero hdiff hz
  intro D s
  rcases Nat.lt_or_ge a 2 with ha | ha
  · interval_cases a
    · obtain ⟨M, hM⟩ := h2 E N f hc (by simpa using hne)
      refine ⟨0, hlow, hne, M, fun n hn ↦ ⟨(hM n hn).1, ?_⟩⟩
      rw [pow_zero, one_mul]
      exact (hM n hn).2
    · obtain ⟨M, hM⟩ := h3 E N f hc (by simpa using hlow 0 Nat.one_pos) (by simpa using hne)
      refine ⟨1, hlow, hne, M, fun n hn ↦ ⟨(hM n hn).1, ?_⟩⟩
      rw [pow_one]
      exact (hM n hn).2
  · obtain ⟨M, hM⟩ := h4 E N f hc a ha hlow hne
    exact ⟨a, hlow, hne, M, hM⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1
