import OMAStatements.S_mo_84505
import Mathlib

/-!
# Proof of MathOverflow 84505

We prove that the region of matrices with strictly negative entries satisfying
strict 2x2 minor inequalities is path-connected whenever it is nonempty.
The continuous map sending B to the matrix with entries -exp (B i j) maps
the convex set of matrices satisfying the corresponding linear inequalities
onto the region. Since a nonempty convex set in a real topological vector space
is path-connected, its continuous image is path-connected as well.
-/

open OMA.S_mo_84505

theorem OMA.solution : type_of% @OMA.S_mo_84505.main := by
  intro n k a b c d hne
  let Φ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun B i j => -Real.exp (B i j)
  let S : Set (Matrix (Fin n) (Fin n) ℝ) :=
    {B | ∀ s, B (a s) (c s) + B (b s) (d s) < B (a s) (d s) + B (b s) (c s)}
  have hΦ_cont : Continuous Φ := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact (Real.continuous_exp.comp ((continuous_apply j).comp (continuous_apply i))).neg
  have hS_conv : Convex ℝ S := by
    intro B₁ hB₁ B₂ hB₂ u v hu hv huv s
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 := hB₁ s
    have h2 := hB₂ s
    rcases hu.eq_or_lt with rfl | hu'
    · have hv' : v = 1 := by linarith
      subst hv'
      linarith
    · nlinarith
  have hΦ_img : Φ '' S = region a b c d := by
    ext A
    constructor
    · rintro ⟨B, hB, rfl⟩
      refine ⟨fun i j => neg_lt_zero.mpr (Real.exp_pos (B i j)), fun s => ?_⟩
      change (-Real.exp (B (a s) (c s))) * (-Real.exp (B (b s) (d s))) <
        (-Real.exp (B (a s) (d s))) * (-Real.exp (B (b s) (c s)))
      rw [neg_mul_neg, neg_mul_neg, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_lt_exp.mpr (hB s)
    · rintro ⟨hneg, hminor⟩
      refine ⟨fun i j => Real.log (-A i j), fun s => ?_, ?_⟩
      · have hpos : ∀ i j, 0 < -A i j := fun i j => neg_pos.mpr (hneg i j)
        apply Real.exp_lt_exp.mp
        rw [Real.exp_add, Real.exp_add,
          Real.exp_log (hpos (a s) (c s)), Real.exp_log (hpos (b s) (d s)),
          Real.exp_log (hpos (a s) (d s)), Real.exp_log (hpos (b s) (c s)),
          neg_mul_neg, neg_mul_neg]
        exact hminor s
      · ext i j
        change -Real.exp (Real.log (-A i j)) = A i j
        rw [Real.exp_log (neg_pos.mpr (hneg i j)), neg_neg]
  have hS_ne : S.Nonempty := by
    rw [← hΦ_img] at hne
    rcases hne with ⟨_, B, hB, rfl⟩
    exact ⟨B, hB⟩
  rw [← hΦ_img]
  exact (hS_conv.isPathConnected hS_ne).image hΦ_cont
