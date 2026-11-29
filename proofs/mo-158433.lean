import OMAStatements.S_mo_158433
import Mathlib

namespace OMA.Proof_mo_158433

open OMA.S_mo_158433

lemma main_disproof : ¬ (∀ (n : ℕ) (ω φ : Fin n → ℝ),
    (∀ j, ∀ q : ℤ, ω j ≠ q * Real.pi) →
    (∀ j k, j ≠ k → ∀ q : ℤ, ω j + ω k ≠ q * Real.pi ∧ ω j - ω k ≠ q * Real.pi) →
    (A ω φ).det ≠ 0) := by
  intro h
  let ω : Fin 1 → ℝ := fun _ => Real.pi / 2
  let φ : Fin 1 → ℝ := fun _ => -(Real.pi / 2)
  have h1 : ∀ j : Fin 1, ∀ q : ℤ, ω j ≠ (q : ℝ) * Real.pi := by
    intro _ q hEq
    dsimp [ω] at hEq
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hq : (q : ℝ) = 1 / 2 := by
      have : ((q : ℝ) - 1 / 2) * Real.pi = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · linarith
      · exact absurd h0 hpi
    have h2q : (2 * q : ℤ) = 1 := by
      exact_mod_cast (show ((2 * q : ℤ) : ℝ) = (1 : ℝ) by push_cast; linarith)
    omega
  have h2 : ∀ j k : Fin 1, j ≠ k →
      ∀ q : ℤ, ω j + ω k ≠ (q : ℝ) * Real.pi ∧ ω j - ω k ≠ (q : ℝ) * Real.pi := by
    intro j k hjk
    exact absurd (Subsingleton.elim j k) hjk
  have hdet : (A ω φ).det = 0 := by
    rw [Matrix.det_unique]
    simp [A, ω, φ]
  exact h 1 ω φ h1 h2 hdet

end OMA.Proof_mo_158433

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158433.main) :=
  OMA.Proof_mo_158433.main_disproof
