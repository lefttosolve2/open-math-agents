import OMAStatements.S_mo_279602
import Mathlib

/-!
# Proof of MO 279602: Sharp uniform bound for a harmonic-exponent sum

For `‖z‖ = 1` and real exponent `H n`, `‖z ^ (H n : ℂ)‖ = ‖z‖ ^ (H n) = 1` (since `H n` is real
and `z ≠ 0`), so the triangle inequality gives `‖S N z‖ ≤ N`, with equality at `z = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_279602.main := by
  intro N
  constructor
  · intro z hz
    have hz0 : z ≠ 0 := by
      intro h0
      simp [h0] at hz
    have hnorm : ∀ n : ℕ, ‖z ^ (OMA.S_mo_279602.H n : ℂ)‖ = 1 := by
      intro n
      rw [Complex.cpow_def_of_ne_zero hz0, Complex.norm_exp]
      simp [Complex.log_re, hz]
    calc
      ‖OMA.S_mo_279602.S N z‖ = ‖∑ n ∈ Finset.Icc 1 N, z ^ (OMA.S_mo_279602.H n : ℂ)‖ := rfl
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖z ^ (OMA.S_mo_279602.H n : ℂ)‖ := norm_sum_le _ _
      _ = ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => hnorm n
      _ = N := by simp [Nat.card_Icc]
  · have hS1 : OMA.S_mo_279602.S N 1 = (N : ℂ) := by
      dsimp [OMA.S_mo_279602.S]
      simp [Nat.card_Icc]
    rw [hS1, Complex.norm_natCast]
