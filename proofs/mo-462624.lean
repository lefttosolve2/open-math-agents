import OMAStatements.S_mo_462624
import Mathlib.Tactic

-- Problem: pre-symplectic matrices (MathOverflow 462624)
-- Credit: @yhay81
-- Mᵀ Ω M = [[0, 0, -aᵀ], [0, 0, -I], [a, I, B - Bᵀ]].

namespace OMA.P462624

open OMA.S_mo_462624

theorem prod_eq (n : ℕ) (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    (M n a B).transpose * Ω n * M n a B =
      Matrix.fromBlocks 0 (Matrix.of fun _ j => Sum.elim 0 (fun k => -a k) j)
        (Matrix.of fun i _ => Sum.elim 0 a i)
        (Matrix.fromBlocks 0 (-1) 1 (B - B.transpose)) := by
  ext i j
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp [M, Ω, Matrix.mul_apply, Matrix.fromBlocks, Matrix.one_apply, Fintype.sum_sum_type, sub_eq_add_neg]

end OMA.P462624

open OMA.P462624 OMA.S_mo_462624 in
theorem OMA.solution : type_of% @OMA.S_mo_462624.main := by
  intro n a B
  rw [prod_eq]
  unfold Ω
  constructor
  · intro h
    rw [Matrix.fromBlocks_inj] at h
    obtain ⟨_, _, h3, h4⟩ := h
    rw [Matrix.fromBlocks_inj] at h4
    obtain ⟨_, _, _, h5⟩ := h4
    constructor
    · funext k
      have := congrFun (congrFun h3 (Sum.inr k)) ()
      simpa using this
    · ext i j
      have := congrFun (congrFun h5 j) i
      simp at this
      simp only [Matrix.transpose_apply]
      linarith
  · rintro ⟨rfl, hB⟩
    rw [hB, sub_self]
    congr 1
    · ext i j; rcases j with j | j <;> simp
    · ext i j; rcases i with i | i <;> simp
