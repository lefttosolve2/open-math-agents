import OMAStatements.S_arxiv_2502_00624
import Mathlib

open Matrix

theorem OMA.powz {K : Type} [Field K] {m : ℕ} (L : Matrix (Fin m) (Fin m) K) (hL : ∀ i j, i ≤ j → L i j = 0) : ∀ k : ℕ, ∀ i j : Fin m, i.val < j.val + k → (L ^ k) i j = 0 := by
  intro k; induction k with
  | zero => intro i j h; simp [Matrix.one_apply_ne (Fin.ne_of_lt h)]
  | succ k ih =>
    intro i j h
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : j < l
    · rw [ih i l (by omega), zero_mul]
    · rw [hL l j (not_lt.mp hl), mul_zero]

theorem OMA.nil {K : Type} [Field K] {m : ℕ} (L : Matrix (Fin m) (Fin m) K) (hL : ∀ i j, i ≤ j → L i j = 0) : L ^ m = 0 := by
  ext i j; exact OMA.powz L hL m i j (by omega)

theorem OMA.geo {K : Type} [Field K] {m : ℕ} (N : Matrix (Fin m) (Fin m) K) (hN : N ^ m = 0) :
    (1 + N) * ∑ k ∈ Finset.range m, (-N) ^ k = 1 := by
  have h := mul_neg_geom_sum (-N) m
  rw [sub_neg_eq_add, neg_pow, hN, mul_zero, sub_zero] at h
  exact h

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_00624.main := by
  intro K _ m L d hL hd D
  have hDE : D * diagonal (fun i => (d i)⁻¹) = 1 := by
    simp only [D, diagonal_mul_diagonal]
    rw [← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hd i)
  have hDinv : D⁻¹ = diagonal (fun i => (d i)⁻¹) := Matrix.inv_eq_right_inv hDE
  refine ⟨Matrix.inv_eq_right_inv (OMA.geo L (OMA.nil L hL)), ?_⟩
  rw [hDinv]
  set E := diagonal (fun i => (d i)⁻¹) with hE
  have hN : ∀ i j, i ≤ j → (E * L) i j = 0 := by
    intro i j h; rw [hE, diagonal_mul, hL i j h, mul_zero]
  apply Matrix.inv_eq_right_inv
  have hsplit : D + L = D * (1 + E * L) := by
    rw [mul_add, mul_one, ← Matrix.mul_assoc, hDE, Matrix.one_mul]
  rw [hsplit, ← Matrix.mul_assoc, Matrix.mul_assoc D, OMA.geo _ (OMA.nil _ hN), Matrix.mul_one, hDE]
