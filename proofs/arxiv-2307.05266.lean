import OMAStatements.S_arxiv_2307_05266
import Mathlib

open OMA.S_arxiv_2307_05266 Matrix
open scoped Matrix

private lemma dotProduct_self_eq_zero_iff {ι : Type} [Fintype ι] (x : ι → ℝ) :
    x ⬝ᵥ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hsum : ∑ j : ι, x j * x j = 0 := h
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (x j))).mp hsum i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hterm
  · rintro rfl; simp

private lemma dotProduct_self_nonneg {ι : Type} [Fintype ι] (x : ι → ℝ) :
    0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma dotProduct_transpose_mulVec' {α β : Type} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (x : β → ℝ) (y : α → ℝ) :
    x ⬝ᵥ Mᵀ *ᵥ y = (M *ᵥ x) ⬝ᵥ y := by
  calc x ⬝ᵥ Mᵀ *ᵥ y = x ᵥ* Mᵀ ⬝ᵥ y := Matrix.dotProduct_mulVec x Mᵀ y
    _ = (Mᵀᵀ *ᵥ x) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
    _ = (M *ᵥ x) ⬝ᵥ y := by rw [Matrix.transpose_transpose]

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_05266.main := by
  intro P V Q _ _ _ _ B C wall hBC p u lam hp hlam hL hBu
  have hCB : C * Bᵀ = 0 := by
    have := congrArg Matrix.transpose hBC
    simpa [Matrix.transpose_mul] using this
  have henergy : (C *ᵥ u) ⬝ᵥ (C *ᵥ u) + (diagonal wall *ᵥ u) ⬝ᵥ (diagonal wall *ᵥ u) =
      lam * (1 - lam) * (p ⬝ᵥ p) := by
    have hdot := congrArg (fun v => u ⬝ᵥ v) hL
    unfold velocityLaplacian at hdot
    simp only [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
               dotProduct_transpose_mulVec'] at hdot
    simp only [hBu, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hdot
    linarith
  have hCnn : 0 ≤ (C *ᵥ u) ⬝ᵥ (C *ᵥ u) := dotProduct_self_nonneg _
  have hDnn : 0 ≤ (diagonal wall *ᵥ u) ⬝ᵥ (diagonal wall *ᵥ u) := dotProduct_self_nonneg _
  have hp_pos : 0 < p ⬝ᵥ p :=
    lt_of_le_of_ne (dotProduct_self_nonneg p) (Ne.symm (mt (dotProduct_self_eq_zero_iff p).mp hp))
  constructor
  · intro h1
    rw [h1] at henergy
    have hD0 : (diagonal wall *ᵥ u) ⬝ᵥ (diagonal wall *ᵥ u) = 0 := by linarith
    exact (dotProduct_self_eq_zero_iff _).mp hD0
  · intro hD
    have hCL := congrArg (fun v => C *ᵥ v) hL
    unfold velocityLaplacian at hCL
    simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec] at hCL
    have h1 : (C * (Bᵀ * B)) *ᵥ u = 0 := by rw [← Matrix.mul_assoc, hCB, Matrix.zero_mul, Matrix.zero_mulVec]
    have h2 : (C * Bᵀ) *ᵥ p = 0 := by rw [hCB, Matrix.zero_mulVec]
    have h3 : (C * ((diagonal wall)ᵀ * diagonal wall)) *ᵥ u = 0 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hD, Matrix.mulVec_zero, Matrix.mulVec_zero]
    rw [h1, h2, h3, zero_add, add_zero] at hCL
    have hCC : ((Cᵀ * C) *ᵥ u) ⬝ᵥ ((Cᵀ * C) *ᵥ u) = 0 := by
      calc ((Cᵀ * C) *ᵥ u) ⬝ᵥ ((Cᵀ * C) *ᵥ u)
          = ((Cᵀ * C) *ᵥ u) ⬝ᵥ (Cᵀ *ᵥ (C *ᵥ u)) := by rw [← Matrix.mulVec_mulVec]
        _ = (C *ᵥ ((Cᵀ * C) *ᵥ u)) ⬝ᵥ (C *ᵥ u) := dotProduct_transpose_mulVec' C _ _
        _ = ((C * (Cᵀ * C)) *ᵥ u) ⬝ᵥ (C *ᵥ u) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hCL, zero_dotProduct]
    have hCTC0 : (Cᵀ * C) *ᵥ u = 0 := (dotProduct_self_eq_zero_iff _).mp hCC
    have hCu0 : (C *ᵥ u) ⬝ᵥ (C *ᵥ u) = 0 := by
      have := congrArg (fun v => u ⬝ᵥ v) hCTC0
      simpa [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec'] using this
    rw [hCu0, hD, dotProduct_zero, add_zero] at henergy
    have hprod : lam * (1 - lam) * (p ⬝ᵥ p) = 0 := henergy.symm
    have h1m : lam * (1 - lam) = 0 := (mul_eq_zero.mp hprod).resolve_right hp_pos.ne'
    have : 1 - lam = 0 := (mul_eq_zero.mp h1m).resolve_left hlam
    linarith
