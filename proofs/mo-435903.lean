import OMAStatements.S_mo_435903

/-!
# Proof of MathOverflow 435903

We construct an explicit counterexample showing that the least-squares matrix objective
`∑ i, ‖X * A i * Y - B i‖_F^2` with diagonal matrices `A i` need not attain its infimum.

Taking `m = r = s = 3` and `n = 2` with `A 0 = diag(1, 0, 1)`, `A 1 = diag(0, 1, 1)`,
`B 0 = E_{01} + E_{10}`, and `B 1 = E_{02} + E_{20}`:
1. No pair `(X, Y)` achieves zero loss: comparing `2×2` minors of the rank-`≤ 1` matrices
   `B 0 - u ⊗ v` and `B 1 - u ⊗ v` (where `u`, `v` are the 3rd column of `X` and 3rd row of `Y`)
   forces `u 2 * v 0 = 0`, `u 0 * v 2 = 0`, and `u 0 * v 2 + u 2 * v 0 = 1`, contradiction.
2. Yet a 1-parameter family `(X K, Y K)` with `K > 0` achieves `loss A B (X K) (Y K) = 6 / K^2`,
   which can be made strictly smaller than any positive loss by choosing `K = 1 + 6 / loss A B X Y`.
-/

namespace OMA.S_mo_435903_proof

open scoped BigOperators
open OMA.S_mo_435903

private def diag3 (d : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j k => if j = k then d j else 0

private def A : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => diag3 fun k => if k = 1 then 0 else 1
  | 1 => diag3 fun k => if k = 0 then 0 else 1

private def B0 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j k => if (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) then 1 else 0

private def B1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j k => if (j = 0 ∧ k = 2) ∨ (j = 2 ∧ k = 0) then 1 else 0

private def B : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => B0
  | 1 => B1

private lemma A_diag (i : Fin 2) (j k : Fin 3) (hjk : j ≠ k) : A i j k = 0 := by
  fin_cases i <;> simp [A, diag3, hjk]

private def Xparam (K : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j r =>
    match r with
    | 0 => if j = 0 then -K else if j = 2 then -1 else 0
    | 1 => if j = 0 then -K else if j = 1 then -1 else 0
    | 2 => if j = 0 then K else 1

private noncomputable def Yparam (K : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r k =>
    match r with
    | 0 => if k = 0 then 1 else if k = 2 then K⁻¹ else 0
    | 1 => if k = 0 then 1 else if k = 1 then K⁻¹ else 0
    | 2 => if k = 0 then 1 else K⁻¹

private lemma loss_Xparam_Yparam {K : ℝ} (hK : K ≠ 0) :
    loss A B (Xparam K) (Yparam K) = 6 / K ^ 2 := by
  simp only [loss, Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue,
    Matrix.sub_apply, Matrix.mul_apply]
  simp only [A, B, B0, B1, diag3, Xparam, Yparam, Matrix.of_apply]
  norm_num [Fin.ext_iff]
  field_simp [hK]
  ring

private lemma loss_nonneg (X Y : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ loss A B X Y := by
  unfold loss
  refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_
  exact sq_nonneg _

private lemma minor_identity (a b : Fin 3 → ℝ) (j₁ j₂ k₁ k₂ : Fin 3) :
    (a j₁ * b k₁) * (a j₂ * b k₂) = (a j₁ * b k₂) * (a j₂ * b k₁) := by
  ring

private lemma loss_pos (X Y : Matrix (Fin 3) (Fin 3) ℝ) : 0 < loss A B X Y := by
  refine lt_of_le_of_ne (loss_nonneg X Y) ?_
  intro hzero
  have hsum : ∀ i : Fin 2, ∑ j : Fin 3, ∑ k : Fin 3, ((X * A i * Y - B i) j k) ^ 2 = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).1 hzero.symm
    exact fun i => h i (Finset.mem_univ i)
  have hentry : ∀ (i : Fin 2) (j k : Fin 3), (X * A i * Y) j k = B i j k := by
    intro i j k
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)).1 (hsum i) j (Finset.mem_univ j)
    have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
      sq_nonneg _)).1 hj k (Finset.mem_univ k)
    have hsq := sq_eq_zero_iff.mp hk
    rw [Matrix.sub_apply, sub_eq_zero] at hsq
    exact hsq
  have h0 : ∀ j k : Fin 3, X j 0 * Y 0 k = B0 j k - X j 2 * Y 2 k := by
    intro j k
    have h := hentry 0 j k
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, A, B, diag3, Matrix.of_apply] at h
    norm_num [Fin.ext_iff] at h
    linarith
  have h1 : ∀ j k : Fin 3, X j 1 * Y 1 k = B1 j k - X j 2 * Y 2 k := by
    intro j k
    have h := hentry 1 j k
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, A, B, diag3, Matrix.of_apply] at h
    norm_num [Fin.ext_iff] at h
    linarith
  have m01 := minor_identity (fun j => X j 0) (fun k => Y 0 k) 0 2 0 1
  have m02 := minor_identity (fun j => X j 0) (fun k => Y 0 k) 0 1 0 2
  have m13 := minor_identity (fun j => X j 1) (fun k => Y 1 k) 0 2 0 2
  rw [h0 0 0, h0 2 1, h0 0 1, h0 2 0] at m01
  rw [h0 0 0, h0 1 2, h0 0 2, h0 1 0] at m02
  rw [h1 0 0, h1 2 2, h1 0 2, h1 2 0] at m13
  simp only [B0, B1, Matrix.of_apply, Fin.isValue] at m01 m02 m13
  norm_num [Fin.ext_iff] at m01 m02 m13
  linarith

private lemma main_proof : type_of% @OMA.S_mo_435903.main := by
  refine ⟨3, 3, 3, 2, A, B, A_diag, ?_⟩
  rintro ⟨X, Y, hmin⟩
  have hpos : 0 < loss A B X Y := loss_pos X Y
  set K : ℝ := 1 + 6 / loss A B X Y
  have hK1 : 1 < K := by
    have : 0 < 6 / loss A B X Y := by positivity
    linarith
  have hK0 : K ≠ 0 := by linarith
  have hle := hmin (Xparam K) (Yparam K)
  rw [loss_Xparam_Yparam hK0] at hle
  have hKL : 6 / loss A B X Y < K := by linarith
  have hKsq : 6 / loss A B X Y < K ^ 2 := by nlinarith
  have hlt : 6 / K ^ 2 < loss A B X Y := by
    have h1 : 6 < K ^ 2 * loss A B X Y := (div_lt_iff₀ hpos).mp hKsq
    exact (div_lt_iff₀ (sq_pos_of_pos (by linarith))).mpr (by linarith)
  linarith

end OMA.S_mo_435903_proof

open OMA.S_mo_435903_proof in
theorem OMA.solution : type_of% @OMA.S_mo_435903.main := main_proof
