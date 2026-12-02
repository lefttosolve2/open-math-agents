import OMAStatements.S_arxiv_2409_02024
import Mathlib

namespace OMA.S_arxiv_2409_02024

open Polynomial

private lemma coeff_prod_X_sub_C_self {R : Type*} [CommRing R] :
    ∀ (s : Finset ι) (f : ι → R),
      (∏ j ∈ s, (X - C (f j))).coeff s.card = 1 ∧
      (∀ k, s.card < k → (∏ j ∈ s, (X - C (f j))).coeff k = 0) := by
  intro s f
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, fun k hk => ?_⟩
    simp only [Finset.prod_empty, Finset.card_empty] at hk ⊢
    rw [Polynomial.coeff_one, if_neg hk.ne']
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hcoeff : ∀ m, ((X - C (f a)) * ∏ j ∈ s, (X - C (f j))).coeff m =
        (if m = 0 then 0 else (∏ j ∈ s, (X - C (f j))).coeff (m - 1)) -
          f a * (∏ j ∈ s, (X - C (f j))).coeff m := by
      intro m
      rw [sub_mul, coeff_sub, coeff_C_mul]
      cases m with
      | zero => simp
      | succ m => simp
    constructor
    · rw [hcoeff (s.card + 1)]
      simp [ih.1, ih.2 (s.card + 1) (Nat.lt_succ_self _)]
    · intro k hk
      rw [hcoeff k]
      have hk0 : k ≠ 0 := by omega
      simp [hk0, ih.2 (k - 1) (by omega), ih.2 k (by omega)]

private lemma coeff_prod_X_sub_C_pred {R : Type*} [CommRing R] {ι : Type*} :
    ∀ (s : Finset ι) (f : ι → R), 1 ≤ s.card →
      (∏ j ∈ s, (X - C (f j))).coeff (s.card - 1) = -∑ j ∈ s, f j := by
  intro s f
  classical
  induction s using Finset.induction_on with
  | empty => intro h; simp at h
  | @insert a s ha ih =>
    intro _
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_sub_cancel,
      Finset.sum_insert ha, sub_mul, coeff_sub, coeff_C_mul]
    cases hs : s.card with
    | zero =>
      have hs0 : s = ∅ := Finset.card_eq_zero.mp hs
      subst hs0
      simp
    | succ m =>
      have h1 : (X * ∏ j ∈ s, (X - C (f j))).coeff (m + 1) =
          (∏ j ∈ s, (X - C (f j))).coeff m := by simp
      have h2 := ih (by omega)
      rw [hs, Nat.add_sub_cancel] at h2
      have h3 := (coeff_prod_X_sub_C_self s f).1
      rw [hs] at h3
      rw [h1, h2, h3]
      ring

private theorem w_main : ∀ (R : Type) [CommRing R] (n : ℕ) (x : Fin (n + 1) → R),
    Matrix.det (Matrix.of fun i j : Fin (n + 1) =>
        x j ^ (if i = Fin.last n then n + 1 else (i : ℕ))) =
      (∑ j, x j) * Matrix.det (Matrix.of fun i j : Fin (n + 1) => x j ^ (i : ℕ)) := by
  intro R _ n x
  let P : Polynomial R := ∏ j : Fin (n + 1), (X - C (x j))
  have hcard : (Finset.univ : Finset (Fin (n + 1))).card = n + 1 := by simp
  have hcn1 : P.coeff (n + 1) = 1 := by
    have := (coeff_prod_X_sub_C_self Finset.univ x).1
    rwa [hcard] at this
  have hcn : P.coeff n = -∑ j, x j := by
    have := coeff_prod_X_sub_C_pred Finset.univ x (by rw [hcard]; omega)
    simpa [hcard] using this
  have hcgt : ∀ k, n + 1 < k → P.coeff k = 0 := by
    intro k hk
    have := (coeff_prod_X_sub_C_self Finset.univ x).2 k (by omega)
    exact this
  have hPsum : P = ∑ k ∈ Finset.range (n + 2), C (P.coeff k) * X ^ k := by
    ext k
    rw [finsetSum_coeff]
    by_cases hk : k < n + 2
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [coeff_C_mul, coeff_X_pow, hbk.symm]
      · intro hk'; exact absurd (Finset.mem_range.mpr hk) hk'
    · rw [Finset.sum_eq_zero]
      · exact hcgt k (by omega)
      · intro b hb
        have hbk : b ≠ k := by have := Finset.mem_range.mp hb; omega
        simp [coeff_C_mul, coeff_X_pow, hbk.symm]
  have hpow : ∀ j : Fin (n + 1),
      x j ^ (n + 1) = (∑ k, x k) * x j ^ n - ∑ i : Fin n, P.coeff i.val * x j ^ i.val := by
    intro j
    have heval : P.eval (x j) = 0 := by
      unfold P
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    rw [hPsum, eval_finsetSum, Finset.sum_range_succ, Finset.sum_range_succ] at heval
    simp only [eval_mul, eval_C, eval_pow, eval_X, hcn1, hcn, one_mul] at heval
    have hfin : ∑ k ∈ Finset.range n, P.coeff k * x j ^ k = ∑ i : Fin n, P.coeff i.val * x j ^ i.val := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => P.coeff k * x j ^ k)]
    rw [hfin] at heval
    linear_combination heval
  let V : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j => x j ^ (i : ℕ)
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i j => x j ^ (if i = Fin.last n then n + 1 else (i : ℕ))
  change M.det = (∑ j, x j) * V.det
  have hM : M = V.updateRow (Fin.last n)
      ((∑ k, x k) • V (Fin.last n) - ∑ i : Fin n, P.coeff i.val • V i.castSucc) := by
    ext i j
    by_cases hi : i = Fin.last n
    · subst hi
      simp only [M, V, Matrix.of_apply, ↓reduceIte, Matrix.updateRow_self, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Fin.val_last, Fin.val_castSucc]
      exact hpow j
    · simp only [M, V, Matrix.of_apply, hi, ↓reduceIte, Matrix.updateRow_ne hi]
  rw [hM, sub_eq_add_neg, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
    Matrix.updateRow_eq_self, ← neg_one_smul R (∑ i : Fin n, P.coeff i.val • V i.castSucc),
    Matrix.det_updateRow_smul]
  have hzero : ∀ (s : Finset (Fin n)),
      (V.updateRow (Fin.last n) (∑ i ∈ s, P.coeff i.val • V i.castSucc)).det = 0 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, ← zero_smul R (V (Fin.last n)), Matrix.det_updateRow_smul, zero_mul]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Matrix.det_updateRow_add, ih, add_zero, Matrix.det_updateRow_smul]
      have hdet0 : (V.updateRow (Fin.last n) (V a.castSucc)).det = 0 := by
        apply Matrix.det_zero_of_row_eq (i := Fin.last n) (j := a.castSucc)
        · exact (Fin.castSucc_lt_last a).ne'
        · ext j
          simp [Matrix.updateRow_self, Matrix.updateRow_ne (Fin.castSucc_lt_last a).ne]
      rw [hdet0, mul_zero]
  rw [hzero Finset.univ, mul_zero, add_zero]

end OMA.S_arxiv_2409_02024

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_02024.main := OMA.S_arxiv_2409_02024.w_main
