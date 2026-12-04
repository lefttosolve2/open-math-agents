import OMAStatements.S_mo_390125
import Mathlib

namespace OMA.P_mo_390125

private lemma det_lower_tri {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hL : ∀ i j : Fin n, i < j → L i j = 0) :
    L.det = ∏ i : Fin n, L i i := by
  have hbt : L.BlockTriangular OrderDual.toDual := fun i j hij => hL i j hij
  exact Matrix.det_of_isLowerTriangular L hbt

private lemma det_upper_tri {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : ∀ i j : Fin n, j < i → U i j = 0) :
    U.det = ∏ i : Fin n, U i i := by
  have hbt : U.BlockTriangular id := fun i j hij => hU i j hij
  exact Matrix.det_of_isUpperTriangular hbt

private lemma leading_mul_eq {n k : ℕ} (hk : k ≤ n)
    (L U : Matrix (Fin n) (Fin n) ℝ)
    (hL : ∀ i j : Fin n, i < j → L i j = 0) :
    (L * U).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      L.submatrix (Fin.castLE hk) (Fin.castLE hk) *
      U.submatrix (Fin.castLE hk) (Fin.castLE hk) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  have hsplit :
      (∑ r : Fin n, L (Fin.castLE hk i) r * U r (Fin.castLE hk j)) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val < k),
        L (Fin.castLE hk i) r * U r (Fin.castLE hk j) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with hr
    · rfl
    · have hlt : Fin.castLE hk i < r := by
        change i.val < r.val
        omega
      rw [hL _ _ hlt, zero_mul]
  rw [hsplit]
  symm
  refine Finset.sum_nbij (fun r : Fin k => Fin.castLE hk r) ?_ ?_ ?_ ?_
  · intro r _
    simp [Finset.mem_filter, r.isLt]
  · intro a _ b _ hab
    exact Fin.ext (by simpa [Fin.ext_iff] using hab)
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact ⟨⟨r.val, hr⟩, Finset.mem_coe.2 (Finset.mem_univ _), Fin.ext rfl⟩
  · intro r _
    rfl

private lemma lu_of_leading_minors :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ),
      (∀ (k : ℕ) (hk : k ≤ n),
        (M.submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0) →
      ∃ L U : Matrix (Fin n) (Fin n) ℝ,
        (∀ i j : Fin n, i < j → L i j = 0) ∧
        L.det ≠ 0 ∧
        (∀ i j : Fin n, j < i → U i j = 0) ∧
        (∀ i : Fin n, U i i = 1) ∧
        M = L * U := by
  intro n
  induction n with
  | zero =>
    intro M _
    refine ⟨1, 1, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · simp
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · ext i; exact Fin.elim0 i
  | succ n ih =>
    intro M hM
    have hM0 : M 0 0 ≠ 0 := by
      have h1 := hM 1 (Nat.succ_le_succ (Nat.zero_le n))
      have hdet1 : (M.submatrix (Fin.castLE (Nat.succ_le_succ (Nat.zero_le n)))
          (Fin.castLE (Nat.succ_le_succ (Nat.zero_le n)))).det = M 0 0 := by
        rw [Matrix.det_fin_one]
        rfl
      rwa [hdet1] at h1
    let a : ℝ := M 0 0
    have ha : a ≠ 0 := hM0
    let S : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j => M i.succ j.succ - a⁻¹ * M i.succ 0 * M 0 j.succ
    have hS : ∀ (k : ℕ) (hk : k ≤ n),
        (S.submatrix (Fin.castLE hk) (Fin.castLE hk)).det ≠ 0 := by
      intro k hk
      have hk1 : k + 1 ≤ n + 1 := Nat.succ_le_succ hk
      let Mk : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
        M.submatrix (Fin.castLE hk1) (Fin.castLE hk1)
      let Ek : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
        Matrix.of fun i j =>
          Fin.cases (if j = 0 then 1 else 0)
            (fun i' => Fin.cases (-a⁻¹ * M (Fin.castLE hk i').succ 0)
              (fun j' => if i' = j' then 1 else 0) j) i
      have hEk_low : ∀ i j : Fin (k + 1), i < j → Ek i j = 0 := by
        intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases ?_ (fun j' => ?_) j
          · intro hij; exact absurd hij (lt_irrefl _)
          · intro _; simp [Ek]
        · refine Fin.cases ?_ (fun j' => ?_) j
          · intro hij; exact absurd hij (not_lt_of_ge (Fin.zero_le _))
          · intro hij
            have hne : i' ≠ j' := by
              intro h; subst h; exact lt_irrefl _ hij
            simp [Ek, hne]
      have hEk_det : Ek.det = 1 := by
        rw [det_lower_tri Ek hEk_low]
        refine Finset.prod_eq_one fun i _ => ?_
        refine Fin.cases ?_ (fun i' => ?_) i <;> simp [Ek]
      have hEM_col0 : ∀ i : Fin (k + 1),
          (Ek * Mk) i 0 = if i = 0 then a else 0 := by
        intro i
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp only [Matrix.mul_apply, Fin.sum_univ_succ, Ek, Mk, Matrix.of_apply,
            Matrix.submatrix_apply, Fin.cases_zero, ↓reduceIte, Fin.succ_ne_zero, zero_mul,
            Finset.sum_const_zero, add_zero, one_mul]
          rfl
        · simp only [Matrix.mul_apply, Fin.sum_univ_succ, Ek, Mk, Matrix.of_apply,
            Matrix.submatrix_apply, Fin.cases_succ, Fin.cases_zero, Fin.succ_ne_zero, ↓reduceIte]
          have hsum : (∑ x : Fin k, (if i' = x then (1 : ℝ) else 0) *
              M (Fin.castLE hk1 x.succ) (Fin.castLE hk1 0)) =
              M (Fin.castLE hk i').succ 0 := by
            rw [Finset.sum_eq_single i']
            · simp [Fin.castLE_succ]
            · intro x _ hxi
              simp [Ne.symm hxi]
            · intro hi'; exact absurd (Finset.mem_univ i') hi'
          rw [hsum]
          have h00 : M (Fin.castLE hk1 0) (Fin.castLE hk1 0) = a := rfl
          rw [h00]
          field_simp [ha]
          ring
      have hEM_sub : (Ek * Mk).submatrix Fin.succ Fin.succ =
          S.submatrix (Fin.castLE hk) (Fin.castLE hk) := by
        ext i' j'
        simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ, Ek, Mk, S,
          Matrix.of_apply, Fin.cases_succ, Fin.cases_zero]
        have hsum : (∑ x : Fin k, (if i' = x then (1 : ℝ) else 0) *
            M (Fin.castLE hk1 x.succ) (Fin.castLE hk1 j'.succ)) =
            M (Fin.castLE hk i').succ (Fin.castLE hk j').succ := by
          rw [Finset.sum_eq_single i']
          · simp
          · intro x _ hxi
            simp [Ne.symm hxi]
          · intro hi'; exact absurd (Finset.mem_univ i') hi'
        rw [hsum]
        have h0j : M (Fin.castLE hk1 0) (Fin.castLE hk1 j'.succ) =
            M 0 (Fin.castLE hk j').succ := rfl
        rw [h0j]
        ring
      have hdet_EM : (Ek * Mk).det = a * (S.submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
        rw [Matrix.det_succ_column_zero]
        rw [Fin.sum_univ_succ]
        have hrest : (∑ i' : Fin k,
            (-1 : ℝ) ^ (i'.succ : ℕ) * (Ek * Mk) i'.succ 0 *
              ((Ek * Mk).submatrix i'.succ.succAbove Fin.succ).det) = 0 := by
          refine Finset.sum_eq_zero fun i' _ => ?_
          rw [hEM_col0 i'.succ]
          simp
        rw [hrest, add_zero, hEM_col0 0]
        simp only [Fin.val_zero, pow_zero, one_mul, ↓reduceIte, Fin.succAbove_zero, hEM_sub]
      have hMk_det : Mk.det ≠ 0 := hM (k + 1) hk1
      intro hdet0
      apply hMk_det
      have h1 : (Ek * Mk).det = 0 := by rw [hdet_EM, hdet0, mul_zero]
      rw [Matrix.det_mul, hEk_det, one_mul] at h1
      exact h1
    obtain ⟨L', U', hL'_low, hL'_det, hU'_up, hU'_diag, hS_eq⟩ := ih S hS
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun i j =>
        Fin.cases (if j = 0 then a else 0)
          (fun i' => Fin.cases (M i'.succ 0) (fun j' => L' i' j') j) i
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun i j =>
        Fin.cases (Fin.cases 1 (fun j' => a⁻¹ * M 0 j'.succ) j)
          (fun i' => Fin.cases 0 (fun j' => U' i' j') j) i
    have hL_low : ∀ i j : Fin (n + 1), i < j → L i j = 0 := by
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij; exact absurd hij (lt_irrefl _)
        · intro _; simp [L]
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij; exact absurd hij (not_lt_of_ge (Fin.zero_le _))
        · intro hij
          simp only [L, Matrix.of_apply, Fin.cases_succ]
          exact hL'_low i' j' (Fin.succ_lt_succ_iff.1 hij)
    have hL_det : L.det ≠ 0 := by
      rw [det_lower_tri L hL_low, Fin.prod_univ_succ]
      have hdiag0 : L 0 0 = a := by simp [L]
      have hdiags : (∏ i' : Fin n, L i'.succ i'.succ) = L'.det := by
        rw [det_lower_tri L' hL'_low]
        refine Finset.prod_congr rfl fun i' _ => by simp [L]
      rw [hdiag0, hdiags]
      exact mul_ne_zero ha hL'_det
    have hU_up : ∀ i j : Fin (n + 1), j < i → U i j = 0 := by
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · intro hij; exact absurd hij (not_lt_of_ge (Fin.zero_le _))
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro _; simp [U]
        · intro hij
          simp only [U, Matrix.of_apply, Fin.cases_succ]
          exact hU'_up i' j' (Fin.succ_lt_succ_iff.1 hij)
    have hU_diag : ∀ i : Fin (n + 1), U i i = 1 := by
      intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp [U]
      · simp [U, hU'_diag i']
    have hLU : M = L * U := by
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp [Matrix.mul_apply, L, U, a]
        · simp only [Matrix.mul_apply, Fin.sum_univ_succ, L, U, Matrix.of_apply, Fin.cases_zero,
            Fin.cases_succ, ↓reduceIte, Fin.succ_ne_zero, zero_mul, Finset.sum_const_zero, add_zero]
          field_simp [ha]
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp [Matrix.mul_apply, Fin.sum_univ_succ, L, U]
        · simp only [Matrix.mul_apply, Fin.sum_univ_succ, L, U, Matrix.of_apply, Fin.cases_succ,
            Fin.cases_zero]
          have hLU' : (∑ x : Fin n, L' i' x * U' x j') = S i' j' := by
            rw [← Matrix.mul_apply, ← hS_eq]
          rw [hLU']
          simp only [S, Matrix.of_apply]
          ring
    exact ⟨L, U, hL_low, hL_det, hU_up, hU_diag, hLU⟩

end OMA.P_mo_390125

theorem OMA.solution : type_of% @OMA.S_mo_390125.main := by
  intro n A σ hA
  let M : Matrix (Fin n) (Fin n) ℝ := A.submatrix σ id
  constructor
  · rintro ⟨L, U, hL_low, hL_det, hU_up, hU_diag, hLU⟩ k hk
    have hMk : M.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le) =
        L.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le) *
        U.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le) := by
      rw [show M = L * U from hLU]
      exact OMA.P_mo_390125.leading_mul_eq hk.le L U hL_low
    rw [hMk, Matrix.det_mul]
    have hL_diag : ∀ i : Fin n, L i i ≠ 0 := by
      rw [OMA.P_mo_390125.det_lower_tri L hL_low] at hL_det
      intro i hi
      exact hL_det (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    have hLk_det : (L.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det ≠ 0 := by
      rw [OMA.P_mo_390125.det_lower_tri (L.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le))
        (fun i j hij => hL_low _ _ hij)]
      exact Finset.prod_ne_zero_iff.2 fun i _ => hL_diag (Fin.castLE hk.le i)
    have hUk_det : (U.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det = 1 := by
      rw [OMA.P_mo_390125.det_upper_tri (U.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le))
        (fun i j hij => hU_up _ _ hij)]
      exact Finset.prod_eq_one fun i _ => hU_diag (Fin.castLE hk.le i)
    rw [hUk_det, mul_one]
    exact hLk_det
  · intro hminors
    apply OMA.P_mo_390125.lu_of_leading_minors n M
    intro k hk
    by_cases hkn : k < n
    · exact hminors k hkn
    · have hkeq : k = n := le_antisymm hk (Nat.le_of_not_lt hkn)
      subst hkeq
      have hMeq : M.submatrix (Fin.castLE (le_refl k)) (Fin.castLE (le_refl k)) = M := by
        ext i j; rfl
      rw [hMeq]
      have hdetM : M.det = (Equiv.Perm.sign σ : ℝ) * A.det := by
        simpa [M] using Matrix.det_permute σ A
      rw [hdetM]
      have hsign : (Equiv.Perm.sign σ : ℝ) ≠ 0 := by
        cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
        | inl h => simp [h]
        | inr h => simp [h]
      exact mul_ne_zero hsign hA
