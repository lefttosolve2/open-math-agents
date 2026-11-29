import OMAStatements.S_oeis_a187660
import Mathlib

/-!
# Proof of OEIS A187660

We prove that for every `n > 1`:
1. The characteristic polynomial of the `n × n` Danzer matrix `danzer n` equals
   `∑ k ∈ Finset.range (n + 1), C (T n k) * X ^ (n - k)`.
2. For each `1 ≤ j ≤ n`, the real number
   `S (n - 1) (2 * (-1) ^ (j + 1) * Real.cos (j * Real.pi / (2 * n + 1)))`
   is a root of `(danzer n).charpoly`.

The key observation is that `danzer n` is invertible over `ℤ` with symmetric
anti-bidiagonal inverse `danzerInv n`, which is orthogonally similar (via a
signed permutation matrix) to a tridiagonal path matrix with a single boundary
loop of weight `(-1)^(n - 1)`. Hence `(danzerInv n).charpoly` equals
`Q_n(X) = S_n(X) + (-1)^n S_{n-1}(X)` where `S_r` are the second-kind Chebyshev
polynomials. Reciprocity relates `(danzer n).charpoly` to `Q_n`, giving both
the binomial coefficient formula `T n k` and the Chebyshev root evaluation.
-/

namespace OMA.A187660Proof

open OMA.S_oeis_a187660 Polynomial Matrix

/-- Integer Chebyshev polynomials of the second kind `S_r(X)`. -/
noncomputable def Spoly : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => X
  | r + 2 => X * Spoly (r + 1) - Spoly r

/-- The polynomial `Q_n(X) = S_n(X) + (-1)^n S_{n-1}(X)` for `n ≥ 1`. -/
noncomputable def Qpoly (n : ℕ) : Polynomial ℤ :=
  Spoly n + C ((-1 : ℤ) ^ n) * Spoly (n - 1)

lemma Spoly_natDegree : ∀ r : ℕ, (Spoly r).natDegree ≤ r
  | 0 => by simp [Spoly]
  | 1 => by simp [Spoly]
  | r + 2 => by
    simp only [Spoly]
    have h1 : (X * Spoly (r + 1)).natDegree ≤ r + 2 := by
      calc (X * Spoly (r + 1)).natDegree
          ≤ X.natDegree + (Spoly (r + 1)).natDegree := natDegree_mul_le
        _ ≤ 1 + (r + 1) := by have := Spoly_natDegree (r + 1); simp; omega
        _ = r + 2 := by omega
    have h2 : (Spoly r).natDegree ≤ r + 2 := le_trans (Spoly_natDegree r) (by omega)
    exact le_trans (natDegree_sub_le _ _) (max_le h1 h2)

lemma Qpoly_natDegree (n : ℕ) : (Qpoly n).natDegree ≤ n := by
  unfold Qpoly
  refine le_trans (natDegree_add_le _ _) (max_le (Spoly_natDegree n) ?_)
  refine le_trans natDegree_mul_le ?_
  have h1 := Spoly_natDegree (n - 1)
  simp only [natDegree_C, zero_add]
  omega

/-- Explicit coefficient formula for `Spoly r`. -/
lemma Spoly_coeff : ∀ r k : ℕ,
    (Spoly r).coeff k =
      if k ≤ r ∧ k % 2 = r % 2 then
        (-1 : ℤ) ^ ((r - k) / 2) * (((r + k) / 2).choose k : ℤ)
      else 0
  | 0, k => by
    cases k with
    | zero => simp [Spoly]
    | succ k => simp [Spoly, coeff_one]
  | 1, k => by
    cases k with
    | zero => simp [Spoly]
    | succ k =>
      cases k with
      | zero => simp [Spoly]
      | succ k => simp [Spoly, coeff_X]
  | r + 2, k => by
    simp only [Spoly, coeff_sub]
    cases k with
    | zero =>
      rw [coeff_X_mul_zero, zero_sub, Spoly_coeff r 0]
      simp only [Nat.zero_le, Nat.zero_mod, true_and, Nat.sub_zero, Nat.add_zero,
        Nat.choose_zero_right, Nat.cast_one, mul_one]
      have hmod : (r + 2) % 2 = r % 2 := by omega
      rw [hmod]
      split_ifs with h
      · have hdiv : (r + 2) / 2 = r / 2 + 1 := by omega
        rw [hdiv, pow_succ]
        ring
      · simp
    | succ k =>
      rw [coeff_X_mul, Spoly_coeff (r + 1) k, Spoly_coeff r (k + 1)]
      by_cases hpar : (k + 1) % 2 = (r + 2) % 2
      · have hpar1 : k % 2 = (r + 1) % 2 := by omega
        have hpar2 : (k + 1) % 2 = r % 2 := by omega
        by_cases hle : k + 1 ≤ r + 2
        · have hle1 : k ≤ r + 1 := by omega
          by_cases hle2 : k + 1 ≤ r
          · rw [if_pos ⟨hle1, hpar1⟩, if_pos ⟨hle2, hpar2⟩, if_pos ⟨hle, hpar⟩]
            have he1 : (r + 1 - k) / 2 = (r + 2 - (k + 1)) / 2 := by omega
            have he2 : (r + 2 - (k + 1)) / 2 = (r - (k + 1)) / 2 + 1 := by omega
            have hm1 : (r + 1 + k) / 2 = (r + (k + 1)) / 2 := by omega
            have hm2 : (r + 2 + (k + 1)) / 2 = (r + (k + 1)) / 2 + 1 := by omega
            rw [he1, hm1, hm2, Nat.choose_succ_succ, Nat.cast_add, he2, pow_succ]
            ring
          · rw [if_pos ⟨hle1, hpar1⟩, if_neg (by omega), if_pos ⟨hle, hpar⟩]
            have hkr : k = r + 1 := by omega
            subst hkr
            have he1 : (r + 1 - (r + 1)) / 2 = 0 := by omega
            have he2 : (r + 2 - (r + 1 + 1)) / 2 = 0 := by omega
            have hm1 : (r + 1 + (r + 1)) / 2 = r + 1 := by omega
            have hm2 : (r + 2 + (r + 1 + 1)) / 2 = r + 2 := by omega
            rw [he1, he2, hm1, hm2]
            simp
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          ring
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        ring

lemma Qpoly_coeff_zero (n : ℕ) (hn : 1 ≤ n) :
    (Qpoly n).coeff 0 = (-1 : ℤ) ^ ((n + 1) / 2) := by
  unfold Qpoly
  rw [coeff_add, coeff_C_mul, Spoly_coeff n 0, Spoly_coeff (n - 1) 0]
  by_cases h : n % 2 = 0
  · have h1 : (0 : ℕ) % 2 = n % 2 := by omega
    have h2 : ¬ ((0 : ℕ) % 2 = (n - 1) % 2) := by omega
    rw [if_pos ⟨Nat.zero_le _, h1⟩, if_neg (by tauto)]
    have hdiv : n / 2 = (n + 1) / 2 := by omega
    simp [hdiv]
  · have h1 : ¬ ((0 : ℕ) % 2 = n % 2) := by omega
    have h2 : (0 : ℕ) % 2 = (n - 1) % 2 := by omega
    rw [if_neg (by tauto), if_pos ⟨Nat.zero_le _, h2⟩]
    simp only [Nat.sub_zero, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, zero_add]
    rw [← pow_add]
    have hpar : (n + (n - 1) / 2) % 2 = ((n + 1) / 2) % 2 := by omega
    rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := (n + 1) / 2), hpar]

lemma Qpoly_coeff_mul_zero (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) :
    (Qpoly n).coeff 0 * (Qpoly n).coeff k = T n k := by
  rw [Qpoly_coeff_zero n hn]
  unfold Qpoly T
  rw [coeff_add, coeff_C_mul, Spoly_coeff n k, Spoly_coeff (n - 1) k]
  by_cases hpar : k % 2 = n % 2
  · have hpar' : ¬ (k % 2 = (n - 1) % 2) := by omega
    rw [if_pos ⟨hk, hpar⟩, if_neg (by tauto), mul_zero, add_zero, ← mul_assoc, ← pow_add]
    congr 1
    have hp : ((n + 1) / 2 + (n - k) / 2) % 2 = (3 * k / 2) % 2 := by omega
    rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := 3 * k / 2), hp]
  · have hkn : k ≤ n - 1 := by omega
    have hpar' : k % 2 = (n - 1) % 2 := by omega
    rw [if_neg (by tauto), if_pos ⟨hkn, hpar'⟩, zero_add]
    have hbin : (n - 1 + k) / 2 = (n + k) / 2 := by omega
    rw [hbin, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
    congr 1
    have hp : ((n + 1) / 2 + n + (n - 1 - k) / 2) % 2 = (3 * k / 2) % 2 := by omega
    rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := 3 * k / 2), hp]

/-- The inverse of `danzer n`. -/
def danzerInv (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j =>
    (if i.val + j.val + 1 = n then 1 else 0) -
    (if i.val + j.val + 2 = n then 1 else 0)

lemma danzer_mul_danzerInv (n : ℕ) : danzer n * danzerInv n = 1 := by
  ext i j
  simp only [mul_apply, danzer, danzerInv, one_apply]
  have hsum :
      ∑ k : Fin n,
        (if n ≤ i.val + k.val + 1 then (1 : ℤ) else 0) *
          ((if k.val + j.val + 1 = n then 1 else 0) -
           (if k.val + j.val + 2 = n then 1 else 0)) =
      (∑ k : Fin n, if k.val + j.val + 1 = n then (if n ≤ i.val + k.val + 1 then (1 : ℤ) else 0) else 0) -
      (∑ k : Fin n, if k.val + j.val + 2 = n then (if n ≤ i.val + k.val + 1 then (1 : ℤ) else 0) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [hsum]
  have hk1 : n - 1 - j.val < n := by omega
  have h1 :
      (∑ k : Fin n, if k.val + j.val + 1 = n then (if n ≤ i.val + k.val + 1 then (1 : ℤ) else 0) else 0) =
      if j.val ≤ i.val then 1 else 0 := by
    rw [Finset.sum_eq_single ⟨n - 1 - j.val, hk1⟩]
    · dsimp only
      have heq : n - 1 - j.val + j.val + 1 = n := by omega
      rw [if_pos heq]
      by_cases hji : j.val ≤ i.val
      · rw [if_pos (by omega), if_pos hji]
      · rw [if_neg (by omega), if_neg hji]
    · intro k _ hk
      rw [if_neg]
      intro heq
      apply hk
      ext
      dsimp
      omega
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 :
      (∑ k : Fin n, if k.val + j.val + 2 = n then (if n ≤ i.val + k.val + 1 then (1 : ℤ) else 0) else 0) =
      if j.val < i.val then 1 else 0 := by
    by_cases hj : j.val + 2 ≤ n
    · have hk2 : n - 2 - j.val < n := by omega
      rw [Finset.sum_eq_single ⟨n - 2 - j.val, hk2⟩]
      · dsimp only
        have heq : n - 2 - j.val + j.val + 2 = n := by omega
        rw [if_pos heq]
        by_cases hji : j.val < i.val
        · rw [if_pos (by omega), if_pos hji]
        · rw [if_neg (by omega), if_neg hji]
      · intro k _ hk
        rw [if_neg]
        intro heq
        apply hk
        ext
        dsimp
        omega
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero, if_neg (by omega)]
      intro k _
      rw [if_neg (by omega)]
  rw [h1, h2]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rw [if_neg hij]
    by_cases hji : j.val ≤ i.val
    · rw [if_pos hji, if_pos (by omega)]; ring
    · rw [if_neg hji, if_neg (by omega)]; ring

/-- The path adjacency matrix on `Fin n`. -/
def pathMat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

/-- The path adjacency matrix with a self-loop `c` at vertex `0`. -/
def loopMat (n : ℕ) (c : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => pathMat n i j + if i.val = 0 ∧ j.val = 0 then c else 0

lemma charpoly_pathMat : ∀ n : ℕ, (pathMat n).charpoly = Spoly n
  | 0 => by
    simp [Matrix.charpoly, Matrix.charmatrix, Spoly]
  | 1 => by
    simp [Matrix.charpoly, Matrix.charmatrix, pathMat, Spoly]
  | n + 2 => by
    rw [Matrix.charpoly, Matrix.det_succ_row_zero]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hrest :
        ∑ i : Fin n,
          (-1 : Polynomial ℤ) ^ (i.succ.succ : ℕ) *
            (pathMat (n + 2)).charmatrix 0 i.succ.succ *
            ((pathMat (n + 2)).charmatrix.submatrix Fin.succ i.succ.succ.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have h0 : (pathMat (n + 2)).charmatrix 0 i.succ.succ = 0 := by
        simp [Matrix.charmatrix, pathMat, Fin.ext_iff]
      rw [h0]; simp
    rw [hrest, add_zero]
    have h00 : (pathMat (n + 2)).charmatrix 0 0 = X := by
      simp [Matrix.charmatrix, pathMat]
    have h01 : (pathMat (n + 2)).charmatrix 0 (Fin.succ 0) = -1 := by
      simp [Matrix.charmatrix, pathMat]
    have hsub0 :
        (pathMat (n + 2)).charmatrix.submatrix Fin.succ (0 : Fin (n + 2)).succAbove =
        (pathMat (n + 1)).charmatrix := by
      ext i j
      simp [Matrix.charmatrix, Matrix.diagonal_apply, pathMat, Fin.succAbove_zero]
    have hsub1_det :
        ((pathMat (n + 2)).charmatrix.submatrix Fin.succ (Fin.succ (0 : Fin (n + 1))).succAbove).det =
        - (pathMat n).charpoly := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have hcol_rest :
          ∑ i : Fin n,
            (-1 : Polynomial ℤ) ^ (i.succ : ℕ) *
              ((pathMat (n + 2)).charmatrix.submatrix Fin.succ (Fin.succ (0 : Fin (n + 1))).succAbove)
                i.succ 0 *
              (((pathMat (n + 2)).charmatrix.submatrix Fin.succ (Fin.succ (0 : Fin (n + 1))).succAbove).submatrix
                i.succ.succAbove Fin.succ).det = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hzero :
            ((pathMat (n + 2)).charmatrix.submatrix Fin.succ (Fin.succ (0 : Fin (n + 1))).succAbove)
              i.succ 0 = 0 := by
          simp [Matrix.charmatrix, pathMat, Fin.succAbove]
        rw [hzero]; simp
      rw [hcol_rest, add_zero]
      have h10 :
          ((pathMat (n + 2)).charmatrix.submatrix Fin.succ (Fin.succ (0 : Fin (n + 1))).succAbove) 0 0 = -1 := by
        simp [Matrix.charmatrix, pathMat, Fin.succAbove]
      have hsub11 :
          (((pathMat (n + 2)).charmatrix.submatrix Fin.succ (Fin.succ (0 : Fin (n + 1))).succAbove).submatrix
            (0 : Fin (n + 1)).succAbove Fin.succ) = (pathMat n).charmatrix := by
        ext i j
        simp [Matrix.charmatrix, Matrix.diagonal_apply, pathMat, Fin.succAbove_zero, Fin.succAbove]
      rw [h10, hsub11]
      simp [Matrix.charpoly]
    rw [h00, h01, hsub0, hsub1_det]
    have ih1 := charpoly_pathMat (n + 1)
    have ih0 := charpoly_pathMat n
    rw [Matrix.charpoly] at ih1
    rw [ih1, ih0]
    simp [Spoly]
    ring

lemma charpoly_loopMat (n : ℕ) (c : ℤ) :
    (loopMat (n + 1) c).charpoly = Spoly (n + 1) - C c * Spoly n := by
  rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hpath := charpoly_pathMat (n + 1)
  rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_succ] at hpath
  have h00 : (loopMat (n + 1) c).charmatrix 0 0 = (pathMat (n + 1)).charmatrix 0 0 - C c := by
    simp [Matrix.charmatrix, loopMat, pathMat]
  have hsub0 :
      (loopMat (n + 1) c).charmatrix.submatrix Fin.succ (0 : Fin (n + 1)).succAbove =
      (pathMat n).charmatrix := by
    ext i j
    simp [Matrix.charmatrix, Matrix.diagonal_apply, loopMat, pathMat, Fin.succAbove_zero]
  have hsub0_path :
      (pathMat (n + 1)).charmatrix.submatrix Fin.succ (0 : Fin (n + 1)).succAbove =
      (pathMat n).charmatrix := by
    ext i j
    simp [Matrix.charmatrix, Matrix.diagonal_apply, pathMat, Fin.succAbove_zero]
  have hrest :
      ∑ i : Fin n,
        (-1 : Polynomial ℤ) ^ (i.succ : ℕ) *
          (loopMat (n + 1) c).charmatrix 0 i.succ *
          ((loopMat (n + 1) c).charmatrix.submatrix Fin.succ i.succ.succAbove).det =
      ∑ i : Fin n,
        (-1 : Polynomial ℤ) ^ (i.succ : ℕ) *
          (pathMat (n + 1)).charmatrix 0 i.succ *
          ((pathMat (n + 1)).charmatrix.submatrix Fin.succ i.succ.succAbove).det := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h0i : (loopMat (n + 1) c).charmatrix 0 i.succ = (pathMat (n + 1)).charmatrix 0 i.succ := by
      simp [Matrix.charmatrix, loopMat, pathMat]
    have hsubi :
        (loopMat (n + 1) c).charmatrix.submatrix Fin.succ i.succ.succAbove =
        (pathMat (n + 1)).charmatrix.submatrix Fin.succ i.succ.succAbove := by
      ext r s
      simp [Matrix.charmatrix, loopMat, pathMat]
    rw [h0i, hsubi]
  rw [h00, hsub0, hrest]
  rw [hsub0_path] at hpath
  have hp0 := charpoly_pathMat n
  rw [Matrix.charpoly] at hp0
  rw [hp0] at hpath ⊢
  simp only [Fin.val_zero, pow_zero, one_mul] at hpath ⊢
  linear_combination hpath

/-- Index permutation conjugating `danzerInv n` to `loopMat n (-(-1)^n)`. -/
def zigIdx (n : ℕ) (k : Fin n) : Fin n :=
  if (n - 1 - k.val) % 2 = 0 then
    ⟨n - 1 - (n - 1 - k.val) / 2, by omega⟩
  else
    ⟨(n - 1 - k.val) / 2, by omega⟩

/-- Inverse of `zigIdx n`. -/
def zigIdxInv (n : ℕ) (m : Fin n) : Fin n :=
  if 2 * m.val + 1 < n then
    ⟨n - 1 - (2 * m.val + 1), by omega⟩
  else
    ⟨n - 1 - 2 * (n - 1 - m.val), by omega⟩

lemma zigIdx_val (n : ℕ) (k : Fin n) :
    (zigIdx n k).val =
      if (n - 1 - k.val) % 2 = 0 then n - 1 - (n - 1 - k.val) / 2 else (n - 1 - k.val) / 2 := by
  unfold zigIdx
  split_ifs <;> rfl

lemma zigIdxInv_val (n : ℕ) (m : Fin n) :
    (zigIdxInv n m).val =
      if 2 * m.val + 1 < n then n - 1 - (2 * m.val + 1) else n - 1 - 2 * (n - 1 - m.val) := by
  unfold zigIdxInv
  split_ifs <;> rfl

def zigPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := zigIdx n
  invFun := zigIdxInv n
  left_inv k := by
    ext
    rw [zigIdxInv_val, zigIdx_val]
    split_ifs <;> omega
  right_inv m := by
    ext
    rw [zigIdx_val, zigIdxInv_val]
    split_ifs <;> omega

lemma zigPerm_val (n : ℕ) (k : Fin n) :
    (zigPerm n k).val =
      if (n - 1 - k.val) % 2 = 0 then n - 1 - (n - 1 - k.val) / 2 else (n - 1 - k.val) / 2 :=
  zigIdx_val n k

/-- Sign vector for orthogonal conjugation of `danzerInv n`. -/
def zigSign (n : ℕ) (k : Fin n) : ℤ :=
  (-1 : ℤ) ^ ((n - 1 - k.val) / 2)

lemma zigSign_sq (n : ℕ) (k : Fin n) : zigSign n k * zigSign n k = 1 := by
  unfold zigSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Signed permutation matrix `U i j = if i = zigPerm n j then zigSign n j else 0`. -/
def zigMat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i = zigPerm n j then zigSign n j else 0

lemma zigMat_transpose_mul_self (n : ℕ) : (zigMat n)ᵀ * zigMat n = 1 := by
  ext i j
  simp only [mul_apply, transpose_apply, zigMat, one_apply]
  rw [Finset.sum_eq_single (zigPerm n i)]
  · by_cases hij : i = j
    · subst hij; simp [zigSign_sq]
    · have hne : zigPerm n i ≠ zigPerm n j := fun h => hij ((zigPerm n).injective h)
      simp [hij, hne]
  · intro k _ hk
    simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma danzerInv_conj (n : ℕ) (hn : 1 ≤ n) :
    (zigMat n)ᵀ * danzerInv n * zigMat n = loopMat n (-((-1 : ℤ) ^ n)) := by
  ext i j
  have hmul :
      ((zigMat n)ᵀ * danzerInv n * zigMat n) i j =
      zigSign n i * danzerInv n (zigPerm n i) (zigPerm n j) * zigSign n j := by
    simp only [mul_apply, transpose_apply, zigMat]
    rw [Finset.sum_eq_single (zigPerm n j)]
    · rw [Finset.sum_eq_single (zigPerm n i)]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmul]
  dsimp only [danzerInv, loopMat, pathMat, zigSign]
  rw [zigPerm_val n i, zigPerm_val n j]
  by_cases hi0 : i.val = 0 ∧ j.val = 0
  · obtain ⟨hi, hj⟩ := hi0
    have hrhs :
        (if i.val + 1 = j.val ∨ j.val + 1 = i.val then (1 : ℤ) else 0) +
        (if i.val = 0 ∧ j.val = 0 then -((-1 : ℤ) ^ n) else 0) = -((-1 : ℤ) ^ n) := by
      rw [if_neg (by omega), if_pos ⟨hi, hj⟩, zero_add]
    rw [hrhs]
    have hsq :
        (-1 : ℤ) ^ ((n - 1 - i.val) / 2) * (-1 : ℤ) ^ ((n - 1 - j.val) / 2) = 1 := by
      rw [hi, hj, ← pow_add, ← two_mul, pow_mul]; norm_num
    set A :=
      (if (if (n - 1 - i.val) % 2 = 0 then n - 1 - (n - 1 - i.val) / 2 else (n - 1 - i.val) / 2) +
          (if (n - 1 - j.val) % 2 = 0 then n - 1 - (n - 1 - j.val) / 2 else (n - 1 - j.val) / 2) + 1 = n
       then (1 : ℤ) else 0) -
      (if (if (n - 1 - i.val) % 2 = 0 then n - 1 - (n - 1 - i.val) / 2 else (n - 1 - i.val) / 2) +
          (if (n - 1 - j.val) % 2 = 0 then n - 1 - (n - 1 - j.val) / 2 else (n - 1 - j.val) / 2) + 2 = n
       then (1 : ℤ) else 0)
    have hstep : (-1 : ℤ) ^ ((n - 1 - i.val) / 2) * A * (-1 : ℤ) ^ ((n - 1 - j.val) / 2) = A := by
      calc _ = ((-1 : ℤ) ^ ((n - 1 - i.val) / 2) * (-1 : ℤ) ^ ((n - 1 - j.val) / 2)) * A := by ring
        _ = 1 * A := by rw [hsq]
        _ = A := one_mul A
    rw [hstep]
    dsimp only [A]
    by_cases hpar : n % 2 = 0
    · have h1 : ¬ ((n - 1 - i.val) % 2 = 0) := by omega
      have h2 : ¬ ((n - 1 - j.val) % 2 = 0) := by omega
      rw [if_neg h1, if_neg h2, if_neg (by omega), if_pos (by omega)]
      have hpow : (-1 : ℤ) ^ n = 1 := by
        rw [neg_one_pow_eq_pow_mod_two, hpar]; norm_num
      rw [hpow]; ring
    · have h1 : (n - 1 - i.val) % 2 = 0 := by omega
      have h2 : (n - 1 - j.val) % 2 = 0 := by omega
      rw [if_pos h1, if_pos h2, if_pos (by omega), if_neg (by omega)]
      have hpow : (-1 : ℤ) ^ n = -1 := by
        rw [neg_one_pow_eq_pow_mod_two, show n % 2 = 1 by omega]; norm_num
      rw [hpow]; ring
  · rw [if_neg hi0, add_zero]
    by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · rw [if_pos hadj]
      rcases hadj with hji | hij
      · by_cases hpar : (n - 1 - i.val) % 2 = 0
        · have hparj : ¬ ((n - 1 - j.val) % 2 = 0) := by omega
          rw [if_pos hpar, if_neg hparj, if_neg (by omega), if_pos (by omega)]
          have hdiv : (n - 1 - i.val) / 2 = (n - 1 - j.val) / 2 + 1 := by omega
          rw [hdiv, pow_succ]
          have hsq : (-1 : ℤ) ^ ((n - 1 - j.val) / 2) * (-1 : ℤ) ^ ((n - 1 - j.val) / 2) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          linear_combination hsq
        · have hparj : (n - 1 - j.val) % 2 = 0 := by omega
          rw [if_neg hpar, if_pos hparj, if_pos (by omega), if_neg (by omega)]
          have hdiv : (n - 1 - i.val) / 2 = (n - 1 - j.val) / 2 := by omega
          rw [hdiv]
          have hsq : (-1 : ℤ) ^ ((n - 1 - j.val) / 2) * (-1 : ℤ) ^ ((n - 1 - j.val) / 2) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          linear_combination hsq
      · by_cases hpar : (n - 1 - j.val) % 2 = 0
        · have hpari : ¬ ((n - 1 - i.val) % 2 = 0) := by omega
          rw [if_neg hpari, if_pos hpar, if_neg (by omega), if_pos (by omega)]
          have hdiv : (n - 1 - j.val) / 2 = (n - 1 - i.val) / 2 + 1 := by omega
          rw [hdiv, pow_succ]
          have hsq : (-1 : ℤ) ^ ((n - 1 - i.val) / 2) * (-1 : ℤ) ^ ((n - 1 - i.val) / 2) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          linear_combination hsq
        · have hpari : (n - 1 - i.val) % 2 = 0 := by omega
          rw [if_pos hpari, if_neg hpar, if_pos (by omega), if_neg (by omega)]
          have hdiv : (n - 1 - j.val) / 2 = (n - 1 - i.val) / 2 := by omega
          rw [hdiv]
          have hsq : (-1 : ℤ) ^ ((n - 1 - i.val) / 2) * (-1 : ℤ) ^ ((n - 1 - i.val) / 2) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          linear_combination hsq
    · rw [if_neg hadj]
      have h1 :
          ¬ ((if (n - 1 - i.val) % 2 = 0 then n - 1 - (n - 1 - i.val) / 2 else (n - 1 - i.val) / 2) +
             (if (n - 1 - j.val) % 2 = 0 then n - 1 - (n - 1 - j.val) / 2 else (n - 1 - j.val) / 2) + 1 = n) := by
        split_ifs <;> omega
      have h2 :
          ¬ ((if (n - 1 - i.val) % 2 = 0 then n - 1 - (n - 1 - i.val) / 2 else (n - 1 - i.val) / 2) +
             (if (n - 1 - j.val) % 2 = 0 then n - 1 - (n - 1 - j.val) / 2 else (n - 1 - j.val) / 2) + 2 = n) := by
        split_ifs <;> omega
      rw [if_neg h1, if_neg h2]
      ring

lemma charpoly_danzerInv (n : ℕ) (hn : 1 ≤ n) :
    (danzerInv n).charpoly = Qpoly n := by
  have hconj := danzerInv_conj n hn
  have hU_mul : (zigMat n)ᵀ * zigMat n = 1 := zigMat_transpose_mul_self n
  have hcp : (loopMat n (-((-1 : ℤ) ^ n))).charpoly = (danzerInv n).charpoly := by
    rw [← hconj, Matrix.charpoly, Matrix.charpoly]
    have hcm :
        ((zigMat n)ᵀ * danzerInv n * zigMat n).charmatrix =
        (C : ℤ →+* Polynomial ℤ).mapMatrix (zigMat n)ᵀ * (danzerInv n).charmatrix *
          (C : ℤ →+* Polynomial ℤ).mapMatrix (zigMat n) := by
      rw [Matrix.charmatrix, Matrix.charmatrix, mul_sub, sub_mul, Matrix.scalar_apply]
      have h1 :
          (C : ℤ →+* Polynomial ℤ).mapMatrix (zigMat n)ᵀ * diagonal (fun _ : Fin n => (X : Polynomial ℤ)) *
            (C : ℤ →+* Polynomial ℤ).mapMatrix (zigMat n) =
          diagonal (fun _ : Fin n => (X : Polynomial ℤ)) := by
        have hdiag :
            diagonal (fun _ : Fin n => (X : Polynomial ℤ)) =
            (X : Polynomial ℤ) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℤ)) := by
          ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
        rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← map_mul, hU_mul, map_one]
      have h2 :
          (C : ℤ →+* Polynomial ℤ).mapMatrix (zigMat n)ᵀ * (C : ℤ →+* Polynomial ℤ).mapMatrix (danzerInv n) *
            (C : ℤ →+* Polynomial ℤ).mapMatrix (zigMat n) =
          (C : ℤ →+* Polynomial ℤ).mapMatrix ((zigMat n)ᵀ * danzerInv n * zigMat n) := by
        simp [map_mul]
      rw [h1, h2]
    rw [hcm, Matrix.det_mul, Matrix.det_mul]
    have hdetU :
        ((C : ℤ →+* Polynomial ℤ).mapMatrix (zigMat n)ᵀ).det *
        ((C : ℤ →+* Polynomial ℤ).mapMatrix (zigMat n)).det = 1 := by
      rw [← Matrix.det_mul, ← map_mul, hU_mul, map_one, Matrix.det_one]
    calc ((C : ℤ →+* Polynomial ℤ).mapMatrix (zigMat n)ᵀ).det * (danzerInv n).charmatrix.det *
          ((C : ℤ →+* Polynomial ℤ).mapMatrix (zigMat n)).det
        = (((C : ℤ →+* Polynomial ℤ).mapMatrix (zigMat n)ᵀ).det *
           ((C : ℤ →+* Polynomial ℤ).mapMatrix (zigMat n)).det) * (danzerInv n).charmatrix.det := by ring
      _ = 1 * (danzerInv n).charmatrix.det := by rw [hdetU]
      _ = (danzerInv n).charmatrix.det := one_mul _
  rw [← hcp]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [charpoly_loopMat m (-((-1 : ℤ) ^ (m + 1)))]
  unfold Qpoly
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, map_neg, neg_mul, sub_neg_eq_add]

lemma charpoly_coeff_zero (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) :
    M.charpoly.coeff 0 = (-1 : ℤ) ^ n * M.det := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.charpoly]
  have hev : Polynomial.eval (0 : ℤ) M.charmatrix.det =
      ((Polynomial.evalRingHom (0 : ℤ)).mapMatrix M.charmatrix).det := by
    change (Polynomial.evalRingHom (0 : ℤ)) M.charmatrix.det = _
    rw [RingHom.map_det]
  rw [hev]
  have hmat : (Polynomial.evalRingHom (0 : ℤ)).mapMatrix M.charmatrix = -M := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix, Matrix.sub_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.neg_apply, map_sub, Polynomial.coe_evalRingHom,
      Polynomial.eval_C]
    split_ifs <;> simp
  rw [hmat, Matrix.det_neg, Fintype.card_fin]

/-- Reciprocal polynomial relation between `danzer n` and `danzerInv n`. -/
lemma charpoly_danzer (n : ℕ) (hn : 1 ≤ n) :
    (danzer n).charpoly =
      ∑ k ∈ Finset.range (n + 1), C (T n k) * X ^ (n - k) := by
  set D := danzer n
  set B := danzerInv n
  have hDB : D * B = 1 := danzer_mul_danzerInv n
  have hdet : D.det * B.det = 1 := by
    rw [← Matrix.det_mul, hDB, Matrix.det_one]
  have hBdet_sq : B.det * B.det = 1 := by
    have hpm : B.det = 1 ∨ B.det = -1 :=
      Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨D.det, by linarith⟩)
    rcases hpm with h | h <;> rw [h] <;> norm_num
  have hmul_cp :
      D.charpoly * C B.det = ((X : Polynomial ℤ) • B.map C - 1).det := by
    rw [Matrix.charpoly, RingHom.map_det (C : ℤ →+* Polynomial ℤ) B, ← Matrix.det_mul]
    congr 1
    rw [Matrix.charmatrix, sub_mul, Matrix.scalar_apply]
    have h1 :
        diagonal (fun _ : Fin n => (X : Polynomial ℤ)) * (C : ℤ →+* Polynomial ℤ).mapMatrix B =
        (X : Polynomial ℤ) • B.map C := by
      ext i j; simp [Matrix.diagonal_mul]
    have h2 : (C : ℤ →+* Polynomial ℤ).mapMatrix D * (C : ℤ →+* Polynomial ℤ).mapMatrix B = 1 := by
      rw [← map_mul, hDB, map_one]
    rw [h1, h2]
  have hcp_eq : D.charpoly = C B.det * ((X : Polynomial ℤ) • B.map C - 1).det := by
    have h1 : C B.det * (D.charpoly * C B.det) = D.charpoly * C (B.det * B.det) := by
      rw [map_mul, mul_left_comm]
    rw [← hmul_cp, h1, hBdet_sq, map_one, mul_one]
  apply Polynomial.toLaurent_injective
  rw [hcp_eq, map_mul]
  set f : Polynomial ℤ →+* LaurentPolynomial ℤ := Polynomial.toLaurent
  have hdet_laurent :
      f (((X : Polynomial ℤ) • B.map C - 1).det) =
      (-1 : LaurentPolynomial ℤ) ^ n * LaurentPolynomial.T (n : ℤ) *
        aeval (LaurentPolynomial.T (-1)) B.charpoly := by
    rw [RingHom.map_det]
    have hmat :
        f.mapMatrix ((X : Polynomial ℤ) • B.map C - 1) =
        (-LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℤ) •
          ((LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial ℤ) •
            (1 : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) -
           B.map (LaurentPolynomial.C)) := by
      apply Matrix.ext
      intro i j
      simp only [f, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, map_sub, map_mul, Polynomial.toLaurent_X, Polynomial.toLaurent_C,
        map_one, smul_eq_mul]
      split_ifs
      · rw [mul_sub, mul_one, neg_mul, ← LaurentPolynomial.T_add]
        simp only [add_neg_cancel, LaurentPolynomial.T_zero]
        ring
      · simp
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
    have hpow : (-LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℤ) ^ n =
        (-1 : LaurentPolynomial ℤ) ^ n * LaurentPolynomial.T (n : ℤ) := by
      rw [neg_eq_neg_one_mul, mul_pow]
      congr 1
      clear hn D B hDB hdet hBdet_sq hmul_cp hcp_eq hmat
      induction n with
      | zero => simp [LaurentPolynomial.T_zero]
      | succ m ih =>
        rw [pow_succ, ih, ← LaurentPolynomial.T_add]
        push_cast
        ring_nf
    rw [hpow]
    congr 1
    set g : Polynomial ℤ →+* LaurentPolynomial ℤ :=
      (aeval (LaurentPolynomial.T (-1 : ℤ)) : Polynomial ℤ →ₐ[ℤ] LaurentPolynomial ℤ).toRingHom
    have haev : aeval (LaurentPolynomial.T (-1 : ℤ)) B.charpoly = (g.mapMatrix B.charmatrix).det := by
      change g (Matrix.det B.charmatrix) = _
      rw [RingHom.map_det]
    rw [haev]
    congr 1
    apply Matrix.ext
    intro i j
    simp only [g, AlgHom.toRingHom_eq_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.charmatrix,
      Matrix.scalar_apply, Matrix.diagonal_apply, map_sub, smul_eq_mul, RingHom.coe_coe]
    split_ifs <;> simp
  rw [hdet_laurent]
  have hBcp : B.charpoly = Qpoly n := charpoly_danzerInv n hn
  rw [hBcp]
  have hrev :
      LaurentPolynomial.T (n : ℤ) * aeval (LaurentPolynomial.T (-1)) (Qpoly n) =
      f (∑ k ∈ Finset.range (n + 1), C ((Qpoly n).coeff k) * X ^ (n - k)) := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (Qpoly_natDegree n)), Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [f, map_mul, map_pow, Polynomial.toLaurent_C, Polynomial.toLaurent_X,
      zsmul_eq_mul]
    have hTp : (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial ℤ) ^ k =
        LaurentPolynomial.T (-(k : ℤ)) := by
      clear hk hkn
      induction k with
      | zero => simp [LaurentPolynomial.T_zero]
      | succ m ih =>
        rw [pow_succ, ih, ← LaurentPolynomial.T_add]
        push_cast
        ring_nf
    have hTp2 : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℤ) ^ (n - k) =
        LaurentPolynomial.T ((n - k : ℕ) : ℤ) := by
      generalize n - k = d
      induction d with
      | zero => simp [LaurentPolynomial.T_zero]
      | succ m ih =>
        rw [pow_succ, ih, ← LaurentPolynomial.T_add]
        push_cast
        ring_nf
    have hC : (((Qpoly n).coeff k : ℤ) : LaurentPolynomial ℤ) =
        LaurentPolynomial.C ((Qpoly n).coeff k) := by
      exact (map_intCast (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ) _).symm
    rw [hTp, hTp2, hC, ← mul_assoc, mul_comm (LaurentPolynomial.T (n : ℤ)), mul_assoc,
      ← LaurentPolynomial.T_add]
    congr 2
    omega
  calc f (C B.det) * ((-1) ^ n * LaurentPolynomial.T (n : ℤ) * aeval (LaurentPolynomial.T (-1)) (Qpoly n))
      = f (C ((-1 : ℤ) ^ n * B.det)) *
          (LaurentPolynomial.T (n : ℤ) * aeval (LaurentPolynomial.T (-1)) (Qpoly n)) := by
        simp only [f, map_mul, map_pow, map_neg, map_one, Polynomial.toLaurent_C]
        ring
    _ = f (C ((Qpoly n).coeff 0)) *
          f (∑ k ∈ Finset.range (n + 1), C ((Qpoly n).coeff k) * X ^ (n - k)) := by
        rw [hrev, ← hBcp, charpoly_coeff_zero]
    _ = f (∑ k ∈ Finset.range (n + 1), C (T n k) * X ^ (n - k)) := by
        rw [← map_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [← mul_assoc, ← map_mul, Qpoly_coeff_mul_zero n k hn hkn]

/-- Evaluation of `Spoly r` over `ℝ` coincides with `S r`. -/
lemma aeval_Spoly : ∀ (r : ℕ) (t : ℝ), aeval t (Spoly r) = S r t
  | 0, t => by simp [Spoly, S]
  | 1, t => by simp [Spoly, S]
  | r + 2, t => by
    simp [Spoly, S, aeval_Spoly (r + 1) t, aeval_Spoly r t]

/-- Chebyshev identity `S r (2 * cos θ) * sin θ = sin ((r + 1) * θ)`. -/
lemma S_two_cos_mul_sin : ∀ (r : ℕ) (θ : ℝ),
    S r (2 * Real.cos θ) * Real.sin θ = Real.sin ((r + 1 : ℕ) * θ)
  | 0, θ => by simp [S]
  | 1, θ => by
    simp only [S]
    push_cast
    have h := Real.sin_two_mul θ
    linarith
  | r + 2, θ => by
    simp only [S]
    have ih1 := S_two_cos_mul_sin (r + 1) θ
    have ih0 := S_two_cos_mul_sin r θ
    have hstep :
        (2 * Real.cos θ * S (r + 1) (2 * Real.cos θ) - S r (2 * Real.cos θ)) * Real.sin θ =
        2 * Real.cos θ * Real.sin ((r + 2 : ℕ) * θ) - Real.sin ((r + 1 : ℕ) * θ) := by
      calc _ = 2 * Real.cos θ * (S (r + 1) (2 * Real.cos θ) * Real.sin θ) -
               S r (2 * Real.cos θ) * Real.sin θ := by ring
        _ = _ := by rw [ih1, ih0]
    rw [hstep]
    have hadd := Real.sin_add ((r + 2 : ℕ) * θ) θ
    have hsub := Real.sin_sub ((r + 2 : ℕ) * θ) θ
    have h1 : (r + 2 : ℕ) * θ + θ = ((r + 3 : ℕ) : ℝ) * θ := by push_cast; ring
    have h2 : (r + 2 : ℕ) * θ - θ = ((r + 1 : ℕ) : ℝ) * θ := by push_cast; ring
    rw [h1] at hadd
    rw [h2] at hsub
    linarith

lemma danzer_roots (n : ℕ) (hn : 1 < n) (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    aeval (S (n - 1) (2 * (-1) ^ (j + 1) * Real.cos (j * Real.pi / (2 * n + 1))))
      (danzer n).charpoly = 0 := by
  have hn1 : 1 ≤ n := by omega
  set N : ℕ := 2 * n + 1
  set m : ℕ := if j % 2 = 1 then j else N - j
  have hm_odd : m % 2 = 1 := by
    dsimp only [m, N]; split_ifs <;> omega
  have hm_pos : 0 < m := by omega
  have hm_lt : m < N := by
    dsimp only [m, N]; split_ifs <;> omega
  set θ : ℝ := (m : ℝ) * Real.pi / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hphi : 2 * (-1 : ℝ) ^ (j + 1) * Real.cos (j * Real.pi / (2 * n + 1)) = 2 * Real.cos θ := by
    have hN_cast : (2 * (n : ℝ) + 1) = (N : ℝ) := by dsimp only [N]; push_cast; ring
    rw [hN_cast]
    dsimp only [θ, m]
    split_ifs with hjodd
    · have hpow : (-1 : ℝ) ^ (j + 1) = 1 := by
        rw [neg_one_pow_eq_pow_mod_two, show (j + 1) % 2 = 0 by omega]; norm_num
      rw [hpow]; ring
    · have hpow : (-1 : ℝ) ^ (j + 1) = -1 := by
        rw [neg_one_pow_eq_pow_mod_two, show (j + 1) % 2 = 1 by omega]; norm_num
      rw [hpow]
      have hang : ((N - j : ℕ) : ℝ) * Real.pi / (N : ℝ) = Real.pi - (j : ℝ) * Real.pi / (N : ℝ) := by
        rw [Nat.cast_sub (by omega : j ≤ N)]
        field_simp
      rw [hang, Real.cos_pi_sub]
      ring
  rw [hphi]
  set w : ℝ := S (n - 1) (2 * Real.cos θ)
  set β : ℝ := (n : ℝ) * θ
  have hsin_θ : Real.sin θ ≠ 0 := by
    apply ne_of_gt
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [div_lt_iff₀ hN_pos]
      have hm_lt' : (m : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hm_lt
      nlinarith [Real.pi_pos]
  have hw_sin : w * Real.sin θ = Real.sin β := by
    have h := S_two_cos_mul_sin (n - 1) θ
    have hsub : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by
      rw [Nat.sub_add_cancel hn1]
    rw [hsub] at h
    exact h
  have h_inv : 2 * Real.cos β * w = 1 := by
    have hmul : (2 * Real.cos β * w) * Real.sin θ = 1 * Real.sin θ := by
      calc (2 * Real.cos β * w) * Real.sin θ
          = 2 * Real.cos β * (w * Real.sin θ) := by ring
        _ = 2 * Real.cos β * Real.sin β := by rw [hw_sin]
        _ = Real.sin (2 * β) := by rw [Real.sin_two_mul]; ring
        _ = Real.sin ((m : ℝ) * Real.pi - θ) := by
            congr 1
            dsimp only [β, θ, N]
            push_cast
            field_simp
            ring
        _ = Real.sin θ := by
            rw [Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
            have hpow : (-1 : ℝ) ^ m = -1 := by
              rw [neg_one_pow_eq_pow_mod_two, hm_odd]; norm_num
            rw [hpow]; ring
        _ = 1 * Real.sin θ := by ring
    exact mul_right_cancel₀ hsin_θ hmul
  have hsin_β : Real.sin β ≠ 0 := by
    intro hzero
    rw [Real.sin_eq_zero_iff] at hzero
    obtain ⟨k, hk⟩ := hzero
    have heq : (k : ℝ) * (N : ℝ) = (n : ℝ) * (m : ℝ) := by
      have h1 : (k : ℝ) * Real.pi = (n : ℝ) * ((m : ℝ) * Real.pi / (N : ℝ)) := hk
      have hNne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
      have hpine : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp at h1
      exact h1
    have hint : k * (N : ℤ) = (n : ℤ) * (m : ℤ) := by exact_mod_cast heq
    have hdvd : (N : ℤ) ∣ (n : ℤ) * (m : ℤ) := ⟨k, by linarith⟩
    have hcop : IsCoprime (N : ℤ) (n : ℤ) := by
      refine ⟨1, -2, ?_⟩
      dsimp only [N]; push_cast; ring
    have hdvd_m : (N : ℤ) ∣ (m : ℤ) := hcop.dvd_of_dvd_mul_left hdvd
    have hdvd_nat : N ∣ m := Int.ofNat_dvd.mp hdvd_m
    exact absurd (Nat.le_of_dvd hm_pos hdvd_nat) (by omega)
  have hQ_zero : aeval (2 * Real.cos β) (Qpoly n) = 0 := by
    apply mul_right_cancel₀ hsin_β
    rw [zero_mul]
    unfold Qpoly
    simp only [map_add, map_mul, map_pow, map_neg, map_one, aeval_Spoly]
    rw [add_mul, mul_assoc, S_two_cos_mul_sin n β, S_two_cos_mul_sin (n - 1) β]
    rw [Nat.sub_add_cancel hn1]
    have hang : ((n + 1 : ℕ) : ℝ) * β = ((n * m : ℕ) : ℝ) * Real.pi - (n : ℝ) * β := by
      dsimp only [β, θ, N]
      push_cast
      field_simp
      ring
    rw [hang, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
    have hpow : (-1 : ℝ) ^ (n * m) = (-1 : ℝ) ^ n := by
      rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := n)]
      have hmod : (n * m) % 2 = n % 2 := by
        rw [Nat.mul_mod, hm_odd, mul_one, Nat.mod_mod]
      rw [hmod]
    rw [hpow]
    ring
  rw [charpoly_danzer n hn1]
  have hrew :
      aeval w (∑ k ∈ Finset.range (n + 1), C (T n k) * X ^ (n - k)) =
      ((Qpoly n).coeff 0 : ℝ) * w ^ n * aeval (2 * Real.cos β) (Qpoly n) := by
    rw [map_sum, aeval_eq_sum_range' (Nat.lt_succ_of_le (Qpoly_natDegree n)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Qpoly_coeff_mul_zero n k hn1 hkn]
    simp only [map_mul, map_pow, aeval_X, map_intCast, eq_intCast, zsmul_eq_mul]
    have hpow : w ^ n * (2 * Real.cos β) ^ k = w ^ (n - k) := by
      have hsplit : w ^ n = w ^ (n - k) * w ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkn]
      rw [hsplit, mul_assoc, ← mul_pow, mul_comm w, h_inv, one_pow, mul_one]
    calc ((Qpoly n).coeff 0 : ℝ) * ((Qpoly n).coeff k : ℝ) * w ^ (n - k)
        = ((Qpoly n).coeff 0 : ℝ) * ((Qpoly n).coeff k : ℝ) * (w ^ n * (2 * Real.cos β) ^ k) := by
          rw [hpow]
      _ = ((Qpoly n).coeff 0 : ℝ) * w ^ n * (((Qpoly n).coeff k : ℝ) * (2 * Real.cos β) ^ k) := by
          ring
  rw [hrew, hQ_zero, mul_zero]

end OMA.A187660Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a187660.main := by
  intro n hn
  exact ⟨OMA.A187660Proof.charpoly_danzer n (by omega),
         OMA.A187660Proof.danzer_roots n hn⟩
