import OMAStatements.S_arxiv_2403_03754
import Mathlib

namespace OMA.P_arxiv_2403_03754

open Polynomial OMA.S_arxiv_2403_03754

/-- Restriction of a vector indexed by naturals to `Fin n`. -/
noncomputable def resV (n : ℕ) (w : ℕ → ℤ[X]) : Fin n → ℤ[X] := fun j => w j

/-- The action of one generator on a row vector. -/
noncomputable def stepT (k : ℕ) (w : ℕ → ℤ[X]) : ℕ → ℤ[X] := fun j =>
  if j + 1 = k then w j * (1 - X) + w k else if j = k then w (k - 1) * X else w j

noncomputable def vecU : ℕ → ℤ[X] := fun j => X ^ j

noncomputable def vecE (r : ℕ) : ℕ → ℤ[X] := fun j => if j = r then 1 else 0

noncomputable def vecF (m : ℕ) : ℕ → ℤ[X] := fun j =>
  if j < m then X ^ j * (1 - X) else if j = m then X ^ m else 0

noncomputable def prodP (n m : ℕ) : Matrix (Fin n) (Fin n) ℤ[X] :=
  ((List.range m).map (fun k => sigma n (k + 1))).prod

lemma vecMul_sigma (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n) (w : ℕ → ℤ[X]) :
    Matrix.vecMul (resV n w) (sigma n k) = resV n (stepT k w) := by
  funext j
  simp only [Matrix.vecMul, dotProduct, stepT, resV]
  split_ifs with h1 h2
  · rw [Fintype.sum_eq_add j ⟨k, hkn⟩
      (fun h => by have h' : (j : ℕ) = k := congrArg Fin.val h; omega)]
    · have e1 : sigma n k j j = 1 - X := by
        simp only [sigma]
        rw [if_pos ⟨h1, h1⟩]
      have e2 : sigma n k ⟨k, hkn⟩ j = 1 := by
        simp only [sigma]
        rw [if_neg (by omega), if_neg (by omega), if_pos ⟨trivial, h1⟩]
      rw [e1, e2, mul_one]
    · intro l hl
      have hl1 : (l : ℕ) ≠ j := fun h => hl.1 (Fin.ext h)
      have hl2 : (l : ℕ) ≠ k := fun h => hl.2 (Fin.ext h)
      have e : sigma n k l j = 0 := by
        simp only [sigma]
        split_ifs <;> first | rfl | omega
      rw [e, mul_zero]
  · rw [Fintype.sum_eq_single (⟨k - 1, by omega⟩ : Fin n)]
    · have e1 : sigma n k ⟨k - 1, by omega⟩ j = X := by
        simp only [sigma]
        rw [if_neg (by omega), if_pos ⟨by omega, h2⟩]
      rw [e1]
    · intro l hl
      have hl1 : (l : ℕ) ≠ k - 1 := fun h => hl (Fin.ext h)
      have e : sigma n k l j = 0 := by
        simp only [sigma]
        split_ifs <;> first | rfl | omega
      rw [e, mul_zero]
  · rw [Fintype.sum_eq_single j]
    · have e1 : sigma n k j j = 1 := by
        simp only [sigma]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos trivial]
      rw [e1, mul_one]
    · intro l hl
      have hl1 : (l : ℕ) ≠ j := fun h => hl (Fin.ext h)
      have e : sigma n k l j = 0 := by
        simp only [sigma]
        split_ifs <;> first | rfl | omega
      rw [e, mul_zero]

lemma stepT_U (k : ℕ) (hk : 1 ≤ k) : stepT k vecU = vecU := by
  funext j
  simp only [stepT, vecU]
  split_ifs with h1 h2
  · subst h1; ring
  · subst h2
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simp [pow_succ]
  · rfl

lemma stepT_E_fix (k r : ℕ) (h1 : r ≠ k) (h2 : r + 1 ≠ k) : stepT k (vecE r) = vecE r := by
  funext j
  simp only [stepT, vecE]
  split_ifs <;> first | omega | simp

lemma stepT_E_move (r : ℕ) (hr : 1 ≤ r) : stepT r (vecE r) = vecE (r - 1) := by
  funext j
  simp only [stepT, vecE]
  split_ifs <;> first | omega | simp

lemma stepT_F (m : ℕ) : stepT (m + 1) (vecF m) = vecF (m + 1) := by
  funext j
  by_cases h1 : j = m
  · subst h1
    simp [stepT, vecF]
  · by_cases h2 : j = m + 1
    · subst h2
      simp [stepT, vecF, pow_succ]
    · simp only [stepT, vecF]
      split_ifs <;> first | omega | rfl

lemma prodP_zero (n : ℕ) : prodP n 0 = 1 := by simp [prodP]

lemma prodP_succ (n m : ℕ) : prodP n (m + 1) = prodP n m * sigma n (m + 1) := by
  simp [prodP, List.range_succ]

lemma U_P (n m : ℕ) (hm : m < n) : Matrix.vecMul (resV n vecU) (prodP n m) = resV n vecU := by
  induction m with
  | zero => rw [prodP_zero, Matrix.vecMul_one]
  | succ m ih =>
    rw [prodP_succ, ← Matrix.vecMul_vecMul, ih (by omega), vecMul_sigma n (m + 1) (by omega) hm,
      stepT_U _ (by omega)]

lemma E_P (n r m : ℕ) (hr : 1 ≤ r) (hm : m < n) :
    Matrix.vecMul (resV n (vecE r)) (prodP n m) =
      if m < r then resV n (vecE r) else resV n (vecE (r - 1)) := by
  induction m with
  | zero => rw [prodP_zero, Matrix.vecMul_one, if_pos (by omega)]
  | succ m ih =>
    rw [prodP_succ, ← Matrix.vecMul_vecMul, ih (by omega)]
    by_cases h : m + 1 < r
    · rw [if_pos (by omega), if_pos h, vecMul_sigma n (m + 1) (by omega) hm,
        stepT_E_fix _ _ (by omega) (by omega)]
    · rw [if_neg h]
      by_cases h' : m < r
      · obtain rfl : r = m + 1 := by omega
        rw [if_pos h', vecMul_sigma n (m + 1) hr hm, stepT_E_move (m + 1) hr]
      · rw [if_neg h', vecMul_sigma n (m + 1) (by omega) hm,
          stepT_E_fix _ _ (by omega) (by omega)]

lemma F_P (n m : ℕ) (hm : m < n) :
    Matrix.vecMul (resV n (vecE 0)) (prodP n m) = resV n (vecF m) := by
  induction m with
  | zero =>
    rw [prodP_zero, Matrix.vecMul_one]
    funext j
    simp [resV, vecE, vecF]
  | succ m ih =>
    rw [prodP_succ, ← Matrix.vecMul_vecMul, ih (by omega), vecMul_sigma n (m + 1) (by omega) hm,
      stepT_F]

lemma U_B (n : ℕ) (hn : 1 ≤ n) :
    Matrix.vecMul (resV n vecU) (prodP n (n - 1)) = resV n vecU :=
  U_P n (n - 1) (by omega)

lemma E_B (n r : ℕ) (hr : 1 ≤ r) (hrn : r < n) :
    Matrix.vecMul (resV n (vecE r)) (prodP n (n - 1)) = resV n (vecE (r - 1)) := by
  rw [E_P n r (n - 1) hr (by omega), if_neg (by omega)]

lemma E0_B (n : ℕ) (hn : 1 ≤ n) :
    Matrix.vecMul (resV n (vecE 0)) (prodP n (n - 1)) =
      (1 - X : ℤ[X]) • resV n vecU + (X ^ n : ℤ[X]) • resV n (vecE (n - 1)) := by
  rw [F_P n (n - 1) (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  funext j
  have hj := j.isLt
  simp only [resV, vecF, vecU, vecE, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.add_sub_cancel]
  rcases Nat.lt_or_ge (j : ℕ) m with h | h
  · have h2 : (j : ℕ) ≠ m := by omega
    rw [if_pos h, if_neg h2]
    ring
  · have h' : (j : ℕ) = m := by omega
    have h3 : ¬ ((j : ℕ) < m) := by omega
    rw [if_neg h3, if_pos h', if_pos h', h']
    ring

lemma U_pow (n : ℕ) (hn : 1 ≤ n) (t : ℕ) :
    Matrix.vecMul (resV n vecU) (prodP n (n - 1) ^ t) = resV n vecU := by
  induction t with
  | zero => rw [pow_zero, Matrix.vecMul_one]
  | succ t ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, U_B n hn]

lemma E_pow (n : ℕ) (t : ℕ) : ∀ r, t ≤ r → r < n →
    Matrix.vecMul (resV n (vecE r)) (prodP n (n - 1) ^ t) = resV n (vecE (r - t)) := by
  induction t with
  | zero =>
    intro r _ _
    rw [pow_zero, Matrix.vecMul_one, Nat.sub_zero]
  | succ t ih =>
    intro r h1 h2
    rw [pow_succ', ← Matrix.vecMul_vecMul, E_B n r (by omega) h2, ih (r - 1) (by omega) (by omega)]
    have h3 : r - 1 - t = r - (t + 1) := by omega
    rw [h3]

lemma row_eq (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ[X]) (i j : Fin n) :
    M i j = Matrix.vecMul (resV n (vecE i)) M j := by
  simp [Matrix.vecMul, dotProduct, resV, vecE, Fin.val_inj]

lemma key (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (hi : i < n) :
    Matrix.vecMul (resV n (vecE i)) (prodP n (n - 1) ^ n) =
      (1 - X : ℤ[X]) • resV n vecU + (X ^ n : ℤ[X]) • resV n (vecE i) := by
  have hsplit : prodP n (n - 1) ^ n =
      prodP n (n - 1) ^ i * (prodP n (n - 1) * prodP n (n - 1) ^ (n - 1 - i)) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  rw [hsplit, ← Matrix.vecMul_vecMul, E_pow n i i le_rfl hi, Nat.sub_self, ← Matrix.vecMul_vecMul,
    E0_B n hn, Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, U_pow n hn,
    E_pow n (n - 1 - i) (n - 1) (by omega) (by omega)]
  have h3 : n - 1 - (n - 1 - i) = i := by omega
  rw [h3]

end OMA.P_arxiv_2403_03754

open OMA.P_arxiv_2403_03754 OMA.S_arxiv_2403_03754 Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_03754.main := by
  intro n hn i j
  have hB : fullTwist n i j =
      Matrix.vecMul (resV n (vecE i)) (prodP n (n - 1) ^ n) j := row_eq n _ i j
  rw [hB, key n (by omega) i i.isLt]
  simp only [resV, vecU, vecE, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos rfl]
    have hs : ∑ m ∈ Finset.univ.erase i, (X : ℤ[X]) ^ (m : ℕ) =
        (∑ m ∈ Finset.range n, (X : ℤ[X]) ^ m) - X ^ (i : ℕ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun m => (X : ℤ[X]) ^ m) n, eq_sub_iff_add_eq,
        Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hg := mul_neg_geom_sum (X : ℤ[X]) n
    rw [hs]
    linear_combination hg
  · have hji : (j : ℕ) ≠ i := fun h => hij (Fin.ext h.symm)
    rw [if_neg hji, if_neg hij]
    ring
