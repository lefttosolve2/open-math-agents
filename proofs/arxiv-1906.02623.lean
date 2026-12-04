import OMAStatements.S_arxiv_1906_02623

open Matrix

namespace OMA.X_arxiv_1906_02623

def L (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i k => ((i : ℕ).choose (k : ℕ) : ℤ)
def T (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun m k => if (m : ℕ) = k then 1 else if (m : ℕ) + 1 = k then 1 else 0
def Q (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun k j => ((j : ℕ).choose (k : ℕ) : ℤ)

theorem LTprod (n : ℕ) (i k : Fin n) : (L n * T n) i k = (((i : ℕ) + 1).choose (k : ℕ) : ℤ) := by
  simp only [mul_apply, L, T, of_apply, mul_ite, mul_one, mul_zero]
  have h1 : ∀ m : Fin n, (if (m : ℕ) = k then ((i : ℕ).choose m : ℤ) else
      if (m : ℕ) + 1 = k then ((i : ℕ).choose m : ℤ) else 0) =
      (if m = k then ((i : ℕ).choose m : ℤ) else 0) +
      (if (m : ℕ) + 1 = k then ((i : ℕ).choose m : ℤ) else 0) := by
    intro m
    by_cases hm : m = k
    · subst hm
      simp
    · have hm' : (m : ℕ) ≠ k := fun h => hm (Fin.ext h)
      simp [hm, hm']
  rw [Finset.sum_congr rfl (fun m _ => h1 m), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
  · rw [Finset.sum_eq_zero (fun m _ => by rw [if_neg (by omega)]), hk]
    simp
  · let m0 : Fin n := ⟨(k : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single m0]
    · have e : (m0 : ℕ) + 1 = k := by simp [m0]; omega
      rw [if_pos e]
      obtain ⟨j, hj⟩ : ∃ j, (k : ℕ) = j + 1 := ⟨(k : ℕ) - 1, by omega⟩
      have hm0 : (m0 : ℕ) = j := by simp [m0]; omega
      rw [hm0, hj, Nat.choose_succ_succ']
      push_cast
      ring
    · intro m _ hm
      rw [if_neg]
      intro h
      apply hm
      ext
      simp [m0]
      omega
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem vand (n : ℕ) (i j : Fin n) :
    (((i : ℕ) + 1 + (j : ℕ)).choose ((i : ℕ) + 1) : ℤ) =
      ∑ k : Fin n, (((i : ℕ) + 1).choose (k : ℕ) : ℤ) * ((j : ℕ).choose (k : ℕ) : ℤ) := by
  rw [Nat.choose_symm_add, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  rw [Fin.sum_univ_eq_sum_range (fun k => (((i : ℕ) + 1).choose k : ℤ) * ((j : ℕ).choose k : ℤ)) n]
  have hjn : (j : ℕ) + 1 ≤ n := j.isLt
  rw [← Finset.sum_range_add_sum_Ico _ hjn]
  have hzero : ∑ k ∈ Finset.Ico ((j : ℕ) + 1) n,
      (((i : ℕ) + 1).choose k : ℤ) * ((j : ℕ).choose k : ℤ) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega : (j : ℕ) < k)]
    simp
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [Nat.choose_symm (by omega : k ≤ (j : ℕ))]

end OMA.X_arxiv_1906_02623

open OMA.X_arxiv_1906_02623 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1906_02623.main := by
  intro n _
  have hM : OMA.S_arxiv_1906_02623.binomMatrix n = L n * T n * Q n := by
    ext i j
    rw [mul_apply]
    simp only [LTprod, Q, of_apply]
    unfold OMA.S_arxiv_1906_02623.binomMatrix
    rw [of_apply, vand]
  have hL : (L n).det = 1 := by
    rw [det_of_isLowerTriangular (L n)]
    · simp [L]
    · intro i j hij
      simp only [L, of_apply]
      have : (i : ℕ) < j := hij
      rw [Nat.choose_eq_zero_of_lt this]
      simp
  have hT : (T n).det = 1 := by
    rw [det_of_isUpperTriangular]
    · simp [T]
    · intro i j hij
      simp only [T, of_apply]
      have : (j : ℕ) < i := hij
      rw [if_neg (by omega), if_neg (by omega)]
  have hQ : (Q n).det = 1 := by
    rw [det_of_isUpperTriangular]
    · simp [Q]
    · intro i j hij
      simp only [Q, of_apply]
      have : (j : ℕ) < i := hij
      rw [Nat.choose_eq_zero_of_lt this]
      simp
  rw [hM, det_mul, det_mul, hL, hT, hQ]
  norm_num
