import OMAStatements.S_mo_456311
import Mathlib

open OMA.S_mo_456311 Polynomial

private lemma prod_sub_range (k : ℕ) :
    ∏ m ∈ Finset.range k, ((k : ℚ) - m) = (k.factorial : ℚ) := by
  rw [← Finset.prod_range_reflect]
  have : ∀ m ∈ Finset.range k, ((k : ℚ) - ((k - 1 - m : ℕ) : ℚ)) = ((m + 1 : ℕ) : ℚ) := by
    intro m hm
    have hm' : m < k := Finset.mem_range.mp hm
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [Finset.prod_congr rfl this, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]

private lemma prod_erase (n j : ℕ) (hj : j ≤ n) :
    ∏ m ∈ (Finset.range (n + 1)).erase j, ((j : ℚ) - m) =
      (-1) ^ (n - j) * ((j.factorial : ℚ) * ((n - j).factorial : ℚ)) := by
  induction n with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp
  | succ n ih =>
    rcases Nat.lt_or_ge n j with h | h
    · obtain rfl : j = n + 1 := by omega
      rw [Finset.range_add_one, Finset.erase_insert (by simp), prod_sub_range]
      simp
    · have hmem : n + 1 ∉ (Finset.range (n + 1)).erase j := by simp
      rw [Finset.range_add_one, Finset.erase_insert_of_ne (by omega), Finset.prod_insert hmem,
        ih h]
      have e1 : n + 1 - j = (n - j) + 1 := by omega
      rw [e1, Nat.factorial_succ, pow_succ]
      have e2 : ((j : ℚ) - ((n + 1 : ℕ) : ℚ)) = -(((n - j + 1 : ℕ)) : ℚ) := by
        rw [Nat.cast_add (n - j), Nat.cast_sub h]
        push_cast
        ring
      rw [e2]
      push_cast
      ring

theorem OMA.solution : type_of% @OMA.S_mo_456311.main := by
  intro n
  set P : Fin (n + 1) → ℚ[X] :=
    fun j => ∏ m ∈ (Finset.range (n + 1)).erase (j : ℕ), (X - C (m : ℚ)) with hP
  set K : Fin (n + 1) → ℚ := fun j =>
    (-1 : ℚ) ^ (n - (j : ℕ)) / (((j : ℕ).factorial : ℚ) * ((n - (j : ℕ)).factorial : ℚ)) with hK
  set N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := Matrix.of fun i j => K j * (P j).coeff (i : ℕ)
    with hN
  have hdeg : ∀ j : Fin (n + 1), (P j).natDegree < n + 1 := by
    intro j
    simp only [hP, natDegree_finsetProd_X_sub_C_eq_card]
    rw [Finset.card_erase_of_mem (by simp [j.isLt]), Finset.card_range]
    omega
  have hMN : M n * N = 1 := by
    ext r j
    rw [Matrix.mul_apply]
    simp only [M, hN, Matrix.of_apply]
    have hsum : ∑ c : Fin (n + 1), ((r : ℕ) : ℚ) ^ (c : ℕ) * (K j * (P j).coeff (c : ℕ)) =
        K j * (P j).eval ((r : ℕ) : ℚ) := by
      rw [eval_eq_sum_range' (hdeg j), Finset.mul_sum]
      rw [Fin.sum_univ_eq_sum_range (fun c => ((r : ℕ) : ℚ) ^ c * (K j * (P j).coeff c)) (n + 1)]
      refine Finset.sum_congr rfl fun c _ => ?_
      ring
    rw [hsum]
    simp only [hP, eval_prod, eval_sub, eval_X, eval_C]
    by_cases hrj : r = j
    · subst hrj
      rw [Matrix.one_apply_eq, prod_erase n r (by omega), hK]
      have h1 : ((r : ℕ).factorial : ℚ) ≠ 0 := by positivity
      have h2 : ((n - (r : ℕ)).factorial : ℚ) ≠ 0 := by positivity
      field_simp
      rw [← pow_mul, mul_comm, pow_mul]
      simp
    · rw [Matrix.one_apply_ne hrj]
      have hr : (r : ℕ) ∈ (Finset.range (n + 1)).erase (j : ℕ) := by
        simp only [Finset.mem_erase, Finset.mem_range]
        exact ⟨fun h => hrj (Fin.ext h), r.isLt⟩
      rw [Finset.prod_eq_zero hr (by ring), mul_zero]
  intro i j
  rw [Matrix.inv_eq_right_inv hMN]
  simp [hN, hK, hP]
