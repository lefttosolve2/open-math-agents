import OMAStatements.S_mo_427719

open Finset Polynomial OMA.S_mo_427719

private theorem entry_eq_zero (a : ℕ → ℂ) (j n : ℕ) (h : n ≤ j) :
    entry a j n = 0 := by
  induction j generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    simp [hn, entry]
  | succ j ih =>
    rw [entry]
    apply sum_eq_zero
    intro k hk
    rw [mem_range] at hk
    rw [ih k (by omega), mul_zero]

private theorem eval_binomial (j : ℕ) (x : ℂ) :
    (binomialPolynomial j).eval x = Ring.choose x j := by
  rw [binomialPolynomial, eval_mul, eval_C, eval_map, Ring.choose_eq_smul]
  rw [← eval₂_smulOneHom_eq_smeval, smul_eq_mul]
  congr 2
  ext z
  simp

theorem OMA.solution : type_of% @OMA.S_mo_427719.main := by
  intro a _ha
  let P : ℕ → Polynomial ℂ :=
    fun n => ∑ j ∈ range n, C (entry a j n) * binomialPolynomial j
  have heval (n : ℕ) (x : ℂ) :
      (P n).eval x = ∑ j ∈ range n, entry a j n * Ring.choose x j := by
    simp [P, eval_finsetSum, eval_binomial]
  refine ⟨P, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · simp [P, entry, binomialPolynomial]
  · intro n hn
    rw [heval]
    apply sum_eq_zero
    intro j hj
    cases j with
    | zero => simp [entry, show n ≠ 1 by omega]
    | succ j => simp [Ring.choose_zero_succ]
  · intro n
    apply natDegree_sum_le_of_forall_le
    intro j hj
    rw [mem_range] at hj
    change (C (entry a j n) * (C ((j.factorial : ℂ)⁻¹) *
      (descPochhammer ℤ j).map (Int.castRingHom ℂ))).natDegree ≤ n - 1
    calc
      _ ≤ ((descPochhammer ℤ j).map (Int.castRingHom ℂ)).natDegree :=
        (natDegree_C_mul_le _ _).trans (natDegree_C_mul_le _ _)
      _ ≤ (descPochhammer ℤ j).natDegree := natDegree_map_le
      _ = j := descPochhammer_natDegree ℤ j
      _ ≤ n - 1 := by omega
  · intro n hn x
    have hpad (k : ℕ) (hk : k ≤ n) :
        (P k).eval x = ∑ j ∈ range n, entry a j k * Ring.choose x j := by
      rw [heval]
      apply sum_subset (range_mono hk)
      intro j _ hj
      simp only [mem_range, not_lt] at hj
      rw [entry_eq_zero _ _ _ hj, zero_mul]
    have hstep (j : ℕ) :
        entry a (j + 1) n * Ring.choose (x + 1) (j + 1) -
          entry a (j + 1) n * Ring.choose x (j + 1) =
        entry a (j + 1) n * Ring.choose x j := by
      rw [Ring.choose_succ_succ]
      ring
    have hdiff : (P n).eval (x + 1) - (P n).eval x =
        ∑ j ∈ range n, entry a (j + 1) n * Ring.choose x j := by
      rw [heval, heval, ← sum_sub_distrib]
      cases n with
      | zero => omega
      | succ n =>
        rw [sum_range_succ']
        simp only [Ring.choose_zero_right, mul_one, sub_self, add_zero, hstep]
        rw [sum_range_succ, entry_eq_zero a (n + 1) (n + 1) le_rfl,
          zero_mul, add_zero]
    have hsum : (∑ j ∈ range n, entry a (j + 1) n * Ring.choose x j) =
        ∑ k ∈ range n, bell a n k * (P k).eval x := by
      simp only [entry]
      simp_rw [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      rw [hpad k (Nat.le_of_lt (mem_range.mp hk)), mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    linear_combination hdiff.trans hsum
