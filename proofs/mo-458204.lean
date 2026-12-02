import OMAStatements.S_mo_458204

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_458204.main := by
  intro n hn x hx
  set M := univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ x with hM
  obtain ⟨k, -, hk⟩ := exists_mem_eq_sup' (⟨⟨0, hn⟩, mem_univ _⟩ : (univ : Finset (Fin n)).Nonempty) x
  have hle : ∀ i, x i ≤ M := fun i => le_sup' x (mem_univ i)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set S := ∑ i, x i with hS
  set Q := ∑ i, x i ^ 2 with hQ
  set d : Fin n → ℝ := fun i => M - x i with hd
  have hd0 : ∀ i, 0 ≤ d i := fun i => sub_nonneg.mpr (hle i)
  have hdk : d k = 0 := by simp only [hd]; rw [← hk, sub_self]
  set D := ∑ i, d i with hD
  have hDeq : D = n * M - S := by
    simp only [hD, hd, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  have hD0 : 0 ≤ D := sum_nonneg fun i _ => hd0 i
  set T := ∑ i, d i ^ 2 with hT
  have hT0 : 0 ≤ T := sum_nonneg fun i _ => sq_nonneg _
  have hTeq : T = n * M ^ 2 - 2 * M * S + Q := by
    have : ∀ i, d i ^ 2 = M ^ 2 - 2 * M * x i + x i ^ 2 := fun i => by simp only [hd]; ring
    simp only [hT, this, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum]
    rfl
  have hvar : n * Q - S ^ 2 = n * T - D ^ 2 := by rw [hTeq, hDeq]; ring
  have hCS : D ^ 2 ≤ (n - 1) * T := by
    have h1 : D = ∑ i ∈ univ.erase k, d i := by
      rw [hD, ← sum_erase_add _ _ (mem_univ k), hdk, add_zero]
    have h2 : T = ∑ i ∈ univ.erase k, d i ^ 2 := by
      rw [hT, ← sum_erase_add _ _ (mem_univ k), hdk]; ring
    have cs := sum_mul_sq_le_sq_mul_sq (univ.erase k) (fun _ => (1 : ℝ)) d
    simp only [one_mul, one_pow, sum_const, card_erase_of_mem (mem_univ k), card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at cs
    have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; simp
    rw [hc] at cs
    rw [h1, h2]; exact cs
  have hsq : T ≤ D ^ 2 := by
    have hdD : ∀ i, d i ≤ D := fun i => single_le_sum (fun j _ => hd0 j) (mem_univ i)
    calc T = ∑ i, d i * d i := by simp only [hT, sq]
      _ ≤ ∑ i, d i * D := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdD i) (hd0 i)
      _ = D ^ 2 := by rw [← sum_mul, sq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hnpos]; linarith
  · have hMk : M = x k := hk
    rw [hMk]; exact single_le_sum (fun i _ => (hx i).le) (mem_univ k)
  · rw [le_div_iff₀ hnpos]
    have harg : 0 ≤ ((n : ℝ) - 1) * (n * Q - S ^ 2) := by
      rw [hvar]; apply mul_nonneg (by linarith); nlinarith
    have : D ≤ Real.sqrt (((n : ℝ) - 1) * (n * Q - S ^ 2)) := by
      rw [Real.le_sqrt hD0 harg, hvar]
      nlinarith [mul_le_mul_of_nonneg_left hCS hnpos.le]
    linarith
  · rw [div_le_iff₀ hnpos]
    have : Real.sqrt ((n * Q - S ^ 2) / ((n : ℝ) - 1)) ≤ D := by
      rcases eq_or_lt_of_le hn1 with h1 | h1
      · rw [← h1, sub_self, div_zero, Real.sqrt_zero]; exact hD0
      · rw [Real.sqrt_le_left hD0, div_le_iff₀ (by linarith), hvar]
        nlinarith [mul_le_mul_of_nonneg_left hsq hnpos.le]
    linarith
