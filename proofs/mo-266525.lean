import OMAStatements.S_mo_266525

open OMA.S_mo_266525

private lemma a_succ (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) =
      (n : ℝ) ^ 2 / (((n : ℝ) + 1 / 2) * ((n : ℝ) + 1 + 1 / 2)) * a n := by
  have hnpos : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n by omega)
  have hhalf : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
  have honehalf : (n : ℝ) + 1 + 1 / 2 ≠ 0 := by positivity
  have hG : Real.Gamma ((n : ℝ) + 1 / 2) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by positivity))
  have htwo : Real.Gamma ((n : ℝ) + 1 + 1 / 2) =
      ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) := by
    rw [show (n : ℝ) + 1 + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 by ring]
    exact Real.Gamma_add_one hhalf
  simp only [a, Nat.cast_add, Nat.cast_one]
  rw [Real.Gamma_add_one (ne_of_gt hnpos), htwo]
  field_simp [hhalf, honehalf, hG]

private lemma a_one : a 1 = 8 / (3 * Real.pi) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hGamma : Real.Gamma (1 + 1 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
    have h := Real.Gamma_add_one (show (1 / 2 : ℝ) ≠ 0 by norm_num)
    rw [Real.Gamma_one_half_eq] at h
    convert h using 1 <;> ring
  simp only [a, Nat.cast_one]
  rw [Real.Gamma_one, hGamma]
  field_simp [ne_of_gt hpi, Real.pi_ne_zero]
  nlinarith [Real.sq_sqrt Real.pi_nonneg]

theorem OMA.solution : type_of% @OMA.S_mo_266525.main := by
  have hrec : ∀ n : ℕ, 1 ≤ n →
      4 * ((n : ℝ) + 1) ^ 2 * a (n + 1) =
        4 * (n : ℝ) ^ 2 * a n + a (n + 1) := by
    intro n hn
    rw [a_succ n hn]
    have hD : (((n : ℝ) + 1 / 2) * ((n : ℝ) + 1 + 1 / 2)) ≠ 0 :=
      mul_ne_zero (by positivity) (by positivity)
    field_simp [hD] <;> ring
  refine ⟨hrec, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_pow,
        mul_one]
      rw [a_one]
      field_simp [Real.pi_ne_zero] <;> ring
  | succ n hn ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
      have h := hrec n hn
      push_cast
      linear_combination -h
