import OMAStatements.S_mo_266525

open OMA.S_mo_266525

private theorem recurrence (n : ℕ) (hn : 1 ≤ n) :
    4 * ((n : ℝ) + 1) ^ 2 * a (n + 1) = 4 * (n : ℝ) ^ 2 * a n + a (n + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hg : Real.Gamma ((n : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h₁ : Real.Gamma ((n : ℝ) + 1) = (n : ℝ) * Real.Gamma n :=
    Real.Gamma_add_one hn'.ne'
  have h₂ : Real.Gamma ((n : ℝ) + 1 + 1 / 2) =
      ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) := by
    rw [add_right_comm, Real.Gamma_add_one (by positivity : (n : ℝ) + 1 / 2 ≠ 0)]
  have hd₁ : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
  have hd₂ : (n : ℝ) + 1 + 1 / 2 ≠ 0 := by positivity
  simp only [a, Nat.cast_add, Nat.cast_one, h₁, h₂]
  field_simp [hg, hd₁, hd₂]
  ring

private theorem first_term : 3 * a 1 = 8 / Real.pi := by
  have hπ := Real.pi_pos
  have hs := Real.sq_sqrt hπ.le
  have hs' : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 hπ
  have hg : Real.Gamma ((1 : ℝ) + 1 / 2) = (1 / 2) * Real.sqrt Real.pi := by
    rw [add_comm, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  simp only [a, Nat.cast_one, Real.Gamma_one, hg]
  field_simp [hπ.ne', hs'.ne']
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_266525.main := by
  refine ⟨recurrence, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    simp
    linarith [first_term]
  | succ n hn ih =>
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
      ext i
      simp [Finset.mem_Icc]
      omega, Finset.sum_insert (by simp), ih, Nat.cast_add, Nat.cast_one]
    linarith [recurrence n hn]
