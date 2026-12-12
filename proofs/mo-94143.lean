import OMAStatements.S_mo_94143

theorem OMA.solution : type_of% @OMA.S_mo_94143.main := by
  have hterm : ∀ k : ℕ, ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2 : ℝ)⁻¹ ^ l) ^ (1 : ℕ)) =
      ((2 : ℝ)⁻¹) ^ (k * (k + 1) / 2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
            ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp), ih]
      simp only [pow_one, sub_sub_cancel, ← pow_add]
      congr 1
      have h2 : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
      have h2' : 2 ∣ (k + 1) * (k + 1 + 1) := (Nat.even_mul_succ_self (k + 1)).two_dvd
      have hmul : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
      omega
  refine ⟨hterm, ?_⟩
  simp_rw [hterm]
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1))
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by
    have h2 : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
    have hle : 2 * k ≤ k * (k + 1) := by
      rcases k with _ | k
      · omega
      · nlinarith
    omega)
