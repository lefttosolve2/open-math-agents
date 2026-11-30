import OMAStatements.S_mo_258536

open OMA.S_mo_258536

theorem OMA.solution : type_of% @OMA.S_mo_258536.main := by
  intro n
  let θ : ℕ → ℝ := fun k => Real.pi * (k : ℝ) / (2 * n + 1)
  let S : ℝ := ∏ k ∈ Finset.Icc 1 n, Real.sin (θ k)
  have hK : K 1 n = ∏ k ∈ Finset.Icc 1 n, 4 * Real.cos (θ k) ^ 2 :=
    Finset.prod_nbij' (fun l => l 0) (fun k _ => k)
      (fun _ hl => Fintype.mem_piFinset.mp hl 0)
      (fun _ hk => Fintype.mem_piFinset.mpr fun _ => hk)
      (fun l _ => funext fun a => by rw [Fin.eq_zero a])
      (fun _ _ => rfl) (fun _ _ => Fin.sum_univ_one _)
  have hSpos : 0 < S := Finset.prod_pos fun k hk => by
    rw [Finset.mem_Icc] at hk
    refine Real.sin_pos_of_pos_of_lt_pi
      (by dsimp [θ]; exact div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))) (by positivity)) ?_
    dsimp [θ]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n + 1)]
    nlinarith [Real.pi_pos, show (k : ℝ) ≤ n from Nat.cast_le.mpr hk.2, show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hdouble : (∏ k ∈ Finset.Icc 1 n, (2 * Real.cos (θ k))) * S = S := by
    calc (∏ k ∈ Finset.Icc 1 n, (2 * Real.cos (θ k))) * S
        = ∏ k ∈ Finset.Icc 1 n, Real.sin (2 * θ k) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun k _ => by rw [Real.sin_two_mul]; ring
      _ = S := by
          refine Finset.prod_nbij' (fun k => if 2 * k ≤ n then 2 * k else 2 * n + 1 - 2 * k)
            (fun m => if m % 2 = 0 then m / 2 else (2 * n + 1 - m) / 2)
            (fun k hk => by rw [Finset.mem_Icc] at hk ⊢; split_ifs <;> omega)
            (fun m hm => by rw [Finset.mem_Icc] at hm ⊢; split_ifs <;> omega)
            (fun k hk => by rw [Finset.mem_Icc] at hk; split_ifs <;> omega)
            (fun m hm => by rw [Finset.mem_Icc] at hm; split_ifs <;> omega)
            (fun k hk => ?_)
          rw [Finset.mem_Icc] at hk
          split_ifs
          · congr 1; dsimp [θ]; push_cast; ring
          · rw [← Real.sin_pi_sub]; congr 1; dsimp [θ]
            rw [Nat.cast_sub (by omega : 2 * k ≤ 2 * n + 1)]; push_cast; field_simp
  have hcos : ∏ k ∈ Finset.Icc 1 n, (2 * Real.cos (θ k)) = 1 :=
    mul_right_cancel₀ hSpos.ne' (hdouble.trans (one_mul S).symm)
  rw [hK, show (∏ k ∈ Finset.Icc 1 n, 4 * Real.cos (θ k) ^ 2) = (∏ k ∈ Finset.Icc 1 n, 2 * Real.cos (θ k)) ^ 2 from
    (Finset.prod_congr rfl fun _ _ => by ring).trans (Finset.prod_pow _ _ _), hcos, one_pow]
