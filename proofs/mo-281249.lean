import OMAStatements.S_mo_281249

open OMA.S_mo_281249
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_281249.main := by
  rintro ⟨E, hadd, -, hb⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ≥0, a = fun n => 2 ^ (n + 1) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (E a 0)
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ → ℝ≥0, b = fun n => if n < N then 2 ^ (n + 1) else 0 := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℝ≥0, c = fun n => if n < N then 0 else 2 ^ (n + 1) := ⟨_, rfl⟩
  have hab : a = b + c := by
    funext n
    simp only [ha, hbdef, hcdef, Pi.add_apply]
    split_ifs <;> simp
  have hbb : ∃ C : ℝ≥0, ∀ n, b n ≤ C := by
    refine ⟨2 ^ (N + 1), fun n => ?_⟩
    simp only [hbdef]
    split_ifs with h
    · exact pow_le_pow_right₀ (by norm_num) (by omega)
    · exact zero_le
  have h1 : E b = fun _ => trace b := hb b hbb
  have htr : trace b = N := by
    unfold trace
    rw [tsum_eq_sum (s := Finset.range N)]
    · have hone : ∀ n ∈ Finset.range N, (2 : ℝ≥0)⁻¹ ^ (n + 1) * b n = 1 := by
        intro n hn
        rw [Finset.mem_range] at hn
        simp only [hbdef, if_pos hn]
        rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
      rw [Finset.sum_congr rfl hone]
      simp
    · intro n hn
      rw [Finset.mem_range] at hn
      simp [hbdef, hn]
  have h2 : E a 0 = E b 0 + E c 0 := by
    rw [hab, hadd, Pi.add_apply]
  have h3 : E b 0 = N := by
    rw [h1]
    exact htr
  have h4 : (N : ℝ≥0) ≤ E a 0 := by
    rw [h2, h3]
    exact le_self_add
  exact absurd hN (not_lt.mpr h4)
