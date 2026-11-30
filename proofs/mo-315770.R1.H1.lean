import OMAReductions.R_mo_315770_R1

open Finset

private lemma tail {p : ℕ} (hp : 2 ≤ p) : ∀ k,
    ∑ i ∈ range (k + 1), (1 : ℚ) / ((p : ℚ) ^ i + 1) + 1 / (((p : ℚ) - 1) * (p : ℚ) ^ k) ≤
      1 / 2 + 1 / ((p : ℚ) - 1)
  | 0 => by norm_num
  | k + 1 => by
    have hp1 : (2 : ℚ) ≤ p := by exact_mod_cast hp
    have hp0 : (p : ℚ) - 1 ≠ 0 := by linarith
    have hpk : (0 : ℚ) < (p : ℚ) ^ (k + 1) := by positivity
    have hpk0 : (p : ℚ) ^ k ≠ 0 := by positivity
    have e : 1 / (((p : ℚ) - 1) * (p : ℚ) ^ k) =
        1 / (((p : ℚ) - 1) * (p : ℚ) ^ (k + 1)) + 1 / (p : ℚ) ^ (k + 1) := by field_simp; ring
    linarith [tail hp k, sum_range_succ (fun i => (1 : ℚ) / ((p : ℚ) ^ i + 1)) (k + 1),
      one_div_le_one_div_of_le hpk (by linarith : (p : ℚ) ^ (k + 1) ≤ (p : ℚ) ^ (k + 1) + 1)]

theorem OMA.solution : OMA.R_mo_315770_R1.H1 := by
  intro p k hp z hz
  have hp2 := hp.two_le
  rw [Nat.divisors_prime_pow hp, sum_map] at hz
  simp only [Function.Embedding.coeFn_mk, Nat.cast_pow] at hz
  have hp1 : (2 : ℚ) ≤ p := by exact_mod_cast hp2
  have hpos : (0 : ℚ) < 1 / (((p : ℚ) - 1) * (p : ℚ) ^ k) := by
    have : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    positivity
  have hup : (z : ℚ) < 1 / 2 + 1 / ((p : ℚ) - 1) := by linarith [tail hp2 k]
  have hlo : (1 : ℚ) / 2 ≤ z := by
    have := single_le_sum (f := fun i => (1 : ℚ) / ((p : ℚ) ^ i + 1)) (fun _ _ => by positivity) (mem_range.2 k.succ_pos)
    rw [hz] at this; norm_num at this; exact this
  have gap (n : ℤ) (h1 : (n : ℚ) < z) (h2 : (z : ℚ) < n + 1) : False := by
    have : n < z := by exact_mod_cast h1
    have : z < n + 1 := by exact_mod_cast h2
    omega
  rcases lt_or_eq_of_le hp2 with hp3 | rfl
  · have : (3 : ℚ) ≤ p := by exact_mod_cast hp3
    exact gap 0 (by push_cast; linarith) (by push_cast; linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) (by linarith : (2 : ℚ) ≤ (p : ℚ) - 1)])
  · rcases lt_or_ge k 2 with hk | hk
    · interval_cases k <;> norm_num [sum_range_succ] at hz <;> exact gap 0 (by push_cast; linarith) (by push_cast; linarith)
    · have h3 : (31 / 30 : ℚ) ≤ z := by
        rw [← hz, show (31 / 30 : ℚ) = ∑ i ∈ range 3, (1 : ℚ) / ((2 : ℚ) ^ i + 1) by norm_num [sum_range_succ]]
        simpa using sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => by positivity
      exact gap 1 (by push_cast; linarith) (by norm_num at hup; push_cast; linarith)
