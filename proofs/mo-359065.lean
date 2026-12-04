import OMAStatements.S_mo_359065
import Mathlib

open OMA.S_mo_359065 Filter
open scoped Topology BigOperators

private def Zs (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1),
  ((2 * (k : ℤ) - n) * (n.choose k : ℤ) * (n.descFactorial k : ℤ) * (n : ℤ) ^ (n - k) * 2 ^ k)

private theorem Zs_odd (n : ℕ) (hn : Odd n) : Odd (Zs n) := by
  unfold Zs
  rw [Finset.sum_range_succ']
  apply Even.add_odd
  · apply Finset.even_sum
    intro k _
    exact even_iff_two_dvd.mpr (Dvd.dvd.mul_left (dvd_pow_self 2 (by omega)) _)
  · have hn' : Odd (n : ℤ) := hn.natCast
    simp only [Nat.cast_zero, mul_zero, zero_sub, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Nat.descFactorial_zero, Nat.sub_zero, pow_zero]
    rw [neg_mul]
    exact (hn'.mul (hn'.pow)).neg

private theorem w_nonneg (n k : ℕ) : 0 ≤ weight n n k (1 / 2) 0 := by
  unfold weight
  split_ifs
  · have : (0 : ℝ) ≤ (1 - 1 / 2) / (1 / 2) := by norm_num
    have : (0 : ℝ) ≤ (n : ℝ) * (1 / 2 + 0) := by positivity
    positivity
  · exact le_rfl

private theorem w_zero_pos (n : ℕ) (hn : 0 < n) : 0 < weight n n 0 (1 / 2) 0 := by
  unfold weight
  rw [if_pos (Nat.zero_le _)]
  have : (0 : ℝ) < (n : ℝ) * (1 / 2 + 0) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.descFactorial_zero, pow_zero, one_mul,
    Nat.sub_zero]
  positivity

private theorem term_eq (n k : ℕ) (hk : k ≤ n) :
    (((2 * (k : ℤ) - n) * (n.choose k : ℤ) * (n.descFactorial k : ℤ) * (n : ℤ) ^ (n - k) * 2 ^ k : ℤ) : ℝ)
      = 2 ^ n * ((2 * (k : ℝ) - n) * weight n n k (1 / 2) 0) := by
  unfold weight
  rw [if_pos hk]
  push_cast
  have h2 : (2 : ℝ) ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  have h3 : ((1 : ℝ) - 1 / 2) / (1 / 2) = 1 := by norm_num
  have h4 : (n : ℝ) * (1 / 2 + 0) = (n : ℝ) / 2 := by ring
  rw [h2, h3, h4, one_pow, div_pow]
  have h5 : (2 : ℝ) ^ (n - k) ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359065.main) := by
  intro h
  have hm : Tendsto (fun n : ℕ => (((fun n : ℕ => n) n : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp [div_self this]
  obtain ⟨C, _, hev⟩ := h (1 / 2) (by norm_num) (by norm_num) (fun _ => 0) (fun n => n)
    (fun _ => by norm_num) tendsto_const_nhds hm
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hn := hN (2 * N + 1) (by omega)
  set n := 2 * N + 1 with hn_def
  have hnpos : 0 < n := by omega
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
  simp only [div_self hn0, sub_self, abs_zero, add_zero, mul_zero] at hn
  have hmean : mean n n (1 / 2) 0 = (n : ℝ) / 2 := by
    have := abs_nonpos_iff.mp hn
    rw [sub_eq_zero, div_eq_iff hn0] at this
    linarith
  set Den := ∑ k ∈ Finset.range (n + 1), weight n n k (1 / 2) 0 with hDen
  set Num := ∑ k ∈ Finset.range (n + 1), (k : ℝ) * weight n n k (1 / 2) 0 with hNum
  have hDpos : 0 < Den := by
    apply Finset.sum_pos' (fun k _ => w_nonneg n k)
    exact ⟨0, by simp, w_zero_pos n hnpos⟩
  have hNum_eq : Num = (n : ℝ) / 2 * Den := by
    have : mean n n (1 / 2) 0 = Num / Den := rfl
    rw [this, div_eq_iff hDpos.ne'] at hmean
    exact hmean
  have hsum0 : ∑ k ∈ Finset.range (n + 1), (2 * (k : ℝ) - n) * weight n n k (1 / 2) 0 = 0 := by
    have : ∑ k ∈ Finset.range (n + 1), (2 * (k : ℝ) - n) * weight n n k (1 / 2) 0 =
        2 * Num - n * Den := by
      rw [hNum, hDen, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [this, hNum_eq]
    ring
  have hZ : ((Zs n : ℤ) : ℝ) = 0 := by
    unfold Zs
    rw [Int.cast_sum]
    rw [Finset.sum_congr rfl (fun k hk => term_eq n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))]
    rw [← Finset.mul_sum, hsum0, mul_zero]
  have hZ0 : Zs n = 0 := by exact_mod_cast hZ
  have hodd := Zs_odd n ⟨N, rfl⟩
  rw [hZ0] at hodd
  exact absurd hodd (by decide)
