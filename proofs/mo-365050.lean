import OMAStatements.S_mo_365050

open Filter
open scoped BigOperators Topology

namespace MO365050

open OMA.S_mo_365050

private theorem wealth_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {n : ℕ} (w : Fin n → Bool) (k : ℕ) : 0 < wealth a b w k := by
  unfold wealth
  apply Finset.prod_pos
  intro i _
  split
  · split <;> assumption
  · norm_num

private theorem wealth_last_le (n : ℕ) (w : Fin (n+1) → Bool) :
    wealth (1/4) 8 w (n+1) ≤ 8 * wealth (1/4) 8 w n := by
  unfold wealth
  rw [Finset.prod_range_succ, dif_pos (Nat.lt_succ_self n)]
  have hw := (wealth_pos (by norm_num : (0:ℝ) < 1/4) (by norm_num : (0:ℝ) < 8) w n).le
  change wealth (1/4) 8 w n * (if w ⟨n, Nat.lt_succ_self n⟩ then 1/4 else 8) ≤ _
  rw [mul_comm (8:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hw
  split <;> norm_num

private theorem quotient_path_le (n : ℕ) (w : Fin (n+1) → Bool) :
    wealth (1/4) 8 w (n+1) / (∑ k ∈ Finset.range (n+1), wealth (1/4) 8 w k)^2 ≤ 8 := by
  let S := ∑ k ∈ Finset.range (n+1), wealth (1/4) 8 w k
  have hw k := (wealth_pos (by norm_num : (0:ℝ) < 1/4) (by norm_num : (0:ℝ) < 8) w k).le
  have hs : 1 ≤ S := by
    have H := Finset.single_le_sum (f := wealth (1/4) 8 w) (fun i (_ : i ∈ Finset.range (n+1)) => hw i)
      (Finset.mem_range.mpr (Nat.zero_lt_succ n))
    simpa [wealth, S] using H
  have hlast : wealth (1/4) 8 w n ≤ S :=
    Finset.single_le_sum (fun i _ => hw i) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  change wealth (1/4) 8 w (n+1) / S^2 ≤ 8
  apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < S))).2
  calc
    wealth (1/4) 8 w (n+1) ≤ 8 * wealth (1/4) 8 w n := wealth_last_le n w
    _ ≤ 8*S := by linarith
    _ ≤ 8*S^2 := by nlinarith only [mul_nonneg (show 0 ≤ S by linarith) (show 0 ≤ S-1 by linarith)]

private theorem quotient_le (n : ℕ) : quotientExpectation (1/4) 8 n ≤ 8 := by
  cases n with
  | zero => norm_num [quotientExpectation, wealth]
  | succ n =>
    unfold quotientExpectation
    apply (div_le_iff₀ (by positivity)).2
    calc
      _ ≤ ∑ _w : Fin (n+1) → Bool, (8:ℝ) := Finset.sum_le_sum fun w _ => quotient_path_le n w
      _ = _ := by simp [Fintype.card_pi, mul_comm]

private theorem quotient_nonneg (n : ℕ) : 0 ≤ quotientExpectation (1/4) 8 n := by
  unfold quotientExpectation
  exact div_nonneg
    (Finset.sum_nonneg fun w _ =>
      div_nonneg (wealth_pos (by norm_num) (by norm_num) w n).le (sq_nonneg _))
    (by positivity)

private theorem guessedNormalizer_ge (n : ℕ) :
    (2:ℝ)^n ≤ guessedNormalizer (1/4) 8 n := by
  let w : Fin n → Bool := fun _ => true
  have hh : wealth (1/4) 8 w n = (1/4:ℝ)^n := by
    unfold wealth
    calc
      _ = ∏ _i ∈ Finset.range n, (1/4:ℝ) := by
        apply Finset.prod_congr rfl
        intro i hi
        simp only [dif_pos (Finset.mem_range.mp hi), w, if_true]
      _ = _ := by simp
  have hw : 1 / wealth (1/4) 8 w n ≤
      ∑ v : Fin n → Bool, 1 / wealth (1/4) 8 v n :=
    Finset.single_le_sum (fun v _ => one_div_nonneg.mpr (wealth_pos (by norm_num) (by norm_num) v n).le)
      (Finset.mem_univ w)
  unfold guessedNormalizer
  apply (le_div_iff₀ (by positivity)).2
  have he : (2:ℝ)^n * 2^n = 1 / (1/4:ℝ)^n := by
    rw [← mul_pow, ← one_div_pow]
    norm_num
  rwa [he, ← hh]

theorem quotient_ratio_zero :
    Tendsto (fun n => quotientExpectation (1/4) 8 n / guessedNormalizer (1/4) 8 n) atTop (𝓝 0) := by
  have hn n : 0 < guessedNormalizer (1/4) 8 n :=
    (show (0:ℝ) < 2^n by positivity).trans_le (guessedNormalizer_ge n)
  have he : Tendsto (fun n : ℕ => 8 / (2:ℝ)^n) atTop (𝓝 0) := by
    have H := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (8:ℝ)
    simp only [mul_zero] at H
    convert H using 1
    ext n
    rw [one_div_pow, div_eq_mul_inv, one_div]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
  · intro n
    exact div_nonneg (quotient_nonneg n) (hn n).le
  · intro n
    exact div_le_div₀ (by norm_num) (quotient_le n) (by positivity) (guessedNormalizer_ge n)

end MO365050

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365050.main) := by
  intro h
  obtain ⟨c, hc, hlim⟩ := h (1/4) 8 (by norm_num) (by norm_num) (by norm_num)
  exact hc.ne' (tendsto_nhds_unique hlim MO365050.quotient_ratio_zero)
