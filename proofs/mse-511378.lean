import OMAStatements.S_mse_511378

open OMA.S_mse_511378
open scoped BigOperators

private lemma summable_one_div_nat_add_sq (c : ℕ) :
    Summable (fun n : ℕ => (1 : ℝ) / ((n + c : ℕ) : ℝ) ^ 2) := by
  have h : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.2 (by norm_num)
  exact (summable_nat_add_iff c).2 h

private lemma summable_half_one_div_nat_add_sq (c : ℕ) :
    Summable (fun n : ℕ => ((1 : ℝ) / ((n + c : ℕ) : ℝ) ^ 2) / 2) := by
  simpa using (summable_one_div_nat_add_sq c).div_const 2

private lemma summable_zetaThree_seq :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 3) := by
  have h := summable_one_div_nat_add_sq 1
  refine Summable.of_norm_bounded h ?_
  intro n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hx : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hpow : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg ((n : ℝ) + 1)) (sub_nonneg.mpr hx)]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hle : (1 : ℝ) / ((n : ℝ) + 1) ^ 3 ≤ 1 / ((n : ℝ) + 1) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) hpow
  simpa only [Nat.cast_add, Nat.cast_one] using hle

private lemma tsum_nat_telescope {q : ℕ → ℝ} (hq : Summable q) :
    (∑' n, (q n - q (n + 1))) = q 0 := by
  have hqs : Summable (fun n => q (n + 1)) := (summable_nat_add_iff 1).2 hq
  rw [Summable.tsum_sub hq hqs]
  have h := hq.tsum_eq_zero_add
  linarith

private lemma cube_telescope_lower {k : ℝ} (hk : 0 < k) :
    (1 / k ^ 2) / 2 - (1 / (k + 1) ^ 2) / 2 ≤ 1 / k ^ 3 := by
  have hk1 : 0 < k + 1 := by linarith
  have heq :
      (1 / k ^ 2) / 2 - (1 / (k + 1) ^ 2) / 2 =
        (2 * k + 1) / (2 * k ^ 2 * (k + 1) ^ 2) := by
    field_simp [hk.ne', hk1.ne'] ; ring
  rw [heq]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hnonneg : 0 ≤ k ^ 2 * (3 * k + 2) :=
    mul_nonneg (sq_nonneg k) (by linarith)
  nlinarith

private lemma cube_telescope_upper {k : ℝ} (hk : 1 < k) :
    1 / k ^ 3 ≤ (1 / (k - 1) ^ 2) / 2 - (1 / k ^ 2) / 2 := by
  have hk0 : 0 < k := by linarith
  have hkm : 0 < k - 1 := by linarith
  have heq :
      (1 / (k - 1) ^ 2) / 2 - (1 / k ^ 2) / 2 =
        (2 * k - 1) / (2 * k ^ 2 * (k - 1) ^ 2) := by
    field_simp [hk0.ne', hkm.ne'] ; ring
  rw [heq]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hnonneg : 0 ≤ k ^ 2 * (3 * k - 2) :=
    mul_nonneg (sq_nonneg k) (by linarith)
  nlinarith

private lemma sum_range_add_tsum_nat_add (f : ℕ → ℝ) (hf : Summable f) (k : ℕ) :
    (∑ i ∈ Finset.range k, f i) + (∑' n, f (n + k)) = ∑' n, f n := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      have hg : Summable (fun n : ℕ => f (n + k)) :=
        (summable_nat_add_iff k).2 hf
      have hz := hg.tsum_eq_zero_add
      have hshift : (∑' n : ℕ, f ((n + 1) + k)) =
          ∑' n : ℕ, f (n + (k + 1)) := by
        apply tsum_congr
        intro n
        congr 1
        omega
      rw [hshift] at hz
      have hzk : (∑' n : ℕ, f (n + k)) =
          f k + ∑' n : ℕ, f (n + (k + 1)) := by
        simpa [Nat.zero_add] using hz
      calc
        (∑ i ∈ Finset.range (k + 1), f i) + (∑' n, f (n + (k + 1)))
            = ((∑ i ∈ Finset.range k, f i) + f k) +
                (∑' n, f (n + (k + 1))) := by
              rw [Finset.sum_range_succ]
        _ = (∑ i ∈ Finset.range k, f i) +
              (f k + (∑' n, f (n + (k + 1)))) := by
              ring
        _ = (∑ i ∈ Finset.range k, f i) + (∑' n, f (n + k)) := by
              rw [hzk]
        _ = ∑' n, f n := ih

theorem OMA.solution : type_of% @OMA.S_mse_511378.main := by
  let f : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) ^ 3
  change (6 : ℝ) / 5 < (∑' n : ℕ, f n) ∧
    (∑' n : ℕ, f n) < (11 : ℝ) / 9 ∧
    ∀ (a : ℤ) (b : ℕ), 0 < b → b ≤ 10 →
      (∑' n : ℕ, f n) ≠ (a : ℝ) / b
  have hs : Summable f := by
    simpa [f] using summable_zetaThree_seq
  have htail : Summable (fun n => f (n + 6)) := (summable_nat_add_iff 6).2 hs
  let q : ℕ → ℕ → ℝ := fun c n => (1 / ((n + c : ℕ) : ℝ) ^ 2) / 2
  have hq (c : ℕ) : Summable (q c) := by
    simpa [q] using summable_half_one_div_nat_add_sq c
  have hqshift (c : ℕ) : Summable (fun n => q c (n + 1)) :=
    (summable_nat_add_iff 1).2 (hq c)
  have htel (c : ℕ) : Summable (fun n => q c n - q c (n + 1)) :=
    (hq c).sub (hqshift c)
  have hpoint_low (n : ℕ) : q 7 n - q 7 (n + 1) ≤ f (n + 6) := by
    have hk : (0 : ℝ) < (n : ℝ) + 7 := by positivity
    dsimp [q, f]
    push_cast
    convert cube_telescope_lower hk using 1 <;> ring
  have hpoint_up (n : ℕ) : f (n + 6) ≤ q 6 n - q 6 (n + 1) := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hk : (1 : ℝ) < (n : ℝ) + 7 := by linarith
    dsimp [q, f]
    push_cast
    convert cube_telescope_upper hk using 1 <;> ring
  have htail_low : q 7 0 ≤ ∑' n, f (n + 6) := by
    have htel7 : Summable (fun n => q 7 n - q 7 (n + 1)) := htel 7
    calc
      q 7 0 = ∑' n, (q 7 n - q 7 (n + 1)) := (tsum_nat_telescope (hq 7)).symm
      _ ≤ ∑' n, f (n + 6) := by
        apply Summable.tsum_le_tsum
        all_goals assumption
  have htail_up : (∑' n, f (n + 6)) ≤ q 6 0 := by
    have htel6 : Summable (fun n => q 6 n - q 6 (n + 1)) := htel 6
    calc
      (∑' n, f (n + 6)) ≤ ∑' n, (q 6 n - q 6 (n + 1)) := by
        apply Summable.tsum_le_tsum
        all_goals assumption
      _ = q 6 0 := tsum_nat_telescope (hq 6)
  have hnum_low :
      (6 : ℝ) / 5 < (∑ i ∈ Finset.range 6, f i) + q 7 0 := by
    norm_num [Finset.sum_range_succ, f, q]
  have hnum_up :
      (∑ i ∈ Finset.range 6, f i) + q 6 0 < (11 : ℝ) / 9 := by
    norm_num [Finset.sum_range_succ, f, q]
  have hsplit := sum_range_add_tsum_nat_add f hs 6
  have hlo : (6 : ℝ) / 5 < ∑' n, f n := by
    calc
      (6 : ℝ) / 5 < (∑ i ∈ Finset.range 6, f i) + q 7 0 := hnum_low
      _ ≤ (∑ i ∈ Finset.range 6, f i) + (∑' n, f (n + 6)) := by
        linarith [htail_low]
      _ = ∑' n, f n := hsplit
  have hup : (∑' n, f n) < (11 : ℝ) / 9 := by
    calc
      (∑' n, f n) = (∑ i ∈ Finset.range 6, f i) + (∑' n, f (n + 6)) := hsplit.symm
      _ ≤ (∑ i ∈ Finset.range 6, f i) + q 6 0 := by
        linarith [htail_up]
      _ < (11 : ℝ) / 9 := hnum_up
  refine ⟨hlo, hup, ?_⟩
  intro a b hb hb10 hab
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hlow' := hlo
  have hupp' := hup
  rw [hab] at hlow' hupp'
  have h1 : (6 : ℝ) * (b : ℝ) < (a : ℝ) * 5 :=
    (div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 5) hbR).mp hlow'
  have h2 : (a : ℝ) * 9 < (11 : ℝ) * (b : ℝ) :=
    (div_lt_div_iff₀ hbR (by norm_num : (0 : ℝ) < 9)).mp hupp'
  have h1Z : 6 * (b : ℤ) < a * 5 := by exact_mod_cast h1
  have h2Z : a * 9 < 11 * (b : ℤ) := by exact_mod_cast h2
  interval_cases b <;> norm_num at h1Z h2Z <;> omega
