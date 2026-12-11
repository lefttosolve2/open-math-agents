import OMAReductions.R_OeisA1157_conjecture_R2_H2_R2

/-! A reciprocal-power tail is strictly dominated by its missing leading divisor. -/

namespace OMA
open scoped BigOperators

private theorem reciprocal_pow_step {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    (m : ℚ) * (1 / ((n + 1 : ℕ) : ℚ) ^ (m + 1)) ≤
      1 / (n : ℚ) ^ m - 1 / ((n + 1 : ℕ) : ℚ) ^ m := by
  have hnQ : 0 < (n : ℚ) := by exact_mod_cast hn
  let a : ℚ := 1 / ((n : ℚ) + 1)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hdiff : 1 / (n : ℚ) - a = 1 / ((n : ℚ) * ((n : ℚ) + 1)) := by
    dsimp [a]
    have hnext : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp [ne_of_gt hnQ, hnext]
    ring
  have ha_le : a + a * a ≤ 1 / (n : ℚ) := by
    have hprod : a * a ≤ 1 / ((n : ℚ) * ((n : ℚ) + 1)) := by
      dsimp [a]
      rw [div_mul_div_comm, one_mul]
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    linarith only [hdiff, hprod]
  have hBern := pow_add_mul_le_add_pow ha (show 0 ≤ 2 * a + a * a by positivity) m
  have hpow : a ^ (m - 1) * (a * a) = a ^ (m + 1) := by
    rw [← pow_two, ← pow_add, show m - 1 + 2 = m + 1 by omega]
  rw [mul_assoc, hpow] at hBern
  have hbound : (m : ℚ) * a ^ (m + 1) ≤ (1 / (n : ℚ)) ^ m - a ^ m := by
    apply le_sub_iff_add_le'.2
    exact hBern.trans (pow_le_pow_left₀ (by positivity) ha_le m)
  simpa only [a, Nat.cast_add, Nat.cast_one, one_div, inv_pow] using hbound

private theorem mul_sum_reciprocal_pow_Ioc_le {d m : ℕ} (hd : 1 ≤ d) (hm : 0 < m)
    (N : ℕ) :
    (m : ℚ) * (∑ t ∈ Finset.Ioc d (d + N), 1 / (t : ℚ) ^ (m + 1)) ≤
      1 / (d : ℚ) ^ m - 1 / ((d + N : ℕ) : ℚ) ^ m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.add_succ, Nat.succ_eq_add_one,
      Finset.sum_Ioc_succ_top (show d ≤ d + N by omega), mul_add]
    have hstep := reciprocal_pow_step (m := m) (n := d + N) (by omega) hm
    linarith only [ih, hstep]

/-- An explicit bound for the reciprocal-power sum over a finite tail in `(d, b]`. -/
theorem sum_one_div_pow_tail_le {d k b : ℕ} (T : Finset ℕ) (hd : 1 ≤ d)
    (hk : 2 ≤ k) (hdb : d ≤ b) (hT : ∀ t ∈ T, d < t ∧ t ≤ b) :
    (∑ t ∈ T, 1 / (t : ℚ) ^ k) ≤
      (1 / (d : ℚ) ^ (k - 1) - 1 / (b : ℚ) ^ (k - 1)) / ((k - 1 : ℕ) : ℚ) := by
  have hm : 0 < k - 1 := by omega
  have hmQ : (0 : ℚ) < ((k - 1 : ℕ) : ℚ) := by exact_mod_cast hm
  have hbound := mul_sum_reciprocal_pow_Ioc_le hd hm (b - d)
  rw [Nat.add_sub_of_le hdb, show k - 1 + 1 = k by omega] at hbound
  apply (le_div_iff₀ hmQ).2
  rw [mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hmQ.le) hbound
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun t ht => Finset.mem_Ioc.mpr (hT t ht)) (by intros; positivity)

/-- When `d + 1 ≤ k`, the reciprocal-power term at `d` exceeds every finite tail. -/
theorem sum_one_div_pow_tail_lt {d k : ℕ} (T : Finset ℕ) (hd : 1 ≤ d)
    (hk : d + 1 ≤ k) (hT : ∀ t ∈ T, d < t) :
    (∑ t ∈ T, 1 / (t : ℚ) ^ k) < 1 / (d : ℚ) ^ k := by
  let b := max d (T.sup id)
  have hdb : d ≤ b := le_max_left _ _
  have hTb (t : ℕ) (ht : t ∈ T) : d < t ∧ t ≤ b :=
    ⟨hT t ht, (Finset.le_sup (f := id) ht).trans (le_max_right _ _)⟩
  have hbQ : 0 < (b : ℚ) := by exact_mod_cast (show 0 < b by omega)
  have hdQ : 0 < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  have hmQ : (0 : ℚ) < ((k - 1 : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < k - 1 by omega)
  have hdk : (d : ℚ) ≤ ((k - 1 : ℕ) : ℚ) := by
    exact_mod_cast (show d ≤ k - 1 by omega)
  calc
    _ ≤ _ := sum_one_div_pow_tail_le T hd (by omega) hdb hTb
    _ < (1 / (d : ℚ) ^ (k - 1)) / ((k - 1 : ℕ) : ℚ) := by
      apply div_lt_div_of_pos_right _ hmQ
      exact sub_lt_self _ (by positivity)
    _ ≤ (1 / (d : ℚ) ^ (k - 1)) / (d : ℚ) :=
      div_le_div_of_nonneg_left (by positivity) hdQ hdk
    _ = _ := by rw [div_div, ← pow_succ, show k - 1 + 1 = k by omega]

private theorem sum_one_div_sq_odd_tail_lt (T : Finset ℕ)
    (hT : ∀ t ∈ T, 2 < t ∧ ¬ 2 ∣ t) :
    (∑ t ∈ T, 1 / (t : ℚ) ^ 2) < 1 / (2 : ℚ) ^ 2 := by
  let b := T.sup id
  let oddIndex (j : ℕ) := 2 * (j + 1) + 1
  have hsub : T ⊆ (Finset.range b).image oddIndex := by
    intro t ht
    have htb : t ≤ b := Finset.le_sup (f := id) ht
    obtain ⟨ht₂, hodd⟩ := hT t ht
    refine Finset.mem_image.mpr ⟨t / 2 - 1, Finset.mem_range.mpr (by omega), ?_⟩
    dsimp [oddIndex]
    omega
  let F (j : ℕ) : ℚ := 1 / (4 * ((j : ℚ) + 1))
  have hstep (j : ℕ) : 1 / (oddIndex j : ℚ) ^ 2 ≤ F j - F (j + 1) := by
    let x : ℚ := (j : ℚ) + 1
    have hx : 0 < x := by dsimp [x]; positivity
    simp only [oddIndex, F, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    change 1 / (2 * x + 1) ^ 2 ≤ 1 / (4 * x) - 1 / (4 * (x + 1))
    have hdiff : 1 / (4 * x) - 1 / (4 * (x + 1)) = 1 / (4 * x * (x + 1)) := by
      field_simp
      ring
    rw [hdiff]
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    nlinarith only
  calc
    _ ≤ ∑ t ∈ (Finset.range b).image oddIndex, 1 / (t : ℚ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = ∑ j ∈ Finset.range b, 1 / (oddIndex j : ℚ) ^ 2 := by
      rw [Finset.sum_image]
      intro j _ k _ hjk
      dsimp [oddIndex] at hjk
      omega
    _ ≤ ∑ j ∈ Finset.range b, (F j - F (j + 1)) :=
      Finset.sum_le_sum fun j _ => hstep j
    _ = F 0 - F b := Finset.sum_range_sub' F b
    _ < _ := by
      have hb : 0 < F b := by dsimp [F]; positivity
      norm_num [F] at hb ⊢
      linarith only [hb]

private theorem sum_one_div_cube_nonmultiple_tail_lt (T : Finset ℕ)
    (hT : ∀ t ∈ T, 3 < t ∧ ¬ 3 ∣ t) :
    (∑ t ∈ T, 1 / (t : ℚ) ^ 3) < 1 / (3 : ℚ) ^ 3 := by
  let S := T.filter (· ≤ 8)
  let U := T.filter (fun t => ¬ t ≤ 8)
  have hsplit : (∑ t ∈ S, 1 / (t : ℚ) ^ 3) + (∑ t ∈ U, 1 / (t : ℚ) ^ 3) =
      ∑ t ∈ T, 1 / (t : ℚ) ^ 3 :=
    Finset.sum_filter_add_sum_filter_not T (· ≤ 8) _
  have hS : S ⊆ ({4, 5, 7, 8} : Finset ℕ) := by
    intro t ht
    obtain ⟨htT, ht₈⟩ := Finset.mem_filter.1 ht
    obtain ⟨ht₃, hndvd⟩ := hT t htT
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hpartial : (∑ t ∈ S, 1 / (t : ℚ) ^ 3) ≤
      1 / (4 : ℚ) ^ 3 + 1 / (5 : ℚ) ^ 3 + 1 / (7 : ℚ) ^ 3 + 1 / (8 : ℚ) ^ 3 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hS (by intros; positivity)).trans ?_
    norm_num [Finset.sum_insert, add_assoc]
  let b := max 8 (U.sup id)
  have hU (t : ℕ) (ht : t ∈ U) : 8 < t ∧ t ≤ b :=
    ⟨lt_of_not_ge (Finset.mem_filter.1 ht).2,
      (Finset.le_sup (f := id) ht).trans (le_max_right _ _)⟩
  have htail : (∑ t ∈ U, 1 / (t : ℚ) ^ 3) ≤ 1 / (2 * (8 : ℚ) ^ 2) := by
    refine (sum_one_div_pow_tail_le U (d := 8) (k := 3) (by decide) (by decide)
      (le_max_left _ _) hU).trans ?_
    change (1 / (8 : ℚ) ^ 2 - 1 / (b : ℚ) ^ 2) / 2 ≤ 1 / (2 * (8 : ℚ) ^ 2)
    calc
      _ ≤ (1 / (8 : ℚ) ^ 2) / 2 :=
        div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
      _ = _ := by norm_num
  rw [← hsplit]
  exact (add_le_add hpartial htail).trans_lt (by norm_num)

/-- For `d = 2` or `d = 3`, the term at `d` exceeds the reciprocal-power sum
of any finite set of larger numbers not divisible by `d`. -/
theorem sum_one_div_pow_small_nonmultiple_tail_lt {d : ℕ} (T : Finset ℕ)
    (hd : d = 2 ∨ d = 3) (hT : ∀ t ∈ T, d < t ∧ ¬ d ∣ t) :
    (∑ t ∈ T, 1 / (t : ℚ) ^ d) < 1 / (d : ℚ) ^ d := by
  rcases hd with rfl | rfl
  · exact sum_one_div_sq_odd_tail_lt T hT
  · exact sum_one_div_cube_nonmultiple_tail_lt T hT

private theorem sum_one_div_pow_tail_split_le {d k c : ℕ} (T : Finset ℕ)
    (hd : 1 ≤ d) (hk : 2 ≤ k) (hdc : d ≤ c) (hT : ∀ t ∈ T, d < t) :
    (∑ t ∈ T, 1 / (t : ℚ) ^ k) ≤
      (∑ t ∈ Finset.Ioc d c, 1 / (t : ℚ) ^ k) +
        (1 / (c : ℚ) ^ (k - 1)) / ((k - 1 : ℕ) : ℚ) := by
  let b := max c (T.sup id)
  have hcb : c ≤ b := le_max_left _ _
  have hsub : T ⊆ Finset.Ioc d b := fun t ht =>
    Finset.mem_Ioc.mpr ⟨hT t ht, (Finset.le_sup (f := id) ht).trans (le_max_right _ _)⟩
  calc
    _ ≤ ∑ t ∈ Finset.Ioc d b, 1 / (t : ℚ) ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = (∑ t ∈ Finset.Ioc d c, 1 / (t : ℚ) ^ k) +
        (∑ t ∈ Finset.Ioc c b, 1 / (t : ℚ) ^ k) :=
      (Finset.sum_Ioc_consecutive _ hdc hcb).symm
    _ ≤ _ := by
      apply add_le_add_right
      refine (sum_one_div_pow_tail_le (Finset.Ioc c b) (hd.trans hdc) hk hcb
        (fun _ => Finset.mem_Ioc.mp)).trans ?_
      exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)

private theorem quadratic_bernoulli {x : ℚ} (hx : 0 ≤ x) (n : ℕ) :
    1 + (n : ℚ) * x + ((n : ℚ) * ((n : ℚ) - 1) / 2) * x ^ 2 ≤ (1 + x) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ (1 + x) n]
    have hcoeff : 0 ≤ (n : ℚ) * ((n : ℚ) - 1) / 2 := by
      cases n with
      | zero => simp
      | succ n => simp only [Nat.cast_succ, add_sub_cancel_right]; positivity
    have hcubic := mul_nonneg hcoeff (pow_nonneg hx 3)
    calc
      _ ≤ (1 + (n : ℚ) * x + ((n : ℚ) * ((n : ℚ) - 1) / 2) * x ^ 2) * (1 + x) := by
        nlinarith only [hcubic]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (by positivity)

private theorem first_term_and_tail_lt {d : ℕ} (hd : 7 ≤ d) :
    1 / ((d : ℚ) + 1) ^ d + (1 / ((d : ℚ) + 1) ^ (d - 1)) / ((d : ℚ) - 1) <
      1 / (d : ℚ) ^ d := by
  let q : ℚ := d
  change 1 / (q + 1) ^ d + (1 / (q + 1) ^ (d - 1)) / (q - 1) < 1 / q ^ d
  have hq7 : 7 ≤ q := by
    change (7 : ℚ) ≤ (d : ℚ)
    exact_mod_cast hd
  have hq : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hcoeff : 2 + 2 / (q - 1) < 2 + (q - 1) / (2 * q) := by
    apply add_lt_add_right
    apply (div_lt_div_iff₀ hq1 (by positivity)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hq7) (show 0 ≤ q + 1 by positivity)]
  have hpoly : 1 + q * (1 / q) + (q * (q - 1) / 2) * (1 / q) ^ 2 =
      2 + (q - 1) / (2 * q) := by
    field_simp [hq.ne']
    ring
  have hbase : (q + 1) / q = 1 + 1 / q := by rw [add_div, div_self hq.ne']
  have hratio : 2 + 2 / (q - 1) < ((q + 1) / q) ^ d := by
    rw [hbase]
    refine hcoeff.trans_le ?_
    rw [← hpoly]
    exact quadratic_bernoulli (by positivity) d
  have hpow : (q + 1) ^ d = (q + 1) ^ (d - 1) * (q + 1) := by
    rw [← pow_succ, show d - 1 + 1 = d by omega]
  calc
    _ = (2 + 2 / (q - 1)) / (q + 1) ^ d := by
      rw [hpow]
      field_simp [hq1.ne', show q + 1 ≠ 0 by positivity,
        show (q + 1) ^ (d - 1) ≠ 0 by positivity]
      ring
    _ < (((q + 1) / q) ^ d) / (q + 1) ^ d :=
      div_lt_div_of_pos_right hratio (by positivity)
    _ = _ := by
      rw [div_pow, div_div, mul_comm, ← div_div, div_self (by positivity)]

/-- From `d = 4` onward, the reciprocal power at `d` exceeds every finite tail at exponent `d`. -/
theorem sum_one_div_pow_tail_eq_exp_lt {d : ℕ} (T : Finset ℕ) (hd : 4 ≤ d)
    (hT : ∀ t ∈ T, d < t) :
    (∑ t ∈ T, 1 / (t : ℚ) ^ d) < 1 / (d : ℚ) ^ d := by
  by_cases hd7 : 7 ≤ d
  · refine (sum_one_div_pow_tail_split_le (c := d + 1) T (by omega) (by omega)
      (by omega) hT).trans_lt ?_
    rw [Nat.Ioc_succ_singleton, Finset.sum_singleton, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    exact first_term_and_tail_lt hd7
  · refine (sum_one_div_pow_tail_split_le (c := d + 3) T (by omega) (by omega)
      (by omega) hT).trans_lt ?_
    interval_cases d
    · rw [show Finset.Ioc 4 7 = {5, 6, 7} by decide]
      norm_num [Finset.sum_insert]
    · rw [show Finset.Ioc 5 8 = {6, 7, 8} by decide]
      norm_num [Finset.sum_insert]
    · rw [show Finset.Ioc 6 9 = {7, 8, 9} by decide]
      norm_num [Finset.sum_insert]

end OMA

open OMA in
theorem OMA.solution : OMA.R_OeisA1157_conjecture_R2_H2_R2.H1 := by
  intro d k T hd hk hT
  rcases eq_or_lt_of_le hk with rfl | h
  · by_cases h4 : 4 ≤ d
    · exact sum_one_div_pow_tail_eq_exp_lt T h4 (fun t ht => (hT t ht).1)
    · exact sum_one_div_pow_small_nonmultiple_tail_lt T (by omega) hT
  · exact sum_one_div_pow_tail_lt T (by omega) h (fun t ht => (hT t ht).1)
