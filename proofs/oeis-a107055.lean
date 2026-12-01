import OMAStatements.S_oeis_a107055

open Finset Filter
open scoped Topology

namespace OMA_A107055_Proof

open OMA.S_oeis_a107055

private noncomputable def A (k m : ℕ) : ℝ :=
  if k < m then 0
  else if k = m then 1 / (m : ℝ) ^ m
  else -(∑ j : Fin k, (k : ℝ) ^ j.val * A j.val m) / (k : ℝ) ^ k
termination_by k
decreasing_by exact j.isLt

private lemma A_of_lt {k m : ℕ} (h : k < m) : A k m = 0 := by
  rw [A]; simp [h]

private lemma A_diag (m : ℕ) : A m m = 1 / (m : ℝ) ^ m := by
  rw [A]; simp

private lemma A_of_gt {k m : ℕ} (h : m < k) :
    A k m = -(∑ j : Fin k, (k : ℝ) ^ j.val * A j.val m) / (k : ℝ) ^ k := by
  rw [A]; simp [not_lt.mpr h.le, h.ne']

private lemma inverseRow_eq_sum (x : ℝ) (k : ℕ) :
    inverseRow x k = ∑ m ∈ range (k + 1), A k m * x ^ m := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [inverseRow, sum_range_succ, A_diag]
    have hsum :
        ∑ j : Fin k, (k : ℝ) ^ j.val * inverseRow x j.val =
          ∑ m ∈ range k, (∑ j : Fin k, (k : ℝ) ^ j.val * A j.val m) * x ^ m := by
      have h1 : ∀ j : Fin k,
          inverseRow x j.val = ∑ m ∈ range k, A j.val m * x ^ m := by
        intro j
        rw [ih j.val j.isLt]
        refine sum_subset (range_mono (Nat.succ_le_of_lt j.isLt)) ?_
        intro m _ hm
        have hlt : j.val < m := by simp only [mem_range, not_lt] at hm; omega
        rw [A_of_lt hlt, zero_mul]
      simp_rw [h1, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun j _ => by ring
    rw [hsum, sub_div, sum_div]
    have hA : ∑ m ∈ range k, A k m * x ^ m =
        -(∑ m ∈ range k, (∑ j : Fin k, (k : ℝ) ^ j.val * A j.val m) * x ^ m / (k : ℝ) ^ k) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun m hm => ?_
      rw [A_of_gt (mem_range.mp hm)]
      ring
    rw [hA]
    ring

private lemma one_add_sum_two_pow (d : ℕ) :
    1 + ∑ r ∈ range d, (2 : ℝ) ^ r = (2 : ℝ) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, pow_succ]
    linarith

private lemma abs_A_le_of_ge_two {m : ℕ} (hm : 2 ≤ m) :
    ∀ k, m < k → |A k m| ≤ (2 : ℝ) ^ (k - m - 1) / ((m + 1 : ℝ) ^ (k - m) * (m : ℝ) ^ m) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hmk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hkm1 : (m + 1 : ℝ) ≤ k := by exact_mod_cast (by omega : m + 1 ≤ k)
    rw [A_of_gt hmk, abs_div, abs_neg, abs_of_pos (pow_pos hk_pos k)]
    have habs : |∑ j : Fin k, (k : ℝ) ^ j.val * A j.val m| ≤
        ∑ j ∈ range k, (k : ℝ) ^ j * |A j m| := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (k : ℝ) ^ j * A j m)]
      refine (abs_sum_le_sum_abs _ _).trans_eq ?_
      refine sum_congr rfl fun j _ => ?_
      rw [abs_mul, abs_of_pos (pow_pos hk_pos j)]
    calc |∑ j : Fin k, (k : ℝ) ^ j.val * A j.val m| / (k : ℝ) ^ k
        ≤ (∑ j ∈ range k, (k : ℝ) ^ j * |A j m|) / (k : ℝ) ^ k :=
          div_le_div_of_nonneg_right habs (pow_nonneg hk_pos.le k)
      _ = ∑ j ∈ range k, (k : ℝ) ^ j * |A j m| / (k : ℝ) ^ k := sum_div _ _ _
      _ ≤ (2 : ℝ) ^ (k - m - 1) / ((m + 1 : ℝ) ^ (k - m) * (m : ℝ) ^ m) := by
          have hk_eq : range k = range (m + 1 + (k - m - 1)) := by congr 1; omega
          rw [hk_eq, sum_range_add, sum_range_succ]
          have hzero : ∑ j ∈ range m, (k : ℝ) ^ j * |A j m| / (k : ℝ) ^ k = 0 := by
            refine sum_eq_zero fun j hj => ?_
            rw [A_of_lt (mem_range.mp hj), abs_zero, mul_zero, zero_div]
          rw [hzero, zero_add]
          have hterm_m :
              (k : ℝ) ^ m * |A m m| / (k : ℝ) ^ k ≤
                1 / ((m + 1 : ℝ) ^ (k - m) * (m : ℝ) ^ m) := by
            rw [A_diag, abs_of_pos (by positivity)]
            have hpow : (k : ℝ) ^ k = (k : ℝ) ^ m * (k : ℝ) ^ (k - m) := by
              rw [← pow_add, Nat.add_sub_of_le hmk.le]
            rw [hpow]
            have hdiv : (k : ℝ) ^ m * (1 / (m : ℝ) ^ m) / ((k : ℝ) ^ m * (k : ℝ) ^ (k - m)) =
                1 / ((k : ℝ) ^ (k - m) * (m : ℝ) ^ m) := by
              field_simp
            rw [hdiv]
            exact one_div_le_one_div_of_le (by positivity)
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm1_pos.le hkm1 _) (by positivity))
          have hterm_tail :
              ∑ r ∈ range (k - m - 1),
                (k : ℝ) ^ (m + 1 + r) * |A (m + 1 + r) m| / (k : ℝ) ^ k ≤
              ∑ r ∈ range (k - m - 1),
                (2 : ℝ) ^ r / ((m + 1 : ℝ) ^ (k - m) * (m : ℝ) ^ m) := by
            refine sum_le_sum fun r hr => ?_
            have hr_lt : r < k - m - 1 := mem_range.mp hr
            have hj_lt : m + 1 + r < k := by omega
            have hm_lt : m < m + 1 + r := by omega
            have hih := ih (m + 1 + r) hj_lt hm_lt
            have hsub1 : m + 1 + r - m - 1 = r := by omega
            have hsub2 : m + 1 + r - m = r + 1 := by omega
            rw [hsub1, hsub2] at hih
            have hpow : (k : ℝ) ^ k = (k : ℝ) ^ (m + 1 + r) * (k : ℝ) ^ (k - (m + 1 + r)) := by
              rw [← pow_add, Nat.add_sub_of_le hj_lt.le]
            have hstep : (k : ℝ) ^ (m + 1 + r) * |A (m + 1 + r) m| / (k : ℝ) ^ k =
                |A (m + 1 + r) m| / (k : ℝ) ^ (k - (m + 1 + r)) := by
              rw [hpow, mul_div_mul_left _ _ (pow_ne_zero _ hk_pos.ne')]
            rw [hstep]
            calc |A (m + 1 + r) m| / (k : ℝ) ^ (k - (m + 1 + r))
                ≤ ((2 : ℝ) ^ r / ((m + 1 : ℝ) ^ (r + 1) * (m : ℝ) ^ m)) /
                    (k : ℝ) ^ (k - (m + 1 + r)) :=
                  div_le_div_of_nonneg_right hih (by positivity)
              _ ≤ ((2 : ℝ) ^ r / ((m + 1 : ℝ) ^ (r + 1) * (m : ℝ) ^ m)) /
                    (m + 1 : ℝ) ^ (k - (m + 1 + r)) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity)
                    (pow_le_pow_left₀ hm1_pos.le hkm1 _)
              _ = (2 : ℝ) ^ r / ((m + 1 : ℝ) ^ (k - m) * (m : ℝ) ^ m) := by
                  rw [div_div]
                  have hexp : (r + 1) + (k - (m + 1 + r)) = k - m := by omega
                  congr 1
                  calc (m + 1 : ℝ) ^ (r + 1) * (m : ℝ) ^ m * (m + 1 : ℝ) ^ (k - (m + 1 + r))
                      = ((m + 1 : ℝ) ^ (r + 1) * (m + 1 : ℝ) ^ (k - (m + 1 + r))) * (m : ℝ) ^ m := by
                        ring
                    _ = (m + 1 : ℝ) ^ (k - m) * (m : ℝ) ^ m := by rw [← pow_add, hexp]
          calc (k : ℝ) ^ m * |A m m| / (k : ℝ) ^ k +
                ∑ r ∈ range (k - m - 1),
                  (k : ℝ) ^ (m + 1 + r) * |A (m + 1 + r) m| / (k : ℝ) ^ k
              ≤ 1 / ((m + 1 : ℝ) ^ (k - m) * (m : ℝ) ^ m) +
                ∑ r ∈ range (k - m - 1),
                  (2 : ℝ) ^ r / ((m + 1 : ℝ) ^ (k - m) * (m : ℝ) ^ m) :=
                add_le_add hterm_m hterm_tail
            _ = (1 + ∑ r ∈ range (k - m - 1), (2 : ℝ) ^ r) /
                  ((m + 1 : ℝ) ^ (k - m) * (m : ℝ) ^ m) := by
                rw [← sum_div, ← add_div]
            _ = (2 : ℝ) ^ (k - m - 1) / ((m + 1 : ℝ) ^ (k - m) * (m : ℝ) ^ m) := by
                rw [one_add_sum_two_pow]

private lemma A_small_values :
    A 0 0 = 1 ∧ A 0 1 = 0 ∧ A 1 0 = -1 ∧ A 1 1 = 1 ∧ A 2 0 = 1 / 4 ∧ A 2 1 = -1 / 2 := by
  have h00 : A 0 0 = 1 := by rw [A_diag]; norm_num
  have h01 : A 0 1 = 0 := A_of_lt (by omega)
  have h10 : A 1 0 = -1 := by
    rw [A_of_gt (by omega), Fin.sum_univ_one]; simp [h00]
  have h11 : A 1 1 = 1 := by rw [A_diag]; norm_num
  have h20 : A 2 0 = 1 / 4 := by
    rw [A_of_gt (by omega), Fin.sum_univ_two]; simp [h00, h10]; norm_num
  have h21 : A 2 1 = -1 / 2 := by
    rw [A_of_gt (by omega), Fin.sum_univ_two]; simp [h01, h11]; norm_num
  exact ⟨h00, h01, h10, h11, h20, h21⟩

private lemma abs_A_le_one_of_lt_three {k m : ℕ} (hk : k < 3) (hm : m ≤ 1) : |A k m| ≤ 1 := by
  obtain ⟨h00, h01, h10, h11, h20, h21⟩ := A_small_values
  interval_cases k <;> interval_cases m <;> simp_all <;> norm_num

private lemma abs_A_le_of_le_one {m : ℕ} (hm : m ≤ 1) :
    ∀ k, |A k m| ≤ (2 / 3 : ℝ) ^ (k - 3) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 3
    · have hsub : k - 3 = 0 := by omega
      rw [hsub, pow_zero]
      exact abs_A_le_one_of_lt_three hk hm
    · push Not at hk
      have hmk : m < k := by omega
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      rw [A_of_gt hmk, abs_div, abs_neg, abs_of_pos (pow_pos hk_pos k)]
      have habs : |∑ j : Fin k, (k : ℝ) ^ j.val * A j.val m| ≤
          ∑ j ∈ range k, (k : ℝ) ^ j * |A j m| := by
        rw [Fin.sum_univ_eq_sum_range (fun j => (k : ℝ) ^ j * A j m)]
        refine (abs_sum_le_sum_abs _ _).trans_eq ?_
        refine sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_of_pos (pow_pos hk_pos j)]
      calc |∑ j : Fin k, (k : ℝ) ^ j.val * A j.val m| / (k : ℝ) ^ k
          ≤ (∑ j ∈ range k, (k : ℝ) ^ j * |A j m|) / (k : ℝ) ^ k :=
            div_le_div_of_nonneg_right habs (pow_nonneg hk_pos.le k)
        _ = ∑ j ∈ range k, (k : ℝ) ^ j * |A j m| / (k : ℝ) ^ k := sum_div _ _ _
        _ ≤ (2 / 3 : ℝ) ^ (k - 3) := by
            have hk_eq : range k = range (3 + (k - 3)) := by congr 1; omega
            rw [hk_eq, sum_range_add]
            have hhead : ∑ j ∈ range 3, (k : ℝ) ^ j * |A j m| / (k : ℝ) ^ k ≤
                1 / (3 : ℝ) ^ (k - 3) := by
              have hterm : ∀ j ∈ range 3,
                  (k : ℝ) ^ j * |A j m| / (k : ℝ) ^ k ≤ 1 / (3 : ℝ) ^ (k - 2) := by
                intro j hj
                have hj3 : j < 3 := mem_range.mp hj
                have hjk : j ≤ k := by omega
                have hpow : (k : ℝ) ^ k = (k : ℝ) ^ j * (k : ℝ) ^ (k - j) := by
                  rw [← pow_add, Nat.add_sub_of_le hjk]
                rw [hpow, mul_div_mul_left _ _ (pow_ne_zero _ hk_pos.ne')]
                have h1 : |A j m| ≤ 1 := abs_A_le_one_of_lt_three hj3 hm
                have h2 : (3 : ℝ) ^ (k - 2) ≤ (k : ℝ) ^ (k - j) := by
                  calc (3 : ℝ) ^ (k - 2) ≤ (3 : ℝ) ^ (k - j) :=
                        pow_le_pow_right₀ (by norm_num) (by omega)
                    _ ≤ (k : ℝ) ^ (k - j) := pow_le_pow_left₀ (by norm_num) hk3 _
                exact (div_le_div_of_nonneg_right h1 (by positivity)).trans
                  (one_div_le_one_div_of_le (by positivity) h2)
              calc ∑ j ∈ range 3, (k : ℝ) ^ j * |A j m| / (k : ℝ) ^ k
                  ≤ ∑ _j ∈ range 3, (1 / (3 : ℝ) ^ (k - 2)) := sum_le_sum hterm
                _ = 3 / (3 : ℝ) ^ (k - 2) := by simp; ring
                _ = 1 / (3 : ℝ) ^ (k - 3) := by
                    have heq : k - 2 = (k - 3) + 1 := by omega
                    rw [heq, pow_succ]
                    field_simp
            have htail : ∑ r ∈ range (k - 3),
                (k : ℝ) ^ (3 + r) * |A (3 + r) m| / (k : ℝ) ^ k ≤
                ∑ r ∈ range (k - 3), (2 : ℝ) ^ r / (3 : ℝ) ^ (k - 3) := by
              refine sum_le_sum fun r hr => ?_
              have hr_lt : r < k - 3 := mem_range.mp hr
              have hj_lt : 3 + r < k := by omega
              have hih := ih (3 + r) hj_lt
              have hsub : 3 + r - 3 = r := by omega
              rw [hsub] at hih
              have hpow : (k : ℝ) ^ k = (k : ℝ) ^ (3 + r) * (k : ℝ) ^ (k - (3 + r)) := by
                rw [← pow_add, Nat.add_sub_of_le hj_lt.le]
              rw [hpow, mul_div_mul_left _ _ (pow_ne_zero _ hk_pos.ne')]
              calc |A (3 + r) m| / (k : ℝ) ^ (k - (3 + r))
                  ≤ (2 / 3 : ℝ) ^ r / (k : ℝ) ^ (k - (3 + r)) :=
                    div_le_div_of_nonneg_right hih (by positivity)
                _ ≤ (2 / 3 : ℝ) ^ r / (3 : ℝ) ^ (k - (3 + r)) :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity)
                      (pow_le_pow_left₀ (by norm_num) hk3 _)
                _ = (2 : ℝ) ^ r / (3 : ℝ) ^ (k - 3) := by
                    rw [div_pow, div_div, ← pow_add]
                    have hexp : r + (k - (3 + r)) = k - 3 := by omega
                    rw [hexp]
            calc ∑ j ∈ range 3, (k : ℝ) ^ j * |A j m| / (k : ℝ) ^ k +
                  ∑ r ∈ range (k - 3), (k : ℝ) ^ (3 + r) * |A (3 + r) m| / (k : ℝ) ^ k
                ≤ 1 / (3 : ℝ) ^ (k - 3) +
                  ∑ r ∈ range (k - 3), (2 : ℝ) ^ r / (3 : ℝ) ^ (k - 3) :=
                  add_le_add hhead htail
              _ = (1 + ∑ r ∈ range (k - 3), (2 : ℝ) ^ r) / (3 : ℝ) ^ (k - 3) := by
                  rw [← sum_div, ← add_div]
              _ = (2 : ℝ) ^ (k - 3) / (3 : ℝ) ^ (k - 3) := by rw [one_add_sum_two_pow]
              _ = (2 / 3 : ℝ) ^ (k - 3) := by rw [div_pow]

private noncomputable def B (m : ℕ) : ℝ := ∑' k : ℕ, A k m

private lemma summable_abs_A_tail {m : ℕ} (hm : 2 ≤ m) :
    Summable (fun r : ℕ => |A (m + 1 + r) m|) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hlt1 : (2 : ℝ) / (m + 1 : ℝ) < 1 := by
    rw [div_lt_one hm1_pos]
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hgeom : Summable (fun r : ℕ =>
      (1 / ((m + 1 : ℝ) * (m : ℝ) ^ m)) * ((2 : ℝ) / (m + 1 : ℝ)) ^ r) :=
    (summable_geometric_of_lt_one (by positivity) hlt1).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun r => ?_) hgeom
  have hbound := abs_A_le_of_ge_two hm (m + 1 + r) (by omega)
  have hsub1 : m + 1 + r - m - 1 = r := by omega
  have hsub2 : m + 1 + r - m = r + 1 := by omega
  rw [hsub1, hsub2] at hbound
  refine hbound.trans_eq ?_
  rw [pow_succ', div_pow]
  field_simp

private lemma tsum_abs_A_tail_le {m : ℕ} (hm : 2 ≤ m) :
    ∑' r : ℕ, |A (m + 1 + r) m| ≤ 1 / (((m : ℝ) - 1) * (m : ℝ) ^ m) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hm_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlt1 : (2 : ℝ) / (m + 1 : ℝ) < 1 := by
    rw [div_lt_one hm1_pos]; linarith
  have hgeom : Summable (fun r : ℕ =>
      (1 / ((m + 1 : ℝ) * (m : ℝ) ^ m)) * ((2 : ℝ) / (m + 1 : ℝ)) ^ r) :=
    (summable_geometric_of_lt_one (by positivity) hlt1).mul_left _
  have hle : ∀ r : ℕ, |A (m + 1 + r) m| ≤
      (1 / ((m + 1 : ℝ) * (m : ℝ) ^ m)) * ((2 : ℝ) / (m + 1 : ℝ)) ^ r := by
    intro r
    have hbound := abs_A_le_of_ge_two hm (m + 1 + r) (by omega)
    have hsub1 : m + 1 + r - m - 1 = r := by omega
    have hsub2 : m + 1 + r - m = r + 1 := by omega
    rw [hsub1, hsub2] at hbound
    refine hbound.trans_eq ?_
    rw [pow_succ', div_pow]
    field_simp
  calc ∑' r : ℕ, |A (m + 1 + r) m|
      ≤ ∑' r : ℕ, (1 / ((m + 1 : ℝ) * (m : ℝ) ^ m)) * ((2 : ℝ) / (m + 1 : ℝ)) ^ r :=
        (summable_abs_A_tail hm).tsum_le_tsum hle hgeom
    _ = (1 / ((m + 1 : ℝ) * (m : ℝ) ^ m)) * (1 - 2 / (m + 1 : ℝ))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlt1]
    _ = 1 / (((m : ℝ) - 1) * (m : ℝ) ^ m) := by
        have hsub : 1 - (2 : ℝ) / (m + 1 : ℝ) = ((m : ℝ) - 1) / (m + 1 : ℝ) := by
          field_simp; ring
        rw [hsub, inv_div]
        field_simp

private lemma summable_abs_A (m : ℕ) : Summable (fun k : ℕ => |A k m|) := by
  by_cases hm : m ≤ 1
  · have hshift : Summable (fun r : ℕ => (2 / 3 : ℝ) ^ ((r + 3) - 3)) := by
      simpa using summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
    have hdom : Summable (fun k : ℕ => (2 / 3 : ℝ) ^ (k - 3)) :=
      (summable_nat_add_iff 3).mp hshift
    exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (abs_A_le_of_le_one hm) hdom
  · push Not at hm
    have h2 : 2 ≤ m := by omega
    rw [← summable_nat_add_iff (m + 1)]
    simpa [Nat.add_comm] using summable_abs_A_tail h2

private lemma tsum_abs_A_le_of_le_one {m : ℕ} (hm : m ≤ 1) :
    ∑' k : ℕ, |A k m| ≤ 6 := by
  have hshift : Summable (fun r : ℕ => (2 / 3 : ℝ) ^ ((r + 3) - 3)) := by
    simpa using summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
  have hdom : Summable (fun k : ℕ => (2 / 3 : ℝ) ^ (k - 3)) :=
    (summable_nat_add_iff 3).mp hshift
  calc ∑' k : ℕ, |A k m|
      ≤ ∑' k : ℕ, (2 / 3 : ℝ) ^ (k - 3) :=
        (summable_abs_A m).tsum_le_tsum (abs_A_le_of_le_one hm) hdom
    _ = ∑ k ∈ range 3, (2 / 3 : ℝ) ^ (k - 3) + ∑' r : ℕ, (2 / 3 : ℝ) ^ ((r + 3) - 3) := by
        rw [← hdom.sum_add_tsum_nat_add 3]
    _ = 3 + (1 - (2 / 3 : ℝ))⁻¹ := by
        have h1 : ∑ k ∈ range 3, (2 / 3 : ℝ) ^ (k - 3) = 3 := by
          rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
          norm_num
        have h2 : ∑' r : ℕ, (2 / 3 : ℝ) ^ ((r + 3) - 3) = (1 - (2 / 3 : ℝ))⁻¹ := by
          simpa using tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
        rw [h1, h2]
    _ = 6 := by norm_num

private lemma tsum_abs_A_le_of_ge_two {m : ℕ} (hm : 2 ≤ m) :
    ∑' k : ℕ, |A k m| ≤ 2 / (m : ℝ) ^ m := by
  have hs := summable_abs_A m
  rw [← hs.sum_add_tsum_nat_add (m + 1), sum_range_succ]
  have hzero : ∑ k ∈ range m, |A k m| = 0 := by
    refine sum_eq_zero fun k hk => ?_
    rw [A_of_lt (mem_range.mp hk), abs_zero]
  rw [hzero, zero_add, A_diag]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [abs_of_pos (by positivity)]
  have htail : ∑' r : ℕ, |A (r + (m + 1)) m| ≤ 1 / (m : ℝ) ^ m := by
    have heq : (fun r => |A (r + (m + 1)) m|) = (fun r => |A (m + 1 + r) m|) := by
      ext r; rw [Nat.add_comm]
    rw [heq]
    have hle : 1 / (((m : ℝ) - 1) * (m : ℝ) ^ m) ≤ 1 / (m : ℝ) ^ m := by
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith [pow_pos hm_pos m]
    exact (tsum_abs_A_tail_le hm).trans hle
  have htwo : 1 / (m : ℝ) ^ m + 1 / (m : ℝ) ^ m = 2 / (m : ℝ) ^ m := by ring
  linarith

private lemma abs_B_le_six {m : ℕ} (hm : m < 3) : |B m| ≤ 6 := by
  have hs : Summable (fun k : ℕ => ‖A k m‖) := by
    simpa [Real.norm_eq_abs] using summable_abs_A m
  have h1 : |B m| ≤ ∑' k : ℕ, |A k m| := by
    simpa [B, Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs
  by_cases hle : m ≤ 1
  · exact h1.trans (tsum_abs_A_le_of_le_one hle)
  · have hm2 : m = 2 := by omega
    subst hm2
    refine h1.trans ((tsum_abs_A_le_of_ge_two le_rfl).trans ?_)
    norm_num

private lemma B_bounds_of_ge_three {m : ℕ} (hm : 3 ≤ m) :
    1 / (2 * (m : ℝ) ^ m) ≤ B m ∧ B m ≤ 2 / (m : ℝ) ^ m := by
  have hm2 : 2 ≤ m := by omega
  have hs_abs := summable_abs_A m
  have hs : Summable (fun k : ℕ => A k m) :=
    Summable.of_norm (by simpa [Real.norm_eq_abs] using hs_abs)
  have hB : B m = 1 / (m : ℝ) ^ m + ∑' r : ℕ, A (m + 1 + r) m := by
    rw [B, ← hs.sum_add_tsum_nat_add (m + 1), sum_range_succ]
    have hzero : ∑ k ∈ range m, A k m = 0 :=
      sum_eq_zero fun k hk => A_of_lt (mem_range.mp hk)
    rw [hzero, zero_add, A_diag]
    congr 1
    exact tsum_congr fun r => by rw [Nat.add_comm]
  have htail_abs : |∑' r : ℕ, A (m + 1 + r) m| ≤ 1 / (2 * (m : ℝ) ^ m) := by
    have hst : Summable (fun r : ℕ => ‖A (m + 1 + r) m‖) := by
      simpa [Real.norm_eq_abs] using summable_abs_A_tail hm2
    have h1 : |∑' r : ℕ, A (m + 1 + r) m| ≤ ∑' r : ℕ, |A (m + 1 + r) m| := by
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hst
    have h2 : 1 / (((m : ℝ) - 1) * (m : ℝ) ^ m) ≤ 1 / (2 * (m : ℝ) ^ m) := by
      have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
      have hm_pos : (0 : ℝ) < m := by linarith
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith [pow_pos hm_pos m]
    exact h1.trans ((tsum_abs_A_tail_le hm2).trans h2)
  have ⟨hlo, hhi⟩ := abs_le.mp htail_abs
  rw [hB]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hpow_pos : 0 < (m : ℝ) ^ m := pow_pos hm_pos m
  have hsplit : 1 / (m : ℝ) ^ m - 1 / (2 * (m : ℝ) ^ m) = 1 / (2 * (m : ℝ) ^ m) := by
    field_simp; ring
  have htwo : 1 / (m : ℝ) ^ m + 1 / (m : ℝ) ^ m = 2 / (m : ℝ) ^ m := by ring
  have hsplit2 : 1 / (m : ℝ) ^ m + 1 / (2 * (m : ℝ) ^ m) ≤ 2 / (m : ℝ) ^ m := by
    have : 0 ≤ 1 / (2 * (m : ℝ) ^ m) := by positivity
    linarith [hsplit, htwo]
  constructor <;> linarith

private noncomputable def F (x : ℝ) : ℝ := ∑' k : ℕ, inverseRow x k

private lemma summable_abs_B_mul_pow (x : ℝ) :
    Summable (fun m : ℕ => (∑' k : ℕ, |A k m|) * |x| ^ m) := by
  have hgeom : Summable (fun m : ℕ => 2 * (1 / 2 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  filter_upwards [eventually_ge_atTop (max 2 (Nat.ceil (2 * |x|)))] with m hm
  have hm2 : 2 ≤ m := le_trans (le_max_left _ _) hm
  have hmx : 2 * |x| ≤ (m : ℝ) :=
    (Nat.le_ceil (2 * |x|)).trans (by exact_mod_cast le_trans (le_max_right _ _) hm)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hnonneg : 0 ≤ (∑' k : ℕ, |A k m|) * |x| ^ m :=
    mul_nonneg (tsum_nonneg fun _ => abs_nonneg _) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  calc (∑' k : ℕ, |A k m|) * |x| ^ m
      ≤ (2 / (m : ℝ) ^ m) * |x| ^ m :=
        mul_le_mul_of_nonneg_right (tsum_abs_A_le_of_ge_two hm2) (by positivity)
    _ = 2 * (|x| / (m : ℝ)) ^ m := by rw [div_pow]; ring
    _ ≤ 2 * (1 / 2 : ℝ) ^ m := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m) (by norm_num)
        rw [div_le_iff₀ hm_pos]
        linarith

private lemma summable_prod_A_mul_pow (x : ℝ) :
    Summable (fun p : ℕ × ℕ => A p.1 p.2 * x ^ p.2) := by
  have hnonneg : 0 ≤ (fun p : ℕ × ℕ => |A p.2 p.1 * x ^ p.1|) := fun _ => abs_nonneg _
  have hprod_swap : Summable (fun p : ℕ × ℕ => |A p.2 p.1 * x ^ p.1|) := by
    rw [summable_prod_of_nonneg hnonneg]
    refine ⟨fun m => ?_, ?_⟩
    · simpa [abs_mul, abs_pow] using (summable_abs_A m).mul_right (|x| ^ m)
    · simpa [abs_mul, abs_pow, tsum_mul_right] using summable_abs_B_mul_pow x
  have hprod_abs : Summable (fun p : ℕ × ℕ => |A p.1 p.2 * x ^ p.2|) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mp hprod_swap
  exact Summable.of_norm (by simpa [Real.norm_eq_abs] using hprod_abs)

private lemma F_eq_tsum_B (x : ℝ) : F x = ∑' m : ℕ, B m * x ^ m := by
  have hprod := summable_prod_A_mul_pow x
  have hcomm : ∑' m : ℕ, ∑' k : ℕ, A k m * x ^ m = ∑' k : ℕ, ∑' m : ℕ, A k m * x ^ m :=
    hprod.tsum_comm
  rw [F]
  have hLHS : ∀ k : ℕ, inverseRow x k = ∑' m : ℕ, A k m * x ^ m := by
    intro k
    rw [inverseRow_eq_sum]
    symm
    refine tsum_eq_sum fun m hm => ?_
    have hlt : k < m := by simp only [mem_range, not_lt] at hm; omega
    rw [A_of_lt hlt, zero_mul]
  have hRHS : ∀ m : ℕ, ∑' k : ℕ, A k m * x ^ m = B m * x ^ m := by
    intro m
    rw [tsum_mul_right, B]
  simp_rw [hLHS, ← hcomm, hRHS]

private lemma summable_abs_B_mul_pow' (x : ℝ) :
    Summable (fun m : ℕ => |B m| * |x| ^ m) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
    (summable_abs_B_mul_pow x)
  have hs : Summable (fun k : ℕ => ‖A k m‖) := by
    simpa [Real.norm_eq_abs] using summable_abs_A m
  have h1 : |B m| ≤ ∑' k : ℕ, |A k m| := by
    simpa [B, Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

private lemma summable_B_mul_pow (x : ℝ) : Summable (fun m : ℕ => B m * x ^ m) := by
  refine Summable.of_norm ?_
  simpa [Real.norm_eq_abs, abs_mul, abs_pow] using summable_abs_B_mul_pow' x

private lemma exp_neg_one_bounds :
    (1 / 3 : ℝ) < Real.exp (-1) ∧ Real.exp (-1) < 1 / 2 := by
  have hgt := Real.exp_one_gt_d9
  have hlt := Real.exp_one_lt_d9
  rw [Real.exp_neg]
  constructor
  · rw [one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)]; linarith
  · rw [one_div, inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)]; linarith

private lemma neg_mul_log_le {t : ℝ} (ht0 : 0 < t) (ht2 : t ≤ 2) :
    -t * Real.log t ≤ Real.exp (-1) - (t - Real.exp (-1)) ^ 2 / 4 := by
  let g : ℝ → ℝ := fun u => -u * Real.log u + (u - Real.exp (-1)) ^ 2 / 4
  have hg_deriv : ∀ u : ℝ, 0 < u →
      HasDerivAt g (-Real.log u - 1 + (u - Real.exp (-1)) / 2) u := by
    intro u hu
    have h1 : HasDerivAt (fun x => -x * Real.log x) (-1 * Real.log u + -u * u⁻¹) u :=
      (hasDerivAt_id u).neg.mul (Real.hasDerivAt_log hu.ne')
    have h1' : HasDerivAt (fun x => -x * Real.log x) (-Real.log u - 1) u := by
      convert h1 using 1
      field_simp [hu.ne']
      ring
    have h2 : HasDerivAt (fun x => (x - Real.exp (-1)) ^ 2 / 4) ((u - Real.exp (-1)) / 2) u := by
      have hsub : HasDerivAt (fun x => x - Real.exp (-1)) 1 u :=
        (hasDerivAt_id u).sub_const (Real.exp (-1))
      have hsq := (hsub.pow 2).div_const 4
      have heq : ((2 : ℕ) : ℝ) * (u - Real.exp (-1)) ^ (2 - 1) * 1 / 4 =
          (u - Real.exp (-1)) / 2 := by
        norm_num; ring
      rwa [heq] at hsq
    exact h1'.add h2
  have hg_val : g (Real.exp (-1)) = Real.exp (-1) := by
    simp [g, Real.log_exp]
  have hle : g t ≤ g (Real.exp (-1)) := by
    by_cases ht : t ≤ Real.exp (-1)
    · have hD : Convex ℝ (Set.Ioc (0 : ℝ) (Real.exp (-1))) := convex_Ioc _ _
      have hcont : ContinuousOn g (Set.Ioc 0 (Real.exp (-1))) := fun u hu =>
        (hg_deriv u hu.1).continuousAt.continuousWithinAt
      have hmono : MonotoneOn g (Set.Ioc 0 (Real.exp (-1))) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u => -Real.log u - 1 + (u - Real.exp (-1)) / 2) hD hcont ?_ ?_
        · intro u hu
          rw [interior_Ioc] at hu
          exact (hg_deriv u hu.1).hasDerivWithinAt
        · intro u hu
          rw [interior_Ioc] at hu
          have heu : 0 < Real.exp 1 * u := mul_pos (Real.exp_pos 1) hu.1
          have hlog : Real.log (Real.exp 1 * u) ≤ Real.exp 1 * u - 1 :=
            Real.log_le_sub_one_of_pos heu
          rw [Real.log_mul (Real.exp_ne_zero 1) hu.1.ne', Real.log_exp] at hlog
          have he1 : (1 : ℝ) / 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have hmul : Real.exp 1 * Real.exp (-1) = 1 := by
            rw [← Real.exp_add]; simp
          nlinarith only [hlog, he1, hmul, hu.2]
      exact hmono ⟨ht0, ht⟩ ⟨Real.exp_pos (-1), le_rfl⟩ ht
    · push Not at ht
      have hD : Convex ℝ (Set.Icc (Real.exp (-1)) 2) := convex_Icc _ _
      have hcont : ContinuousOn g (Set.Icc (Real.exp (-1)) 2) := fun u hu =>
        (hg_deriv u (lt_of_lt_of_le (Real.exp_pos (-1)) hu.1)).continuousAt.continuousWithinAt
      have hanti : AntitoneOn g (Set.Icc (Real.exp (-1)) 2) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun u => -Real.log u - 1 + (u - Real.exp (-1)) / 2) hD hcont ?_ ?_
        · intro u hu
          rw [interior_Icc] at hu
          exact (hg_deriv u (lt_trans (Real.exp_pos (-1)) hu.1)).hasDerivWithinAt
        · intro u hu
          rw [interior_Icc] at hu
          have hu_pos : 0 < u := lt_trans (Real.exp_pos (-1)) hu.1
          have heu : 0 < Real.exp 1 * u := mul_pos (Real.exp_pos 1) hu_pos
          have hlog := Real.one_sub_inv_le_log_of_pos heu
          rw [Real.log_mul (Real.exp_ne_zero 1) hu_pos.ne', Real.log_exp] at hlog
          have hinv : (Real.exp 1 * u)⁻¹ = Real.exp (-1) / u := by
            rw [mul_inv, ← Real.exp_neg, div_eq_mul_inv]
          rw [hinv] at hlog
          have hfrac : (u - Real.exp (-1)) / 2 ≤ 1 - Real.exp (-1) / u := by
            have h1 : 1 - Real.exp (-1) / u = (u - Real.exp (-1)) / u := by
              field_simp [hu_pos.ne']
            rw [h1]
            exact div_le_div_of_nonneg_left (by linarith [hu.1]) hu_pos hu.2.le
          linarith
      exact hanti ⟨le_rfl, by linarith [exp_neg_one_bounds.2]⟩ ⟨ht.le, ht2⟩ ht.le
  rw [hg_val] at hle
  dsimp [g] at hle
  linarith

private lemma tail_bound {ε x y : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 6) (hx18 : 18 ≤ x) (hxε : 2 / ε ≤ x)
    (hy_lo : x ≤ y) (hy_hi : y ≤ x + 1) :
    ∑' m : ℕ, (if m ∈ Icc ⌈(Real.exp (-1) - ε) * x⌉₊ ⌊(Real.exp (-1) + ε) * x⌋₊
        then (0 : ℝ) else |B m| * y ^ m) ≤
      18 * (x + 1) ^ 2 + 4 +
        (2 * x + 3) * (2 * Real.exp 1) * Real.exp (Real.exp (-1) * x) *
          Real.exp (-(ε ^ 2 / 16) * x) := by
  set W : Finset ℕ := Icc ⌈(Real.exp (-1) - ε) * x⌉₊ ⌊(Real.exp (-1) + ε) * x⌋₊
  let f : ℕ → ℝ := fun m => if m ∈ W then 0 else |B m| * y ^ m
  have hy0 : 0 ≤ y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hsf : Summable f := by
    refine Summable.of_nonneg_of_le (fun m => by dsimp [f]; split_ifs <;> positivity) (fun m => ?_)
      (summable_abs_B_mul_pow' y)
    dsimp [f]
    rw [abs_of_nonneg hy0]
    split_ifs
    · positivity
    · exact le_rfl
  set N : ℕ := ⌈2 * y⌉₊
  have hN3 : 3 ≤ N := by
    have : (3 : ℝ) ≤ 2 * y := by linarith
    exact_mod_cast (this.trans (Nat.le_ceil (2 * y)))
  have hN_le : (N : ℝ) ≤ 2 * x + 3 := by
    have hlt := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 2 * y)
    linarith
  rw [← hsf.sum_add_tsum_nat_add N]
  have htail : ∑' r : ℕ, f (r + N) ≤ 4 := by
    have hgeom : Summable (fun r : ℕ => 2 * (1 / 2 : ℝ) ^ r) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
    have hle : ∀ r : ℕ, f (r + N) ≤ 2 * (1 / 2 : ℝ) ^ r := by
      intro r
      dsimp [f]
      split_ifs
      · positivity
      · have hm3 : 3 ≤ r + N := by omega
        have hm_pos : (0 : ℝ) < (r + N : ℕ) := by exact_mod_cast (by omega : 0 < r + N)
        have hB := B_bounds_of_ge_three hm3
        have hBpos : 0 ≤ B (r + N) := le_trans (by positivity) hB.1
        rw [abs_of_nonneg hBpos]
        have h2y : 2 * y ≤ ((r + N : ℕ) : ℝ) := by
          have h1 : 2 * y ≤ (N : ℝ) := Nat.le_ceil (2 * y)
          push_cast; linarith
        have hdiv : y / ((r + N : ℕ) : ℝ) ≤ 1 / 2 := by
          rw [div_le_iff₀ hm_pos]; linarith
        calc B (r + N) * y ^ (r + N)
            ≤ (2 / ((r + N : ℕ) : ℝ) ^ (r + N)) * y ^ (r + N) :=
              mul_le_mul_of_nonneg_right hB.2 (by positivity)
          _ = 2 * (y / ((r + N : ℕ) : ℝ)) ^ (r + N) := by rw [div_pow]; ring
          _ ≤ 2 * (1 / 2 : ℝ) ^ (r + N) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv _) (by norm_num)
          _ ≤ 2 * (1 / 2 : ℝ) ^ r := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right r N)
    calc ∑' r : ℕ, f (r + N)
        ≤ ∑' r : ℕ, 2 * (1 / 2 : ℝ) ^ r :=
          ((summable_nat_add_iff N).mpr hsf).tsum_le_tsum hle hgeom
      _ = 2 * (1 - (1 / 2 : ℝ))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = 4 := by norm_num
  have hN_eq : range N = range (3 + (N - 3)) := by congr 1; omega
  rw [hN_eq, sum_range_add]
  have hhead : ∑ m ∈ range 3, f m ≤ 18 * (x + 1) ^ 2 := by
    have hterm : ∀ m ∈ range 3, f m ≤ 6 * (x + 1) ^ 2 := by
      intro m hm
      dsimp [f]
      split_ifs
      · positivity
      · have hm3 : m < 3 := mem_range.mp hm
        have hB : |B m| ≤ 6 := abs_B_le_six hm3
        have hypow : y ^ m ≤ (x + 1) ^ 2 := by
          calc y ^ m ≤ (x + 1) ^ m := pow_le_pow_left₀ hy0 hy_hi m
            _ ≤ (x + 1) ^ 2 := pow_le_pow_right₀ (by linarith) (by omega)
        exact mul_le_mul hB hypow (by positivity) (by norm_num)
    calc ∑ m ∈ range 3, f m
        ≤ ∑ _m ∈ range 3, (6 * (x + 1) ^ 2) := sum_le_sum hterm
      _ = 18 * (x + 1) ^ 2 := by simp only [sum_const, card_range, nsmul_eq_mul]; norm_num; ring
  have hmid : ∑ r ∈ range (N - 3), f (3 + r) ≤
      (2 * x + 3) * (2 * Real.exp 1) * Real.exp (Real.exp (-1) * x) *
        Real.exp (-(ε ^ 2 / 16) * x) := by
    set C := (2 * Real.exp 1) * Real.exp (Real.exp (-1) * x) * Real.exp (-(ε ^ 2 / 16) * x)
    have hterm : ∀ r ∈ range (N - 3), f (3 + r) ≤ C := by
      intro r hr
      set m := 3 + r
      have hm3 : 3 ≤ m := by omega
      have hmN : m < N := by have := mem_range.mp hr; omega
      dsimp [f]
      split_ifs with hmW
      · positivity
      · have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
        have hB := B_bounds_of_ge_three hm3
        rw [abs_of_nonneg (le_trans (by positivity) hB.1)]
        have ht_pos : 0 < (m : ℝ) / y := div_pos hm_pos (by linarith)
        have ht_lt2 : (m : ℝ) / y < 2 := by
          have h1 : (m : ℝ) < 2 * y := Nat.lt_ceil.mp hmN
          rw [div_lt_iff₀ (by linarith)]; linarith
        have hdist : ε / 2 ≤ |(m : ℝ) / y - Real.exp (-1)| := by
          simp only [W, mem_Icc, not_and_or, not_le] at hmW
          rcases hmW with hlt | hgt
          · have hm_lt : (m : ℝ) < (Real.exp (-1) - ε) * x := Nat.lt_ceil.mp hlt
            have hmy : (m : ℝ) / y < Real.exp (-1) - ε := by
              rw [div_lt_iff₀ (by linarith)]
              have he_pos : 0 ≤ Real.exp (-1) - ε := by linarith [exp_neg_one_bounds.1]
              nlinarith only [hm_lt, he_pos, hy_lo]
            rw [abs_of_neg (by linarith)]; linarith
          · have hm_gt : (Real.exp (-1) + ε) * x < (m : ℝ) :=
              Nat.lt_of_floor_lt hgt
            have hratio : (Real.exp (-1) + ε / 2) * (x + 1) ≤ (Real.exp (-1) + ε) * x := by
              have hεx : 2 ≤ ε * x := by linarith [(div_le_iff₀ hε0).mp hxε]
              have he_lt : Real.exp (-1) < 1 / 2 := exp_neg_one_bounds.2
              nlinarith only [hεx, he_lt, hε1]
            have hmy : Real.exp (-1) + ε / 2 < (m : ℝ) / y := by
              rw [lt_div_iff₀ (by linarith)]
              have hpos : 0 ≤ Real.exp (-1) + ε / 2 := by positivity
              nlinarith only [hm_gt, hratio, hpos, hy_hi]
            rw [abs_of_pos (by linarith)]; linarith
        have hsq : ε ^ 2 / 16 ≤ ((m : ℝ) / y - Real.exp (-1)) ^ 2 / 4 := by
          have h1 : (ε / 2) ^ 2 ≤ ((m : ℝ) / y - Real.exp (-1)) ^ 2 := by
            rw [← sq_abs ((m : ℝ) / y - Real.exp (-1))]
            exact pow_le_pow_left₀ (by positivity) hdist 2
          linarith
        have hconv := neg_mul_log_le ht_pos ht_lt2.le
        have hlog_bound :
            (m : ℝ) * Real.log (y / m) ≤
              Real.exp (-1) * x + 1 - (ε ^ 2 / 16) * x := by
          have hy_ne : y ≠ 0 := by linarith
          have hrewrite : (m : ℝ) * Real.log (y / m) =
              y * (-((m : ℝ) / y) * Real.log ((m : ℝ) / y)) := by
            rw [Real.log_div hy_ne hm_pos.ne', Real.log_div hm_pos.ne' hy_ne]
            field_simp [hy_ne]
            ring
          rw [hrewrite]
          have h1 : -((m : ℝ) / y) * Real.log ((m : ℝ) / y) ≤ Real.exp (-1) - ε ^ 2 / 16 := by
            linarith
          have hpos : 0 ≤ Real.exp (-1) - ε ^ 2 / 16 := by
            have : ε ^ 2 ≤ 1 := by nlinarith only [hε0, hε1]
            linarith [exp_neg_one_bounds.1]
          have h2 : y * (Real.exp (-1) - ε ^ 2 / 16) ≤ (x + 1) * (Real.exp (-1) - ε ^ 2 / 16) :=
            mul_le_mul_of_nonneg_right hy_hi hpos
          have h3 : (x + 1) * (Real.exp (-1) - ε ^ 2 / 16) ≤
              Real.exp (-1) * x + 1 - (ε ^ 2 / 16) * x := by
            have hle1 : Real.exp (-1) ≤ 1 := by linarith [exp_neg_one_bounds.2]
            have hnonneg : 0 ≤ ε ^ 2 / 16 := by positivity
            have hexp : (x + 1) * (Real.exp (-1) - ε ^ 2 / 16) =
                Real.exp (-1) * x + Real.exp (-1) - (ε ^ 2 / 16) * x - ε ^ 2 / 16 := by ring
            linarith only [hexp, hle1, hnonneg]
          exact (mul_le_mul_of_nonneg_left h1 hy0).trans (h2.trans h3)
        have hpow_exp : (y / (m : ℝ)) ^ m = Real.exp ((m : ℝ) * Real.log (y / m)) := by
          rw [Real.exp_nat_mul, Real.exp_log (div_pos (by linarith) hm_pos)]
        calc B m * y ^ m
            ≤ (2 / (m : ℝ) ^ m) * y ^ m :=
              mul_le_mul_of_nonneg_right hB.2 (by positivity)
          _ = 2 * (y / (m : ℝ)) ^ m := by rw [div_pow]; ring
          _ = 2 * Real.exp ((m : ℝ) * Real.log (y / m)) := by rw [hpow_exp]
          _ ≤ 2 * Real.exp (Real.exp (-1) * x + 1 - (ε ^ 2 / 16) * x) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog_bound) (by norm_num)
          _ = C := by
              dsimp [C]
              have hneg : -((ε ^ 2 / 16) * x) = -(ε ^ 2 / 16) * x := by ring
              rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, hneg]
              ring
    calc ∑ r ∈ range (N - 3), f (3 + r)
        ≤ ∑ _r ∈ range (N - 3), C := sum_le_sum hterm
      _ = ((N - 3 : ℕ) : ℝ) * C := by simp
      _ ≤ (2 * x + 3) * C := by
          refine mul_le_mul_of_nonneg_right ?_ (by dsimp [C]; positivity)
          have : ((N - 3 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 3
          linarith
      _ = (2 * x + 3) * (2 * Real.exp 1) * Real.exp (Real.exp (-1) * x) *
            Real.exp (-(ε ^ 2 / 16) * x) := by dsimp [C]; ring
  linarith

private lemma lower_bound_m0 {x : ℝ} (hx : 10 ≤ x) :
    (1 / (2 * Real.exp 1)) * Real.exp (Real.exp (-1) * x) ≤
      B ⌊Real.exp (-1) * x⌋₊ * x ^ ⌊Real.exp (-1) * x⌋₊ := by
  set m0 : ℕ := ⌊Real.exp (-1) * x⌋₊
  have hm0_ge3 : 3 ≤ m0 := by
    refine Nat.le_floor ?_
    have := exp_neg_one_bounds.1
    push_cast
    nlinarith only [this, hx]
  have hm0_pos : (0 : ℝ) < m0 := by exact_mod_cast (by omega : 0 < m0)
  have hm0_le : (m0 : ℝ) ≤ Real.exp (-1) * x := Nat.floor_le (by positivity)
  have hm0_gt : Real.exp (-1) * x - 1 < (m0 : ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.exp (-1) * x)]
  have hB := (B_bounds_of_ge_three hm0_ge3).1
  have hx_div : Real.exp 1 ≤ x / (m0 : ℝ) := by
    rw [le_div_iff₀ hm0_pos]
    have hmul : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp 1 * (m0 : ℝ)
        ≤ Real.exp 1 * (Real.exp (-1) * x) :=
          mul_le_mul_of_nonneg_left hm0_le (Real.exp_pos 1).le
      _ = (Real.exp 1 * Real.exp (-1)) * x := by ring
      _ = x := by rw [hmul, one_mul]
  have hpow : Real.exp (m0 : ℝ) ≤ (x / (m0 : ℝ)) ^ m0 := by
    calc Real.exp (m0 : ℝ) = (Real.exp 1) ^ m0 := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (x / (m0 : ℝ)) ^ m0 := pow_le_pow_left₀ (Real.exp_pos 1).le hx_div m0
  calc (1 / (2 * Real.exp 1)) * Real.exp (Real.exp (-1) * x)
      = (1 / 2) * Real.exp (Real.exp (-1) * x - 1) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
        field_simp [Real.exp_ne_zero 1]
    _ ≤ (1 / 2) * Real.exp (m0 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm0_gt.le) (by norm_num)
    _ ≤ (1 / 2) * (x / (m0 : ℝ)) ^ m0 :=
        mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = (1 / (2 * (m0 : ℝ) ^ m0)) * x ^ m0 := by rw [div_pow]; ring
    _ ≤ B m0 * x ^ m0 := mul_le_mul_of_nonneg_right hB (by positivity)

private lemma tendsto_pow_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun x : ℝ => x ^ k * Real.exp (-(c * x))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => u ^ k * Real.exp (-u)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have h2 : Tendsto (fun x : ℝ => c * x) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  have h3 := (h1.comp h2).const_mul ((c ^ k)⁻¹)
  simp only [mul_zero] at h3
  refine h3.congr fun x => ?_
  dsimp only [Function.comp_apply]
  rw [mul_pow]
  field_simp [pow_ne_zero k hc.ne']

private lemma tail_div_M_tendsto_zero {ε : ℝ} (hε0 : 0 < ε) :
    Tendsto (fun x : ℝ =>
      (18 * (x + 1) ^ 2 + 4 +
        (2 * x + 3) * (2 * Real.exp 1) * Real.exp (Real.exp (-1) * x) *
          Real.exp (-(ε ^ 2 / 16) * x)) /
      ((1 / (2 * Real.exp 1)) * Real.exp (Real.exp (-1) * x))) atTop (𝓝 0) := by
  have h0_e : Tendsto (fun x : ℝ => x ^ 0 * Real.exp (-(Real.exp (-1) * x))) atTop (𝓝 0) :=
    tendsto_pow_mul_exp_neg_mul (Real.exp_pos (-1)) 0
  have h1_e : Tendsto (fun x : ℝ => x ^ 1 * Real.exp (-(Real.exp (-1) * x))) atTop (𝓝 0) :=
    tendsto_pow_mul_exp_neg_mul (Real.exp_pos (-1)) 1
  have h2_e : Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-(Real.exp (-1) * x))) atTop (𝓝 0) :=
    tendsto_pow_mul_exp_neg_mul (Real.exp_pos (-1)) 2
  have hc_pos : 0 < ε ^ 2 / 16 := by positivity
  have h0_c : Tendsto (fun x : ℝ => x ^ 0 * Real.exp (-((ε ^ 2 / 16) * x))) atTop (𝓝 0) :=
    tendsto_pow_mul_exp_neg_mul hc_pos 0
  have h1_c : Tendsto (fun x : ℝ => x ^ 1 * Real.exp (-((ε ^ 2 / 16) * x))) atTop (𝓝 0) :=
    tendsto_pow_mul_exp_neg_mul hc_pos 1
  have hsum : Tendsto (fun x : ℝ =>
      (2 * Real.exp 1) * (18 * (x ^ 2 * Real.exp (-(Real.exp (-1) * x))) +
        36 * (x ^ 1 * Real.exp (-(Real.exp (-1) * x))) +
        22 * (x ^ 0 * Real.exp (-(Real.exp (-1) * x)))) +
      (4 * Real.exp 1 ^ 2) * (2 * (x ^ 1 * Real.exp (-((ε ^ 2 / 16) * x))) +
        3 * (x ^ 0 * Real.exp (-((ε ^ 2 / 16) * x))))) atTop (𝓝 0) := by
    have t1 := ((h2_e.const_mul 18).add (h1_e.const_mul 36)).add (h0_e.const_mul 22)
    have t2 := (h1_c.const_mul 2).add (h0_c.const_mul 3)
    have hcomb := (t1.const_mul (2 * Real.exp 1)).add (t2.const_mul (4 * Real.exp 1 ^ 2))
    simpa only [mul_zero, add_zero] using hcomb
  refine hsum.congr fun x => ?_
  have he1 : Real.exp (Real.exp (-1) * x) ≠ 0 := Real.exp_ne_zero _
  have he2 : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  rw [Real.exp_neg (Real.exp (-1) * x)]
  have hneg : -(ε ^ 2 / 16) * x = -((ε ^ 2 / 16) * x) := by ring
  rw [hneg]
  field_simp [he1, he2]
  ring

private lemma split_tsum_finset {g : ℕ → ℝ} (hg : Summable g) (W : Finset ℕ) :
    ∑' m : ℕ, g m = ∑ m ∈ W, g m + ∑' m : ℕ, (if m ∈ W then 0 else g m) := by
  have hfin : Summable (fun m : ℕ => if m ∈ W then g m else 0) := by
    refine summable_of_ne_finset_zero (s := W) fun m hm => by simp [hm]
  have hrest : Summable (fun m : ℕ => if m ∈ W then 0 else g m) := by
    have : (fun m : ℕ => if m ∈ W then 0 else g m) =
        fun m => g m - (if m ∈ W then g m else 0) := by
      ext m; split_ifs <;> ring
    rw [this]
    exact hg.sub hfin
  have hsum : ∑' m : ℕ, (if m ∈ W then g m else 0) = ∑ m ∈ W, g m := by
    rw [tsum_eq_sum (s := W) (fun m hm => by simp [hm])]
    exact sum_congr rfl fun m hm => by simp [hm]
  rw [← hsum, ← hfin.tsum_add hrest]
  refine tsum_congr fun m => by split_ifs <;> ring

private lemma window_estimates {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 6) :
    ∀ᶠ x : ℝ in atTop,
      0 < F x ∧
      (1 / (4 * Real.exp 1)) * Real.exp (Real.exp (-1) * x) ≤ F x ∧
      (Real.exp (Real.exp (-1) - 2 * ε) - ε) / (1 + ε) ≤ F (x + 1) / F x ∧
      F (x + 1) / F x ≤ (Real.exp (Real.exp (-1) + ε) + ε) / (1 - ε) := by
  have htend := tail_div_M_tendsto_zero hε0
  have hev_small : ∀ᶠ x : ℝ in atTop,
      (18 * (x + 1) ^ 2 + 4 +
        (2 * x + 3) * (2 * Real.exp 1) * Real.exp (Real.exp (-1) * x) *
          Real.exp (-(ε ^ 2 / 16) * x)) /
      ((1 / (2 * Real.exp 1)) * Real.exp (Real.exp (-1) * x)) < ε :=
    htend.eventually (gt_mem_nhds hε0)
  filter_upwards [eventually_ge_atTop (max 18 (2 / ε)), hev_small] with x hx hsmall
  have hx18 : 18 ≤ x := le_trans (le_max_left _ _) hx
  have hxε : 2 / ε ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  set W : Finset ℕ := Icc ⌈(Real.exp (-1) - ε) * x⌉₊ ⌊(Real.exp (-1) + ε) * x⌋₊
  set m0 : ℕ := ⌊Real.exp (-1) * x⌋₊
  set M_lo : ℝ := (1 / (2 * Real.exp 1)) * Real.exp (Real.exp (-1) * x)
  have hM_lo_pos : 0 < M_lo := by positivity
  have hm0_mem : m0 ∈ W := by
    rw [mem_Icc]
    refine ⟨?_, Nat.floor_mono (by nlinarith only [hε0, hx0])⟩
    have ha0 : 0 ≤ (Real.exp (-1) - ε) * x := by
      have : 0 ≤ Real.exp (-1) - ε := by linarith [exp_neg_one_bounds.1]
      positivity
    have hlt := Nat.ceil_lt_add_one ha0
    have h1 : 1 ≤ ε * x := by
      have : 2 ≤ x * ε := (div_le_iff₀ hε0).mp hxε
      linarith
    exact Nat.le_floor (by linarith)
  have hW_ge3 : ∀ m ∈ W, 3 ≤ m := by
    intro m hm
    have hge : ⌈(Real.exp (-1) - ε) * x⌉₊ ≤ m := (mem_Icc.mp hm).1
    have h3 : (3 : ℝ) ≤ (Real.exp (-1) - ε) * x := by
      have : 1 / 6 ≤ Real.exp (-1) - ε := by linarith [exp_neg_one_bounds.1]
      nlinarith only [this, hx18]
    have h3' : 3 ≤ ⌈(Real.exp (-1) - ε) * x⌉₊ := by
      exact_mod_cast (h3.trans (Nat.le_ceil _))
    omega
  set SW : ℝ := ∑ m ∈ W, B m * x ^ m
  set TW : ℝ := ∑ m ∈ W, B m * (x + 1) ^ m
  set Rx : ℝ := ∑' m : ℕ, (if m ∈ W then 0 else B m * x ^ m)
  set Rx1 : ℝ := ∑' m : ℕ, (if m ∈ W then 0 else B m * (x + 1) ^ m)
  have hFx : F x = SW + Rx := by
    rw [F_eq_tsum_B, split_tsum_finset (summable_B_mul_pow x) W]
  have hFx1 : F (x + 1) = TW + Rx1 := by
    rw [F_eq_tsum_B, split_tsum_finset (summable_B_mul_pow (x + 1)) W]
  have hSW_ge : M_lo ≤ SW := by
    have h1 : M_lo ≤ B m0 * x ^ m0 := lower_bound_m0 (by linarith)
    have h2 : B m0 * x ^ m0 ≤ SW := by
      refine Finset.single_le_sum (f := fun m => B m * x ^ m) (fun m hm => ?_) hm0_mem
      have hB := (B_bounds_of_ge_three (hW_ge3 m hm)).1
      exact mul_nonneg (le_trans (by positivity) hB) (by positivity)
    exact h1.trans h2
  have hSW_pos : 0 < SW := lt_of_lt_of_le hM_lo_pos hSW_ge
  have hR_bound : ∀ y : ℝ, x ≤ y → y ≤ x + 1 →
      |∑' m : ℕ, (if m ∈ W then 0 else B m * y ^ m)| ≤ ε * SW := by
    intro y hy_lo hy_hi
    have hy0 : 0 ≤ y := by linarith
    have hs_abs : Summable (fun m : ℕ => |if m ∈ W then (0 : ℝ) else B m * y ^ m|) := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun m => ?_)
        (summable_abs_B_mul_pow' y)
      split_ifs
      · rw [abs_zero]; positivity
      · rw [abs_mul, abs_pow]
    have hs_norm : Summable (fun m : ℕ => ‖if m ∈ W then (0 : ℝ) else B m * y ^ m‖) := by
      simpa [Real.norm_eq_abs] using hs_abs
    have h1 : |∑' m : ℕ, (if m ∈ W then 0 else B m * y ^ m)| ≤
        ∑' m : ℕ, (if m ∈ W then (0 : ℝ) else |B m| * y ^ m) := by
      have hnorm' : |∑' m : ℕ, (if m ∈ W then 0 else B m * y ^ m)| ≤
          ∑' m : ℕ, |if m ∈ W then (0 : ℝ) else B m * y ^ m| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_norm
      refine hnorm'.trans_eq ?_
      refine tsum_congr fun m => ?_
      split_ifs
      · simp
      · rw [abs_mul, abs_pow, abs_of_nonneg hy0]
    have h2 := tail_bound hε0 hε1 hx18 hxε hy_lo hy_hi
    have h3 : (18 * (x + 1) ^ 2 + 4 +
        (2 * x + 3) * (2 * Real.exp 1) * Real.exp (Real.exp (-1) * x) *
          Real.exp (-(ε ^ 2 / 16) * x)) ≤ ε * M_lo := by
      exact ((div_lt_iff₀ hM_lo_pos).mp hsmall).le
    calc |∑' m : ℕ, (if m ∈ W then 0 else B m * y ^ m)|
        ≤ ε * M_lo := h1.trans (h2.trans h3)
      _ ≤ ε * SW := mul_le_mul_of_nonneg_left hSW_ge hε0.le
  have hRx : |Rx| ≤ ε * SW := hR_bound x le_rfl (by linarith)
  have hRx1 : |Rx1| ≤ ε * SW := hR_bound (x + 1) (by linarith) le_rfl
  have hTW_bounds :
      Real.exp (Real.exp (-1) - 2 * ε) * SW ≤ TW ∧
      TW ≤ Real.exp (Real.exp (-1) + ε) * SW := by
    have hterm : ∀ m ∈ W,
        Real.exp (Real.exp (-1) - 2 * ε) * (B m * x ^ m) ≤ B m * (x + 1) ^ m ∧
        B m * (x + 1) ^ m ≤ Real.exp (Real.exp (-1) + ε) * (B m * x ^ m) := by
      intro m hm
      have hB_pos : 0 ≤ B m :=
        le_trans (by positivity) (B_bounds_of_ge_three (hW_ge3 m hm)).1
      have hxm_pos : 0 ≤ B m * x ^ m := mul_nonneg hB_pos (by positivity)
      have hpow_eq : B m * (x + 1) ^ m =
          Real.exp ((m : ℝ) * Real.log (1 + 1 / x)) * (B m * x ^ m) := by
        have h1 : 1 + 1 / x = (x + 1) / x := by field_simp [hx0.ne']
        have h2 : Real.exp ((m : ℝ) * Real.log (1 + 1 / x)) = ((x + 1) / x) ^ m := by
          rw [h1, Real.exp_nat_mul, Real.exp_log (by positivity)]
        rw [h2, div_pow]
        field_simp [pow_ne_zero m hx0.ne']
      rw [hpow_eq]
      have hm_lo : (Real.exp (-1) - ε) * x ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (mem_Icc.mp hm).1)
      have hm_hi : (m : ℝ) ≤ (Real.exp (-1) + ε) * x := by
        have hm_le : (m : ℝ) ≤ (⌊(Real.exp (-1) + ε) * x⌋₊ : ℝ) := by
          exact_mod_cast (mem_Icc.mp hm).2
        exact hm_le.trans (Nat.floor_le (by positivity))
      constructor
      · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hxm_pos
        have hlog := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 1 + 1 / x)
        have h1 : 1 - (1 + 1 / x)⁻¹ = 1 / (x + 1) := by field_simp [hx0.ne']; ring
        rw [h1] at hlog
        have hmul : (Real.exp (-1) - ε) * x * (1 / (x + 1)) ≤ (m : ℝ) * Real.log (1 + 1 / x) :=
          mul_le_mul hm_lo hlog (by positivity) (by positivity)
        have hstep : Real.exp (-1) - 2 * ε ≤ (Real.exp (-1) - ε) * x * (1 / (x + 1)) := by
          rw [mul_one_div, le_div_iff₀ (by linarith)]
          have hεx : 2 ≤ ε * x := by linarith [(div_le_iff₀ hε0).mp hxε]
          have he_lt : Real.exp (-1) < 1 / 2 := exp_neg_one_bounds.2
          nlinarith only [hεx, he_lt, hε0]
        exact hstep.trans hmul
      · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hxm_pos
        have hlog : Real.log (1 + 1 / x) ≤ 1 / x := by
          simpa using Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / x)
        calc (m : ℝ) * Real.log (1 + 1 / x)
            ≤ (m : ℝ) * (1 / x) := mul_le_mul_of_nonneg_left hlog (by positivity)
          _ ≤ ((Real.exp (-1) + ε) * x) * (1 / x) :=
              mul_le_mul_of_nonneg_right hm_hi (by positivity)
          _ = Real.exp (-1) + ε := by field_simp [hx0.ne']
    constructor
    · rw [mul_sum]
      exact sum_le_sum fun m hm => (hterm m hm).1
    · rw [mul_sum]
      exact sum_le_sum fun m hm => (hterm m hm).2
  have ⟨hRx_lo, hRx_hi⟩ := abs_le.mp hRx
  have ⟨hRx1_lo, hRx1_hi⟩ := abs_le.mp hRx1
  have hFx_lo : (1 - ε) * SW ≤ F x := by linarith only [hFx, hRx_lo]
  have hFx_hi : F x ≤ (1 + ε) * SW := by linarith only [hFx, hRx_hi]
  have hFx_pos : 0 < F x := by nlinarith only [hFx_lo, hε1, hSW_pos]
  have hFx_exp : (1 / (4 * Real.exp 1)) * Real.exp (Real.exp (-1) * x) ≤ F x := by
    have : (1 / 2) * M_lo ≤ (1 - ε) * SW := by nlinarith only [hε1, hSW_ge, hM_lo_pos]
    have hhalf : (1 / 2) * M_lo = (1 / (4 * Real.exp 1)) * Real.exp (Real.exp (-1) * x) := by
      dsimp [M_lo]; ring
    linarith only [hFx_lo, this, hhalf]
  have hratio_lo : (Real.exp (Real.exp (-1) - 2 * ε) - ε) / (1 + ε) ≤ F (x + 1) / F x := by
    rw [div_le_div_iff₀ (by linarith only [hε0]) hFx_pos]
    have hnum_nonneg : 0 ≤ Real.exp (Real.exp (-1) - 2 * ε) - ε := by
      have : 1 ≤ Real.exp (Real.exp (-1) - 2 * ε) :=
        Real.one_le_exp (by linarith only [exp_neg_one_bounds.1, hε1])
      linarith only [this, hε1]
    have hFx1_lo : (Real.exp (Real.exp (-1) - 2 * ε) - ε) * SW ≤ F (x + 1) := by
      linarith only [hFx1, hTW_bounds.1, hRx1_lo]
    nlinarith only [hFx_hi, hFx1_lo, hnum_nonneg, hε0]
  have hratio_hi : F (x + 1) / F x ≤ (Real.exp (Real.exp (-1) + ε) + ε) / (1 - ε) := by
    rw [div_le_div_iff₀ hFx_pos (by linarith only [hε1])]
    have hnum_nonneg : 0 ≤ Real.exp (Real.exp (-1) + ε) + ε := by positivity
    have hFx1_hi : F (x + 1) ≤ (Real.exp (Real.exp (-1) + ε) + ε) * SW := by
      linarith only [hFx1, hTW_bounds.2, hRx1_hi]
    nlinarith only [hFx_lo, hFx1_hi, hnum_nonneg, hε1]
  exact ⟨hFx_pos, hFx_exp, hratio_lo, hratio_hi⟩

private lemma tendsto_F_atTop : Tendsto F atTop atTop := by
  have hev := window_estimates (ε := 1 / 6) (by norm_num) le_rfl
  have hexp : Tendsto (fun x : ℝ => (1 / (4 * Real.exp 1)) * Real.exp (Real.exp (-1) * x))
      atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (Real.exp_pos (-1)))).const_mul_atTop
      (by positivity)
  refine tendsto_atTop_mono' atTop ?_ hexp
  filter_upwards [hev] with x hx
  exact hx.2.1

private lemma tendsto_F_ratio :
    Tendsto (fun x : ℝ => F (x + 1) / F x) atTop (𝓝 (Real.exp (Real.exp (-1)))) := by
  rw [tendsto_order]
  constructor
  · intro l hl
    have hcont : ContinuousAt
        (fun ε : ℝ => (Real.exp (Real.exp (-1) - 2 * ε) - ε) / (1 + ε)) 0 := by
      refine ContinuousAt.div ?_ ?_ (by norm_num)
      · exact (Real.continuous_exp.continuousAt.comp
          ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)))).sub continuousAt_id
      · exact continuousAt_const.add continuousAt_id
    have hval : (Real.exp (Real.exp (-1) - 2 * (0 : ℝ)) - 0) / (1 + 0) =
        Real.exp (Real.exp (-1)) := by simp
    have hnhds : ∀ᶠ ε in 𝓝 (0 : ℝ),
        l < (Real.exp (Real.exp (-1) - 2 * ε) - ε) / (1 + ε) := by
      have := hcont.tendsto.eventually (lt_mem_nhds (hval ▸ hl))
      exact this
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ, hδ, hmem⟩ := hnhds
    set ε := min (δ / 2) (1 / 6)
    have hε0 : 0 < ε := lt_min (half_pos hδ) (by norm_num)
    have hε1 : ε ≤ 1 / 6 := min_le_right _ _
    have hlt_l : l < (Real.exp (Real.exp (-1) - 2 * ε) - ε) / (1 + ε) := by
      refine hmem ?_
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
      linarith [min_le_left (δ / 2) (1 / 6)]
    filter_upwards [window_estimates hε0 hε1] with x hx
    exact lt_of_lt_of_le hlt_l hx.2.2.1
  · intro u hu
    have hcont : ContinuousAt
        (fun ε : ℝ => (Real.exp (Real.exp (-1) + ε) + ε) / (1 - ε)) 0 := by
      refine ContinuousAt.div ?_ ?_ (by norm_num)
      · exact (Real.continuous_exp.continuousAt.comp
          (continuousAt_const.add continuousAt_id)).add continuousAt_id
      · exact continuousAt_const.sub continuousAt_id
    have hval : (Real.exp (Real.exp (-1) + (0 : ℝ)) + 0) / (1 - 0) =
        Real.exp (Real.exp (-1)) := by simp
    have hnhds : ∀ᶠ ε in 𝓝 (0 : ℝ),
        (Real.exp (Real.exp (-1) + ε) + ε) / (1 - ε) < u :=
      hcont.tendsto.eventually (gt_mem_nhds (hval ▸ hu))
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ, hδ, hmem⟩ := hnhds
    set ε := min (δ / 2) (1 / 6)
    have hε0 : 0 < ε := lt_min (half_pos hδ) (by norm_num)
    have hε1 : ε ≤ 1 / 6 := min_le_right _ _
    have hlt_u : (Real.exp (Real.exp (-1) + ε) + ε) / (1 - ε) < u := by
      refine hmem ?_
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
      linarith [min_le_left (δ / 2) (1 / 6)]
    filter_upwards [window_estimates hε0 hε1] with x hx
    exact lt_of_le_of_lt hx.2.2.2 hlt_u

private lemma main_proof :
    Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) atTop
      (𝓝 (Real.exp (Real.exp (-1)))) := by
  have hcast : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hF_inf : Tendsto (fun n : ℕ => F ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_F_atTop.comp hcast
  have hF_ratio : Tendsto (fun n : ℕ => F (((n + 1 : ℕ) : ℝ) + 1) / F ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 (Real.exp (Real.exp (-1)))) :=
    tendsto_F_ratio.comp hcast
  have hfloor_div : Tendsto (fun n : ℕ => (a n : ℝ) / F ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ => 1 - 1 / F ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => 1 / F ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hF_inf
      simpa using tendsto_const_nhds.sub h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
    · filter_upwards [hF_inf.eventually_gt_atTop 0] with n hn
      have ha : F ((n + 1 : ℕ) : ℝ) - 1 < (a n : ℝ) := by
        simp [a, F, sub_lt_iff_lt_add, Int.lt_floor_add_one]
      rw [le_div_iff₀ hn]
      have h1 : (1 - 1 / F ((n + 1 : ℕ) : ℝ)) * F ((n + 1 : ℕ) : ℝ) = F ((n + 1 : ℕ) : ℝ) - 1 := by
        field_simp [hn.ne']
      linarith
    · filter_upwards [hF_inf.eventually_gt_atTop 0] with n hn
      have ha : (a n : ℝ) ≤ F ((n + 1 : ℕ) : ℝ) := by
        simpa [a, F] using Int.floor_le (F ((n + 1 : ℕ) : ℝ))
      exact (div_le_one hn).mpr ha
  have hfloor_div_succ :
      Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / F (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 1) := by
    have h := hfloor_div.comp (tendsto_add_atTop_nat 1)
    refine h.congr fun n => ?_
    dsimp only [Function.comp_apply]
    congr 2
    push_cast
    ring
  have hcomb : Tendsto (fun n : ℕ =>
      ((a (n + 1) : ℝ) / F (((n + 1 : ℕ) : ℝ) + 1)) *
      (F (((n + 1 : ℕ) : ℝ) + 1) / F ((n + 1 : ℕ) : ℝ)) /
      ((a n : ℝ) / F ((n + 1 : ℕ) : ℝ))) atTop (𝓝 (Real.exp (Real.exp (-1)))) := by
    have h1 := (hfloor_div_succ.mul hF_ratio).div hfloor_div one_ne_zero
    rw [one_mul, div_one] at h1
    exact h1
  refine hcomb.congr' ?_
  have hF_inf_succ : Tendsto (fun n : ℕ => F (((n + 1 : ℕ) : ℝ) + 1)) atTop atTop := by
    have h := hF_inf.comp (tendsto_add_atTop_nat 1)
    refine h.congr fun n => ?_
    dsimp only [Function.comp_apply]
    congr 1
    push_cast
    ring
  filter_upwards [hF_inf.eventually_gt_atTop 1, hF_inf_succ.eventually_gt_atTop 0] with n hn hn1
  have ha_pos : (0 : ℝ) < (a n : ℝ) := by
    have : F ((n + 1 : ℕ) : ℝ) - 1 < (a n : ℝ) := by
      simp [a, F, sub_lt_iff_lt_add, Int.lt_floor_add_one]
    linarith
  have hF_ne : F ((n + 1 : ℕ) : ℝ) ≠ 0 := by linarith
  have hF1_ne : F (((n + 1 : ℕ) : ℝ) + 1) ≠ 0 := hn1.ne'
  field_simp [hF_ne, hF1_ne, ha_pos.ne']

end OMA_A107055_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a107055.main :=
  OMA_A107055_Proof.main_proof
