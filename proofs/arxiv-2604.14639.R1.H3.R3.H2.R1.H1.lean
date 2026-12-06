import OMAReductions.R_arxiv_2604_14639_R1_H3_R3_H2_R1
import Mathlib

/-!
Proof of the `m = 4` case (`OMA.R_arxiv_2604_14639_R1_H3_R3_H2_R1.H1`) of Conjecture 1.1(c)
in arXiv:2604.14639 (Byun–Poznanović).

For every `a ≥ 1`, `⌊(4a + a + 2) / (2a + 1)⌋ = 2`, so any `r ∈ {1, 2}` lies within `1` of `2`.
The unique strict maximizer on `{1, 2, 3}` is `r = 2` for `a = 1, l ∈ {1, 2}` and all `a ≥ 2`,
and `r = 1` for `a = 1, l ≥ 3`, verified via elementary polynomial/exponential bounds.
-/

namespace Arxiv2604_14639_M4

open OMA.S_arxiv_2604_14639

private lemma div_four_eq_two {a : ℕ} (ha : 0 < a) :
    (a * 4 + a + 2) / (2 * a + 1) = 2 := by
  have h1 : a * 4 + a + 2 = a + (2 * a + 1) * 2 := by ring
  rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]

private lemma x_four_one (l : ℕ) (a : ℝ) :
    x 4 l a 1 = (1 + (4 * a) ^ l) / (1 + a ^ l) := by
  simp [x, Finset.sum_range_succ, Nat.choose]

private lemma x_four_two (l : ℕ) (a : ℝ) :
    x 4 l a 2 = (1 + (4 * a) ^ l + (6 * a ^ 2) ^ l) / (1 + (2 * a) ^ l + (a ^ 2) ^ l) := by
  simp [x, Finset.sum_range_succ, Nat.choose]

private lemma x_four_three (l : ℕ) (a : ℝ) :
    x 4 l a 3 = (1 + (4 * a) ^ l + (6 * a ^ 2) ^ l + (4 * a ^ 3) ^ l) /
      (1 + (3 * a) ^ l + (3 * a ^ 2) ^ l + (a ^ 3) ^ l) := by
  simp [x, Finset.sum_range_succ, Nat.choose]

private lemma mul_coeff_pow (c d : ℝ) (e : ℕ) : c ^ e * d ^ e = (c * d) ^ e :=
  (mul_pow c d e).symm

private lemma two_mul_six_pow_lt_eight_pow : ∀ l : ℕ, 3 ≤ l →
    2 * (6 : ℝ) ^ l < (8 : ℝ) ^ l := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    have hpos : (0 : ℝ) < (8 : ℝ) ^ k := by positivity
    calc
      2 * (6 : ℝ) ^ (k + 1) = 6 * (2 * (6 : ℝ) ^ k) := by ring
      _ < 6 * (8 : ℝ) ^ k := by linarith
      _ < 8 * (8 : ℝ) ^ k := by linarith
      _ = (8 : ℝ) ^ (k + 1) := by ring

private lemma two_mul_eight_pow_lt_twelve_pow : ∀ l : ℕ, 2 ≤ l →
    2 * (8 : ℝ) ^ l < (12 : ℝ) ^ l := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    have hpos : (0 : ℝ) < (12 : ℝ) ^ k := by positivity
    calc
      2 * (8 : ℝ) ^ (k + 1) = 8 * (2 * (8 : ℝ) ^ k) := by ring
      _ < 8 * (12 : ℝ) ^ k := by linarith
      _ < 12 * (12 : ℝ) ^ k := by linarith
      _ = (12 : ℝ) ^ (k + 1) := by ring

private lemma two_mul_eight_pow_le_eighteen_pow : ∀ l : ℕ, 1 ≤ l →
    2 * (8 : ℝ) ^ l ≤ (18 : ℝ) ^ l := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    have hnn : (0 : ℝ) ≤ (18 : ℝ) ^ k := by positivity
    calc
      2 * (8 : ℝ) ^ (k + 1) = 8 * (2 * (8 : ℝ) ^ k) := by ring
      _ ≤ 8 * (18 : ℝ) ^ k := by linarith
      _ ≤ 18 * (18 : ℝ) ^ k := by linarith
      _ = (18 : ℝ) ^ (k + 1) := by ring

private lemma two_mul_four_pow_le_twelve_pow : ∀ l : ℕ, 1 ≤ l →
    2 * (4 : ℝ) ^ l ≤ (12 : ℝ) ^ l := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    have hnn : (0 : ℝ) ≤ (12 : ℝ) ^ k := by positivity
    calc
      2 * (4 : ℝ) ^ (k + 1) = 4 * (2 * (4 : ℝ) ^ k) := by ring
      _ ≤ 4 * (12 : ℝ) ^ k := by linarith
      _ ≤ 12 * (12 : ℝ) ^ k := by linarith
      _ = (12 : ℝ) ^ (k + 1) := by ring

private lemma x_three_lt_x_two {l : ℕ} (hl : 0 < l) {a : ℝ} (ha : 1 ≤ a) :
    x 4 l a 3 < x 4 l a 2 := by
  rw [x_four_three, x_four_two, div_lt_div_iff₀ (by positivity) (by positivity)]
  have ha0 : 0 < a := by linarith
  have h1 : (4 : ℝ) ^ l < (6 : ℝ) ^ l := by gcongr; norm_num
  have h2 : (8 : ℝ) ^ l + (6 : ℝ) ^ l ≤ (18 : ℝ) ^ l := by
    have h6le8 : (6 : ℝ) ^ l ≤ (8 : ℝ) ^ l := by gcongr; norm_num
    linarith [two_mul_eight_pow_le_eighteen_pow l hl]
  have h3 : 2 * (4 : ℝ) ^ l ≤ (12 : ℝ) ^ l := two_mul_four_pow_le_twelve_pow l hl
  have h23 : (2 * a) ^ l ≤ (3 * a) ^ l := by gcongr; linarith
  have ha23 : (a ^ 2) ^ l ≤ (3 * a ^ 2) ^ l := by
    gcongr
    have : 0 ≤ a ^ 2 := sq_nonneg a
    linarith
  have p6 : (6 * a ^ 2) ^ l * (a ^ 3) ^ l = (6 : ℝ) ^ l * a ^ (5 * l) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    calc
      (6 : ℝ) ^ l * a ^ (2 * l) * a ^ (3 * l) = (6 : ℝ) ^ l * (a ^ (2 * l) * a ^ (3 * l)) := by ring
      _ = (6 : ℝ) ^ l * a ^ (2 * l + 3 * l) := by rw [← pow_add]
      _ = (6 : ℝ) ^ l * a ^ (5 * l) := by congr 2; omega
  have p4 : (4 * a ^ 3) ^ l * (a ^ 2) ^ l = (4 : ℝ) ^ l * a ^ (5 * l) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    calc
      (4 : ℝ) ^ l * a ^ (3 * l) * a ^ (2 * l) = (4 : ℝ) ^ l * (a ^ (3 * l) * a ^ (2 * l)) := by ring
      _ = (4 : ℝ) ^ l * a ^ (3 * l + 2 * l) := by rw [← pow_add]
      _ = (4 : ℝ) ^ l * a ^ (5 * l) := by congr 2; omega
  have p18 : (6 * a ^ 2) ^ l * (3 * a ^ 2) ^ l = (18 : ℝ) ^ l * a ^ (4 * l) := by
    rw [mul_pow, mul_pow, ← pow_mul]
    calc
      (6 : ℝ) ^ l * a ^ (2 * l) * ((3 : ℝ) ^ l * a ^ (2 * l))
          = ((6 : ℝ) ^ l * (3 : ℝ) ^ l) * (a ^ (2 * l) * a ^ (2 * l)) := by ring
      _ = ((6 : ℝ) * 3) ^ l * a ^ (2 * l + 2 * l) := by rw [← mul_pow, ← pow_add]
      _ = (18 : ℝ) ^ l * a ^ (4 * l) := by norm_num; congr 2; omega
  have p6b : (6 * a ^ 2) ^ l * (a ^ 2) ^ l = (6 : ℝ) ^ l * a ^ (4 * l) := by
    rw [mul_pow, ← pow_mul]
    calc
      (6 : ℝ) ^ l * a ^ (2 * l) * a ^ (2 * l) = (6 : ℝ) ^ l * (a ^ (2 * l) * a ^ (2 * l)) := by ring
      _ = (6 : ℝ) ^ l * a ^ (2 * l + 2 * l) := by rw [← pow_add]
      _ = (6 : ℝ) ^ l * a ^ (4 * l) := by congr 2; omega
  have p4b : (4 * a) ^ l * (a ^ 3) ^ l = (4 : ℝ) ^ l * a ^ (4 * l) := by
    rw [mul_pow, ← pow_mul]
    calc
      (4 : ℝ) ^ l * a ^ l * a ^ (3 * l) = (4 : ℝ) ^ l * (a ^ l * a ^ (3 * l)) := by ring
      _ = (4 : ℝ) ^ l * a ^ (l + 3 * l) := by rw [← pow_add]
      _ = (4 : ℝ) ^ l * a ^ (4 * l) := by congr 2; omega
  have p8 : (4 * a ^ 3) ^ l * (2 * a) ^ l = (8 : ℝ) ^ l * a ^ (4 * l) := by
    rw [mul_pow, mul_pow, ← pow_mul]
    calc
      (4 : ℝ) ^ l * a ^ (3 * l) * ((2 : ℝ) ^ l * a ^ l)
          = ((4 : ℝ) ^ l * (2 : ℝ) ^ l) * (a ^ (3 * l) * a ^ l) := by ring
      _ = ((4 : ℝ) * 2) ^ l * a ^ (3 * l + l) := by rw [← mul_pow, ← pow_add]
      _ = (8 : ℝ) ^ l * a ^ (4 * l) := by norm_num; congr 2; omega
  have p12 : (4 * a) ^ l * (3 * a ^ 2) ^ l = (12 : ℝ) ^ l * a ^ (3 * l) := by
    rw [mul_pow, mul_pow, ← pow_mul]
    calc
      (4 : ℝ) ^ l * a ^ l * ((3 : ℝ) ^ l * a ^ (2 * l))
          = ((4 : ℝ) ^ l * (3 : ℝ) ^ l) * (a ^ l * a ^ (2 * l)) := by ring
      _ = ((4 : ℝ) * 3) ^ l * a ^ (l + 2 * l) := by rw [← mul_pow, ← pow_add]
      _ = (12 : ℝ) ^ l * a ^ (3 * l) := by norm_num; congr 2; omega
  have p4c : (4 * a) ^ l * (a ^ 2) ^ l = (4 : ℝ) ^ l * a ^ (3 * l) := by
    rw [mul_pow, ← pow_mul]
    calc
      (4 : ℝ) ^ l * a ^ l * a ^ (2 * l) = (4 : ℝ) ^ l * (a ^ l * a ^ (2 * l)) := by ring
      _ = (4 : ℝ) ^ l * a ^ (l + 2 * l) := by rw [← pow_add]
      _ = (4 : ℝ) ^ l * a ^ (3 * l) := by congr 2; omega
  have p4d : (4 * a ^ 3) ^ l = (4 : ℝ) ^ l * a ^ (3 * l) := by
    rw [mul_pow, ← pow_mul]
  have ha5 : 0 < a ^ (5 * l) := by positivity
  have ha4 : 0 ≤ a ^ (4 * l) := by positivity
  have ha3 : 0 ≤ a ^ (3 * l) := by positivity
  have h5l : (4 * a ^ 3) ^ l * (a ^ 2) ^ l < (6 * a ^ 2) ^ l * (a ^ 3) ^ l := by
    rw [p4, p6]; exact mul_lt_mul_of_pos_right h1 ha5
  have h4l : (4 * a ^ 3) ^ l * (2 * a) ^ l + (6 * a ^ 2) ^ l * (a ^ 2) ^ l ≤
      (6 * a ^ 2) ^ l * (3 * a ^ 2) ^ l + (4 * a) ^ l * (a ^ 3) ^ l := by
    rw [p8, p6b, p18, p4b]
    have hm := mul_le_mul_of_nonneg_right h2 ha4
    rw [add_mul] at hm
    have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ l * a ^ (4 * l) := by positivity
    linarith
  have h3l : (4 * a ^ 3) ^ l + (4 * a) ^ l * (a ^ 2) ^ l ≤
      (4 * a) ^ l * (3 * a ^ 2) ^ l := by
    rw [p4d, p4c, p12]
    nlinarith [mul_le_mul_of_nonneg_right h3 ha3]
  have hrem1 : 0 ≤ (1 + (4 * a) ^ l + (6 * a ^ 2) ^ l) * ((3 * a) ^ l - (2 * a) ^ l) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr h23)
  have hrem2 : 0 ≤ (3 * a ^ 2) ^ l - (a ^ 2) ^ l := sub_nonneg.mpr ha23
  have hF_nn : (0 : ℝ) ≤ (a ^ 3) ^ l := by positivity
  have hdiff_id :
      (1 + (4 * a) ^ l + (6 * a ^ 2) ^ l) * (1 + (3 * a) ^ l + (3 * a ^ 2) ^ l + (a ^ 3) ^ l) -
        (1 + (4 * a) ^ l + (6 * a ^ 2) ^ l + (4 * a ^ 3) ^ l) * (1 + (2 * a) ^ l + (a ^ 2) ^ l) =
      (1 + (4 * a) ^ l + (6 * a ^ 2) ^ l) * ((3 * a) ^ l - (2 * a) ^ l) +
        ((3 * a ^ 2) ^ l - (a ^ 2) ^ l) + (a ^ 3) ^ l +
        ((6 * a ^ 2) ^ l * (a ^ 3) ^ l - (4 * a ^ 3) ^ l * (a ^ 2) ^ l) +
        (((6 * a ^ 2) ^ l * (3 * a ^ 2) ^ l + (4 * a) ^ l * (a ^ 3) ^ l) -
          ((4 * a ^ 3) ^ l * (2 * a) ^ l + (6 * a ^ 2) ^ l * (a ^ 2) ^ l)) +
        ((4 * a) ^ l * (3 * a ^ 2) ^ l - ((4 * a ^ 3) ^ l + (4 * a) ^ l * (a ^ 2) ^ l)) := by
    ring
  linarith

private lemma x_one_lt_x_two {l : ℕ} (hl : 0 < l) {a : ℝ} (ha : 2 ≤ a) :
    x 4 l a 1 < x 4 l a 2 := by
  rw [x_four_one, x_four_two, div_lt_div_iff₀ (by positivity) (by positivity)]
  have ha0 : 0 < a := by linarith
  have ha_pow : (2 : ℝ) ^ l ≤ a ^ l := by gcongr
  have hl_ineq : 2 * (8 : ℝ) ^ l + (2 : ℝ) ^ l + 1 < (12 : ℝ) ^ l + (6 : ℝ) ^ l + (4 : ℝ) ^ l := by
    rcases Nat.eq_or_lt_of_le hl with rfl | hl2
    · norm_num
    · have h8 : 2 * (8 : ℝ) ^ l < (12 : ℝ) ^ l := two_mul_eight_pow_lt_twelve_pow l hl2
      have h26 : (2 : ℝ) ^ l < (6 : ℝ) ^ l := by gcongr; norm_num
      have h14 : (1 : ℝ) < (4 : ℝ) ^ l := one_lt_pow₀ (by norm_num) (by omega)
      linarith
  have h4le6 : (4 : ℝ) ^ l ≤ (6 : ℝ) ^ l := by gcongr; norm_num
  have p6 : (6 * a ^ 2) ^ l * a ^ l = (6 : ℝ) ^ l * a ^ (3 * l) := by
    rw [mul_pow, ← pow_mul]
    calc
      (6 : ℝ) ^ l * a ^ (2 * l) * a ^ l = (6 : ℝ) ^ l * (a ^ (2 * l) * a ^ l) := by ring
      _ = (6 : ℝ) ^ l * a ^ (2 * l + l) := by rw [← pow_add]
      _ = (6 : ℝ) ^ l * a ^ (3 * l) := by congr 2; omega
  have p4 : (4 * a) ^ l * (a ^ 2) ^ l = (4 : ℝ) ^ l * a ^ (3 * l) := by
    rw [mul_pow, ← pow_mul]
    calc
      (4 : ℝ) ^ l * a ^ l * a ^ (2 * l) = (4 : ℝ) ^ l * (a ^ l * a ^ (2 * l)) := by ring
      _ = (4 : ℝ) ^ l * a ^ (l + 2 * l) := by rw [← pow_add]
      _ = (4 : ℝ) ^ l * a ^ (3 * l) := by congr 2; omega
  have p8 : (2 * a) ^ l * (4 * a) ^ l = (8 : ℝ) ^ l * a ^ (2 * l) := by
    rw [mul_pow, mul_pow]
    calc
      (2 : ℝ) ^ l * a ^ l * ((4 : ℝ) ^ l * a ^ l)
          = ((2 : ℝ) ^ l * (4 : ℝ) ^ l) * (a ^ l * a ^ l) := by ring
      _ = ((2 : ℝ) * 4) ^ l * a ^ (l + l) := by rw [← mul_pow, ← pow_add]
      _ = (8 : ℝ) ^ l * a ^ (2 * l) := by norm_num; congr 2; omega
  have p6b : (6 * a ^ 2) ^ l = (6 : ℝ) ^ l * a ^ (2 * l) := by
    rw [mul_pow, ← pow_mul]
  have p4b : (4 * a) ^ l * a ^ l = (4 : ℝ) ^ l * a ^ (2 * l) := by
    rw [mul_pow]
    calc
      (4 : ℝ) ^ l * a ^ l * a ^ l = (4 : ℝ) ^ l * (a ^ l * a ^ l) := by ring
      _ = (4 : ℝ) ^ l * a ^ (l + l) := by rw [← pow_add]
      _ = (4 : ℝ) ^ l * a ^ (2 * l) := by congr 2; omega
  have p1a2 : (a ^ 2) ^ l = a ^ (2 * l) := by rw [← pow_mul]
  have p2a : (2 * a) ^ l = (2 : ℝ) ^ l * a ^ l := mul_pow 2 a l
  have ha2l : 0 < a ^ (2 * l) := by positivity
  have heq : a ^ (3 * l) = a ^ l * a ^ (2 * l) := by rw [← pow_add]; congr 1; omega
  have hmul : (6 : ℝ) ^ l * a ^ (3 * l) - (4 : ℝ) ^ l * a ^ (3 * l) ≥
      ((6 : ℝ) ^ l - (4 : ℝ) ^ l) * ((2 : ℝ) ^ l * a ^ (2 * l)) := by
    have hdiff : (0 : ℝ) ≤ (6 : ℝ) ^ l - (4 : ℝ) ^ l := sub_nonneg.mpr h4le6
    have ha2_nn : (0 : ℝ) ≤ a ^ (2 * l) := by positivity
    have h1 : ((6 : ℝ) ^ l - (4 : ℝ) ^ l) * ((2 : ℝ) ^ l * a ^ (2 * l)) ≤
        ((6 : ℝ) ^ l - (4 : ℝ) ^ l) * (a ^ l * a ^ (2 * l)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha_pow ha2_nn) hdiff
    calc
      ((6 : ℝ) ^ l - (4 : ℝ) ^ l) * ((2 : ℝ) ^ l * a ^ (2 * l))
          ≤ ((6 : ℝ) ^ l - (4 : ℝ) ^ l) * (a ^ l * a ^ (2 * l)) := h1
      _ = (6 : ℝ) ^ l * a ^ (3 * l) - (4 : ℝ) ^ l * a ^ (3 * l) := by rw [← heq]; ring
  have hgap : (2 * (8 : ℝ) ^ l + (2 : ℝ) ^ l + 1) * a ^ (2 * l) <
      ((12 : ℝ) ^ l + (6 : ℝ) ^ l + (4 : ℝ) ^ l) * a ^ (2 * l) :=
    mul_lt_mul_of_pos_right hl_ineq ha2l
  have hgap' : 2 * ((8 : ℝ) ^ l * a ^ (2 * l)) + (2 : ℝ) ^ l * a ^ (2 * l) + a ^ (2 * l) <
      (12 : ℝ) ^ l * a ^ (2 * l) + (6 : ℝ) ^ l * a ^ (2 * l) + (4 : ℝ) ^ l * a ^ (2 * l) := by
    calc
      2 * ((8 : ℝ) ^ l * a ^ (2 * l)) + (2 : ℝ) ^ l * a ^ (2 * l) + a ^ (2 * l)
          = (2 * (8 : ℝ) ^ l + (2 : ℝ) ^ l + 1) * a ^ (2 * l) := by ring
      _ < ((12 : ℝ) ^ l + (6 : ℝ) ^ l + (4 : ℝ) ^ l) * a ^ (2 * l) := hgap
      _ = (12 : ℝ) ^ l * a ^ (2 * l) + (6 : ℝ) ^ l * a ^ (2 * l) + (4 : ℝ) ^ l * a ^ (2 * l) := by ring
  have h12eq : ((6 : ℝ) ^ l - (4 : ℝ) ^ l) * (2 : ℝ) ^ l = (12 : ℝ) ^ l - (8 : ℝ) ^ l := by
    calc
      ((6 : ℝ) ^ l - (4 : ℝ) ^ l) * (2 : ℝ) ^ l = (6 : ℝ) ^ l * (2 : ℝ) ^ l - (4 : ℝ) ^ l * (2 : ℝ) ^ l := by ring
      _ = (6 * 2 : ℝ) ^ l - (4 * 2 : ℝ) ^ l := by rw [← mul_pow, ← mul_pow]
      _ = (12 : ℝ) ^ l - (8 : ℝ) ^ l := by norm_num
  have ha_ge1 : (1 : ℝ) ≤ a ^ l := one_le_pow₀ (by linarith)
  have ha_pos : (0 : ℝ) < a ^ l := by positivity
  have ha2_le : a ^ l ≤ a ^ (2 * l) := by
    have h2l : a ^ (2 * l) = a ^ l * a ^ l := by rw [← pow_add]; congr 1; omega
    nlinarith
  have h2a_le : (2 : ℝ) ^ l * a ^ l ≤ (2 : ℝ) ^ l * a ^ (2 * l) :=
    mul_le_mul_of_nonneg_left ha2_le (by positivity)
  have hstep1 : ((6 : ℝ) ^ l - (4 : ℝ) ^ l) * ((2 : ℝ) ^ l * a ^ (2 * l)) =
      (12 : ℝ) ^ l * a ^ (2 * l) - (8 : ℝ) ^ l * a ^ (2 * l) := by
    rw [← mul_assoc, h12eq, sub_mul]
  have hsub_mul : (8 : ℝ) ^ l * a ^ (2 * l) + (2 : ℝ) ^ l * a ^ l + a ^ (2 * l) + (4 : ℝ) ^ l * a ^ (3 * l) <
      a ^ l + (4 : ℝ) ^ l * a ^ (2 * l) + (6 : ℝ) ^ l * a ^ (2 * l) + (6 : ℝ) ^ l * a ^ (3 * l) := by
    linarith
  have hsub1 : (2 * a) ^ l * (4 * a) ^ l + (2 * a) ^ l + (a ^ 2) ^ l + (4 * a) ^ l * (a ^ 2) ^ l <
      a ^ l + (4 * a) ^ l * a ^ l + (6 * a ^ 2) ^ l + (6 * a ^ 2) ^ l * a ^ l := by
    rw [p8, p2a, p4, p1a2, p4b, p6, p6b]
    exact hsub_mul
  linarith

end Arxiv2604_14639_M4

open Arxiv2604_14639_M4 OMA.S_arxiv_2604_14639 in
/-- Proof of the `m = 4` case of Conjecture 1.1(c) in arXiv:2604.14639. -/
theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R3_H2_R1.H1 := by
  intro l a m hl ha hm4 hm4'
  have hm : m = 4 := by omega
  subst hm
  have hdiv : (a * 4 + a + 2) / (2 * a + 1) = 2 := div_four_eq_two ha
  by_cases ha1 : a = 1
  · subst ha1
    rcases Nat.lt_or_ge l 3 with hl3 | hl3
    · have hl_cases : l = 1 ∨ l = 2 := by omega
      rcases hl_cases with rfl | rfl
      · refine ⟨2, by omega, by omega, ?_, by rw [hdiv]; omega, by rw [hdiv]; omega⟩
        intro s hs1 hs4 hne
        have hs_cases : s = 1 ∨ s = 3 := by omega
        rcases hs_cases with rfl | rfl
        · norm_num [x_four_one, x_four_two]
        · norm_num [x_four_three, x_four_two]
      · refine ⟨2, by omega, by omega, ?_, by rw [hdiv]; omega, by rw [hdiv]; omega⟩
        intro s hs1 hs4 hne
        have hs_cases : s = 1 ∨ s = 3 := by omega
        rcases hs_cases with rfl | rfl
        · norm_num [x_four_one, x_four_two]
        · norm_num [x_four_three, x_four_two]
    · refine ⟨1, by omega, by omega, ?_, by rw [hdiv]; try omega, by rw [hdiv]; try omega⟩
      intro s hs1 hs4 hne
      have hs_cases : s = 2 ∨ s = 3 := by omega
      rcases hs_cases with rfl | rfl
      · rw [x_four_two, x_four_one, div_lt_div_iff₀ (by positivity) (by positivity)]
        simp only [Nat.cast_one, mul_one, one_pow]
        have h68 : 2 * (6 : ℝ) ^ l < (8 : ℝ) ^ l := two_mul_six_pow_lt_eight_pow l hl3
        have h2p : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
        have hmul8 : (4 : ℝ) ^ l * (2 : ℝ) ^ l = (8 : ℝ) ^ l := by rw [← mul_pow]; norm_num
        linarith
      · rw [x_four_three, x_four_one, div_lt_div_iff₀ (by positivity) (by positivity)]
        simp only [Nat.cast_one, mul_one, one_pow]
        have h46 : (4 : ℝ) ^ l < (6 : ℝ) ^ l := by gcongr; norm_num
        have h612 : 2 * (6 : ℝ) ^ l ≤ (12 : ℝ) ^ l := by
          have : (2 : ℝ) ^ l ≥ 2 := by
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
              _ ≤ (2 : ℝ) ^ l := by gcongr; norm_num; omega
          have h12 : (6 : ℝ) ^ l * (2 : ℝ) ^ l = (12 : ℝ) ^ l := by rw [← mul_pow]; norm_num
          nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (6 : ℝ) ^ l)]
        have h3p : (0 : ℝ) < (3 : ℝ) ^ l := by positivity
        have hmul12 : (4 : ℝ) ^ l * (3 : ℝ) ^ l = (12 : ℝ) ^ l := by rw [← mul_pow]; norm_num
        linarith
  · have ha2 : 2 ≤ a := by omega
    have haR1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
    have haR2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
    refine ⟨2, by omega, by omega, ?_, by rw [hdiv]; omega, by rw [hdiv]; omega⟩
    intro s hs1 hs4 hne
    have hs_cases : s = 1 ∨ s = 3 := by omega
    rcases hs_cases with rfl | rfl
    · exact x_one_lt_x_two hl haR2
    · exact x_three_lt_x_two hl haR1
