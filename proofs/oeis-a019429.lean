import OMAStatements.S_oeis_a019429
import Mathlib

namespace OMA.P_oeis_a019429

open OMA.S_oeis_a019429 Finset

private noncomputable def q1 (n k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, ((2 * (n + j) + 1 : ℕ) : ℝ)

private lemma q7 (n k : ℕ) : 0 < q1 n k := by
  unfold q1
  refine Finset.prod_pos (fun j _ => by positivity)

private lemma qh (n k : ℕ) : 1 ≤ q1 n k := by
  induction k with
  | zero => simp [q1]
  | succ k ih =>
    unfold q1 at *
    rw [Finset.prod_range_succ]
    have h1 : (1 : ℝ) ≤ ((2 * (n + k) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ 2 * (n + k) + 1)
    nlinarith

private lemma qe (k : ℕ) :
    (k.factorial : ℝ) * (2 : ℝ) ^ k * q1 0 k = ((2 * k).factorial : ℝ) := by
  induction k with
  | zero => simp [q1]
  | succ k ih =>
    have h1 : q1 0 (k + 1) = q1 0 k * ((2 * k + 1 : ℕ) : ℝ) := by
      unfold q1
      rw [Finset.prod_range_succ]
      simp
    rw [h1, Nat.factorial_succ, pow_succ, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    linear_combination (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ih

private lemma qg (k : ℕ) :
    (k.factorial : ℝ) * (2 : ℝ) ^ k * q1 1 k = ((2 * k + 1).factorial : ℝ) := by
  induction k with
  | zero => simp [q1]
  | succ k ih =>
    have h1 : q1 1 (k + 1) = q1 1 k * ((2 * k + 3 : ℕ) : ℝ) := by
      unfold q1
      rw [Finset.prod_range_succ]
      have : 2 * (1 + k) + 1 = 2 * k + 3 := by omega
      rw [this]
    rw [h1, Nat.factorial_succ, pow_succ, show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    linear_combination (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 2) * ih

private noncomputable def q0 (n : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  x ^ (2 * k) / ((k.factorial : ℝ) * (2 : ℝ) ^ k * q1 n k)

private noncomputable def q5 (n : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * q0 n x k

private lemma q9 (n : ℕ) (x : ℝ) (k : ℕ) : 0 ≤ q0 n x k := by
  unfold q0
  have hden : 0 < (k.factorial : ℝ) * (2 : ℝ) ^ k * q1 n k :=
    mul_pos (mul_pos (by positivity) (by positivity)) (q7 n k)
  have hnum : 0 ≤ x ^ (2 * k) := by rw [pow_mul]; positivity
  exact div_nonneg hnum (le_of_lt hden)

private lemma q6 (n : ℕ) (x : ℝ) : Summable (q0 n x) := by
  have hexp : Summable (fun k : ℕ => (x ^ 2) ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (x ^ 2)
  refine Summable.of_nonneg_of_le (q9 n x) (fun k => ?_) hexp
  unfold q0
  rw [pow_mul]
  have hden_le : (k.factorial : ℝ) ≤ (k.factorial : ℝ) * (2 : ℝ) ^ k * q1 n k := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ q1 n k := qh n k
    have h3 : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 (le_of_lt h3)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le

private lemma q2 (n : ℕ) (x : ℝ) :
    Summable (fun k : ℕ => (-1 : ℝ) ^ k * q0 n x k) := by
  refine Summable.of_norm ?_
  have hnorm : (fun k : ℕ => ‖(-1 : ℝ) ^ k * q0 n x k‖) = q0 n x := by
    ext k
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (q9 n x k)]
  rw [hnorm]
  exact q6 n x

private lemma qi (x : ℝ) : q5 0 x = Real.cos x := by
  rw [Real.cos_eq_tsum]
  unfold q5 q0
  refine tsum_congr (fun k => ?_)
  rw [qe k, mul_div_assoc]

private lemma qf (x : ℝ) : x * q5 1 x = Real.sin x := by
  rw [Real.sin_eq_tsum]
  unfold q5 q0
  rw [← tsum_mul_left]
  refine tsum_congr (fun k => ?_)
  rw [qg k, pow_succ]
  ring

private lemma qd (n k : ℕ) :
    q1 n (k + 1) = ((2 * n + 1 : ℕ) : ℝ) * q1 (n + 1) k := by
  unfold q1
  rw [Finset.prod_range_succ']
  simp only [Nat.add_zero, mul_comm]
  congr 1
  refine Finset.prod_congr rfl (fun j _ => ?_)
  congr 1; omega

private lemma qj (n : ℕ) (x : ℝ) :
    q5 n x - q5 (n + 1) x =
      -(x ^ 2 / (((2 * n + 1 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ))) * q5 (n + 2) x := by
  unfold q5
  rw [← (q2 n x).tsum_sub (q2 (n + 1) x)]
  have hsub_summable : Summable (fun k : ℕ =>
      (-1 : ℝ) ^ k * q0 n x k - (-1 : ℝ) ^ k * q0 (n + 1) x k) :=
    (q2 n x).sub (q2 (n + 1) x)
  rw [hsub_summable.tsum_eq_zero_add]
  have h0 : (-1 : ℝ) ^ 0 * q0 n x 0 - (-1 : ℝ) ^ 0 * q0 (n + 1) x 0 = 0 := by
    simp [q0, q1]
  rw [h0, zero_add, ← tsum_mul_left]
  refine tsum_congr (fun m => ?_)
  unfold q0
  have hp1 : q1 n (m + 1) = ((2 * n + 1 : ℕ) : ℝ) * q1 (n + 1) m := qd n m
  have hp2 : q1 (n + 1) (m + 1) = q1 (n + 1) m * ((2 * (n + 1 + m) + 1 : ℕ) : ℝ) := by
    unfold q1; rw [Finset.prod_range_succ]
  have hp3 : q1 (n + 1) (m + 1) = ((2 * n + 3 : ℕ) : ℝ) * q1 (n + 2) m := by
    simpa [show 2 * (n + 1) + 1 = 2 * n + 3 by omega] using qd (n + 1) m
  have hne1 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne2 : ((2 * n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne3 : ((2 * (n + 1 + m) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne4 : q1 (n + 1) m ≠ 0 := (q7 (n + 1) m).ne'
  have hne5 : q1 (n + 2) m ≠ 0 := (q7 (n + 2) m).ne'
  have hne_f : (m.factorial : ℝ) ≠ 0 := by positivity
  have hne_m : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne_2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hdiff_inv : 1 / q1 n (m + 1) - 1 / q1 (n + 1) (m + 1) =
      (2 * ((m + 1 : ℕ) : ℝ)) /
        (((2 * n + 1 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ) * q1 (n + 2) m) := by
    have hrel : q1 (n + 1) m * ((2 * (n + 1 + m) + 1 : ℕ) : ℝ) =
        ((2 * n + 3 : ℕ) : ℝ) * q1 (n + 2) m := by rw [← hp2, hp3]
    rw [hp1, hp2]
    field_simp
    have hmul : (((2 * (n + 1 + m) + 1 : ℕ) : ℝ) - ((2 * n + 1 : ℕ) : ℝ)) =
        2 * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hmul, mul_assoc, ← hrel]
    ring
  have hLHS : (-1 : ℝ) ^ (m + 1) *
        (x ^ (2 * (m + 1)) / (((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1) * q1 n (m + 1))) -
      (-1 : ℝ) ^ (m + 1) *
        (x ^ (2 * (m + 1)) / (((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1) * q1 (n + 1) (m + 1))) =
      (-1 : ℝ) ^ (m + 1) * (x ^ (2 * (m + 1)) / (((m + 1).factorial : ℝ) * (2 : ℝ) ^ (m + 1))) *
        (1 / q1 n (m + 1) - 1 / q1 (n + 1) (m + 1)) := by ring
  rw [hLHS, hdiff_inv, Nat.factorial_succ, pow_succ (2 : ℝ), pow_succ (-1 : ℝ),
    show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
  push_cast
  field_simp

private lemma q8 (n : ℕ) :
    (71 / 72 : ℝ) ≤ q5 n (1 / 6) ∧ q5 n (1 / 6) ≤ 1 := by
  have hdec : ∀ k : ℕ, q0 n (1 / 6) (k + 1) ≤ q0 n (1 / 6) k := by
    intro k
    unfold q0
    have hp : q1 n (k + 1) = q1 n k * ((2 * (n + k) + 1 : ℕ) : ℝ) := by
      unfold q1; rw [Finset.prod_range_succ]
    rw [hp, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, Nat.factorial_succ, pow_succ]
    have hnum_le : (1 / 6 : ℝ) ^ (2 * k) * (1 / 6 : ℝ) ^ 2 ≤ (1 / 6 : ℝ) ^ (2 * k) := by
      have : (0 : ℝ) ≤ (1 / 6 : ℝ) ^ (2 * k) := by positivity
      nlinarith [show (1 / 6 : ℝ) ^ 2 ≤ 1 by norm_num]
    have hden_ge : (k.factorial : ℝ) * (2 : ℝ) ^ k * q1 n k ≤
        (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) * ((2 : ℝ) ^ k * 2) *
          (q1 n k * ((2 * (n + k) + 1 : ℕ) : ℝ)) := by
      have hpos : 0 < (k.factorial : ℝ) * (2 : ℝ) ^ k * q1 n k :=
        mul_pos (mul_pos (by positivity) (by positivity)) (q7 n k)
      have hfac : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * 2 * ((2 * (n + k) + 1 : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
        have h2 : (1 : ℝ) ≤ ((2 * (n + k) + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ 2 * (n + k) + 1)
        nlinarith
      nlinarith
    have hpos_d : 0 < (k.factorial : ℝ) * (2 : ℝ) ^ k * q1 n k :=
      mul_pos (mul_pos (by positivity) (by positivity)) (q7 n k)
    have hpos_d1 : 0 < ((((k + 1 : ℕ) * k.factorial : ℕ) : ℝ) * ((2 : ℝ) ^ k * 2) *
        (q1 n k * ((2 * (n + k) + 1 : ℕ) : ℝ))) :=
      mul_pos (mul_pos (by positivity) (by positivity)) (mul_pos (q7 n k) (by positivity))
    calc
      (1 / 6 : ℝ) ^ (2 * k) * (1 / 6 : ℝ) ^ 2 /
          ((((k + 1 : ℕ) * k.factorial : ℕ) : ℝ) * ((2 : ℝ) ^ k * 2) *
            (q1 n k * ((2 * (n + k) + 1 : ℕ) : ℝ)))
        ≤ (1 / 6 : ℝ) ^ (2 * k) /
          ((((k + 1 : ℕ) * k.factorial : ℕ) : ℝ) * ((2 : ℝ) ^ k * 2) *
            (q1 n k * ((2 * (n + k) + 1 : ℕ) : ℝ))) := by
            exact div_le_div_of_nonneg_right hnum_le (le_of_lt hpos_d1)
      _ ≤ (1 / 6 : ℝ) ^ (2 * k) / ((k.factorial : ℝ) * (2 : ℝ) ^ k * q1 n k) := by
            rw [Nat.cast_mul]
            exact div_le_div_of_nonneg_left (by positivity) hpos_d hden_ge
  
  have hs := q2 n (1 / 6)
  have hpair : q5 n (1 / 6) =
      ∑' j : ℕ, (q0 n (1 / 6) (2 * j) - q0 n (1 / 6) (2 * j + 1)) := by
    unfold q5
    have hev : Summable (fun j : ℕ => (-1 : ℝ) ^ (2 * j) * q0 n (1 / 6) (2 * j)) :=
      hs.comp_injective (fun a b h => by omega)
    have hodd : Summable (fun j : ℕ => (-1 : ℝ) ^ (2 * j + 1) * q0 n (1 / 6) (2 * j + 1)) :=
      hs.comp_injective (fun a b h => by omega)
    rw [← tsum_even_add_odd (f := fun k : ℕ => (-1 : ℝ) ^ k * q0 n (1 / 6) k) hev hodd,
      ← hev.tsum_add hodd]
    refine tsum_congr (fun j => ?_)
    have h1 : (-1 : ℝ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
    have h2 : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [h1, h2]; ring
  have hpair_nonneg : ∀ j : ℕ, 0 ≤ q0 n (1 / 6) (2 * j) - q0 n (1 / 6) (2 * j + 1) :=
    fun j => sub_nonneg.mpr (hdec (2 * j))
  have hpair_summable : Summable (fun j : ℕ =>
      q0 n (1 / 6) (2 * j) - q0 n (1 / 6) (2 * j + 1)) := by
    have h1 : Summable (fun j : ℕ => q0 n (1 / 6) (2 * j)) :=
      (q6 n (1 / 6)).comp_injective (fun a b h => by omega)
    have h2 : Summable (fun j : ℕ => q0 n (1 / 6) (2 * j + 1)) :=
      (q6 n (1 / 6)).comp_injective (fun a b h => by omega)
    exact h1.sub h2
  constructor
  · rw [hpair, hpair_summable.tsum_eq_zero_add]
    have htail : 0 ≤ ∑' j : ℕ,
        (q0 n (1 / 6) (2 * (j + 1)) - q0 n (1 / 6) (2 * (j + 1) + 1)) :=
      tsum_nonneg (fun j => hpair_nonneg (j + 1))
    have hu0 : q0 n (1 / 6) 0 = 1 := by simp [q0, q1]
    have hu1 : q0 n (1 / 6) 1 ≤ 1 / 72 := by
      unfold q0 q1
      simp only [Finset.prod_range_one, Nat.add_zero, Nat.factorial_one, Nat.cast_one, pow_one]
      have hge : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
      have hden : (2 : ℝ) ≤ 1 * 2 * ((2 * n + 1 : ℕ) : ℝ) := by linarith
      calc
        (1 / 6 : ℝ) ^ (2 * 1) / ((1 : ℝ) * 2 * ((2 * n + 1 : ℕ) : ℝ))
          ≤ (1 / 6 : ℝ) ^ (2 * 1) / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
        _ = 1 / 72 := by norm_num
    simp only [mul_zero, zero_add] at *
    linarith
  · 
    unfold q5
    rw [hs.tsum_eq_zero_add]
    have hu0 : (-1 : ℝ) ^ 0 * q0 n (1 / 6) 0 = 1 := by simp [q0, q1]
    rw [hu0]
    have hshift : Summable (fun k : ℕ => (-1 : ℝ) ^ (k + 1) * q0 n (1 / 6) (k + 1)) :=
      hs.comp_injective (fun a b h => by omega)
    have hev2 : Summable (fun j : ℕ => (-1 : ℝ) ^ (2 * j + 1) * q0 n (1 / 6) (2 * j + 1)) :=
      hshift.comp_injective (fun a b h => by omega)
    have hodd2 : Summable (fun j : ℕ => (-1 : ℝ) ^ (2 * j + 1 + 1) * q0 n (1 / 6) (2 * j + 1 + 1)) :=
      hshift.comp_injective (fun a b h => by omega)
    rw [← tsum_even_add_odd (f := fun k : ℕ => (-1 : ℝ) ^ (k + 1) * q0 n (1 / 6) (k + 1)) hev2 hodd2,
      ← hev2.tsum_add hodd2]
    have hle0 : ∑' j : ℕ,
        ((-1 : ℝ) ^ (2 * j + 1) * q0 n (1 / 6) (2 * j + 1) +
         (-1 : ℝ) ^ (2 * j + 1 + 1) * q0 n (1 / 6) (2 * j + 1 + 1)) ≤ 0 := by
      have hneg : ∀ j : ℕ,
          (-1 : ℝ) ^ (2 * j + 1) * q0 n (1 / 6) (2 * j + 1) +
          (-1 : ℝ) ^ (2 * j + 1 + 1) * q0 n (1 / 6) (2 * j + 1 + 1) ≤ 0 := by
        intro j
        have h1 : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        have h2 : (-1 : ℝ) ^ (2 * j + 1 + 1) = 1 := by rw [pow_succ, h1]; norm_num
        rw [h1, h2]
        have := hdec (2 * j + 1)
        linarith
      exact tsum_nonpos hneg
    linarith

private noncomputable def q3 (n : ℕ) : ℝ :=
  (1 / 6 : ℝ) * q5 (n + 1) (1 / 6) / (((2 * n + 1 : ℕ) : ℝ) * q5 n (1 / 6))

private lemma qa : q3 0 = Real.tan (1 / 6) := by
  unfold q3
  rw [Real.tan_eq_sin_div_cos, ← qi, ← qf]
  simp

private lemma q4 (n : ℕ) : 0 < q3 n ∧ q3 n < 1 / 2 := by
  unfold q3
  have hb0 := q8 n
  have hb1 := q8 (n + 1)
  have hden : 0 < ((2 * n + 1 : ℕ) : ℝ) * q5 n (1 / 6) := by
    have : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
    nlinarith
  refine ⟨div_pos (by linarith) hden, ?_⟩
  rw [div_lt_iff₀ hden]
  have h1 : (1 : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
  nlinarith

private lemma qb (n : ℕ) :
    (q3 n)⁻¹ = (12 * (n : ℝ) + 6) - q3 (n + 1) := by
  have hrec := qj n (1 / 6)
  have hH0 : q5 n (1 / 6) ≠ 0 := by linarith [(q8 n).1]
  have hH1 : q5 (n + 1) (1 / 6) ≠ 0 := by linarith [(q8 (n + 1)).1]
  have hne1 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hne3 : ((2 * n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have hrec' : ((2 * n + 1 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ) *
      (q5 n (1 / 6) - q5 (n + 1) (1 / 6)) =
      -(1 / 6 : ℝ) ^ 2 * q5 (n + 2) (1 / 6) := by
    rw [hrec]; field_simp
  unfold q3
  rw [inv_div]
  have h2n3 : ((2 * (n + 1) + 1 : ℕ) : ℝ) = ((2 * n + 3 : ℕ) : ℝ) := by push_cast; ring
  rw [h2n3]
  field_simp
  have h2n1 : ((2 * n + 1 : ℕ) : ℝ) * 6 = 12 * (n : ℝ) + 6 := by push_cast; ring
  linear_combination 36 * hrec' + 6 * ((2 * n + 3 : ℕ) : ℝ) * q5 (n + 1) (1 / 6) * h2n1

private lemma qc (n : ℕ) (hn : 1 ≤ n) :
    cfRem (Real.tan (1 / 6)) (2 * n) = (1 - q3 n)⁻¹ ∧
    cfRem (Real.tan (1 / 6)) (2 * n + 1) = (12 * (n : ℝ) + 4) + (1 - q3 (n + 1)) := by
  induction n with
  | zero => omega
  | succ m ih =>
    have hstep_even : cfRem (Real.tan (1 / 6)) (2 * (m + 1)) = (1 - q3 (m + 1))⁻¹ := by
      cases m with
      | zero =>
        have hr0 : cfRem (Real.tan (1 / 6)) 0 = q3 0 := by simp [cfRem, qa]
        have hf0 : ⌊cfRem (Real.tan (1 / 6)) 0⌋ = 0 := by
          rw [hr0, Int.floor_eq_iff]; have := q4 0; norm_num; constructor <;> linarith
        have hr1 : cfRem (Real.tan (1 / 6)) 1 = 5 + (1 - q3 1) := by
          change (cfRem (Real.tan (1 / 6)) 0 - (⌊cfRem (Real.tan (1 / 6)) 0⌋ : ℝ))⁻¹ = _
          rw [hf0, hr0, Int.cast_zero, sub_zero, qb 0]
          norm_num; ring
        have hf1 : ⌊cfRem (Real.tan (1 / 6)) 1⌋ = 5 := by
          rw [hr1, Int.floor_eq_iff]; have := q4 1; norm_num; constructor <;> linarith
        change (cfRem (Real.tan (1 / 6)) 1 - (⌊cfRem (Real.tan (1 / 6)) 1⌋ : ℝ))⁻¹ = _
        rw [hf1, hr1]
        norm_num
      | succ m' =>
        have hprev := (ih (by omega)).2
        have hfl : ⌊cfRem (Real.tan (1 / 6)) (2 * (m' + 1) + 1)⌋ = 12 * ((m' + 1 : ℕ) : ℤ) + 4 := by
          rw [hprev, Int.floor_eq_iff]
          have hb := q4 (m' + 2)
          push_cast
          constructor <;> linarith
        have h2eq : 2 * (m' + 1 + 1) = (2 * (m' + 1) + 1) + 1 := by omega
        rw [h2eq, cfRem, hfl, hprev]
        congr 1
        push_cast
        ring
    refine ⟨hstep_even, ?_⟩
    have hb := q4 (m + 1)
    have hfl_even : ⌊cfRem (Real.tan (1 / 6)) (2 * (m + 1))⌋ = 1 := by
      rw [hstep_even, Int.floor_eq_iff]
      have hpos : 0 < 1 - q3 (m + 1) := by linarith
      constructor
      · norm_num
        rw [le_inv_comm₀ zero_lt_one hpos]
        linarith
      · norm_num
        rw [inv_lt_comm₀ hpos (by norm_num)]
        linarith
    rw [cfRem, hfl_even, hstep_even]
    have hpos : 0 < 1 - q3 (m + 1) := by linarith
    have hTpos : 0 < q3 (m + 1) := hb.1
    have hsimp : ((1 - q3 (m + 1))⁻¹ - (1 : ℝ))⁻¹ = (q3 (m + 1))⁻¹ - 1 := by
      field_simp [hpos.ne', hTpos.ne']
      ring
    rw [Int.cast_one, hsimp, qb (m + 1)]
    push_cast
    ring

lemma solve_a019429 :
    cfCoeff (Real.tan (1 / 6)) 0 = 0 ∧
    cfCoeff (Real.tan (1 / 6)) 1 = 5 ∧
    (∀ n : ℕ, 1 ≤ n → cfCoeff (Real.tan (1 / 6)) (2 * n) = 1) ∧
    (∀ n : ℕ, 1 ≤ n → cfCoeff (Real.tan (1 / 6)) (2 * n + 1) = 12 * (n : ℤ) + 4) ∧
    (∀ n : ℕ, 2 ≤ n →
      2 * cfCoeff (Real.tan (1 / 6)) n =
        -1 + 3 * (-1 : ℤ) ^ n - 6 * (-1 + (-1 : ℤ) ^ n) * (n : ℤ)) ∧
    (∀ n : ℕ, 6 ≤ n →
      cfCoeff (Real.tan (1 / 6)) n =
        2 * cfCoeff (Real.tan (1 / 6)) (n - 2) - cfCoeff (Real.tan (1 / 6)) (n - 4)) := by
  have hc0 : cfCoeff (Real.tan (1 / 6)) 0 = 0 := by
    unfold cfCoeff cfRem
    rw [← qa, Int.floor_eq_iff]
    have := q4 0
    norm_num
    constructor <;> linarith
  have hc1 : cfCoeff (Real.tan (1 / 6)) 1 = 5 := by
    unfold cfCoeff
    have hr1 : cfRem (Real.tan (1 / 6)) 1 = 5 + (1 - q3 1) := by
      simp only [cfRem]
      have hf0 : ⌊Real.tan (1 / 6)⌋ = 0 := hc0
      rw [hf0, Int.cast_zero, sub_zero, ← qa, qb 0]
      norm_num; ring
    rw [hr1, Int.floor_eq_iff]
    have := q4 1
    norm_num
    constructor <;> linarith
  have hce : ∀ n : ℕ, 1 ≤ n → cfCoeff (Real.tan (1 / 6)) (2 * n) = 1 := by
    intro n hn
    unfold cfCoeff
    rw [(qc n hn).1, Int.floor_eq_iff]
    have hb := q4 n
    have hpos : 0 < 1 - q3 n := by linarith
    constructor
    · norm_num; rw [le_inv_comm₀ zero_lt_one hpos]; linarith
    · norm_num; rw [inv_lt_comm₀ hpos (by norm_num)]; linarith
  have hco : ∀ n : ℕ, 1 ≤ n → cfCoeff (Real.tan (1 / 6)) (2 * n + 1) = 12 * (n : ℤ) + 4 := by
    intro n hn
    unfold cfCoeff
    rw [(qc n hn).2, Int.floor_eq_iff]
    have hb := q4 (n + 1)
    push_cast
    constructor <;> linarith
  refine ⟨hc0, hc1, hce, hco, ?_, ?_⟩
  · intro n hn
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : 1 ≤ k := by omega
      rw [show k + k = 2 * k by omega, hce k hk]
      have h1 : (-1 : ℤ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
      rw [h1]; ring
    · have hk : 1 ≤ k := by omega
      rw [hco k hk]
      have h1 : (-1 : ℤ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [h1]; push_cast; ring
  · intro n hn
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk : 3 ≤ k := by omega
      rw [show k + k = 2 * k by omega,
        show 2 * k - 2 = 2 * (k - 1) by omega,
        show 2 * k - 4 = 2 * (k - 2) by omega,
        hce k (by omega), hce (k - 1) (by omega), hce (k - 2) (by omega)]
      rfl
    · have hk : 3 ≤ k := by omega
      rw [show 2 * k + 1 - 2 = 2 * (k - 1) + 1 by omega,
        show 2 * k + 1 - 4 = 2 * (k - 2) + 1 by omega,
        hco k (by omega), hco (k - 1) (by omega), hco (k - 2) (by omega)]
      have h1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have h2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
      rw [h1, h2]
      ring

end OMA.P_oeis_a019429

theorem OMA.solution : type_of% @OMA.S_oeis_a019429.main :=
  OMA.P_oeis_a019429.solve_a019429
