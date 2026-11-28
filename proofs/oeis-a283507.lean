import OMAStatements.S_oeis_a283507
import Mathlib

namespace OMA.S_oeis_a283507

open PowerSeries

def pat (par : Bool) (i j : ℤ) : Bool :=
  decide (¬ (-1 ≤ i ∧ i ≤ 1 ∧ -1 ≤ j ∧ j ≤ 1)) || (decide (i = 0 ∧ j = 0) && par)

lemma cellStep (par : Bool) (i j : ℤ) :
    (641 : ℕ).testBit ((pat par i j).toNat + 2 * ((pat par (i + 1) j).toNat +
      (pat par (i - 1) j).toNat + (pat par i (j + 1)).toNat + (pat par i (j - 1)).toNat)) =
      pat (!par) i j := by
  by_cases hw : -2 ≤ i ∧ i ≤ 2 ∧ -2 ≤ j ∧ j ≤ 2
  · obtain ⟨h1, h2, h3, h4⟩ := hw
    interval_cases i <;> interval_cases j <;> cases par <;> decide
  · have a1 : pat par i j = true := by
      unfold pat; simp only [Bool.or_eq_true, decide_eq_true_eq]; left; omega
    have a2 : pat par (i + 1) j = true := by
      unfold pat; simp only [Bool.or_eq_true, decide_eq_true_eq]; left; omega
    have a3 : pat par (i - 1) j = true := by
      unfold pat; simp only [Bool.or_eq_true, decide_eq_true_eq]; left; omega
    have a4 : pat par i (j + 1) = true := by
      unfold pat; simp only [Bool.or_eq_true, decide_eq_true_eq]; left; omega
    have a5 : pat par i (j - 1) = true := by
      unfold pat; simp only [Bool.or_eq_true, decide_eq_true_eq]; left; omega
    have b : pat (!par) i j = true := by
      unfold pat; simp only [Bool.or_eq_true, decide_eq_true_eq]; left; omega
    rw [a1, a2, a3, a4, a5, b]
    decide

lemma cell_succ (t : ℕ) (i j : ℤ) : cell 641 (t + 1) i j =
    (641 : ℕ).testBit ((cell 641 t i j).toNat + 2 * ((cell 641 t (i + 1) j).toNat +
      (cell 641 t (i - 1) j).toNat + (cell 641 t i (j + 1)).toNat + (cell 641 t i (j - 1)).toNat)) := rfl

lemma far1 : ∀ t : ℕ, ∀ i j : ℤ, (t : ℤ) + 1 < (max i (-i) + max j (-j)) → cell 641 (t + 1) i j = true := by
  intro t
  induction t with
  | zero =>
    intro i j h
    rw [cell_succ]
    have e : ∀ a b : ℤ, (max a (-a) + max b (-b)) > 0 → cell 641 0 a b = false := by
      intro a b hab
      simp only [cell, decide_eq_false_iff_not]; omega
    rw [e i j (by omega), e (i + 1) j (by omega), e (i - 1) j (by omega), e i (j + 1) (by omega),
      e i (j - 1) (by omega)]
    decide
  | succ t ih =>
    intro i j h
    rw [cell_succ, ih i j (by omega), ih (i + 1) j (by omega), ih (i - 1) j (by omega),
      ih i (j + 1) (by omega), ih i (j - 1) (by omega)]
    decide

lemma cell2 : cell 641 2 = pat true := by
  funext i j
  by_cases hw : -2 ≤ i ∧ i ≤ 2 ∧ -2 ≤ j ∧ j ≤ 2
  · obtain ⟨h1, h2, h3, h4⟩ := hw
    interval_cases i <;> interval_cases j <;> decide
  · rw [far1 1 i j (by omega)]
    symm
    unfold pat; simp only [Bool.or_eq_true, decide_eq_true_eq]; left; omega

lemma cell_pat (t : ℕ) : cell 641 (t + 2) = pat (decide (t % 2 = 0)) := by
  induction t with
  | zero => simpa using cell2
  | succ t ih =>
    funext i j
    rw [cell_succ, ih]
    have := cellStep (decide (t % 2 = 0)) i j
    rw [this]
    have e : (!decide (t % 2 = 0)) = decide ((t + 1) % 2 = 0) := by
      rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [h, Nat.add_mod]
    rw [e]

lemma geomZ (t : ℕ) : ∑ k ∈ Finset.range (t + 1), (2 : ℤ) ^ (t - k) = 2 ^ (t + 1) - 1 := by
  have h := Finset.sum_range_reflect (fun j => (2 : ℤ) ^ j) (t + 1)
  have h2 : ∑ j ∈ Finset.range (t + 1), (2 : ℤ) ^ (t + 1 - 1 - j) = ∑ j ∈ Finset.range (t + 1), (2 : ℤ) ^ j := h
  simp only [Nat.add_sub_cancel] at h2
  rw [h2]
  have := geom_sum_mul (2 : ℤ) (t + 1)
  linarith

lemma a_form (t : ℕ) : a (t + 2) = 2 ^ (t + 1) - 1 + (if t % 2 = 0 then 2 ^ (t + 2) else 0) := by
  unfold a
  rw [cell_pat]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have e : ∀ k : ℕ, (if pat (decide (t % 2 = 0)) ((k + 1 + 1 : ℕ) : ℤ) 0 = true then (2 : ℤ) ^ (t + 2 - (k + 1 + 1)) else 0)
      = 2 ^ (t - k) := by
    intro k
    have : pat (decide (t % 2 = 0)) ((k + 1 + 1 : ℕ) : ℤ) 0 = true := by
      unfold pat; simp only [Bool.or_eq_true, decide_eq_true_eq]; left; push_cast; omega
    rw [if_pos this]; congr 1; omega
  simp only [e, geomZ]
  have h1 : pat (decide (t % 2 = 0)) ((0 + 1 : ℕ) : ℤ) 0 = false := by
    unfold pat; simp
  have h0 : pat (decide (t % 2 = 0)) ((0 : ℕ) : ℤ) 0 = decide (t % 2 = 0) := by
    unfold pat; simp
  rw [h1, h0]
  by_cases h : t % 2 = 0 <;> simp [h]

lemma a_vals : a 0 = 1 ∧ a 1 = 0 := by
  constructor <;> decide +kernel

lemma neg2 (k : ℕ) : (-2 : ℚ) ^ k = (-1) ^ k * 2 ^ k := by
  rw [← mul_pow]; norm_num

lemma a_closed (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = (-2 + (-2 : ℚ) ^ n + (2 : ℚ) ^ (1 + n)) / 2 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n = 1 := by omega
    subst this
    have := a_vals.2
    rw [this]; norm_num
  · obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
    rw [a_form]
    rcases Nat.even_or_odd t with ht | ht
    · have h0 : t % 2 = 0 := Nat.even_iff.1 ht
      have hT : (-1 : ℚ) ^ t = 1 := ht.neg_one_pow
      rw [if_pos h0]
      push_cast
      simp only [neg2, pow_add, hT]
      ring
    · have h1 : ¬ t % 2 = 0 := by have := Nat.odd_iff.1 ht; omega
      have hT : (-1 : ℚ) ^ t = -1 := ht.neg_one_pow
      rw [if_neg h1]
      push_cast
      simp only [neg2, pow_add, hT]
      ring

lemma a_rec (n : ℕ) : (a (n + 4) : ℚ) = a (n + 3) + 4 * a (n + 2) - 4 * a (n + 1) := by
  rw [a_closed (n + 4) (by omega), a_closed (n + 3) (by omega), a_closed (n + 2) (by omega),
    a_closed (n + 1) (by omega)]
  rcases Nat.even_or_odd n with hn | hn
  · have hT : (-1 : ℚ) ^ n = 1 := hn.neg_one_pow
    simp only [neg2, pow_add, hT]
    ring
  · have hT : (-1 : ℚ) ^ n = -1 := hn.neg_one_pow
    simp only [neg2, pow_add, hT]
    ring

theorem coeff_eq (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 - 2 * X) * (1 + 2 * X) : PowerSeries ℚ)) =
      PowerSeries.coeff n (1 - X + X ^ 2 + 2 * X ^ 3 : PowerSeries ℚ) := by
  have e : ((1 - X) * (1 - 2 * X) * (1 + 2 * X) : PowerSeries ℚ) = C 1 - C 1 * X^1 - C 4 * X ^ 2 + C 4 * X ^ 3 := by
    simp only [map_one, map_ofNat]; ring
  have e2 : (1 - X + X ^ 2 + 2 * X ^ 3 : PowerSeries ℚ) = C 1 - C 1 * X ^ 1 + C 1 * X ^ 2 + C 2 * X ^ 3 := by
    simp only [map_one, map_ofNat]; ring
  rw [e, e2, mul_comm]
  simp only [sub_mul, add_mul, mul_assoc, map_sub, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow, coeff_mk, one_mul, map_one,
    PowerSeries.coeff_one]
  have h2 : (a 2 : ℚ) = 5 := by have := a_form 0; norm_num at this; exact_mod_cast this
  have h3 : (a 3 : ℚ) = 3 := by have := a_form 1; norm_num at this; exact_mod_cast this
  obtain ⟨h0, h1⟩ := a_vals
  by_cases hn : n < 4
  · interval_cases n <;> simp [h0, h1, h2, h3] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have := a_rec m
    simp
    linarith

end OMA.S_oeis_a283507

theorem OMA.solution : type_of% @OMA.S_oeis_a283507.main := by
  refine ⟨PowerSeries.ext OMA.S_oeis_a283507.coeff_eq, fun n hn => OMA.S_oeis_a283507.a_closed n hn,
    fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have := OMA.S_oeis_a283507.a_rec m
  simpa using this
