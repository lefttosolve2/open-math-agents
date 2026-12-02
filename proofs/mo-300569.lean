import OMAStatements.S_mo_300569
import Mathlib

namespace OMA.P300569

noncomputable def P (N : ℕ) (t : ℝ) : ℝ :=
  ((N : ℝ) + 1) + 2 * ∑ k ∈ Finset.range N, ((N : ℝ) - k) * Real.cos (((k : ℝ) + 1) * t)

theorem P_succ (N : ℕ) (t : ℝ) :
    P (N + 1) t = P N t + 1 + 2 * ∑ k ∈ Finset.range (N + 1), Real.cos (((k : ℝ) + 1) * t) := by
  unfold P
  rw [Finset.sum_range_succ (fun k => (((N + 1 : ℕ) : ℝ) - k) * Real.cos (((k : ℝ) + 1) * t)),
    Finset.sum_range_succ (fun k => Real.cos (((k : ℝ) + 1) * t))]
  have : ∑ k ∈ Finset.range N, (((N + 1 : ℕ) : ℝ) - k) * Real.cos (((k : ℝ) + 1) * t) =
      ∑ k ∈ Finset.range N, ((N : ℝ) - k) * Real.cos (((k : ℝ) + 1) * t) +
      ∑ k ∈ Finset.range N, Real.cos (((k : ℝ) + 1) * t) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    push_cast
    ring
  rw [this]
  push_cast
  ring

theorem P_zero (N : ℕ) : P N 0 = ((N : ℝ) + 1) ^ 2 := by
  induction N with
  | zero => simp [P]
  | succ N ih =>
    rw [P_succ, ih]
    simp
    ring

theorem dir (t : ℝ) (m : ℕ) :
    Real.sin (t / 2) * (1 + 2 * ∑ k ∈ Finset.range m, Real.cos (((k : ℝ) + 1) * t)) =
      Real.sin ((2 * m + 1) * t / 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, mul_add] at *
    have e : Real.sin ((2 * ((m + 1 : ℕ) : ℝ) + 1) * t / 2) =
        Real.sin ((2 * m + 1) * t / 2) + 2 * Real.sin (t / 2) * Real.cos (((m : ℝ) + 1) * t) := by
      have h1 : (2 * ((m + 1 : ℕ) : ℝ) + 1) * t / 2 = ((m : ℝ) + 1) * t + t / 2 := by
        push_cast; ring
      have h2 : (2 * (m : ℝ) + 1) * t / 2 = ((m : ℝ) + 1) * t - t / 2 := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    rw [e, ← ih]
    ring

theorem sq_diff (A B : ℝ) : Real.sin A ^ 2 - Real.sin B ^ 2 = Real.sin (A + B) * Real.sin (A - B) := by
  rw [Real.sin_add, Real.sin_sub]
  have hA := Real.sin_sq_add_cos_sq A
  have hB := Real.sin_sq_add_cos_sq B
  have : Real.cos A ^ 2 = 1 - Real.sin A ^ 2 := by linarith
  have h2 : Real.cos B ^ 2 = 1 - Real.sin B ^ 2 := by linarith
  ring_nf
  rw [this, h2]
  ring

theorem fej_id (N : ℕ) (t : ℝ) :
    Real.sin (t / 2) ^ 2 * P N t = Real.sin (((N : ℝ) + 1) * t / 2) ^ 2 := by
  induction N with
  | zero => simp [P]
  | succ N ih =>
    rw [P_succ, mul_add, mul_add, ih]
    have hd := dir t (N + 1)
    have e1 : Real.sin (t / 2) ^ 2 * 1 +
        Real.sin (t / 2) ^ 2 * (2 * ∑ k ∈ Finset.range (N + 1), Real.cos (((k : ℝ) + 1) * t)) =
        Real.sin (t / 2) * Real.sin ((2 * ((N + 1 : ℕ) : ℝ) + 1) * t / 2) := by
      rw [← hd]; ring
    rw [add_assoc, e1]
    have := sq_diff ((((N + 1 : ℕ) : ℝ) + 1) * t / 2) (((N : ℝ) + 1) * t / 2)
    have h3 : (((N + 1 : ℕ) : ℝ) + 1) * t / 2 + ((N : ℝ) + 1) * t / 2 =
        (2 * ((N + 1 : ℕ) : ℝ) + 1) * t / 2 := by push_cast; ring
    have h4 : (((N + 1 : ℕ) : ℝ) + 1) * t / 2 - ((N : ℝ) + 1) * t / 2 = t / 2 := by
      push_cast; ring
    rw [h3, h4] at this
    linarith

theorem tele (x a : ℝ) (m : ℕ) :
    Real.sin (x / 2) * ∑ i ∈ Finset.range m, Real.cos (((i : ℝ) + a) * x) =
      (Real.sin ((m + a - 1 / 2) * x) - Real.sin ((a - 1 / 2) * x)) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : ((((m + 1 : ℕ) : ℝ)) + a - 1 / 2) * x = ((m : ℝ) + a) * x + x / 2 := by
      push_cast; ring
    have h2 : ((m : ℝ) + a - 1 / 2) * x = ((m : ℝ) + a) * x - x / 2 := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring

theorem altB (m : ℕ) : ∑ k ∈ Finset.range m, ((-1 : ℝ) ^ k) = (1 - (-1) ^ m) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem altA (N : ℕ) : |∑ k ∈ Finset.range N, ((N : ℝ) - k) * (-1) ^ k| ≤ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : ∑ k ∈ Finset.range (N + 1), (((N + 1 : ℕ) : ℝ) - k) * (-1) ^ k =
        ∑ k ∈ Finset.range N, ((N : ℝ) - k) * (-1) ^ k +
        ∑ k ∈ Finset.range (N + 1), ((-1 : ℝ) ^ k) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ (fun k => ((-1 : ℝ) ^ k))]
      have : ∑ k ∈ Finset.range N, (((N + 1 : ℕ) : ℝ) - k) * (-1) ^ k =
          ∑ k ∈ Finset.range N, ((N : ℝ) - k) * (-1) ^ k +
          ∑ k ∈ Finset.range N, ((-1 : ℝ) ^ k) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        push_cast; ring
      rw [this]
      push_cast; ring
    rw [e, altB]
    have hb : |(1 - (-1 : ℝ) ^ (N + 1)) / 2| ≤ 1 := by
      rcases neg_one_pow_eq_or ℝ (N + 1) with h | h <;> rw [h] <;> norm_num
    calc _ ≤ |∑ k ∈ Finset.range N, ((N : ℝ) - k) * (-1) ^ k| + |(1 - (-1 : ℝ) ^ (N + 1)) / 2| :=
          abs_add_le _ _
      _ ≤ (N : ℝ) + 1 := by linarith
      _ = ((N + 1 : ℕ) : ℝ) := by push_cast; ring


theorem qbound (m n δ : ℝ) (hm : 0 < m) (hmn : m ≤ n) (hδ : |δ| ≤ 1 / (2 * n)) :
    |Real.sin (m * δ) / (n * Real.sin (m / (2 * n))) - 2 * δ| ≤ m ^ 2 / n ^ 3 := by
  have hn : 0 < n := by linarith
  set x := m / (2 * n) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 2 := by rw [hx, div_le_iff₀ (by positivity)]; linarith
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have hs : 2 / Real.pi * x ≤ Real.sin x := Real.mul_le_sin hx0.le (by linarith)
  have hs0 : 0 < Real.sin x := lt_of_lt_of_le (by positivity) hs
  have hns : m / Real.pi ≤ n * Real.sin x := by
    have : n * (2 / Real.pi * x) = m / Real.pi := by
      rw [hx]; field_simp
    rw [← this]
    exact mul_le_mul_of_nonneg_left hs hn.le
  have hnum1 : |m * δ - Real.sin (m * δ)| ≤ m ^ 3 / (48 * n ^ 3) := by
    refine (Real.abs_sub_sin_le _).trans ?_
    rw [abs_mul, abs_of_pos hm]
    have h1 : m * |δ| ≤ m / (2 * n) := by
      calc m * |δ| ≤ m * (1 / (2 * n)) := mul_le_mul_of_nonneg_left hδ hm.le
        _ = m / (2 * n) := by ring
    have h2 : (m * |δ|) ^ 3 ≤ (m / (2 * n)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h1 3
    have : (m / (2 * n)) ^ 3 / 6 = m ^ 3 / (48 * n ^ 3) := by field_simp; ring
    linarith
  have hnum2 : |x - Real.sin x| ≤ m ^ 3 / (48 * n ^ 3) := by
    refine (Real.abs_sub_sin_le _).trans ?_
    rw [abs_of_pos hx0, hx]
    have : (m / (2 * n)) ^ 3 / 6 = m ^ 3 / (48 * n ^ 3) := by field_simp; ring
    linarith
  have hkey : Real.sin (m * δ) - 2 * δ * (n * Real.sin x) =
      -(m * δ - Real.sin (m * δ)) + 2 * δ * n * (x - Real.sin x) := by
    have : 2 * δ * n * x = m * δ := by rw [hx]; field_simp
    linarith [this]
  have hnum : |Real.sin (m * δ) - 2 * δ * (n * Real.sin x)| ≤ m ^ 3 / (24 * n ^ 3) := by
    rw [hkey]
    have hdn : |2 * δ * n| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_of_pos hn]
      have : |δ| * n ≤ 1 / 2 := by
        calc |δ| * n ≤ 1 / (2 * n) * n := mul_le_mul_of_nonneg_right hδ hn.le
          _ = 1 / 2 := by field_simp
      norm_num; linarith
    calc |-(m * δ - Real.sin (m * δ)) + 2 * δ * n * (x - Real.sin x)|
        ≤ |m * δ - Real.sin (m * δ)| + |2 * δ * n| * |x - Real.sin x| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg, abs_mul]
      _ ≤ m ^ 3 / (48 * n ^ 3) + 1 * (m ^ 3 / (48 * n ^ 3)) := by
          gcongr
      _ = m ^ 3 / (24 * n ^ 3) := by ring
  have hns0 : 0 < n * Real.sin x := by positivity
  have heq : Real.sin (m * δ) / (n * Real.sin x) - 2 * δ =
      (Real.sin (m * δ) - 2 * δ * (n * Real.sin x)) / (n * Real.sin x) := by
    field_simp
  rw [heq, abs_div, abs_of_pos hns0, div_le_iff₀ hns0]
  calc |Real.sin (m * δ) - 2 * δ * (n * Real.sin x)| ≤ m ^ 3 / (24 * n ^ 3) := hnum
    _ ≤ m ^ 2 / n ^ 3 * (m / Real.pi) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        have : m ^ 3 * (n ^ 3 * Real.pi) ≤ m ^ 2 * m * (24 * n ^ 3) := by
          have h3 : 0 < m ^ 3 * n ^ 3 := by positivity
          nlinarith
        linarith
    _ ≤ m ^ 2 / n ^ 3 * (n * Real.sin x) := by gcongr

theorem idx (n : ℕ) (hn : 0 < n) :
    ∃ J : ℕ, (J : ℝ) < Real.pi * n ∧ Real.pi * n ≤ J + 1 ∧
      (Finset.Icc (-⌈Real.pi * (n : ℝ)⌉) ⌈Real.pi * (n : ℝ)⌉).filter
        (fun j : ℤ => -(Real.pi * (n : ℝ)) < (j : ℝ) ∧ (j : ℝ) < Real.pi * (n : ℝ)) =
      (Finset.range (2 * J + 1)).image (fun i : ℕ => (i : ℤ) - J) := by
  set b := Real.pi * (n : ℝ) with hb
  have hb0 : 0 < b := by positivity
  have hc : 0 < ⌈b⌉ := Int.ceil_pos.mpr hb0
  refine ⟨(⌈b⌉ - 1).toNat, ?_, ?_, ?_⟩
  · have e : (((⌈b⌉ - 1).toNat : ℕ) : ℝ) = ((⌈b⌉ - 1 : ℤ) : ℝ) := by
      have : (((⌈b⌉ - 1).toNat : ℕ) : ℤ) = ⌈b⌉ - 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [e]
    have : ⌈b⌉ - 1 < ⌈b⌉ := by omega
    exact Int.lt_ceil.mp this
  · have e : (((⌈b⌉ - 1).toNat : ℕ) : ℝ) = ((⌈b⌉ - 1 : ℤ) : ℝ) := by
      have : (((⌈b⌉ - 1).toNat : ℕ) : ℤ) = ⌈b⌉ - 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [e]
    push_cast
    linarith [Int.le_ceil b]
  · ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    have h1 : (j : ℝ) < b ↔ j < ⌈b⌉ := Int.lt_ceil.symm
    have h2 : -b < (j : ℝ) ↔ -j < ⌈b⌉ := by
      have := (Int.lt_ceil (z := -j) (a := b))
      push_cast at this
      rw [this]
      constructor <;> intro h <;> linarith
    rw [h1, h2]
    constructor
    · rintro ⟨⟨_, _⟩, h3, h4⟩
      refine ⟨(j + (⌈b⌉ - 1).toNat).toNat, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega


open OMA.S_mo_300569

theorem fejP (N : ℕ) (t : ℝ) (ht : |t| < Real.pi) : fejer N t = P N t / ((N : ℝ) + 1) := by
  unfold fejer
  split_ifs with h
  · subst h
    rw [P_zero]
    field_simp
  · have hs : Real.sin (t / 2) ≠ 0 := by
      intro h0
      rw [abs_lt] at ht
      rw [Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)] at h0
      exact h (by linarith)
    rw [← fej_id N t]
    field_simp

theorem cosum (J n k : ℕ) (hn : 0 < n) (hk : k + 1 ≤ n) :
    ∑ i ∈ Finset.range (2 * J + 1), Real.cos (((k : ℝ) + 1) * (((i : ℝ) - J) / n)) =
      (-1) ^ k * Real.sin (((k : ℝ) + 1) * (Real.pi - ((J : ℝ) + 1 / 2) / n)) /
        Real.sin (((k : ℝ) + 1) / (2 * n)) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hkr : ((k : ℝ) + 1) ≤ n := by exact_mod_cast hk
  set x : ℝ := ((k : ℝ) + 1) / n with hx
  have hx2 : ((k : ℝ) + 1) / (2 * n) = x / 2 := by rw [hx]; field_simp
  have hpi := Real.pi_gt_three
  have hxpos : 0 < x / 2 := by positivity
  have hxle : x / 2 < Real.pi := by
    have : x ≤ 1 := by rw [hx, div_le_one hnr]; exact hkr
    linarith
  have hsx : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi hxpos hxle
  have ht := tele x (-(J : ℝ)) (2 * J + 1)
  have hsum : ∑ i ∈ Finset.range (2 * J + 1), Real.cos (((k : ℝ) + 1) * (((i : ℝ) - J) / n)) =
      ∑ i ∈ Finset.range (2 * J + 1), Real.cos (((i : ℝ) + -(J : ℝ)) * x) := by
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    rw [hx]
    field_simp
    ring
  rw [hsum, hx2]
  rw [eq_div_iff hsx.ne', mul_comm, ht]
  have e1 : ((((2 * J + 1 : ℕ) : ℝ)) + -(J : ℝ) - 1 / 2) * x =
      ((k + 1 : ℕ) : ℝ) * Real.pi - ((k : ℝ) + 1) * (Real.pi - ((J : ℝ) + 1 / 2) / n) := by
    rw [hx]; push_cast; field_simp; ring
  have e2 : (-(J : ℝ) - 1 / 2) * x =
      -(((k + 1 : ℕ) : ℝ) * Real.pi - ((k : ℝ) + 1) * (Real.pi - ((J : ℝ) + 1 / 2) / n)) := by
    rw [hx]; push_cast; field_simp; ring
  rw [e1, e2, Real.sin_neg, Real.sin_nat_mul_pi_sub, pow_succ]
  ring

theorem rem_eq (N n : ℕ) (hn : 0 < n) (hNn : N ≤ n) :
    ∃ δ : ℝ, |δ| ≤ 1 / (2 * n) ∧ remainder N n = 2 * δ - 2 / ((N : ℝ) + 1) *
      ∑ k ∈ Finset.range N, ((N : ℝ) - k) * ((-1) ^ k *
        (Real.sin (((k : ℝ) + 1) * δ) / (n * Real.sin (((k : ℝ) + 1) / (2 * n))))) := by
  obtain ⟨J, hJ1, hJ2, hI⟩ := idx n hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨Real.pi - ((J : ℝ) + 1 / 2) / n, ?_, ?_⟩
  · rw [abs_le]
    constructor
    · rw [neg_le, neg_sub, sub_le_iff_le_add, div_le_iff₀ hnr]
      have : (1 / (2 * (n : ℝ)) + Real.pi) * n = 1 / 2 + Real.pi * n := by field_simp
      rw [this]; linarith
    · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hnr]
      have : (Real.pi - 1 / (2 * (n : ℝ))) * n = Real.pi * n - 1 / 2 := by field_simp
      rw [this]; linarith
  · have hr : remainder N n = 2 * Real.pi -
        (∑ i ∈ Finset.range (2 * J + 1), fejer N ((((i : ℤ) - J : ℤ) : ℝ) / (n : ℝ))) / n := by
      unfold remainder
      simp only
      rw [hI, Finset.sum_image]
      intro a _ b _ hab
      simpa using hab
    rw [hr]
    have hf : ∀ i ∈ Finset.range (2 * J + 1), fejer N ((((i : ℤ) - J : ℤ) : ℝ) / (n : ℝ)) =
        P N (((i : ℝ) - J) / n) / ((N : ℝ) + 1) := by
      intro i hi
      rw [Finset.mem_range] at hi
      push_cast
      apply fejP
      rw [abs_div, abs_of_pos hnr, div_lt_iff₀ hnr, abs_lt]
      have hi' : (i : ℝ) ≤ 2 * J := by exact_mod_cast (by omega : i ≤ 2 * J)
      have hi0 : (0 : ℝ) ≤ i := by positivity
      constructor <;> nlinarith
    rw [Finset.sum_congr rfl hf, ← Finset.sum_div]
    have hP : ∑ i ∈ Finset.range (2 * J + 1), P N (((i : ℝ) - J) / n) =
        (2 * J + 1) * ((N : ℝ) + 1) + 2 * ∑ k ∈ Finset.range N, ((N : ℝ) - k) *
          ∑ i ∈ Finset.range (2 * J + 1), Real.cos (((k : ℝ) + 1) * (((i : ℝ) - J) / n)) := by
      unfold P
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.mul_sum]
      simp
      ring
    rw [hP]
    have hc : ∀ k ∈ Finset.range N, ((N : ℝ) - k) *
        ∑ i ∈ Finset.range (2 * J + 1), Real.cos (((k : ℝ) + 1) * (((i : ℝ) - J) / n)) =
        n * (((N : ℝ) - k) * ((-1) ^ k * (Real.sin (((k : ℝ) + 1) *
          (Real.pi - ((J : ℝ) + 1 / 2) / n)) / (n * Real.sin (((k : ℝ) + 1) / (2 * n)))))) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [cosum J n k hn (by omega)]
      field_simp
    rw [Finset.sum_congr rfl hc, ← Finset.mul_sum]
    generalize (∑ k ∈ Finset.range N, ((N : ℝ) - k) * ((-1) ^ k * (Real.sin (((k : ℝ) + 1) *
          (Real.pi - ((J : ℝ) + 1 / 2) / n)) / (n * Real.sin (((k : ℝ) + 1) / (2 * n)))))) = S
    field_simp
    ring


theorem rem_bound (N n : ℕ) (hn : 0 < n) (hNn : N ≤ n) :
    |remainder N n| ≤ 3 / n + 2 * (N : ℝ) ^ 3 / (n : ℝ) ^ 3 := by
  obtain ⟨δ, hδ, h⟩ := rem_eq N n hn hNn
  rw [h]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hNr : (N : ℝ) ≤ n := by exact_mod_cast hNn
  set r : ℕ → ℝ := fun k =>
    Real.sin (((k : ℝ) + 1) * δ) / (n * Real.sin (((k : ℝ) + 1) / (2 * n))) with hr
  have hq : ∀ k ∈ Finset.range N, |r k - 2 * δ| ≤ (N : ℝ) ^ 2 / (n : ℝ) ^ 3 := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk1 : ((k : ℝ) + 1) ≤ N := by exact_mod_cast (by omega : k + 1 ≤ N)
    refine (qbound ((k : ℝ) + 1) n δ (by positivity) (hk1.trans hNr) hδ).trans ?_
    gcongr
  have split : ∑ k ∈ Finset.range N, ((N : ℝ) - k) * ((-1) ^ k * r k) =
      2 * δ * ∑ k ∈ Finset.range N, ((N : ℝ) - k) * (-1) ^ k +
      ∑ k ∈ Finset.range N, ((N : ℝ) - k) * ((-1) ^ k * (r k - 2 * δ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [split]
  set A := ∑ k ∈ Finset.range N, ((N : ℝ) - k) * (-1) ^ k with hA
  set Q := ∑ k ∈ Finset.range N, ((N : ℝ) - k) * ((-1) ^ k * (r k - 2 * δ)) with hQ
  have hAb : |A| ≤ N := altA N
  have hQb : |Q| ≤ N * (N * ((N : ℝ) ^ 2 / (n : ℝ) ^ 3)) := by
    rw [hQ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ k ∈ Finset.range N, |((N : ℝ) - k) * ((-1) ^ k * (r k - 2 * δ))| ≤
        N * ((N : ℝ) ^ 2 / (n : ℝ) ^ 3) := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have h0 : (0 : ℝ) ≤ (N : ℝ) - k := by
        have : (k : ℝ) ≤ N := by exact_mod_cast hk'.le
        linarith
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg h0]
      have hk0 : (0 : ℝ) ≤ k := by positivity
      exact mul_le_mul (by linarith) (hq k hk) (abs_nonneg _) (by positivity)
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have hδ' : |δ| ≤ 1 / (2 * n) := hδ
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have t1 : |2 / ((N : ℝ) + 1) * (2 * δ * A)| ≤ 4 * |δ| := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / ((N : ℝ) + 1)),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : |A| / ((N : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hN1]; linarith
    have e : 2 / ((N : ℝ) + 1) * (2 * |δ| * |A|) = 4 * |δ| * (|A| / ((N : ℝ) + 1)) := by
      field_simp
      ring
    rw [e]
    have := abs_nonneg δ
    nlinarith
  have t2 : |2 / ((N : ℝ) + 1) * Q| ≤ 2 * (N : ℝ) ^ 3 / (n : ℝ) ^ 3 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / ((N : ℝ) + 1))]
    calc 2 / ((N : ℝ) + 1) * |Q| ≤ 2 / ((N : ℝ) + 1) * (N * (N * ((N : ℝ) ^ 2 / (n : ℝ) ^ 3))) :=
          mul_le_mul_of_nonneg_left hQb (by positivity)
      _ = 2 * (N : ℝ) ^ 3 / (n : ℝ) ^ 3 * (N / ((N : ℝ) + 1)) := by
          field_simp
      _ ≤ 2 * (N : ℝ) ^ 3 / (n : ℝ) ^ 3 * 1 := by
          gcongr
          rw [div_le_one hN1]; linarith
      _ = _ := by ring
  have e3 : 2 * δ - 2 / ((N : ℝ) + 1) * (2 * δ * A + Q) =
      2 * δ - 2 / ((N : ℝ) + 1) * (2 * δ * A) - 2 / ((N : ℝ) + 1) * Q := by ring
  rw [e3]
  have hd2 : |2 * δ| = 2 * |δ| := by rw [abs_mul]; norm_num
  have h6 : 6 * |δ| ≤ 3 / n := by
    calc 6 * |δ| ≤ 6 * (1 / (2 * n)) := by linarith
      _ = 3 / n := by field_simp; ring
  calc |2 * δ - 2 / ((N : ℝ) + 1) * (2 * δ * A) - 2 / ((N : ℝ) + 1) * Q|
      ≤ |2 * δ - 2 / ((N : ℝ) + 1) * (2 * δ * A)| + |2 / ((N : ℝ) + 1) * Q| := abs_sub _ _
    _ ≤ |2 * δ| + |2 / ((N : ℝ) + 1) * (2 * δ * A)| + |2 / ((N : ℝ) + 1) * Q| := by
        gcongr; exact abs_sub _ _
    _ ≤ 3 / n + 2 * (N : ℝ) ^ 3 / (n : ℝ) ^ 3 := by linarith

end OMA.P300569

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_300569.main := by
  intro K hK
  refine ⟨0, ?_⟩
  intro n hn
  have hev1 : ∀ᶠ N : ℕ in atTop, K / 2 < (n N : ℝ) / (N : ℝ) ^ 2 :=
    hn.eventually (lt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ N ∧ 2 / K ≤ N := by
    obtain ⟨M, hM⟩ := exists_nat_ge (2 / K)
    filter_upwards [eventually_ge_atTop (max M 1)] with N hN
    have h1 : (max M 1 : ℝ) ≤ N := by exact_mod_cast hN
    constructor
    · exact le_trans (le_max_right _ _) h1
    · exact hM.trans (le_trans (le_max_left _ _) h1)
  have hlim : Tendsto (fun N : ℕ => 6 / K * (1 / (N : ℝ)) + 16 / K ^ 3 * (1 / (N : ℝ)) ^ 2)
      atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    have := (h.const_mul (6 / K)).add ((h.pow 2).const_mul (16 / K ^ 3))
    simpa using this
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hev1, hev2] with N h1 h2
  obtain ⟨hN1, hNK⟩ := h2
  have hNpos : (0 : ℝ) < N := by linarith
  set m : ℝ := (n N : ℝ) with hm
  have hmK : K * (N : ℝ) ^ 2 / 2 < m := by
    rw [lt_div_iff₀ (by positivity)] at h1
    linarith
  have hKN : (N : ℝ) ≤ K * (N : ℝ) ^ 2 / 2 := by
    have : 2 ≤ K * N := by rw [div_le_iff₀ hK] at hNK; linarith
    nlinarith
  have hmpos : 0 < m := lt_of_lt_of_le (by positivity) hmK.le
  have hmpos' : (0 : ℝ) < (n N : ℝ) := by rw [← hm]; exact hmpos
  have hNn' : (N : ℝ) ≤ (n N : ℝ) := by rw [← hm]; exact hKN.trans hmK.le
  have hnpos : 0 < n N := by exact_mod_cast hmpos'
  have hNn : N ≤ n N := by exact_mod_cast hNn'
  have hb := OMA.P300569.rem_bound N (n N) hnpos hNn
  rw [← hm] at hb
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hNpos]
  set L : ℝ := K * (N : ℝ) ^ 2 / 2 with hL
  have hLpos : 0 < L := by positivity
  have b1 : (N : ℝ) * (3 / m) ≤ 6 / K * (1 / (N : ℝ)) := by
    calc (N : ℝ) * (3 / m) ≤ (N : ℝ) * (3 / L) := by gcongr
      _ = 6 / K * (1 / (N : ℝ)) := by rw [hL]; field_simp; ring
  have b2 : (N : ℝ) * (2 * (N : ℝ) ^ 3 / m ^ 3) ≤ 16 / K ^ 3 * (1 / (N : ℝ)) ^ 2 := by
    calc (N : ℝ) * (2 * (N : ℝ) ^ 3 / m ^ 3) ≤ (N : ℝ) * (2 * (N : ℝ) ^ 3 / L ^ 3) := by
          gcongr
      _ = 16 / K ^ 3 * (1 / (N : ℝ)) ^ 2 := by rw [hL]; field_simp; ring
  calc (N : ℝ) * |OMA.S_mo_300569.remainder N (n N)|
      ≤ (N : ℝ) * (3 / m + 2 * (N : ℝ) ^ 3 / m ^ 3) := by gcongr
    _ ≤ _ := by rw [mul_add]; linarith
