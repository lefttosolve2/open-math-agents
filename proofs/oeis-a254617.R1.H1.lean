import OMAReductions.R_oeis_a254617_R1
import Mathlib

/-! For each `n ≤ 100` an explicit `m` with `r m = n`. The triple count `r m` is rewritten as a
nested loop that stops as soon as the partial sum exceeds `m` (each of the three quadratic forms is
monotone), and the kernel evaluates the loops for the listed witnesses. -/

namespace OMA.Helpers.A254617

open Finset

/-- Sum of `f (i + j)` for `j < fuel`, cut off at the first `i + j` where `stop` holds. -/
def cutSum (f : ℕ → ℕ) (stop : ℕ → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, fuel+1 => if stop i then 0 else f i + cutSum f stop (i+1) fuel

theorem cutSum_eq (f : ℕ → ℕ) (stop : ℕ → Bool)
    (hmono : ∀ i j, i ≤ j → stop i = true → stop j = true)
    (hzero : ∀ i, stop i = true → f i = 0) :
    ∀ fuel i, cutSum f stop i fuel = ∑ j ∈ range fuel, f (i + j)
  | 0, i => by simp [cutSum]
  | fuel+1, i => by
    rw [Finset.sum_range_succ']
    by_cases hs : stop i = true
    · simp only [cutSum, hs, if_true]
      have : ∀ j ∈ range fuel, f (i + (j+1)) = 0 :=
        fun j _ => hzero _ (hmono i _ (by omega) hs)
      rw [Finset.sum_eq_zero this]; simp [hzero i hs]
    · simp only [cutSum, hs, if_false, Bool.false_eq_true]
      rw [cutSum_eq f stop hmono hzero fuel (i+1)]
      simp only [Nat.add_zero]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      omega

def tri (x : ℕ) : ℕ := x * (x + 1) / 2
def penA (y : ℕ) : ℕ := y * (3 * y + 1) / 2
def penB (z : ℕ) : ℕ := z * (3 * z - 1) / 2

theorem tri_mono {a b : ℕ} (h : a ≤ b) : tri a ≤ tri b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))
theorem penA_mono {a b : ℕ} (h : a ≤ b) : penA a ≤ penA b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))
theorem penB_mono {a b : ℕ} (h : a ≤ b) : penB a ≤ penB b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right (by omega) 1))

def fz (m s : ℕ) (z : ℕ) : ℕ := if s + penB z = m then 1 else 0

/-- `t` is a value of `penB`: `t = 0`, or `24 t + 1 = (6 z - 1)^2` for some `z ≥ 1`. -/
def hasQ (t : ℕ) : Bool :=
  t == 0 || (Nat.sqrt (24 * t + 1) * Nat.sqrt (24 * t + 1) == 24 * t + 1 &&
    Nat.sqrt (24 * t + 1) % 6 == 5)

theorem two_penB (k : ℕ) : 2 * penB (k + 1) = (k + 1) * (3 * k + 2) := by
  unfold penB
  have h3 : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
  rw [h3]
  have hev : 2 ∣ (k + 1) * (3 * k + 2) := by
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · subst hj; exact Dvd.intro ((2 * j + 1) * (3 * j + 1)) (by ring)
    · subst hj; exact Dvd.intro ((j + 1) * (6 * j + 5)) (by ring)
  exact Nat.mul_div_cancel' hev

theorem penB_eq_iff (k t : ℕ) : penB (k + 1) = t ↔ (6 * k + 5) * (6 * k + 5) = 24 * t + 1 := by
  have h := two_penB k
  constructor
  · intro e; subst e; nlinarith [h]
  · intro e
    have : 2 * penB (k + 1) = 2 * t := by nlinarith [h, e]
    omega

theorem penB_zero : penB 0 = 0 := by decide

theorem penB_pos (k : ℕ) : 0 < penB (k + 1) := by
  have h := two_penB k
  have : 0 < (k + 1) * (3 * k + 2) := Nat.mul_pos (by omega) (by omega)
  omega

theorem hasQ_iff (t : ℕ) : hasQ t = true ↔ ∃ z, penB z = t := by
  unfold hasQ
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact ⟨0, by rw [h, penB_zero]⟩
    · set s := Nat.sqrt (24 * t + 1) with hs
      obtain ⟨k, hk⟩ : ∃ k, s = 6 * k + 5 := ⟨s / 6, by omega⟩
      refine ⟨k + 1, (penB_eq_iff k t).mpr ?_⟩
      rw [← hk]; exact h1
  · rintro ⟨z, hz⟩
    rcases z with _ | k
    · left; rw [← hz, penB_zero]
    · right
      have e := (penB_eq_iff k t).mp hz
      have hsq : Nat.sqrt (24 * t + 1) = 6 * k + 5 := by
        rw [← e]; exact Nat.sqrt_eq (6 * k + 5)
      rw [hsq]
      exact ⟨e, by omega⟩

theorem penB_strictMono {a b : ℕ} (h : a < b) : penB a < penB b := by
  rcases b with _ | b
  · omega
  rcases a with _ | a
  · rw [penB_zero]; exact penB_pos b
  · have ha := two_penB a
    have hb := two_penB b
    have : (a + 1) * (3 * a + 2) < (b + 1) * (3 * b + 2) :=
      Nat.mul_lt_mul'' (by omega) (by omega)
    omega

theorem le_penB (z : ℕ) : z ≤ penB z := by
  rcases z with _ | k
  · simp
  · have h := two_penB k
    have : 2 * (k + 1) ≤ (k + 1) * (3 * k + 2) := by nlinarith
    omega

theorem sumZ (m s : ℕ) :
    ∑ z ∈ range (m + 1), fz m s z = if s ≤ m ∧ hasQ (m - s) = true then 1 else 0 := by
  unfold fz
  rw [Finset.sum_boole]
  by_cases hc : s ≤ m ∧ hasQ (m - s) = true
  · rw [if_pos hc]
    obtain ⟨z0, hz0⟩ := (hasQ_iff _).mp hc.2
    have : (range (m + 1)).filter (fun z => s + penB z = m) = {z0} := by
      ext z
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨_, hz⟩
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hl | hl
        · have := penB_strictMono hl; omega
        · have := penB_strictMono hl; omega
      · rintro rfl
        have := le_penB z
        omega
    rw [this, card_singleton]; simp
  · rw [if_neg hc]
    simp only [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff, mem_range]
    intro z _ hz
    exact hc ⟨by omega, (hasQ_iff _).mpr ⟨z, by omega⟩⟩

def gy (m s : ℕ) (y : ℕ) : ℕ := if s + penA y ≤ m ∧ hasQ (m - (s + penA y)) = true then 1 else 0
def fx (m fuel : ℕ) (x : ℕ) : ℕ :=
  cutSum (gy m (tri x)) (fun y => decide (m < tri x + penA y)) 0 fuel
def cnt (m : ℕ) : ℕ :=
  cutSum (fx m (m+1)) (fun x => decide (m < tri x)) 0 (m+1)

theorem fx_eq (m fuel x : ℕ) :
    fx m fuel x = ∑ y ∈ range fuel, gy m (tri x) y := by
  unfold fx
  rw [cutSum_eq]
  · simp
  · intro i j hij hi
    simp only [decide_eq_true_eq] at hi ⊢
    have := penA_mono hij; omega
  · intro i hi
    simp only [decide_eq_true_eq] at hi
    simp only [gy]; split_ifs with h <;> omega

theorem cnt_eq (m : ℕ) :
    cnt m = ∑ x ∈ range (m+1), ∑ y ∈ range (m+1), gy m (tri x) y := by
  unfold cnt
  rw [cutSum_eq]
  · simp [fx_eq]
  · intro i j hij hi
    simp only [decide_eq_true_eq] at hi ⊢
    have := tri_mono hij; omega
  · intro i hi
    simp only [decide_eq_true_eq] at hi
    rw [fx_eq]
    apply Finset.sum_eq_zero
    intro y _
    simp only [gy]; split_ifs with h <;> omega

theorem r_eq (m : ℕ) : OMA.S_oeis_a254617.r m = cnt m := by
  rw [cnt_eq, OMA.S_oeis_a254617.r, Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro y _
  rw [show gy m (tri x) y = ∑ z ∈ range (m + 1), fz m (tri x + penA y) z by rw [sumZ]; rfl]
  apply Finset.sum_congr rfl
  intro z _
  simp only [fz, tri, penA, penB]
  exact if_congr Iff.rfl rfl rfl

def wit : List ℕ := [49, 1, 3, 20, 8, 15, 30, 22, 58, 48, 93, 78, 92, 148, 113, 127, 155, 198,
  197, 323, 268, 272, 288, 345, 358, 338, 555, 568, 443, 498, 612, 547, 653, 730, 708, 687, 722,
  778, 1002, 897, 1107, 1030, 1112, 1205, 1535, 1343, 1458, 1093, 1203, 1588, 1548, 1822, 1623,
  2162, 2208, 1577, 1497, 1948, 2228, 2473, 2207, 2193, 2302, 2017, 2283, 2087, 2542, 2708, 2438,
  2512, 3282, 3733, 3348, 2967, 3417, 2988, 3018, 3257, 4005, 3513, 3732, 3373, 3473, 4357, 3667,
  4223, 4192, 5228, 4122, 4397, 4318, 4682, 4747, 5438, 5088, 5097, 4943, 5662, 5237, 5077]

/-- Check the witnesses for `n` in `[lo, lo + len)`. -/
def okFrom (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len+1 => (decide (0 < wit.getD (lo - 1) 0) && (cnt (wit.getD (lo - 1) 0) == lo))
      && okFrom (lo + 1) len

theorem okFrom_spec : ∀ len lo, okFrom lo len = true → ∀ n, lo ≤ n → n < lo + len →
    0 < wit.getD (n - 1) 0 ∧ cnt (wit.getD (n - 1) 0) = n
  | 0, lo => by intro _ n h1 h2; omega
  | len+1, lo => by
    intro h n h1 h2
    simp only [okFrom, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases Nat.eq_or_lt_of_le h1 with e | hlt
    · subst e; exact h.1
    · exact okFrom_spec len (lo+1) h.2 n (by omega) (by omega)

theorem ok1 : okFrom 1 20 = true := by decide +kernel
theorem ok2 : okFrom 21 20 = true := by decide +kernel
theorem ok3 : okFrom 41 20 = true := by decide +kernel
theorem ok4 : okFrom 61 20 = true := by decide +kernel
theorem ok5 : okFrom 81 20 = true := by decide +kernel

end OMA.Helpers.A254617

open OMA.Helpers.A254617 in
theorem OMA.solution : OMA.R_oeis_a254617_R1.H1 := by
  intro n hn h0
  have key : 0 < wit.getD (n - 1) 0 ∧ cnt (wit.getD (n - 1) 0) = n := by
    rcases Nat.lt_or_ge n 21 with h | h
    · exact okFrom_spec 20 1 ok1 n (by omega) (by omega)
    rcases Nat.lt_or_ge n 41 with h' | h'
    · exact okFrom_spec 20 21 ok2 n (by omega) (by omega)
    rcases Nat.lt_or_ge n 61 with h'' | h''
    · exact okFrom_spec 20 41 ok3 n (by omega) (by omega)
    rcases Nat.lt_or_ge n 81 with h3 | h3
    · exact okFrom_spec 20 61 ok4 n (by omega) (by omega)
    · exact okFrom_spec 20 81 ok5 n (by omega) (by omega)
  exact ⟨_, key.1, by rw [r_eq]; exact key.2⟩
