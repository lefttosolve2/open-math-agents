import OMAReductions.R_OeisA109671_conjecture_R1_H2_R2
import Mathlib

/-!
Reduction of step OeisA109671.conjecture.R1.H2.R2.H1: every m > 0 coprime to 105 with
m ≡ 1 (mod 3) is a value a(n), n > 0, of A109671.

main proves three infinite families in this class, read off just above a power of two
(new: earlier legs only multiplied values that already occur, or used the indices 2^k ± 1):

* a(2^(2h+4) + 5) = 3^h + 1,
* a(2^(2h+6) + 15) = 3^(h+1) - 2,
* a(2^(2h+6) + 19) = 2 * 3^h + 1 (h ≥ 1),

each by following the odd steps a(2n+1) = a(2n-1) ∓ a(n) from the top value a(2^k - 1)
(3^h or 2 * 3^(h-1)) and a(2^k + 1) = a(2^k - 1) - 1. The rest, split by parity, is H1, H2.

* H1: m odd, coprime to 105, m ≡ 1 (mod 3), m + 2 ≠ 3^j, m ≠ 2 * 3^j + 1: m occurs.
* H2: m even, coprime to 105, m ≡ 1 (mod 3), m ≠ 3^j + 1: m occurs.
Tested range: every m ≤ 14731 with 3 ∤ m occurs among a(1..2^30) (compute/a109671.c on the
research branch oma/OeisA109671.conjecture.R1.H2-research), the same range as the step itself.
The three closed forms were checked against the table for every index up to 2^24.
-/

-- Reduction OeisA109671.conjecture.R1.H2.R2.H1.R1 of step OeisA109671.conjecture.R1.H2.R2.H1
-- Proves the families 3^h + 1, 3^(h+1) - 2, 2 * 3^h + 1; the rest, split by parity, are H1, H2.

namespace OMA.R_OeisA109671_conjecture_R1_H2_R2_H1_R1

open OeisA109671 Finset
open A109671R2 (a_even a_odd a_dyadic a_block_scale firstValue firstDouble focusDouble a_one)

theorem seed : ∀ k : ℕ, 0 < k → a (3 * 2 ^ k - 1) = 1 := by
  intro k hk
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk) with ⟨j, rfl⟩
  have hf (j : ℕ) : ∀ i < 3 * 2 ^ j - 1, 2 * a (3 * 2 ^ j - (i + 1)) ≤
      ∑ l ∈ range i, a (3 * 2 ^ j - (l + 1)) + 2 := by
    induction j with
    | zero =>
      intro i hi
      have hi' : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases hi' with rfl | rfl
      · have h : a 2 = 1 := by rw [show (2 : ℕ) = 2 * 1 by decide, a_even, firstValue]
        simp [h]
      · simp [firstValue]
    | succ j ih =>
      rw [pow_succ, show 3 * (2 ^ j * 2) = 2 * (3 * 2 ^ j) by ring]
      exact focusDouble (by positivity) (dvd_mul_right 3 _) ih
  rw [pow_succ, show 3 * (2 ^ j * 2) = 2 * (3 * 2 ^ j) by ring]
  exact firstDouble (by positivity) (dvd_mul_right 3 _) (hf j)

theorem T_step (k : ℕ) (hk : 1 ≤ k) : a (2 ^ (k + 2) - 1) = 3 * a (2 ^ k - 1) := by
  have h1 : 0 < 2 ^ k - 1 := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have h2 : 2 ^ k - 1 < 2 ^ k := by omega
  have e : 2 ^ (k + 2) - 1 = 3 * 2 ^ k + (2 ^ k - 1) := by
    rw [pow_add]; omega
  rw [e, a_block_scale seed k _ h1 h2]

theorem a_three : a 3 = 2 := by
  change a (2 * 1 + 1) = 2
  rw [a_odd 1 (by decide), show 2 * 1 - 1 = 1 by decide, a_one]
  decide

theorem top_odd (h : ℕ) : a (2 ^ (2 * h + 1) - 1) = 3 ^ h := by
  induction h with
  | zero => simpa using a_one
  | succ h ih =>
    rw [show 2 * (h + 1) + 1 = (2 * h + 1) + 2 by ring, T_step _ (by omega), ih, pow_succ]
    ring

theorem top_even (h : ℕ) (hh : 1 ≤ h) : a (2 ^ (2 * h) - 1) = 2 * 3 ^ (h - 1) := by
  induction h, hh using Nat.le_induction with
  | base => simpa using a_three
  | succ h hh ih =>
    rw [show 2 * (h + 1) = 2 * h + 2 by ring, T_step _ (by omega), ih,
      show h + 1 - 1 = (h - 1) + 1 by omega, pow_succ]
    ring

theorem top_gt_one (k : ℕ) (hk : 2 ≤ k) : 1 < a (2 ^ k - 1) := by
  obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [top_even h (by omega)]
    have := Nat.one_le_pow (h - 1) 3 (by norm_num)
    omega
  · rw [top_odd h]
    exact Nat.one_lt_pow (by omega) (by norm_num)

theorem after_pow (k : ℕ) (hk : 2 ≤ k) : a (2 ^ k + 1) = a (2 ^ k - 1) - 1 := by
  have hp : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : 0 < 2 ^ (k - 1) := by positivity
  have hmid : a (2 ^ (k - 1)) = 1 := by
    have := a_dyadic 1 (k - 1)
    rw [mul_one] at this
    rw [this, a_one]
  have hgt := top_gt_one k hk
  rw [hp, a_odd _ hpos, hmid] at *
  rw [if_pos hgt]

/-- One odd step at offset `o = 2 * i + 1` past `2 ^ (k + 1)`, previous offset `p = o - 2`. -/
theorem stepAt (k i o p : ℕ) (ho : o = 2 * i + 1) (hp : p + 2 = o) : a (2 ^ (k + 1) + o) =
    if a (2 ^ (k + 1) + p) > a (2 ^ k + i) then a (2 ^ (k + 1) + p) - a (2 ^ k + i)
    else a (2 ^ (k + 1) + p) + a (2 ^ k + i) := by
  have hk : 0 < 2 ^ k := by positivity
  have e : 2 ^ (k + 1) + o = 2 * (2 ^ k + i) + 1 := by rw [pow_succ]; omega
  have e2 : 2 ^ (k + 1) + p = 2 * (2 ^ k + i) - 1 := by rw [pow_succ]; omega
  rw [e2, e]
  exact a_odd _ (by positivity)

/-- Even offsets halve. -/
theorem evenAt (k i : ℕ) : a (2 ^ (k + 1) + 2 * i) = a (2 ^ k + i) := by
  rw [show 2 ^ (k + 1) + 2 * i = 2 * (2 ^ k + i) by rw [pow_succ]; ring, a_even]

/-- Family A: `a (2 ^ (2h+4) + 5) = 3 ^ h + 1`. -/
theorem famA (h : ℕ) : a (2 ^ (2 * h + 4) + 5) = 3 ^ h + 1 := by
  have x0 : 1 ≤ 3 ^ h := Nat.one_le_pow _ _ (by norm_num)
  have t4 : a (2 ^ (2 * h + 4) - 1) = 6 * 3 ^ h := by
    rw [show 2 * h + 4 = 2 * (h + 2) by ring, top_even _ (by omega),
      show h + 2 - 1 = h + 1 by omega, pow_succ]; ring
  have t3 : a (2 ^ (2 * h + 3) - 1) = 3 * 3 ^ h := by
    rw [show 2 * h + 3 = 2 * (h + 1) + 1 by ring, top_odd, pow_succ]; ring
  have t2 : a (2 ^ (2 * h + 2) - 1) = 2 * 3 ^ h := by
    rw [show 2 * h + 2 = 2 * (h + 1) by ring, top_even _ (by omega), Nat.add_sub_cancel]
  have p4 : a (2 ^ (2 * h + 4) + 1) = 6 * 3 ^ h - 1 := by rw [after_pow _ (by omega), t4]
  have p3 : a (2 ^ (2 * h + 3) + 1) = 3 * 3 ^ h - 1 := by rw [after_pow _ (by omega), t3]
  have p2 : a (2 ^ (2 * h + 2) + 1) = 2 * 3 ^ h - 1 := by rw [after_pow _ (by omega), t2]
  have q3 : a (2 ^ (2 * h + 4) + 3) = 3 * 3 ^ h := by
    have := stepAt (2 * h + 3) 1 3 1 rfl rfl
    rw [show 2 * h + 3 + 1 = 2 * h + 4 by ring, p4, p3, if_pos (by omega)] at this
    rw [this]; omega
  have q5 : a (2 ^ (2 * h + 4) + 5) = 3 ^ h + 1 := by
    have := stepAt (2 * h + 3) 2 5 3 rfl rfl
    have hh : a (2 ^ (2 * h + 3) + 2) = 2 * 3 ^ h - 1 := by
      rw [show 2 * h + 3 = (2 * h + 2) + 1 by ring, show (2 : ℕ) = 2 * 1 by rfl, evenAt]; exact p2
    rw [show 2 * h + 3 + 1 = 2 * h + 4 by ring, q3, hh, if_pos (by omega)] at this
    rw [this]; omega
  exact q5

/-- The offsets past `2 ^ (2h+6)` up to 19, in terms of `x = 3 ^ h`. -/
theorem famBC (h : ℕ) : a (2 ^ (2 * h + 6) + 15) = 3 * 3 ^ h - 2 ∧
    (1 ≤ h → a (2 ^ (2 * h + 6) + 19) = 2 * 3 ^ h + 1) := by
  have x0 : 1 ≤ 3 ^ h := Nat.one_le_pow _ _ (by norm_num)
  have t6 : a (2 ^ (2 * h + 6) - 1) = 18 * 3 ^ h := by
    rw [show 2 * h + 6 = 2 * (h + 3) by ring, top_even _ (by omega),
      show h + 3 - 1 = h + 2 by omega, pow_add]; ring
  have t5 : a (2 ^ (2 * h + 5) - 1) = 9 * 3 ^ h := by
    rw [show 2 * h + 5 = 2 * (h + 2) + 1 by ring, top_odd, pow_add]; ring
  have t4 : a (2 ^ (2 * h + 4) - 1) = 6 * 3 ^ h := by
    rw [show 2 * h + 4 = 2 * (h + 2) by ring, top_even _ (by omega),
      show h + 2 - 1 = h + 1 by omega, pow_succ]; ring
  have t3 : a (2 ^ (2 * h + 3) - 1) = 3 * 3 ^ h := by
    rw [show 2 * h + 3 = 2 * (h + 1) + 1 by ring, top_odd, pow_succ]; ring
  have t2 : a (2 ^ (2 * h + 2) - 1) = 2 * 3 ^ h := by
    rw [show 2 * h + 2 = 2 * (h + 1) by ring, top_even _ (by omega), Nat.add_sub_cancel]
  have p6 : a (2 ^ (2 * h + 6) + 1) = 18 * 3 ^ h - 1 := by rw [after_pow _ (by omega), t6]
  have p5 : a (2 ^ (2 * h + 5) + 1) = 9 * 3 ^ h - 1 := by rw [after_pow _ (by omega), t5]
  have p4 : a (2 ^ (2 * h + 4) + 1) = 6 * 3 ^ h - 1 := by rw [after_pow _ (by omega), t4]
  have p3 : a (2 ^ (2 * h + 3) + 1) = 3 * 3 ^ h - 1 := by rw [after_pow _ (by omega), t3]
  have p2 : a (2 ^ (2 * h + 2) + 1) = 2 * 3 ^ h - 1 := by rw [after_pow _ (by omega), t2]
  -- even level 2h+4
  have e3 : a (2 ^ (2 * h + 4) + 3) = 3 * 3 ^ h := by
    have := stepAt (2 * h + 3) 1 3 1 rfl rfl
    rw [show 2 * h + 3 + 1 = 2 * h + 4 by ring, p4, p3, if_pos (by omega)] at this
    rw [this]; omega
  -- odd level 2h+5
  have o3 : a (2 ^ (2 * h + 5) + 3) = 3 * 3 ^ h := by
    have := stepAt (2 * h + 4) 1 3 1 rfl rfl
    rw [show 2 * h + 4 + 1 = 2 * h + 5 by ring, p5, p4, if_pos (by omega)] at this
    rw [this]; omega
  have o5 : a (2 ^ (2 * h + 5) + 5) = 1 := by
    have := stepAt (2 * h + 4) 2 5 3 rfl rfl
    have hh : a (2 ^ (2 * h + 4) + 2) = 3 * 3 ^ h - 1 := by
      rw [show 2 * h + 4 = (2 * h + 3) + 1 by ring, show (2 : ℕ) = 2 * 1 by rfl, evenAt]; exact p3
    rw [show 2 * h + 4 + 1 = 2 * h + 5 by ring, o3, hh, if_pos (by omega)] at this
    rw [this]; omega
  have o7 : a (2 ^ (2 * h + 5) + 7) = 3 * 3 ^ h + 1 := by
    have := stepAt (2 * h + 4) 3 7 5 rfl rfl
    rw [show 2 * h + 4 + 1 = 2 * h + 5 by ring, o5, e3, if_neg (by omega)] at this
    rw [this]; omega
  have o9 : a (2 ^ (2 * h + 5) + 9) = 3 ^ h + 2 := by
    have := stepAt (2 * h + 4) 4 9 7 rfl rfl
    have hh : a (2 ^ (2 * h + 4) + 4) = 2 * 3 ^ h - 1 := by
      rw [show 2 * h + 4 = (2 * h + 3) + 1 by ring, show (4 : ℕ) = 2 * 2 by rfl, evenAt,
        show 2 * h + 3 = (2 * h + 2) + 1 by ring, show (2 : ℕ) = 2 * 1 by rfl, evenAt]; exact p2
    rw [show 2 * h + 4 + 1 = 2 * h + 5 by ring, o7, hh, if_pos (by omega)] at this
    rw [this]; omega
  -- even level 2h+6
  have halfQ (i : ℕ) : a (2 ^ (2 * h + 6) + 2 * i) = a (2 ^ (2 * h + 5) + i) := by
    rw [show 2 * h + 6 = (2 * h + 5) + 1 by ring, evenAt]
  have s3 : a (2 ^ (2 * h + 6) + 3) = 9 * 3 ^ h := by
    have := stepAt (2 * h + 5) 1 3 1 rfl rfl
    rw [show 2 * h + 5 + 1 = 2 * h + 6 by ring, p6, p5, if_pos (by omega)] at this
    rw [this]; omega
  have s5 : a (2 ^ (2 * h + 6) + 5) = 3 * 3 ^ h + 1 := by
    have := stepAt (2 * h + 5) 2 5 3 rfl rfl
    have hh : a (2 ^ (2 * h + 5) + 2) = 6 * 3 ^ h - 1 := by
      rw [show 2 * h + 5 = (2 * h + 4) + 1 by ring, show (2 : ℕ) = 2 * 1 by rfl, evenAt]; exact p4
    rw [show 2 * h + 5 + 1 = 2 * h + 6 by ring, s3, hh, if_pos (by omega)] at this
    rw [this]; omega
  have s7 : a (2 ^ (2 * h + 6) + 7) = 1 := by
    have := stepAt (2 * h + 5) 3 7 5 rfl rfl
    rw [show 2 * h + 5 + 1 = 2 * h + 6 by ring, s5, o3, if_pos (by omega)] at this
    rw [this]; omega
  have s9 : a (2 ^ (2 * h + 6) + 9) = 3 * 3 ^ h := by
    have := stepAt (2 * h + 5) 4 9 7 rfl rfl
    have hh : a (2 ^ (2 * h + 5) + 4) = 3 * 3 ^ h - 1 := by
      rw [show 2 * h + 5 = (2 * h + 4) + 1 by ring, show (4 : ℕ) = 2 * 2 by rfl, evenAt,
        show 2 * h + 4 = (2 * h + 3) + 1 by ring, show (2 : ℕ) = 2 * 1 by rfl, evenAt]; exact p3
    rw [show 2 * h + 5 + 1 = 2 * h + 6 by ring, s7, hh, if_neg (by omega)] at this
    rw [this]; omega
  have s11 : a (2 ^ (2 * h + 6) + 11) = 3 * 3 ^ h - 1 := by
    have := stepAt (2 * h + 5) 5 11 9 rfl rfl
    rw [show 2 * h + 5 + 1 = 2 * h + 6 by ring, s9, o5, if_pos (by omega)] at this
    rw [this]
  have s13 : a (2 ^ (2 * h + 6) + 13) = 6 * 3 ^ h - 1 := by
    have := stepAt (2 * h + 5) 6 13 11 rfl rfl
    have hh : a (2 ^ (2 * h + 5) + 6) = 3 * 3 ^ h := by
      rw [show 2 * h + 5 = (2 * h + 4) + 1 by ring, show (6 : ℕ) = 2 * 3 by rfl, evenAt]; exact e3
    rw [show 2 * h + 5 + 1 = 2 * h + 6 by ring, s11, hh, if_neg (by omega)] at this
    rw [this]; omega
  have s15 : a (2 ^ (2 * h + 6) + 15) = 3 * 3 ^ h - 2 := by
    have := stepAt (2 * h + 5) 7 15 13 rfl rfl
    rw [show 2 * h + 5 + 1 = 2 * h + 6 by ring, s13, o7, if_pos (by omega)] at this
    rw [this]; omega
  refine ⟨s15, fun hh1 => ?_⟩
  have x3 : 3 ≤ 3 ^ h := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ h := Nat.pow_le_pow_right (by norm_num) hh1
  have s17 : a (2 ^ (2 * h + 6) + 17) = 3 ^ h - 1 := by
    have := stepAt (2 * h + 5) 8 17 15 rfl rfl
    have hh : a (2 ^ (2 * h + 5) + 8) = 2 * 3 ^ h - 1 := by
      rw [show 2 * h + 5 = (2 * h + 4) + 1 by ring, show (8 : ℕ) = 2 * 4 by rfl, evenAt,
        show 2 * h + 4 = (2 * h + 3) + 1 by ring, show (4 : ℕ) = 2 * 2 by rfl, evenAt,
        show 2 * h + 3 = (2 * h + 2) + 1 by ring, show (2 : ℕ) = 2 * 1 by rfl, evenAt]; exact p2
    rw [show 2 * h + 5 + 1 = 2 * h + 6 by ring, s15, hh, if_pos (by omega)] at this
    rw [this]; omega
  have := stepAt (2 * h + 5) 9 19 17 rfl rfl
  rw [show 2 * h + 5 + 1 = 2 * h + 6 by ring, s17, o9, if_neg (by omega)] at this
  rw [this]; omega

def H1 : Prop := ∀ m : ℕ, 0 < m → Nat.Coprime m 105 → m % 3 = 1 → m % 2 = 1 →
  (∀ j : ℕ, m + 2 ≠ 3 ^ j) → (∀ j : ℕ, m ≠ 2 * 3 ^ j + 1) → ∃ n : ℕ, 0 < n ∧ a n = m

def H2 : Prop := ∀ m : ℕ, 0 < m → Nat.Coprime m 105 → m % 3 = 1 → m % 2 = 0 →
  (∀ j : ℕ, m ≠ 3 ^ j + 1) → ∃ n : ℕ, 0 < n ∧ a n = m

theorem main : H1 → H2 → OMA.R_OeisA109671_conjecture_R1_H2_R2.H1 := by
  intro h1 h2 m hm hc h3
  by_cases hA : ∃ j : ℕ, m = 3 ^ j + 1
  · obtain ⟨j, rfl⟩ := hA
    exact ⟨2 ^ (2 * j + 4) + 5, by positivity, famA j⟩
  by_cases hB : ∃ j : ℕ, m + 2 = 3 ^ j
  · obtain ⟨j, hj⟩ := hB
    rcases j with _ | j
    · simp at hj
    refine ⟨2 ^ (2 * j + 6) + 15, by positivity, ?_⟩
    rw [(famBC j).1]
    rw [pow_succ] at hj
    omega
  by_cases hC : ∃ j : ℕ, m = 2 * 3 ^ j + 1
  · obtain ⟨j, rfl⟩ := hC
    rcases j with _ | j
    · simp at h3
    exact ⟨2 ^ (2 * (j + 1) + 6) + 19, by positivity, (famBC (j + 1)).2 (by omega)⟩
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · exact h2 m hm hc h3 h (fun j hj => hA ⟨j, hj⟩)
  · exact h1 m hm hc h3 h (fun j hj => hB ⟨j, hj⟩) (fun j hj => hC ⟨j, hj⟩)

end OMA.R_OeisA109671_conjecture_R1_H2_R2_H1_R1
