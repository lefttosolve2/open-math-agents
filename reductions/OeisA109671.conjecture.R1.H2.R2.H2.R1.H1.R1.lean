import OMAReductions.R_OeisA109671_conjecture_R1_H2_R2_H2_R1
import Mathlib

/-!
Reduction of step OeisA109671.conjecture.R1.H2.R2.H2.R1.H1: every odd m > 0 coprime to 105 with
m ≡ 2 (mod 3), m + 1 neither 3^j nor 2 * 3^j, is a value a(n), n > 0, of A109671.

main proves the family m = 3^h + 2 (odd, ≡ 2 mod 3): a(2^(2h+5) + 9) = 3^h + 2, by following
the odd steps a(2n+1) = a(2n-1) ∓ a(n) from the top values a(2^k - 1) and a(2^k + 1) =
a(2^k - 1) - 1 (top_odd, top_even, after_pow of the parent). The rest, split by m mod 4, is H1, H2.

* H1: as the step, with m ≡ 1 (mod 4) and m ≠ 3^j + 2: m occurs.
* H2: as the step, with m ≡ 3 (mod 4) and m ≠ 3^j + 2: m occurs.
Tested range: every m ≤ 14731 with 3 ∤ m occurs among a(1..2^30) (compute/a109671.c on the
research branch oma/OeisA109671.conjecture.R1.H2-research), the same range as the step itself.
The closed form was checked against the table for every index up to 2^24.
-/

-- Reduction OeisA109671.conjecture.R1.H2.R2.H2.R1.H1.R1 of step OeisA109671.conjecture.R1.H2.R2.H2.R1.H1
-- Proves the family 3^h + 2; the rest, split by m mod 4, are H1, H2.

namespace OMA.R_OeisA109671_conjecture_R1_H2_R2_H2_R1_H1_R1

open OeisA109671
open A109671R2 (a_even a_odd)
open OMA.R_OeisA109671_conjecture_R1_H2_R2_H2_R1 (top_odd top_even after_pow)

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

/-- Family: `a (2 ^ (2h+5) + 9) = 3 ^ h + 2`. -/
theorem famD (h : ℕ) : a (2 ^ (2 * h + 5) + 9) = 3 ^ h + 2 := by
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
  exact o9

def H1 : Prop := ∀ m : ℕ, 0 < m → Nat.Coprime m 105 → m % 3 = 2 → m % 4 = 1 →
  (∀ j : ℕ, m + 1 ≠ 3 ^ j) → (∀ j : ℕ, m + 1 ≠ 2 * 3 ^ j) → (∀ j : ℕ, m ≠ 3 ^ j + 2) →
  ∃ n : ℕ, 0 < n ∧ a n = m

def H2 : Prop := ∀ m : ℕ, 0 < m → Nat.Coprime m 105 → m % 3 = 2 → m % 4 = 3 →
  (∀ j : ℕ, m + 1 ≠ 3 ^ j) → (∀ j : ℕ, m + 1 ≠ 2 * 3 ^ j) → (∀ j : ℕ, m ≠ 3 ^ j + 2) →
  ∃ n : ℕ, 0 < n ∧ a n = m

theorem main : H1 → H2 → OMA.R_OeisA109671_conjecture_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 m hm hc h3 hodd hA hB
  by_cases hD : ∃ j : ℕ, m = 3 ^ j + 2
  · obtain ⟨j, rfl⟩ := hD
    exact ⟨2 ^ (2 * j + 5) + 9, by positivity, famD j⟩
  have h4 : m % 4 = 1 ∨ m % 4 = 3 := by omega
  rcases h4 with h | h
  · exact h1 m hm hc h3 h hA hB (fun j hj => hD ⟨j, hj⟩)
  · exact h2 m hm hc h3 h hA hB (fun j hj => hD ⟨j, hj⟩)

end OMA.R_OeisA109671_conjecture_R1_H2_R2_H2_R1_H1_R1
