import OMAReductions.R_OeisA160324_conjecture3_R1
import Mathlib

/-!
Step `OeisA160324.conjecture3.R1.H1`: every `0 < k ≤ 100` is a value `a n` with `n ≤ 20000`.

`a n` counts the triples `(x, y, z)` with `x ^ 2 + pentagonal y + hexagonal z = n`. All such triples
have coordinates below `150` when `n ≤ 20000`, so `a n` is the coefficient `c n` of `X ^ n` in the
product of the three generating polynomials (`a_eq`). Evaluating the polynomials at `W = 2 ^ 22`,
larger than every coefficient, turns the product into one integer `T` whose base `W` digits are
the coefficients (`c_eq`), so each value is read off by a division and a remainder.
-/

namespace OMA.A160324

open Finset OeisA160324

/-- The base: larger than the number `150 ^ 3` of triples. -/
def W : ℕ := 2 ^ 22

/-- The value represented by a triple. -/
def g (t : ℕ × ℕ × ℕ) : ℕ := t.1 ^ 2 + pentagonal t.2.1 + hexagonal t.2.2

/-- All triples with coordinates below `150`. -/
def S : Finset (ℕ × ℕ × ℕ) := range 150 ×ˢ range 150 ×ˢ range 150

/-- The number of triples in `S` representing `m`. -/
def c (m : ℕ) : ℕ := (S.filter fun t => g t = m).card

/-- The product of the three generating polynomials at `W`. -/
def T : ℕ :=
  (∑ x ∈ range 150, W ^ x ^ 2) * (∑ y ∈ range 150, W ^ pentagonal y) *
    (∑ z ∈ range 150, W ^ hexagonal z)

/-- `wit k` is the least `n` with `a n = k`, for `1 ≤ k ≤ 100`. -/
def wit (k : ℕ) : ℕ := [0, 0, 9, 1, 6, 16, 36, 50, 37, 66, 82, 167, 121, 162, 236, 226, 276, 302, 446, 478, 532, 457, 586, 677, 521, 666, 852, 976, 877, 1006, 1046, 1277, 1381, 1857, 1556, 1507, 1657, 1832, 1732, 2336, 2299, 2007, 2677, 2326, 2117, 2591, 2502, 2516, 2592, 3106, 3557, 3152, 3971, 3652, 4301, 3421, 4527, 3547, 4917, 4686, 4111, 4587, 4496, 5427, 5461, 6407, 5329, 6571, 6956, 5966, 6802, 6037, 7166, 7012, 6841, 8342, 6641, 7607, 8816, 8507, 9812, 8321, 8332, 10377, 9697, 10736, 10412, 9376, 10041, 10362, 10687, 12056, 10271, 9922, 9816, 12427, 12512, 12771, 10986, 11737, 14696].getD k 0

theorem digit (c : ℕ → ℕ) (W : ℕ) (hc : ∀ m, c m < W) (D n : ℕ) (hz : ∀ m, D ≤ m → c m = 0) :
    (∑ m ∈ range D, c m * W ^ m) / W ^ n % W = c n := by
  have hW : 0 < W := (Nat.zero_le _).trans_lt (hc 0)
  have lt : ∀ D, ∑ m ∈ range D, c m * W ^ m < W ^ D := by
    intro D
    induction D with
    | zero => simp
    | succ D ih =>
      rw [sum_range_succ, pow_succ]
      have h1 : (c D + 1) * W ^ D ≤ W * W ^ D := Nat.mul_le_mul_right _ (hc D)
      nlinarith
  rcases lt_or_ge n D with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, D = n + (k + 1) := ⟨D - n - 1, by omega⟩
    have e : ∑ j ∈ range (k + 1), c (n + j) * W ^ (n + j) =
        W ^ n * (c n + W * ∑ j ∈ range k, c (n + (j + 1)) * W ^ j) := by
      rw [sum_range_succ', mul_add, mul_sum, mul_sum, add_comm]
      congr 1
      · simp [mul_comm]
      · exact sum_congr rfl fun j _ => by ring
    rw [sum_range_add, e, Nat.add_mul_div_left _ _ (pow_pos hW n), Nat.div_eq_of_lt (lt n),
      zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc n)]
  · rw [Nat.div_eq_of_lt ((lt D).trans_le (Nat.pow_le_pow_right hW h)), Nat.zero_mod, hz n h]

theorem T_eq : T = ∑ t ∈ S, W ^ g t := by
  simp only [T, S, g, sum_product, pow_add, sum_mul, mul_sum]

theorem fiber : ∑ t ∈ S, W ^ g t = ∑ m ∈ range (S.sup g + 1), c m * W ^ m := by
  rw [← sum_fiberwise_of_maps_to (g := g) (t := range (S.sup g + 1))
    fun t ht => mem_range.2 (Nat.lt_succ_of_le (le_sup ht))]
  refine sum_congr rfl fun m _ => ?_
  rw [c, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun t ht => by rw [(mem_filter.1 ht).2]

theorem c_lt (m : ℕ) : c m < W :=
  (card_filter_le _ _).trans_lt (by simp [S, W])

theorem c_zero (m : ℕ) (h : S.sup g + 1 ≤ m) : c m = 0 :=
  card_eq_zero.2 (filter_eq_empty_iff.2 fun t ht e => by
    have := le_sup (f := g) ht
    omega)

theorem c_eq (m : ℕ) : T / W ^ m % W = c m := by
  rw [T_eq, fiber]
  exact digit c W c_lt _ m c_zero

theorem sq_le_poly (k y : ℕ) (hk : 4 ≤ k) : y ^ 2 ≤ polygonalNumber k y := by
  unfold polygonalNumber
  have h2 : 2 * (y * (y - 1) / 2) = y * (y - 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.1 (Nat.even_mul_pred_self y))
  have h3 : 2 * (y * (y - 1) / 2) ≤ (k - 2) * (y * (y - 1) / 2) :=
    Nat.mul_le_mul_right _ (by omega)
  rcases y with _ | y
  · simp
  · simp only [Nat.add_sub_cancel] at h2 h3 ⊢
    nlinarith

theorem a_eq (n : ℕ) (hn : n ≤ 20000) : a n = c n := by
  have hb : n.sqrt + 2 ≤ 150 := by
    have := Nat.sqrt_lt'.2 (show n < 142 ^ 2 by omega)
    omega
  have e : a n = ((range (n.sqrt + 2) ×ˢ range (n.sqrt + 2) ×ˢ range (n.sqrt + 2)).filter
      fun t => g t = n).card := by
    simp only [a, g, card_filter, sum_product]
  rw [e, c]
  congr 1
  ext ⟨x, y, z⟩
  simp only [S, g, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨⟨hx, hy, hz⟩, h⟩
    exact ⟨⟨by omega, by omega, by omega⟩, h⟩
  · rintro ⟨-, h⟩
    have hy := sq_le_poly 5 y (by norm_num)
    have hz := sq_le_poly 6 z (by norm_num)
    have bound : ∀ w : ℕ, w ^ 2 ≤ n → w < n.sqrt + 2 := fun w hw => by
      have := Nat.le_sqrt'.2 hw
      omega
    simp only [pentagonal, hexagonal] at h
    exact ⟨⟨bound x (by omega), bound y (by omega), bound z (by omega)⟩, h⟩

set_option maxRecDepth 100000 in
theorem comp : ∀ k < 101, 0 < k → wit k ≤ 20000 ∧ T / W ^ wit k % W = k := by decide +kernel

end OMA.A160324

theorem OMA.solution : OMA.R_OeisA160324_conjecture3_R1.H1 := by
  intro k hk hk'
  have h := OMA.A160324.comp k (by omega) hk
  exact ⟨_, h.1, by rw [OMA.A160324.a_eq _ h.1, ← OMA.A160324.c_eq, h.2]⟩
