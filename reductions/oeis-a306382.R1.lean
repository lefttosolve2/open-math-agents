import OMAStatements.S_oeis_a306382

-- Reduction oeis-a306382.R1 of A306382: the 49 listed numbers are exactly the exceptions
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A306382: two bounded searches and a ternary quadratic form with congruence conditions

A positive integer `n` is *represented* when `n = Pen x + Pen y + 2 * Pen z`.

* `H1`: none of the 49 listed numbers is represented with `x, y, z < 51`. A bounded search.
* `H2`: every positive `n ≤ 3793` outside the list is represented. A bounded search.
* `H3`: for every `n > 3793` the number `24 n + 4` is `a^2 + b^2 + 2 c^2` with each of `a, b, c`
  equal to `1` or congruent to `5` modulo `6`. This is the open rest, stated for the quadratic
  form.

The reduction proves the rest:
* `Pen` is large beyond `50`: `Pen x ≤ 3793` forces `x < 51`, so a representation of a listed
  number only uses `x, y, z < 51` and `H1` is a complete search;
* completing the square: `24 * Pen x + 1 = (6 x - 1)^2` for `x ≥ 1` and `24 * Pen 0 + 1 = 1^2`,
  so every `a` that is `1` or `≡ 5 (mod 6)` has `a^2 = 24 * Pen x + 1` for some `x`, and a
  solution of `H3` gives `24 n + 4 = 24 (Pen x + Pen y + 2 Pen z) + 4`;
* the two inclusions of the set equality are assembled from these.
-/

namespace OMA.R_oeis_a306382_R1

open OMA.S_oeis_a306382

/-- No listed number is represented with `x, y, z < 51`. -/
def H1 : Prop :=
  ∀ n ∈ ([9, 18, 21, 28, 31, 39, 43, 55, 69, 74, 89, 90, 98, 109, 111, 113, 134, 135, 144, 193,
      202, 214, 230, 243, 260, 265, 273, 275, 310, 510, 553, 698, 699, 749, 773, 780, 865,
      878, 945, 965, 1219, 1398, 1413, 2153, 2168, 2335, 2828, 3178, 3793] : List ℕ),
    ∀ x y z : ℕ, x < 51 → y < 51 → z < 51 → n ≠ Pen x + Pen y + 2 * Pen z

/-- Every positive `n ≤ 3793` outside the list is represented. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 3793 → n ∉ ([9, 18, 21, 28, 31, 39, 43, 55, 69, 74, 89, 90, 98, 109, 111, 113, 134, 135, 144, 193,
      202, 214, 230, 243, 260, 265, 273, 275, 310, 510, 553, 698, 699, 749, 773, 780, 865,
      878, 945, 965, 1219, 1398, 1413, 2153, 2168, 2335, 2828, 3178, 3793] : List ℕ) →
    ∃ x y z : ℕ, n = Pen x + Pen y + 2 * Pen z

/-- For `n > 3793`, `24 n + 4 = a^2 + b^2 + 2 c^2` with `a, b, c` each `1` or `≡ 5 (mod 6)`. -/
def H3 : Prop :=
  ∀ n : ℕ, 3793 < n → ∃ a b c : ℕ, (a = 1 ∨ a % 6 = 5) ∧ (b = 1 ∨ b % 6 = 5) ∧
    (c = 1 ∨ c % 6 = 5) ∧ a ^ 2 + b ^ 2 + 2 * c ^ 2 = 24 * n + 4

lemma mem_iff (n : ℕ) :
    n ∈ ({9, 18, 21, 28, 31, 39, 43, 55, 69, 74, 89, 90, 98, 109, 111, 113, 134, 135, 144, 193,
      202, 214, 230, 243, 260, 265, 273, 275, 310, 510, 553, 698, 699, 749, 773, 780, 865,
      878, 945, 965, 1219, 1398, 1413, 2153, 2168, 2335, 2828, 3178, 3793} : Set ℕ) ↔
    n ∈ ([9, 18, 21, 28, 31, 39, 43, 55, 69, 74, 89, 90, 98, 109, 111, 113, 134, 135, 144, 193,
      202, 214, 230, 243, 260, 265, 273, 275, 310, 510, 553, 698, 699, 749, 773, 780, 865,
      878, 945, 965, 1219, 1398, 1413, 2153, 2168, 2335, 2828, 3178, 3793] : List ℕ) := by
  simp

lemma list_bounds : ∀ n ∈ ([9, 18, 21, 28, 31, 39, 43, 55, 69, 74, 89, 90, 98, 109, 111, 113, 134, 135, 144, 193,
      202, 214, 230, 243, 260, 265, 273, 275, 310, 510, 553, 698, 699, 749, 773, 780, 865,
      878, 945, 965, 1219, 1398, 1413, 2153, 2168, 2335, 2828, 3178, 3793] : List ℕ), 0 < n ∧ n ≤ 3793 := by
  decide

/-- `Pen x ≤ 3793` forces `x < 51`. -/
lemma pen_bound (x : ℕ) (h : Pen x ≤ 3793) : x < 51 := by
  by_contra hx
  have hx' : 51 ≤ x := by omega
  have h1 : 51 * 152 ≤ x * (3 * x - 1) := Nat.mul_le_mul hx' (by omega)
  have h2 : 51 * 152 / 2 ≤ x * (3 * x - 1) / 2 := Nat.div_le_div_right h1
  unfold Pen at h
  norm_num at h2
  omega

/-- `x (3 x - 1)` is even. -/
lemma two_pen (x : ℕ) : 2 * Pen x = x * (3 * x - 1) := by
  unfold Pen
  apply Nat.mul_div_cancel'
  rcases Nat.even_or_odd x with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · exact Dvd.dvd.mul_right ⟨s, by ring⟩ _
  · exact Dvd.dvd.mul_left ⟨3 * s + 1, by omega⟩ _

/-- Completing the square: `24 * Pen x + 1 = (6 x - 1)^2`, with `x = 0` giving `1`. -/
lemma sq_form (a : ℕ) (h : a = 1 ∨ a % 6 = 5) : ∃ x : ℕ, a ^ 2 = 24 * Pen x + 1 := by
  rcases h with rfl | h
  · exact ⟨0, by simp [Pen]⟩
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, a = 6 * t + 5 := ⟨a / 6, by omega⟩
    refine ⟨t + 1, ?_⟩
    have h2 := two_pen (t + 1)
    have e : 3 * (t + 1) - 1 = 3 * t + 2 := by omega
    rw [e] at h2
    have h24 : 24 * Pen (t + 1) = 12 * ((t + 1) * (3 * t + 2)) := by
      rw [← h2]
      ring
    rw [h24]
    ring

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a306382.main := by
  intro h1 h2 h3
  ext n
  refine Iff.trans ?_ (mem_iff n).symm
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hpos, hnot⟩
    by_contra hmem
    apply hnot
    by_cases hle : n ≤ 3793
    · exact h2 n hpos hle hmem
    · obtain ⟨a, b, c, ha, hb, hc, h⟩ := h3 n (by omega)
      obtain ⟨x, hx⟩ := sq_form a ha
      obtain ⟨y, hy⟩ := sq_form b hb
      obtain ⟨z, hz⟩ := sq_form c hc
      refine ⟨x, y, z, ?_⟩
      rw [hx, hy, hz] at h
      omega
  · intro hmem
    obtain ⟨hpos, hle⟩ := list_bounds n hmem
    refine ⟨hpos, ?_⟩
    rintro ⟨x, y, z, hxyz⟩
    exact h1 n hmem x y z (pen_bound x (by omega)) (pen_bound y (by omega))
      (pen_bound z (by omega)) hxyz

end OMA.R_oeis_a306382_R1
