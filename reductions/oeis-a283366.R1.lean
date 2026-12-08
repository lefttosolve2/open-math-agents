import OMAStatements.S_oeis_a283366

-- Reduction oeis-a283366.R1 of A283366: Number of ways to write 2*n + 1 as x^2 + y^2 + 2*z^2 with x,y,z integers such that 2*x + y + z is a square or a power of two.
-- Credit: @perturbedmuffin
-- Idea: a(n) counts the "good" triples (x^2 + y^2 + 2z^2 = 2n+1 and 2x+y+z a square or a power of 2) in
-- the box [-B, B]^3, B = 2n+1. Every solution of x^2 + y^2 + 2z^2 = 2n+1 already lies in that box
-- (|x| <= x^2 <= B), so main turns witnesses into bounds on a(n): two distinct good triples give
-- a(n) >= 2, and a unique good triple gives a(n) = 1. That splits the conjecture into
--   H1 (finite): every n <= 15881 outside the 13 listed values has two distinct good triples;
--   H2 (finite): each of the 13 listed n has exactly one good triple;
--   H3 (open core, Sun): every n > 15881 has two distinct good triples, i.e. a(n) >= 2.
-- An exhaustive count over all (x, y, z) for n <= 16000 confirms H1 and H2: a(n) > 0 throughout and
-- a(n) = 1 exactly at 19, 32, 47, 115, 200, 974, 1271, 2240, 2549, 3185, 4865, 9254, 15881.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a283366_R1
open OMA.S_oeis_a283366

private theorem abs_le_sq (x : ℤ) : |x| ≤ x ^ 2 := by
  rcases eq_or_ne x 0 with h | h
  · simp [h]
  · have h1 : 1 ≤ |x| := Int.one_le_abs h
    have h2 : |x| * 1 ≤ |x| * |x| := mul_le_mul_of_nonneg_left h1 (abs_nonneg x)
    calc |x| = |x| * 1 := (mul_one _).symm
      _ ≤ |x| * |x| := h2
      _ = x ^ 2 := by rw [← sq, sq_abs]

/-- Every solution of `x^2 + y^2 + 2 z^2 = 2n + 1` lies in the box used by `a`. -/
private theorem mem_box {n : ℕ} {x y z : ℤ} (h : x ^ 2 + y ^ 2 + 2 * z ^ 2 = 2 * n + 1) :
    (x, y, z) ∈ Finset.Icc (-((2 * n + 1 : ℕ) : ℤ)) ((2 * n + 1 : ℕ) : ℤ) ×ˢ
        Finset.Icc (-((2 * n + 1 : ℕ) : ℤ)) ((2 * n + 1 : ℕ) : ℤ) ×ˢ
          Finset.Icc (-((2 * n + 1 : ℕ) : ℤ)) ((2 * n + 1 : ℕ) : ℤ) := by
  have hx := abs_le_sq x
  have hy := abs_le_sq y
  have hz := abs_le_sq z
  have hx2 := sq_nonneg x
  have hy2 := sq_nonneg y
  have hz2 := sq_nonneg z
  have bx : |x| ≤ 2 * (n : ℤ) + 1 := by linarith
  have by' : |y| ≤ 2 * (n : ℤ) + 1 := by linarith
  have bz : |z| ≤ 2 * (n : ℤ) + 1 := by linarith
  rw [abs_le] at bx by' bz
  simp only [Finset.mem_product, Finset.mem_Icc]
  push_cast
  exact ⟨⟨bx.1, bx.2⟩, ⟨by'.1, by'.2⟩, ⟨bz.1, bz.2⟩⟩

open Classical in
/-- Two distinct good triples give `2 ≤ a n`. -/
private theorem two_le_a {n : ℕ} {x₁ y₁ z₁ x₂ y₂ z₂ : ℤ} (hne : (x₁, y₁, z₁) ≠ (x₂, y₂, z₂))
    (h₁ : x₁ ^ 2 + y₁ ^ 2 + 2 * z₁ ^ 2 = 2 * n + 1 ∧
      (IsSquare (2 * x₁ + y₁ + z₁) ∨ ∃ j : ℕ, 2 * x₁ + y₁ + z₁ = 2 ^ j))
    (h₂ : x₂ ^ 2 + y₂ ^ 2 + 2 * z₂ ^ 2 = 2 * n + 1 ∧
      (IsSquare (2 * x₂ + y₂ + z₂) ∨ ∃ j : ℕ, 2 * x₂ + y₂ + z₂ = 2 ^ j)) :
    2 ≤ a n := by
  unfold a
  dsimp only
  refine (Finset.card_pair hne).symm.le.trans (Finset.card_le_card ?_)
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · rw [Finset.mem_filter]
    exact ⟨mem_box h₁.1, h₁⟩
  · rw [Finset.mem_filter]
    exact ⟨mem_box h₂.1, h₂⟩

open Classical in
/-- A unique good triple gives `a n = 1`. -/
private theorem a_eq_one {n : ℕ} {x₀ y₀ z₀ : ℤ}
    (h : ∀ x y z : ℤ, (x ^ 2 + y ^ 2 + 2 * z ^ 2 = 2 * n + 1 ∧
      (IsSquare (2 * x + y + z) ∨ ∃ j : ℕ, 2 * x + y + z = 2 ^ j)) ↔ (x, y, z) = (x₀, y₀, z₀)) :
    a n = 1 := by
  unfold a
  dsimp only
  rw [Finset.card_eq_one]
  refine ⟨(x₀, y₀, z₀), ?_⟩
  ext ⟨x, y, z⟩
  rw [Finset.mem_singleton]
  constructor
  · intro ht
    rw [Finset.mem_filter] at ht
    exact (h x y z).mp ht.2
  · intro ht
    rw [Finset.mem_filter]
    exact ⟨mem_box ((h x y z).mpr ht).1, (h x y z).mpr ht⟩

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 15881 →
    n ∉ ({19, 32, 47, 115, 200, 974, 1271, 2240, 2549, 3185, 4865, 9254, 15881} : Finset ℕ) →
    ∃ x₁ y₁ z₁ x₂ y₂ z₂ : ℤ, (x₁, y₁, z₁) ≠ (x₂, y₂, z₂) ∧
      (x₁ ^ 2 + y₁ ^ 2 + 2 * z₁ ^ 2 = 2 * n + 1 ∧
        (IsSquare (2 * x₁ + y₁ + z₁) ∨ ∃ j : ℕ, 2 * x₁ + y₁ + z₁ = 2 ^ j)) ∧
      (x₂ ^ 2 + y₂ ^ 2 + 2 * z₂ ^ 2 = 2 * n + 1 ∧
        (IsSquare (2 * x₂ + y₂ + z₂) ∨ ∃ j : ℕ, 2 * x₂ + y₂ + z₂ = 2 ^ j))

def H2 : Prop :=
  ∀ n ∈ ({19, 32, 47, 115, 200, 974, 1271, 2240, 2549, 3185, 4865, 9254, 15881} : Finset ℕ),
    ∃ x₀ y₀ z₀ : ℤ, ∀ x y z : ℤ,
      (x ^ 2 + y ^ 2 + 2 * z ^ 2 = 2 * n + 1 ∧
        (IsSquare (2 * x + y + z) ∨ ∃ j : ℕ, 2 * x + y + z = 2 ^ j)) ↔ (x, y, z) = (x₀, y₀, z₀)

def H3 : Prop :=
  ∀ n : ℕ, 15881 < n →
    ∃ x₁ y₁ z₁ x₂ y₂ z₂ : ℤ, (x₁, y₁, z₁) ≠ (x₂, y₂, z₂) ∧
      (x₁ ^ 2 + y₁ ^ 2 + 2 * z₁ ^ 2 = 2 * n + 1 ∧
        (IsSquare (2 * x₁ + y₁ + z₁) ∨ ∃ j : ℕ, 2 * x₁ + y₁ + z₁ = 2 ^ j)) ∧
      (x₂ ^ 2 + y₂ ^ 2 + 2 * z₂ ^ 2 = 2 * n + 1 ∧
        (IsSquare (2 * x₂ + y₂ + z₂) ∨ ∃ j : ℕ, 2 * x₂ + y₂ + z₂ = 2 ^ j))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a283366.main := by
  intro h1 h2 h3
  have key : ∀ n : ℕ,
      n ∉ ({19, 32, 47, 115, 200, 974, 1271, 2240, 2549, 3185, 4865, 9254, 15881} : Finset ℕ) →
      2 ≤ a n := by
    intro n hn
    by_cases hN : n ≤ 15881
    · obtain ⟨x₁, y₁, z₁, x₂, y₂, z₂, hne, g₁, g₂⟩ := h1 n hN hn
      exact two_le_a hne g₁ g₂
    · obtain ⟨x₁, y₁, z₁, x₂, y₂, z₂, hne, g₁, g₂⟩ := h3 n (by omega)
      exact two_le_a hne g₁ g₂
  have one : ∀ n : ℕ,
      n ∈ ({19, 32, 47, 115, 200, 974, 1271, 2240, 2549, 3185, 4865, 9254, 15881} : Finset ℕ) →
      a n = 1 := by
    intro n hn
    obtain ⟨x₀, y₀, z₀, h⟩ := h2 n hn
    exact a_eq_one h
  refine ⟨fun n => ?_, fun n => ⟨fun h => ?_, one n⟩⟩
  · by_cases hn : n ∈ ({19, 32, 47, 115, 200, 974, 1271, 2240, 2549, 3185, 4865, 9254, 15881} :
        Finset ℕ)
    · rw [one n hn]
      exact Nat.one_pos
    · exact lt_of_lt_of_le (by norm_num) (key n hn)
  · by_contra hn
    have := key n hn
    omega

end OMA.R_oeis_a283366_R1
