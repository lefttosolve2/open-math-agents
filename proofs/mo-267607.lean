import OMAStatements.S_mo_267607
import Mathlib

open OMA.S_mo_267607

lemma quartic_bound (x y : ℝ) : 2 * x^2 * y^2 ≤ x^4 + y^4 := by
  nlinarith [sq_nonneg (x^2 - y^2)]

lemma positivity_iff (lam : ℝ) : (∀ x y, 0 ≤ V lam x y) ↔ lam ≤ 2 := by
  constructor
  · intro h
    have hh := h 1 1
    dsimp [V] at hh
    linarith
  · intro h x y
    dsimp [V]
    have hp : 0 ≤ x^2 * y^2 := mul_nonneg (sq_nonneg x) (sq_nonneg y)
    have hmul : lam * (x^2 * y^2) ≤ 2 * (x^2 * y^2) := by
      nlinarith
    nlinarith [quartic_bound x y]

lemma unbounded_above (lam : ℝ) (hl : 2 < lam) : ∀ M : ℝ, ∃ x y, V lam x y < M := by
  intro M
  let q : ℝ := (-M) / (lam - 2)
  obtain ⟨n : ℕ, hn⟩ := exists_nat_gt (max q 1)
  have hn1 : (1 : ℝ) < n := lt_of_le_of_lt (le_max_right q 1) hn
  have hnq : q < n := lt_of_le_of_lt (le_max_left q 1) hn
  have hnnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn4 : q < (n : ℝ)^4 := by
    have hpow : (n : ℝ) ≤ (n : ℝ)^4 := by nlinarith [sq_nonneg ((n : ℝ)^2 - 1)]
    linarith
  refine ⟨n, n, ?_⟩
  dsimp [V]
  have hp : 0 < lam - 2 := by linarith
  have hmul : -M < (lam - 2) * (n : ℝ)^4 := by
    have := (div_lt_iff₀ hp).mp hn4
    linarith
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_267607.main := by
  intro lam
  exact ⟨positivity_iff lam, unbounded_above lam⟩
