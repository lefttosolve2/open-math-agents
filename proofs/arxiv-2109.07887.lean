import OMAStatements.S_arxiv_2109_07887
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_07887.main := by
  intro V _ _ J R complex skew₁ skew₂ bianchi kähler₁ kähler₂
  -- key identity: R x (J x) y (J y) = R x y x y + R x (J y) x (J y)
  have key : ∀ x y, R x (J x) y (J y) = R x y x y + R x (J y) x (J y) := by
    intro x y
    have h1 := bianchi x (J x) y (J y)
    have h2 := kähler₂ y x x y
    have h3 := skew₁ y x x y
    have h4 := kähler₁ y (J x) x (J y)
    rw [complex x] at h4
    simp only [map_neg, LinearMap.neg_apply] at h4
    have h5 := skew₁ (J x) y x (J y)
    have h6 := skew₁ (J y) x x (J y)
    linarith
  -- degenerate case
  have deg : ∀ x (a : ℝ) z w, R x (a • x) z w = 0 := by
    intro x a z w
    have h1 := skew₁ x x z w
    have h2 : R x x z w = 0 := by linarith
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, h2, mul_zero]
  -- J x is never a real multiple of x
  have Jne : ∀ x, x ≠ 0 → ¬ ∃ c : ℝ, J x = c • x := by
    intro x hx ⟨c, hc⟩
    have h1 := complex x
    rw [hc, map_smul, hc, smul_smul] at h1
    have h2 : (c * c + 1) • x = 0 := by
      rw [add_smul, one_smul, h1]
      simp
    rcases smul_eq_zero.mp h2 with h | h
    · nlinarith [mul_self_nonneg c]
    · exact hx h
  have nonpos : (∀ x y, x ≠ 0 → (¬ ∃ a : ℝ, y = a • x) → R x y x y ≤ 0) →
      ∀ x v, x ≠ 0 → R x v x v ≤ 0 := by
    intro hsec x v hx
    by_cases hv : ∃ a : ℝ, v = a • x
    · obtain ⟨a, rfl⟩ := hv
      exact (deg x a x (a • x)).le
    · exact hsec x v hx hv
  refine ⟨?_, ?_⟩
  · intro hsec x y hx hy
    have h1 := nonpos hsec x y hx
    have h2 := nonpos hsec x (J y) hx
    rw [key]
    linarith
  · intro hsec x y hx hy
    have hsec' : ∀ x y, x ≠ 0 → (¬ ∃ a : ℝ, y = a • x) → R x y x y ≤ 0 :=
      fun x y hx h => (hsec x y hx h).le
    rw [key]
    by_cases hv : ∃ a : ℝ, y = a • x
    · obtain ⟨a, rfl⟩ := hv
      have ha : a ≠ 0 := by
        rintro rfl
        exact hy (zero_smul _ _)
      have h1 := deg x a x (a • x)
      have h2 : R x (J (a • x)) x (J (a • x)) < 0 := by
        apply hsec x _ hx
        rintro ⟨b, hb⟩
        apply Jne x hx
        refine ⟨a⁻¹ * b, ?_⟩
        rw [map_smul] at hb
        rw [← smul_smul, ← hb, inv_smul_smul₀ ha]
      linarith
    · have h1 := hsec x y hx hv
      have h2 := nonpos hsec' x (J y) hx
      linarith
