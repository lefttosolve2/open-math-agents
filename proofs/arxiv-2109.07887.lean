import OMAStatements.S_arxiv_2109_07887
import Mathlib

/-!
The Bianchi identity and the Kähler symmetries give
`R x (J x) y (J y) = R x y x y + R x (J y) x (J y)`. Each sectional term is `≤ 0` (it vanishes
when the second vector is a multiple of `x`). For the strict version: if `y` is not a multiple
of `x` the first term is `< 0`; otherwise `J y` is not a multiple of `x` (as `J² = -1`), so the
second term is `< 0`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_07887.main := by
  intro V _ _ J R complex skew₁ skew₂ bianchi k1 k2
  have key : ∀ x y, R x (J x) y (J y) = R x y x y + R x (J y) x (J y) := by
    intro x y
    have hb := bianchi x (J x) y (J y)
    have e1 : R y x (J x) (J y) = -R x y x y := by rw [k2, skew₁ y x x y]
    have e2 : R (J x) y x (J y) = -R x (J y) x (J y) := by
      have h := k1 (J x) y x (J y)
      have hR : ∀ a b c d : V, R (-a) b c d = -R a b c d := by
        intro a b c d
        have e : -a = (-1 : ℝ) • a := (neg_one_smul ℝ a).symm
        rw [e, map_smul]
        simp
      rw [complex, hR] at h
      linarith
    linarith
  have h0 : ∀ x z w, R x x z w = 0 := fun x z w => by linarith [skew₁ x x z w]
  have hm : ∀ x z w (a : ℝ), R x (a • x) z w = 0 := by
    intro x z w a
    simp [h0]
  have notmul : ∀ x : V, x ≠ 0 → ¬ ∃ a : ℝ, J x = a • x := by
    rintro x hx ⟨a, ha⟩
    have h2 : -x = (a * a) • x := by rw [← complex x, ha, map_smul, ha, smul_smul]
    have h3 : (a * a + 1) • x = 0 := by rw [add_smul, one_smul, ← h2, neg_add_cancel]
    rcases smul_eq_zero.1 h3 with h | h
    · have := mul_self_nonneg a
      linarith
    · exact hx h
  have multJ : ∀ x y : V, x ≠ 0 → (∃ a : ℝ, y = a • x) → y ≠ 0 → ¬ ∃ c : ℝ, J y = c • x := by
    rintro x y hx ⟨a, rfl⟩ hy ⟨c, hc⟩
    have ha : a ≠ 0 := by
      rintro rfl
      exact hy (zero_smul _ _)
    apply notmul x hx ⟨c / a, ?_⟩
    rw [map_smul] at hc
    rw [div_eq_inv_mul, mul_smul, ← hc, smul_smul, inv_mul_cancel₀ ha, one_smul]
  refine ⟨?_, ?_⟩
  · intro H x y hx _
    have np : ∀ y, R x y x y ≤ 0 := fun y => by
      by_cases hy' : ∃ a : ℝ, y = a • x
      · obtain ⟨a, rfl⟩ := hy'
        exact (hm x x (a • x) a).le
      · exact H x y hx hy'
    rw [key]
    have := np y
    have := np (J y)
    linarith
  · intro H x y hx hy
    have np : ∀ y, R x y x y ≤ 0 := fun y => by
      by_cases hy' : ∃ a : ℝ, y = a • x
      · obtain ⟨a, rfl⟩ := hy'
        exact (hm x x (a • x) a).le
      · exact (H x y hx hy').le
    rw [key]
    by_cases hy' : ∃ a : ℝ, y = a • x
    · have := H x (J y) hx (multJ x y hx hy' hy)
      have := np y
      linarith
    · have := H x y hx hy'
      have := np (J y)
      linarith
