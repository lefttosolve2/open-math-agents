import OMAStatements.S_arxiv_2109_07887
import Mathlib

open OMA.S_arxiv_2109_07887

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_07887.main := by
  intro V _ _ J R complex skew₁ skew₂ bianchi kähler₁ kähler₂
  have iden : ∀ x y, R x (J x) y (J y) = R x y x y + R x (J y) x (J y) := by
    intro x y
    have b := bianchi x (J x) y (J y)
    have k1 := kähler₁ (J x) y x (J y)
    have hJJ : J (J x) = -x := complex x
    have hneg : R (J (J x)) (J y) x (J y) = - R x (J y) x (J y) := by
      have h : R (-x) = (-1 : ℝ) • R x := by rw [← LinearMap.map_smul, neg_one_smul]
      rw [hJJ, h, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    have k2 := kähler₂ y x x y
    have s := skew₁ y x x y
    linarith
  have par0 : ∀ x (a : ℝ), R x (a • x) x (a • x) = 0 := by
    intro x a
    have h0 : R x x x (a • x) = 0 := by
      have := skew₁ x x x (a • x)
      linarith
    rw [(R x).map_smul a x, LinearMap.smul_apply, LinearMap.smul_apply, h0, smul_zero]
  have notpar : ∀ x : V, x ≠ 0 → ¬ ∃ b : ℝ, J x = b • x := by
    rintro x hx ⟨b, hb⟩
    have h := complex x
    rw [hb, map_smul, hb, smul_smul] at h
    have : (b * b + 1) • x = 0 := by rw [add_smul, h, one_smul, neg_add_cancel]
    rcases smul_eq_zero.mp this with h1 | h1
    · nlinarith [sq_nonneg b]
    · exact hx h1
  have le_of : (∀ x y, x ≠ 0 → (¬ ∃ a : ℝ, y = a • x) → R x y x y ≤ 0) →
      ∀ x y, x ≠ 0 → R x y x y ≤ 0 := by
    intro h x y hx
    by_cases hp : ∃ a : ℝ, y = a • x
    · obtain ⟨a, rfl⟩ := hp
      rw [par0]
    · exact h x y hx hp
  refine ⟨?_, ?_⟩
  · intro h x y hx _
    rw [iden]
    have t1 := le_of h x y hx
    have t2 := le_of h x (J y) hx
    linarith
  · intro h x y hx hy
    have hle : ∀ x y, x ≠ 0 → (¬ ∃ a : ℝ, y = a • x) → R x y x y ≤ 0 :=
      fun x y hx hp => (h x y hx hp).le
    rw [iden]
    by_cases hp : ∃ a : ℝ, y = a • x
    · obtain ⟨a, rfl⟩ := hp
      have ha : a ≠ 0 := by rintro rfl; simp at hy
      have hnp : ¬ ∃ b : ℝ, J (a • x) = b • x := by
        rintro ⟨b, hb⟩
        apply notpar x hx
        refine ⟨b / a, ?_⟩
        rw [map_smul] at hb
        have := congrArg (fun v => a⁻¹ • v) hb
        simp only [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
        rw [this, div_eq_inv_mul]
      have t1 := le_of hle x (a • x) hx
      have t2 := h x (J (a • x)) hx hnp
      linarith
    · have t1 := h x y hx hp
      have t2 := le_of hle x (J y) hx
      linarith
