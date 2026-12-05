import OMAStatements.S_mo_358978
import Mathlib

open OMA.S_mo_358978

theorem OMA.solution : type_of% @OMA.S_mo_358978.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M _
    refine ⟨id, 1, 0, 0, le_refl 1, le_refl 0, le_refl 0, ?_, ?_⟩
    · intro x y; simp
    · intro z; exact ⟨z, by simp⟩
  · intro M₁ M₂ _ _ ⟨φ, A, B, C, hA, hB, hC, hqi, hsurj⟩
    have hA_pos : 0 < A := by linarith
    choose ψ hψ using hsurj
    refine ⟨ψ, A, A * (B + 2 * C), A * (B + C), hA, by positivity, by positivity, ?_, ?_⟩
    · intro z₁ z₂
      have h1 := hψ z₁
      have h2 := hψ z₂
      have hq := hqi (ψ z₁) (ψ z₂)
      constructor
      · have htri : dist z₁ z₂ ≤ dist z₁ (φ (ψ z₁)) + dist (φ (ψ z₁)) (φ (ψ z₂)) +
            dist (φ (ψ z₂)) z₂ := by
          linarith [dist_triangle z₁ (φ (ψ z₁)) z₂, dist_triangle (φ (ψ z₁)) (φ (ψ z₂)) z₂]
        have hsym2 : dist (φ (ψ z₂)) z₂ = dist z₂ (φ (ψ z₂)) := dist_comm _ _
        have hmul : dist z₁ z₂ ≤ A * dist (ψ z₁) (ψ z₂) + (B + 2 * C) := by linarith
        have hdiv : 1 / A * dist z₁ z₂ ≤ dist (ψ z₁) (ψ z₂) + (B + 2 * C) / A := by
          have := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 1 / A)
          have hsimp1 : 1 / A * (A * dist (ψ z₁) (ψ z₂) + (B + 2 * C)) =
              dist (ψ z₁) (ψ z₂) + (B + 2 * C) / A := by
            field_simp [hA_pos.ne']
          linarith
        have hBC_le : (B + 2 * C) / A ≤ A * (B + 2 * C) := by
          rw [div_le_iff₀ hA_pos]
          have hAA : 1 ≤ A * A := by nlinarith
          nlinarith
        linarith
      · have htri : dist (φ (ψ z₁)) (φ (ψ z₂)) ≤ dist (φ (ψ z₁)) z₁ + dist z₁ z₂ +
            dist z₂ (φ (ψ z₂)) := by
          linarith [dist_triangle (φ (ψ z₁)) z₁ (φ (ψ z₂)), dist_triangle z₁ z₂ (φ (ψ z₂))]
        have hsym1 : dist (φ (ψ z₁)) z₁ = dist z₁ (φ (ψ z₁)) := dist_comm _ _
        have hstep : 1 / A * dist (ψ z₁) (ψ z₂) ≤ dist z₁ z₂ + (B + 2 * C) := by linarith
        have hmul := mul_le_mul_of_nonneg_left hstep hA_pos.le
        have hsimp : A * (1 / A * dist (ψ z₁) (ψ z₂)) = dist (ψ z₁) (ψ z₂) := by
          field_simp [hA_pos.ne']
        linarith
    · intro x
      refine ⟨φ x, ?_⟩
      have hq := (hqi x (ψ (φ x))).1
      have hc := hψ (φ x)
      have hstep : 1 / A * dist x (ψ (φ x)) ≤ B + C := by linarith
      have hmul := mul_le_mul_of_nonneg_left hstep hA_pos.le
      have hsimp : A * (1 / A * dist x (ψ (φ x))) = dist x (ψ (φ x)) := by
        field_simp [hA_pos.ne']
      linarith
  · intro M₁ M₂ M₃ _ _ _ ⟨φ₁, A₁, B₁, C₁, hA₁, hB₁, hC₁, hqi₁, hsurj₁⟩
      ⟨φ₂, A₂, B₂, C₂, hA₂, hB₂, hC₂, hqi₂, hsurj₂⟩
    have hA₁_pos : 0 < A₁ := by linarith
    have hA₂_pos : 0 < A₂ := by linarith
    refine ⟨φ₂ ∘ φ₁, A₁ * A₂, A₂ * B₁ + B₂, A₂ * C₁ + B₂ + C₂,
      by nlinarith, by positivity, by positivity, ?_, ?_⟩
    · intro x y
      have h1 := hqi₁ x y
      have h2 := hqi₂ (φ₁ x) (φ₁ y)
      constructor
      · have hstep : 1 / A₂ * (1 / A₁ * dist x y - B₁) - B₂ ≤ dist (φ₂ (φ₁ x)) (φ₂ (φ₁ y)) := by
          have := mul_le_mul_of_nonneg_left h1.1 (by positivity : 0 ≤ 1 / A₂)
          linarith
        have heq : 1 / A₂ * (1 / A₁ * dist x y - B₁) = 1 / (A₁ * A₂) * dist x y - B₁ / A₂ := by
          field_simp [hA₁_pos.ne', hA₂_pos.ne']
        have hB1 : B₁ / A₂ ≤ A₂ * B₁ := by
          rw [div_le_iff₀ hA₂_pos]
          have hAA : 1 ≤ A₂ * A₂ := by nlinarith
          nlinarith
        dsimp [Function.comp]
        linarith
      · have hstep := mul_le_mul_of_nonneg_left h1.2 hA₂_pos.le
        dsimp [Function.comp]
        nlinarith
    · intro z
      obtain ⟨y, hy⟩ := hsurj₂ z
      obtain ⟨x, hx⟩ := hsurj₁ y
      refine ⟨x, ?_⟩
      have htri := dist_triangle z (φ₂ y) (φ₂ (φ₁ x))
      have h2 := (hqi₂ y (φ₁ x)).2
      have hmul := mul_le_mul_of_nonneg_left hx hA₂_pos.le
      dsimp [Function.comp]
      linarith
