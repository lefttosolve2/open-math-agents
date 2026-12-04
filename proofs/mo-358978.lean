import OMAStatements.S_mo_358978
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_358978.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M _
    unfold OMA.S_mo_358978.Rel
    refine ⟨id, 1, 0, 0, le_refl _, le_refl _, le_refl _, ?_, ?_⟩
    · intro x y
      simp
    · intro z
      exact ⟨z, by simp⟩
  · intro M₁ M₂ _ _
    unfold OMA.S_mo_358978.Rel
    rintro ⟨φ, A, B, C, hA, hB, hC, hq, hs⟩
    choose ψ hψ using hs
    have hA0 : 0 < A := by linarith
    have hAne : A ≠ 0 := hA0.ne'
    have hi : A * (1 / A) = 1 := mul_one_div_cancel hAne
    have hinv : 0 < 1 / A := by positivity
    have hinv1 : 1 / A ≤ 1 := by rw [div_le_one hA0]; exact hA
    refine ⟨ψ, A, A * (B + 2 * C), A * (B + C), hA, mul_nonneg hA0.le (by linarith),
      mul_nonneg hA0.le (by linarith), ?_, ?_⟩
    · intro z w
      have h1 := (hq (ψ z) (ψ w)).1
      have h2 := (hq (ψ z) (ψ w)).2
      have t1 : dist (φ (ψ z)) (φ (ψ w)) ≤
          dist (φ (ψ z)) z + dist z w + dist w (φ (ψ w)) := dist_triangle4 _ _ _ _
      have t2 : dist z w ≤
          dist z (φ (ψ z)) + dist (φ (ψ z)) (φ (ψ w)) + dist (φ (ψ w)) w := dist_triangle4 _ _ _ _
      have hz := hψ z
      have hw := hψ w
      have hz' : dist (φ (ψ z)) z ≤ C := by rw [dist_comm]; exact hz
      have hw' : dist (φ (ψ w)) w ≤ C := by rw [dist_comm]; exact hw
      constructor
      · have k1 : 1 / A * dist z w ≤ 1 / A * (2 * C + A * dist (ψ z) (ψ w) + B) :=
          mul_le_mul_of_nonneg_left (by linarith) hinv.le
        have k2 : 1 / A * (2 * C + A * dist (ψ z) (ψ w) + B)
            = 1 / A * (2 * C + B) + dist (ψ z) (ψ w) := by
          linear_combination (dist (ψ z) (ψ w)) * hi
        have k3 : 1 / A * (2 * C + B) ≤ 1 * (2 * C + B) :=
          mul_le_mul_of_nonneg_right hinv1 (by linarith)
        have k4 : 1 * (2 * C + B) ≤ A * (2 * C + B) :=
          mul_le_mul_of_nonneg_right hA (by linarith)
        linarith
      · have k1 : 1 / A * dist (ψ z) (ψ w) ≤ dist z w + 2 * C + B := by linarith
        have k2 := mul_le_mul_of_nonneg_left k1 hA0.le
        have k3 : A * (1 / A * dist (ψ z) (ψ w)) = dist (ψ z) (ψ w) := by
          linear_combination (dist (ψ z) (ψ w)) * hi
        linarith
    · intro x
      refine ⟨φ x, ?_⟩
      have h1 := (hq x (ψ (φ x))).1
      have h2 := hψ (φ x)
      have k1 : 1 / A * dist x (ψ (φ x)) ≤ B + C := by linarith
      have k2 := mul_le_mul_of_nonneg_left k1 hA0.le
      have k3 : A * (1 / A * dist x (ψ (φ x))) = dist x (ψ (φ x)) := by
        linear_combination (dist x (ψ (φ x))) * hi
      linarith
  · intro M₁ M₂ M₃ _ _ _
    unfold OMA.S_mo_358978.Rel
    rintro ⟨φ, A₁, B₁, C₁, hA₁, hB₁, hC₁, hq₁, hs₁⟩ ⟨χ, A₂, B₂, C₂, hA₂, hB₂, hC₂, hq₂, hs₂⟩
    have hA₁0 : 0 < A₁ := by linarith
    have hA₂0 : 0 < A₂ := by linarith
    have hA₁ne : A₁ ≠ 0 := hA₁0.ne'
    have hA₂ne : A₂ ≠ 0 := hA₂0.ne'
    have hinv : 0 < 1 / A₂ := by positivity
    have hinv1 : 1 / A₂ ≤ 1 := by rw [div_le_one hA₂0]; exact hA₂
    refine ⟨fun x => χ (φ x), A₁ * A₂, A₂ * B₁ + B₂, A₂ * C₁ + B₂ + C₂, ?_, ?_, ?_, ?_, ?_⟩
    · nlinarith
    · have := mul_nonneg hA₂0.le hB₁
      linarith
    · have := mul_nonneg hA₂0.le hC₁
      linarith
    · intro x y
      have h1 := (hq₁ x y).1
      have h2 := (hq₁ x y).2
      have h3 := (hq₂ (φ x) (φ y)).1
      have h4 := (hq₂ (φ x) (φ y)).2
      constructor
      · have k1 : 1 / A₂ * (1 / A₁ * dist x y - B₁) ≤ 1 / A₂ * dist (φ x) (φ y) :=
          mul_le_mul_of_nonneg_left h1 hinv.le
        have k2 : 1 / (A₁ * A₂) * dist x y = 1 / A₂ * (1 / A₁ * dist x y) := by
          field_simp
        have k3 : 1 / A₂ * B₁ ≤ 1 * B₁ := mul_le_mul_of_nonneg_right hinv1 hB₁
        have k4 : 1 * B₁ ≤ A₂ * B₁ := mul_le_mul_of_nonneg_right hA₂ hB₁
        have k5 : 1 / A₂ * (1 / A₁ * dist x y - B₁)
            = 1 / A₂ * (1 / A₁ * dist x y) - 1 / A₂ * B₁ := by ring
        show 1 / (A₁ * A₂) * dist x y - (A₂ * B₁ + B₂) ≤ dist (χ (φ x)) (χ (φ y))
        rw [k2]
        linarith
      · have k1 : A₂ * dist (φ x) (φ y) ≤ A₂ * (A₁ * dist x y + B₁) :=
          mul_le_mul_of_nonneg_left h2 hA₂0.le
        have k2 : A₂ * (A₁ * dist x y + B₁) = A₁ * A₂ * dist x y + A₂ * B₁ := by ring
        show dist (χ (φ x)) (χ (φ y)) ≤ A₁ * A₂ * dist x y + (A₂ * B₁ + B₂)
        linarith
    · intro z
      obtain ⟨y, hy⟩ := hs₂ z
      obtain ⟨x, hx⟩ := hs₁ y
      refine ⟨x, ?_⟩
      have t := dist_triangle z (χ y) (χ (φ x))
      have h4 := (hq₂ y (φ x)).2
      have k1 : A₂ * dist y (φ x) ≤ A₂ * C₁ := mul_le_mul_of_nonneg_left hx hA₂0.le
      show dist z (χ (φ x)) ≤ A₂ * C₁ + B₂ + C₂
      linarith
