import OMAStatements.S_mo_358978
import Mathlib

theorem OMA.mo358978_aux {A d e B : ℝ} (hA : 1 ≤ A) (h : 1 / A * d - B ≤ e) :
    d ≤ A * e + A * B := by
  have hA0 : 0 < A := by linarith
  have h1 : d / A ≤ e + B := by rw [div_eq_mul_one_div, mul_comm]; linarith
  rw [div_le_iff₀ hA0] at h1
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_358978.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M _
    refine ⟨id, 1, 0, 0, le_rfl, le_rfl, le_rfl, fun x y => ?_, fun z => ⟨z, by simp⟩⟩
    simp
  · intro M₁ M₂ _ _ h
    obtain ⟨φ, A, B, C, hA, hB, hC, hd, hs⟩ := h
    choose ψ hψ using hs
    have hA0 : 0 < A := by linarith
    set u := 1 / A with hu
    have hu0 : 0 < u := by positivity
    have huA : u * A = 1 := by rw [hu]; field_simp
    have hu1 : u ≤ 1 := by rw [hu, div_le_one hA0]; exact hA
    refine ⟨ψ, A, A * (B + 2 * C), A * (B + C), hA, by positivity, by positivity,
      fun z w => ?_, fun x => ⟨φ x, ?_⟩⟩
    · have h1 := hd (ψ z) (ψ w)
      have t1 := dist_triangle4 (φ (ψ z)) z w (φ (ψ w))
      have t2 := dist_triangle4 z (φ (ψ z)) (φ (ψ w)) w
      have c1 := hψ z
      have c2 := hψ w
      rw [dist_comm] at c1
      have c2' : dist w (φ (ψ w)) ≤ C := c2
      have c1' : dist z (φ (ψ z)) ≤ C := by rw [dist_comm]; exact c1
      rw [dist_comm (φ (ψ w)) w] at t2
      constructor
      · have hD : dist z w ≤ A * dist (ψ z) (ψ w) + (B + 2 * C) := by linarith [h1.2]
        have := mul_le_mul_of_nonneg_left hD hu0.le
        have hBC : 0 ≤ B + 2 * C := by positivity
        have e : u * (A * dist (ψ z) (ψ w) + (B + 2 * C)) = dist (ψ z) (ψ w) + u * (B + 2 * C) := by
          rw [mul_add, ← mul_assoc, huA, one_mul]
        rw [← hu]
        nlinarith [mul_le_mul_of_nonneg_right hu1 hBC, mul_le_mul_of_nonneg_right hA hBC]
      · have := OMA.mo358978_aux hA h1.1
        nlinarith [mul_le_mul_of_nonneg_left (show dist (φ (ψ z)) (φ (ψ w)) ≤ dist z w + 2 * C
          by linarith) hA0.le]
    · have h1 := (hd x (ψ (φ x))).1
      have c := hψ (φ x)
      have := OMA.mo358978_aux hA h1
      nlinarith [mul_le_mul_of_nonneg_left c hA0.le]
  · intro M₁ M₂ M₃ _ _ _ h₁ h₂
    obtain ⟨φ₁, A₁, B₁, C₁, hA₁, hB₁, hC₁, hd₁, hs₁⟩ := h₁
    obtain ⟨φ₂, A₂, B₂, C₂, hA₂, hB₂, hC₂, hd₂, hs₂⟩ := h₂
    have hA₁0 : 0 < A₁ := by linarith
    have hA₂0 : 0 < A₂ := by linarith
    have hu₁ : 0 < 1 / A₁ := by positivity
    have hu₂ : 0 < 1 / A₂ := by positivity
    have hu₂1 : 1 / A₂ ≤ 1 := by rw [div_le_one hA₂0]; exact hA₂
    refine ⟨φ₂ ∘ φ₁, A₁ * A₂, A₂ * B₁ + B₂, C₂ + A₂ * C₁ + B₂,
      one_le_mul_of_one_le_of_one_le hA₁ hA₂, by positivity, by positivity,
      fun x y => ?_, fun z => ?_⟩
    · have e1 := hd₁ x y
      have e2 := hd₂ (φ₁ x) (φ₁ y)
      simp only [Function.comp]
      constructor
      · rw [show 1 / (A₁ * A₂) = 1 / A₁ * (1 / A₂) by field_simp]
        have := mul_le_mul_of_nonneg_left e1.1 hu₂.le
        nlinarith [mul_le_mul_of_nonneg_right hu₂1 hB₁, mul_le_mul_of_nonneg_right hA₂ hB₁]
      · nlinarith [mul_le_mul_of_nonneg_left e1.2 hA₂0.le]
    · obtain ⟨y, hy⟩ := hs₂ z
      obtain ⟨x, hx⟩ := hs₁ y
      refine ⟨x, ?_⟩
      have e2 := (hd₂ y (φ₁ x)).2
      have t := dist_triangle z (φ₂ y) (φ₂ (φ₁ x))
      simp only [Function.comp]
      nlinarith [mul_le_mul_of_nonneg_left hx hA₂0.le]
