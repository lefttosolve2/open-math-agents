import OMAStatements.S_mo_83880

open OMA.S_mo_83880

namespace OMA.X_mo_83880

theorem gcdTest (a b c : ℤ) :
    (∃ x y : ℤ, x * a + y * b = c) ↔ (Int.gcd a b : ℤ) ∣ c := by
  constructor
  · rintro ⟨x, y, rfl⟩
    exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left a b) _) 
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right a b) _)
  · rintro ⟨k, rfl⟩
    refine ⟨k * Int.gcdA a b, k * Int.gcdB a b, ?_⟩
    rw [Int.gcd_eq_gcd_ab]
    ring

end OMA.X_mo_83880

open OMA.X_mo_83880

theorem OMA.solution : type_of% @OMA.S_mo_83880.main := by
  rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
  have hleft (x y : ℤ) :
      x • ((a₁, a₂) : ℤ × ℤ) + y • ((b₁, b₂) : ℤ × ℤ) = (c₁, c₂) ↔
        x * a₁ + y * b₁ = c₁ ∧ x * a₂ + y * b₂ = c₂ := by
    simp [Prod.ext_iff, zsmul_eq_mul]
  simp_rw [hleft]
  unfold latticeTest det
  dsimp only [Prod.fst, Prod.snd]
  let D := a₁ * b₂ - a₂ * b₁
  let E := c₁ * b₂ - c₂ * b₁
  let F := a₁ * c₂ - a₂ * c₁
  let H := b₁ * c₂ - b₂ * c₁
  change (∃ x y : ℤ, x * a₁ + y * b₁ = c₁ ∧ x * a₂ + y * b₂ = c₂) ↔
    if D ≠ 0 then D ∣ E ∧ D ∣ F
    else if a₁ ≠ 0 ∨ b₁ ≠ 0 then F = 0 ∧ H = 0 ∧ (Int.gcd a₁ b₁ : ℤ) ∣ c₁
    else if a₂ ≠ 0 ∨ b₂ ≠ 0 then c₁ = 0 ∧ (Int.gcd a₂ b₂ : ℤ) ∣ c₂
    else (c₁, c₂) = (0, 0)
  by_cases hD : D ≠ 0
  · rw [if_pos hD]
    constructor
    · rintro ⟨x, y, h₁, h₂⟩
      refine ⟨⟨x, ?_⟩, ⟨y, ?_⟩⟩
      · dsimp [D, E]
        linear_combination b₁ * h₂ - b₂ * h₁
      · dsimp [D, F]
        linear_combination a₂ * h₁ - a₁ * h₂
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      refine ⟨x, y, mul_right_cancel₀ hD ?_, mul_right_cancel₀ hD ?_⟩
      · dsimp [D, E, F] at *
        linear_combination -a₁ * hx - b₁ * hy
      · dsimp [D, E, F] at *
        linear_combination -a₂ * hx - b₂ * hy
  · rw [if_neg hD]
    have hd := not_ne_iff.mp hD
    by_cases h₁ : a₁ ≠ 0 ∨ b₁ ≠ 0
    · rw [if_pos h₁]
      constructor
      · rintro ⟨x, y, hx, hy⟩
        refine ⟨?_, ?_, (gcdTest _ _ _).1 ⟨x, y, hx⟩⟩
        · dsimp [D, F] at *
          linear_combination a₂ * hx - a₁ * hy + y * hd
        · dsimp [D, H] at *
          linear_combination b₂ * hx - b₁ * hy - x * hd
      · rintro ⟨hf, hh, hg⟩
        obtain ⟨x, y, hxy⟩ := (gcdTest _ _ _).2 hg
        refine ⟨x, y, hxy, ?_⟩
        rcases h₁ with ha | hb
        · apply mul_left_cancel₀ ha
          dsimp [D, F] at *
          linear_combination a₂ * hxy + y * hd - hf
        · apply mul_left_cancel₀ hb
          dsimp [D, H] at *
          linear_combination b₂ * hxy - x * hd - hh
    · push_neg at h₁
      obtain ⟨ha, hb⟩ := h₁
      simp only [ha, hb, mul_zero, add_zero, eq_comm (a := (0 : ℤ))]
      by_cases h₂ : a₂ ≠ 0 ∨ b₂ ≠ 0
      · rw [if_pos h₂]
        constructor
        · rintro ⟨x, y, hc, hh⟩
          exact ⟨hc, (gcdTest _ _ _).1 ⟨x, y, hh⟩⟩
        · rintro ⟨hc, hh⟩
          obtain ⟨x, y, he⟩ := (gcdTest _ _ _).2 hh
          exact ⟨x, y, hc, he⟩
      · push_neg at h₂
        obtain ⟨ha', hb'⟩ := h₂
        simp [ha', hb', Prod.ext_iff, eq_comm (a := (0 : ℤ))]
