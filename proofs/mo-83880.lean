import OMAStatements.S_mo_83880

open OMA.S_mo_83880

private lemma rowTest (a b c : ℤ) :
    (∃ x y : ℤ, a * x + b * y = c) ↔ (Int.gcd a b : ℤ) ∣ c := by
  constructor
  · rintro ⟨x, y, rfl⟩
    exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left a b) x)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right a b) y)
  · rintro ⟨k, rfl⟩
    refine ⟨Int.gcdA a b * k, Int.gcdB a b * k, ?_⟩
    rw [Int.gcd_eq_gcd_ab]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_83880.main := by
  rintro ⟨a, d⟩ ⟨b, e⟩ ⟨c, f⟩
  have hEq (x y : ℤ) :
      (x • ((a, d) : ℤ × ℤ) + y • (b, e) = (c, f)) ↔
        a * x + b * y = c ∧ d * x + e * y = f := by
    simp [Prod.add_def, Prod.smul_mk, mul_comm]
  simp only [hEq, latticeTest, det, Prod.mk.injEq]
  split_ifs with hdet hfirst hsecond
  · constructor
    · rintro ⟨x, y, h₁, h₂⟩
      constructor
      · refine ⟨x, ?_⟩
        linear_combination b * h₂ - e * h₁
      · refine ⟨y, ?_⟩
        linear_combination d * h₁ - a * h₂
    · rintro ⟨⟨x, h₁⟩, ⟨y, h₂⟩⟩
      refine ⟨x, y, ?_, ?_⟩
      · apply mul_left_cancel₀ hdet
        linear_combination -a * h₁ - b * h₂
      · apply mul_left_cancel₀ hdet
        linear_combination -d * h₁ - e * h₂
  · push Not at hdet
    constructor
    · rintro ⟨x, y, h₁, h₂⟩
      refine ⟨?_, ?_, (rowTest _ _ _).mp ⟨x, y, h₁⟩⟩
      · linear_combination d * h₁ - a * h₂ + y * hdet
      · linear_combination e * h₁ - b * h₂ - x * hdet
    · rintro ⟨hac, hbc, hdvd⟩
      obtain ⟨x, y, hx⟩ := (rowTest _ _ _).mpr hdvd
      refine ⟨x, y, hx, ?_⟩
      rcases hfirst with ha | hb
      · apply mul_left_cancel₀ ha
        linear_combination d * hx + y * hdet - hac
      · apply mul_left_cancel₀ hb
        linear_combination e * hx - x * hdet - hbc
  · push Not at hfirst
    simp [hfirst.1, hfirst.2, rowTest, eq_comm (a := (0 : ℤ))]
  · push Not at hfirst hsecond
    simp [hfirst.1, hfirst.2, hsecond.1, hsecond.2, eq_comm (a := (0 : ℤ))]
