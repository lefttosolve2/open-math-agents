import OMAStatements.S_mo_281987
import Mathlib

/-!
With `M i j = y i / v j - x j / u i` the system asks for `M i j = a i - b j`. Subtracting the four equations of
a rectangle gives the identity; conversely the identity with a fixed corner `(i₀, j₀)` shows that
`a i = M i j₀`, `b j = M i₀ j₀ - M i₀ j` works. Example: `x = y = a = b = (0, 1)`, `u = v = (1, √2)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_281987.main := by
  constructor
  · intro H V hH hV y x u v _ _
    constructor
    · rintro ⟨a, b, h⟩ i i' j j'
      have h1 := h i j
      have h2 := h i j'
      have h3 := h i' j
      have h4 := h i' j'
      simp only [div_eq_mul_inv] at h1 h2 h3 h4
      linear_combination h1 - h2 - h3 + h4
    · intro h
      obtain ⟨i0⟩ := hH
      obtain ⟨j0⟩ := hV
      refine ⟨fun i => y i / v j0 - x j0 / u i,
        fun j => (y i0 / v j0 - x j0 / u i0) - (y i0 / v j - x j / u i0), fun i j => ?_⟩
      have key := h i i0 j j0
      simp only [div_eq_mul_inv]
      linear_combination key
  · have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    refine ⟨![0, 1], ![0, 1], ![1, Real.sqrt 2], ![1, Real.sqrt 2], ![0, 1], ![0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      fin_cases i <;> simp [h2]
    · intro j
      fin_cases j <;> simp [h2]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp
    · simpa using irrational_sqrt_two
