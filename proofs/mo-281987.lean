import OMAStatements.S_mo_281987

private theorem crossingCriterion {H V : Type} [Nonempty H] [Nonempty V]
    (y : H → ℝ) (x : V → ℝ) (u : H → ℝ) (v : V → ℝ) :
    (∃ a : H → ℝ, ∃ b : V → ℝ,
      ∀ i j, a i + x j / u i = b j + y i / v j) ↔
    ∀ i i' j j', (x j - x j') * ((u i)⁻¹ - (u i')⁻¹) =
      (y i - y i') * ((v j)⁻¹ - (v j')⁻¹) := by
  constructor
  · rintro ⟨a, b, h⟩ i i' j j'
    simp only [div_eq_mul_inv] at h
    linear_combination h i j - h i' j - h i j' + h i' j'
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty H›
    obtain ⟨j₀⟩ := ‹Nonempty V›
    refine ⟨fun i => y i / v j₀ - x j₀ / u i,
      fun j => y i₀ / v j₀ - x j₀ / u i₀ + x j / u i₀ - y i₀ / v j, ?_⟩
    intro i j
    simp only [div_eq_mul_inv]
    linear_combination h i i₀ j j₀

theorem OMA.solution : type_of% @OMA.S_mo_281987.main := by
  constructor
  · intro H V _ _ y x u v _ _
    exact crossingCriterion y x u v
  ·
    let pos (i : Fin 2) : ℝ := i.val
    let speed (i : Fin 2) : ℝ := if i = 0 then 1 else √2
    have hpos : Function.Injective pos := fun a b h => Fin.ext (Nat.cast_inj.mp h)
    have hs (i : Fin 2) : 0 < speed i := by
      fin_cases i <;> norm_num [speed] <;> positivity
    suffices ∃ a b : Fin 2 → ℝ, ∀ i j, a i + pos j / speed i = b j + pos i / speed j by
      obtain ⟨a, b, h⟩ := this
      refine ⟨pos, pos, speed, speed, a, b, hpos, hpos, hs, hs, h, ?_⟩
      simpa [speed] using irrational_sqrt_two
    apply (crossingCriterion pos pos speed speed).mpr
    intro i i' j j'
    fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;>
      norm_num [pos, speed] <;> ring
