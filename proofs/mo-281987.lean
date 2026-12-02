import OMAStatements.S_mo_281987

open Fin

theorem OMA.solution : type_of% @OMA.S_mo_281987.main := by
  classical
  constructor
  · intro H V _ _ y x u v _ _
    let D (i : H) (j : V) := y i / v j - x j / u i
    constructor
    · rintro ⟨a, b, hab⟩ i i' j j'
      simp only [div_eq_mul_inv] at hab
      linear_combination hab i j - hab i j' - hab i' j + hab i' j'
    · intro h
      let i₀ : H := Classical.choice inferInstance
      let j₀ : V := Classical.choice inferInstance
      refine ⟨fun i => D i j₀, fun j => D i₀ j₀ - D i₀ j, ?_⟩
      intro i j
      simp only [D, div_eq_mul_inv]
      linear_combination h i i₀ j j₀
  · let t (i : Fin 2) : ℝ := i.val
    let w : Fin 2 → ℝ := ![1, Real.sqrt 2]
    have ht : Function.Injective t := fun _ _ h => Fin.ext (Nat.cast_injective h)
    have hw (i : Fin 2) : 0 < w i := by fin_cases i <;> norm_num [w]
    refine ⟨t, t, w, w, t, t, ht, ht, hw, hw, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [t, w]
    · simpa [w] using irrational_sqrt_two
