import OMAStatements.S_mo_86970

/-! The first coordinate is admissible but does not see the second coordinate. -/

open MeasureTheory OMA.S_mo_86970

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86970.main) := by
  intro h
  let g : (Fin 2 → ℝ) → ℝ := fun x => x 0
  let x : positiveOrthant 2 := ⟨fun _ => 1, fun _ => one_pos⟩
  let y : positiveOrthant 2 :=
    ⟨fun i => if i = 0 then 1 else 2, by intro i; by_cases hi : i = 0 <;> norm_num [hi]⟩
  have hconc : ConcaveOn ℝ (positiveOrthant 2) g := by
    constructor
    · intro u hu v hv a b ha hb hab i
      change 0 < a * u i + b * v i
      rcases ha.eq_or_lt with e | e
      · rw [← e] at hab ⊢
        simpa [show b = 1 by linarith] using hv i
      · exact add_pos_of_pos_of_nonneg (mul_pos e (hu i)) (mul_nonneg hb (hv i).le)
    · intro u hu v hv a b ha hb hab
      exact le_rfl
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) g (positiveOrthant 2) := by
    unfold g
    fun_prop
  have he := h 2 (by decide) g (fun u hu => hu 0) (fun _ _ _ _ => rfl)
    hconc hs (Measure.dirac x) (Measure.dirac y) (by
      intro k p
      simp only [moment, integral_dirac]
      rfl)
  have eq := dirac_eq_dirac_iff.mp he
  have h12 := congrArg (fun z : positiveOrthant 2 => z.val 1) eq
  norm_num [x, y] at h12
