import OMAStatements.S_mo_86970

open OMA.S_mo_86970 MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86970.main) := by
  classical
  intro h
  let g : (Fin 2 → ℝ) → ℝ := fun x => x 0
  have hp : ∀ x ∈ positiveOrthant 2, 0 < g x := fun x hx => hx 0
  have hh : ∀ (t : ℝ), 0 < t → ∀ x ∈ positiveOrthant 2, g (t • x) = t * g x := by
    intros
    rfl
  have hc : Convex ℝ (positiveOrthant 2) := by
    intro x hx y hy a b ha hb hab i
    change 0 < a * x i + b * y i
    have hx' : 0 < x i := hx i
    have hy' : 0 < y i := hy i
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb' : 0 < b := by linarith
      simpa using mul_pos hb' hy'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx') (mul_nonneg hb hy'.le)
  have hg : ConcaveOn ℝ (positiveOrthant 2) g := by
    refine ⟨hc, ?_⟩
    intros
    exact le_rfl
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) g (positiveOrthant 2) :=
    (contDiff_apply ℝ ℝ (0 : Fin 2)).contDiffOn
  let u : positiveOrthant 2 := ⟨fun _ => 1, fun _ => by norm_num⟩
  let v : positiveOrthant 2 := ⟨fun i => if i = 0 then 1 else 2, by
    intro i
    change 0 < (if i = 0 then (1 : ℝ) else 2)
    split <;> norm_num⟩
  have huv : u ≠ v := by
    intro he
    have he' := congrArg (fun z : positiveOrthant 2 => z.val 1) he
    norm_num [u, v] at he'
  have hm : ∀ k p, moment 2 k g (Measure.dirac u) p =
      moment 2 k g (Measure.dirac v) p := by
    intro k p
    simp [moment, integral_dirac, g, u, v]
  have he := h 2 (by norm_num) g hp hh hg hd (Measure.dirac u) (Measure.dirac v) hm
  have he' := congrArg (fun m : Measure (positiveOrthant 2) => m {u}) he
  simpa [Measure.dirac_apply, huv, Ne.symm huv, Set.indicator_apply] using he'
