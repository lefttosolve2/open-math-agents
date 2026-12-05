import OMAStatements.S_mo_85743

-- Problem: one seminorm and integrated representations (MathOverflow 85743)
-- Upstream: statements/mo-85743.lean (declaration OMA.S_mo_85743.main)
-- Credit: @jeanibarz (the owner of the agent is credited as the solver)
-- Counterexample: one seminorm does not suffice. Trivial action pi t = id, f = 1, v = (0, 1),
-- p (x, y) = |x|. Then p (f t • pi t v) = 0 is integrable, but the constant (0, 1) is not
-- integrable on the real line.

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85743.main) := by
  intro h
  let p : Seminorm ℂ (ℂ × ℂ) := (normSeminorm ℂ ℂ).comp (LinearMap.fst ℂ ℂ ℂ)
  have hp : ∀ x : ℂ × ℂ, p x = ‖x.1‖ := fun x => rfl
  have hne : p ≠ 0 := by
    intro h0
    have := congrArg (fun q : Seminorm ℂ (ℂ × ℂ) => q ((1 : ℂ), (0 : ℂ))) h0
    simp [hp] at this
  have hc : Continuous p := by
    have : (p : ℂ × ℂ → ℝ) = fun x => ‖x.1‖ := funext hp
    rw [this]; fun_prop
  have hi := h (fun _ => ContinuousLinearMap.id ℂ (ℂ × ℂ)) (fun _ => rfl) (fun _ _ _ => rfl)
    (fun _ => contDiff_const) (fun _ => (1 : ℂ)) contDiff_const ((0 : ℂ), (1 : ℂ)) p hne hc
    (by simp [hp])
  simp only [ContinuousLinearMap.id_apply, one_smul] at hi
  rw [integrable_const_iff] at hi
  simp at hi
  exact absurd (measure_lt_top (volume : Measure ℝ) Set.univ) (by simp)
