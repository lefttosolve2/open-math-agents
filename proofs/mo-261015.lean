import OMAStatements.S_mo_261015

/-!
# Disproof of mo-261015

We disprove the Gronwall-type conditional expectation inequality using a deterministic
one-point probability space `(Unit, Measure.dirac ())` with the constant filtration.
Setting `a = 10`, `T = 0`, `U_n = 1 / 2`, `X_0 = 11`, and `X_n = (1 / 2) ^ n` for `n ≥ 1`,
every hypothesis holds (since `∑_{k=0}^n U_k X_k = 6 - (1 / 2) ^ (n + 1)`), while
`E[X_T] = 11 > 10 = a * E[∏_{k < T} (1 - U_k)]`.
-/

open MeasureTheory

private noncomputable def ceX (n : ℕ) (_ : Unit) : ℝ :=
  if n = 0 then 11 else (1 / 2 : ℝ) ^ n

private noncomputable def ceU (_ : ℕ) (_ : Unit) : ℝ :=
  1 / 2

private lemma sum_ceU_mul_ceX (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ceU k () * ceX k () = 6 - (1 / 2 : ℝ) ^ (n + 1) := by
  induction n with
  | zero =>
    simp [ceU, ceX]
    norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp [ceU, ceX]
    ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261015.main) := by
  intro h
  let m : MeasurableSpace Unit := ⊤
  let μ : Measure Unit := Measure.dirac ()
  let ℱ : Filtration ℕ m := ⟨fun _ => ⊤, fun _ _ _ => le_rfl, fun _ => le_rfl⟩
  have hspec := h Unit m μ (inferInstanceAs (IsProbabilityMeasure (Measure.dirac ())))
    ℱ ceX ceU 10 (fun _ => 0)
    (fun _ => measurable_const)
    (fun _ => measurable_const)
    (fun _ => integrable_const _)
    (fun n _ => by
      unfold ceX
      split_ifs <;> positivity)
    (fun _ _ => by
      unfold ceU
      norm_num)
    (fun n => by
      have hce : μ[ceX (n + 1) | ℱ n] = ceX (n + 1) :=
        condExp_of_stronglyMeasurable le_rfl stronglyMeasurable_const (integrable_const _)
      rw [hce]
      refine Filter.Eventually.of_forall fun ω => ?_
      cases ω
      dsimp only
      rw [sum_ceU_mul_ceX n]
      simp [ceX]
      linarith)
    (fun _ => by simp)
    ⟨0, fun _ => le_rfl⟩
  simp [μ, ceX] at hspec
  norm_num at hspec
