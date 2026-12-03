import OMAStatements.S_mo_430055


open MeasureTheory ProbabilityTheory

noncomputable def mo430055Pi : Measure Bool :=
  (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

instance mo430055Pi_prob : IsProbabilityMeasure mo430055Pi := by
  constructor
  simp [mo430055Pi, ENNReal.inv_two_add_inv_two]

lemma mo430055_int (f : Bool → ℝ) : ∫ x, f x ∂mo430055Pi = (f true + f false) / 2 := by
  unfold mo430055Pi
  rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  simp
  ring

noncomputable def mo430055P : Kernel Bool Bool := Kernel.deterministic not (by fun_prop)

instance mo430055P_markov : IsMarkovKernel mo430055P := by
  unfold mo430055P; infer_instance

noncomputable def mo430055P' : Kernel (Bool × Bool) (Bool × Bool) :=
  Kernel.deterministic (Prod.map not not) (by fun_prop)

lemma mo430055P_apply (x : Bool) : mo430055P x = Measure.dirac (!x) := by
  simp [mo430055P, Kernel.deterministic_apply]

lemma mo430055P'_apply (p : Bool × Bool) : mo430055P' p = Measure.dirac (Prod.map not not p) := by
  simp [mo430055P', Kernel.deterministic_apply]

lemma mo430055_inv : mo430055P.Invariant mo430055Pi := by
  unfold Kernel.Invariant
  rw [Measure.ext_iff_singleton]
  intro b
  rw [Measure.bind_apply (measurableSet_singleton b) (Kernel.aemeasurable _)]
  simp only [mo430055P_apply]
  unfold mo430055Pi
  rw [lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac]
  cases b <;> simp [add_comm]

lemma mo430055_gap : OMA.S_mo_430055.PosRightGap mo430055Pi mo430055P := by
  refine ⟨0, by norm_num, ?_⟩
  intro f _ hf
  rw [mo430055_int] at hf
  simp only [mo430055P_apply, integral_dirac]
  rw [mo430055_int]
  simp only [Bool.not_true, Bool.not_false, zero_mul]
  have : f false = - f true := by linarith
  rw [this]
  nlinarith [sq_nonneg (f true)]

lemma mo430055_nogap : ¬ OMA.S_mo_430055.PosRightGap (mo430055Pi.prod mo430055Pi) mo430055P' := by
  rintro ⟨c, hc, h⟩
  let s : Bool → ℝ := fun b => if b then 1 else -1
  let g : Bool × Bool → ℝ := fun p => s p.1 * s p.2
  have hg : MemLp g 2 (mo430055Pi.prod mo430055Pi) :=
    MemLp.of_bound (measurable_of_finite g).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (fun p => by
        rcases p with ⟨a, b⟩; cases a <;> cases b <;> simp [g, s]))
  have hg0 : ∫ p, g p ∂(mo430055Pi.prod mo430055Pi) = 0 := by
    have := integral_prod_mul (μ := mo430055Pi) (ν := mo430055Pi) s s
    simp only [g]
    rw [this, mo430055_int]
    simp [s]
  have key := h g hg hg0
  have e1 : (fun p => g p * ∫ q, g q ∂(mo430055P' p)) = fun _ => (1 : ℝ) := by
    funext p
    rw [mo430055P'_apply, integral_dirac]
    rcases p with ⟨a, b⟩; cases a <;> cases b <;> simp [g, s]
  have e2 : (fun p => g p ^ 2) = fun _ => (1 : ℝ) := by
    funext p
    rcases p with ⟨a, b⟩; cases a <;> cases b <;> simp [g, s]
  rw [e1, e2] at key
  simp at key
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430055.main) := by
  intro hmain
  apply mo430055_nogap
  refine hmain Bool mo430055Pi mo430055P mo430055P' mo430055_inv ?_ mo430055_gap
  intro x y
  rw [mo430055P'_apply, mo430055P_apply, mo430055P_apply, Measure.dirac_prod_dirac]
  rfl
