import OMAStatements.S_mo_492357
import Mathlib

open MeasureTheory ProbabilityTheory

namespace OMA.Aux492357

-- the fair coin on `Bool`
noncomputable def ν : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

instance instProbν : IsProbabilityMeasure ν := by unfold ν; infer_instance

-- infinitely many independent fair coins
noncomputable def P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ => ν)

instance instProbP : IsProbabilityMeasure P := by unfold P; infer_instance

-- the value of a coin as a real number
def g (b : Bool) : ℝ := if b then 1 else 0

-- the `i`-th coin as a real random variable
def f (i : ℕ) (ω : ℕ → Bool) : ℝ := g (ω i)

lemma g_meas : Measurable g := .of_discrete

lemma f_meas (i : ℕ) : Measurable (f i) := g_meas.comp (measurable_pi_apply i)

lemma f_sm (i : ℕ) : StronglyMeasurable (f i) := (f_meas i).stronglyMeasurable

lemma f_indep : iIndepFun f P :=
  iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ => g) (fun _ => g_meas)

lemma f_nonneg (i : ℕ) (ω : ℕ → Bool) : 0 ≤ f i ω := by
  unfold f g; split_ifs <;> norm_num

lemma f_le_one (i : ℕ) (ω : ℕ → Bool) : f i ω ≤ 1 := by
  unfold f g; split_ifs <;> norm_num

lemma f_sq (i : ℕ) (ω : ℕ → Bool) : (f i ω - 1 / 2) ^ 2 = 1 / 4 := by
  unfold f g; split_ifs <;> norm_num

lemma f_int (i : ℕ) : Integrable (f i) P := by
  refine Integrable.of_bound (f_sm i).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (f_nonneg i ω)]
  exact f_le_one i ω

lemma integral_g : ∫ b, g b ∂ν = 1 / 2 := by
  unfold ν
  rw [PMF.integral_eq_sum]
  simp [g, PMF.uniformOfFintype_apply]

lemma integral_f (i : ℕ) : ∫ ω, f i ω ∂P = 1 / 2 := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i).map_eq
  have h2 : ∫ b, g b ∂(Measure.map (Function.eval i) P) = ∫ ω, g (Function.eval i ω) ∂P :=
    integral_map (measurable_pi_apply i).aemeasurable g_meas.aestronglyMeasurable
  unfold P at h2 ⊢
  rw [h] at h2
  rw [← integral_g, h2]
  rfl

-- the natural filtration of the coins
noncomputable def ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
  Filtration.natural f f_sm

lemma condExp_f (n : ℕ) : P[f (n + 1) | ℱ n] =ᵐ[P] fun _ => (1 / 2 : ℝ) := by
  have h := f_indep.condExp_natural_ae_eq_of_lt f_sm (Nat.lt_succ_self n)
  rw [integral_f] at h
  exact h

lemma condVar_f (n : ℕ) : condVar (ℱ n) (f (n + 1)) P =ᵐ[P] fun _ => (1 / 4 : ℝ) := by
  unfold condVar
  have h : (f (n + 1) - P[f (n + 1) | ℱ n]) ^ 2 =ᵐ[P] fun _ => (1 / 4 : ℝ) := by
    filter_upwards [condExp_f n] with ω hω
    simp only [Pi.pow_apply, Pi.sub_apply, hω]
    exact f_sq (n + 1) ω
  refine (condExp_congr_ae h).trans ?_
  rw [condExp_const (ℱ.le n)]

-- the number of heads among coins `1, ..., n`
def X (n : ℕ) (ω : ℕ → Bool) : ℝ := ∑ i ∈ Finset.range n, f (i + 1) ω

lemma X_succ_sub (n : ℕ) : X (n + 1) - X n = f (n + 1) := by
  funext ω
  simp [X, Finset.sum_range_succ]

lemma X_nonneg (n : ℕ) (ω : ℕ → Bool) : 0 ≤ X n ω :=
  Finset.sum_nonneg fun i _ => f_nonneg (i + 1) ω

lemma X_adapted : StronglyAdapted ℱ X := by
  intro n
  have h : X n = ∑ i ∈ Finset.range n, f (i + 1) := by
    funext ω; simp [X]
  rw [h]
  refine Finset.stronglyMeasurable_sum _ fun i hi => ?_
  have h1 : StronglyMeasurable[ℱ (i + 1)] (f (i + 1)) :=
    Filtration.stronglyAdapted_natural f_sm (i + 1)
  exact h1.mono (ℱ.mono (Finset.mem_range.mp hi))

lemma X_int (n : ℕ) : Integrable (X n) P :=
  integrable_finsetSum (Finset.range n) fun i _ => f_int (i + 1)

lemma X_sub : Submartingale X ℱ P := by
  refine submartingale_of_condExp_sub_nonneg_nat X_adapted X_int fun n => ?_
  rw [X_succ_sub]
  exact condExp_nonneg (ae_of_all _ fun ω => f_nonneg (n + 1) ω)

lemma P_false : P.real {ω | ω 1 = false} = 1 / 2 := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) 1).measure_preimage
    (s := {false}) (MeasurableSet.singleton _).nullMeasurableSet
  have h3 : ν {false} = 2⁻¹ := by
    unfold ν
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
    simp [PMF.uniformOfFintype_apply]
  have h4 : P {ω | ω 1 = false} = 2⁻¹ := by
    rw [← h3, ← h]
    rfl
  simp [Measure.real, h4]

end OMA.Aux492357

open OMA.Aux492357
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492357.main) := by
  intro hmain
  obtain ⟨C, hC, h⟩ := hmain P ℱ X X_sub
    (fun n => ae_of_all _ fun ω => X_nonneg n ω)
    ⟨1, fun n => ae_of_all _ fun ω => by
      have h := congrFun (X_succ_sub n) ω
      simp only [Pi.sub_apply] at h
      rw [h, abs_of_nonneg (f_nonneg _ ω)]
      exact f_le_one _ ω⟩
    ⟨1 / 4, by norm_num, fun n => by
      rw [X_succ_sub]
      filter_upwards [condVar_f n] with ω hω
      rw [hω]⟩
  have h1 := h 1 one_pos (1 / (2 * C)) (by positivity)
  have hsub : {ω : ℕ → Bool | ω 1 = false} ⊆ {ω | X 1 ω < 1 / (2 * C)} := by
    intro ω hω
    have hω' : ω 1 = false := hω
    have : X 1 ω = 0 := by simp [X, f, g, hω']
    show X 1 ω < 1 / (2 * C)
    rw [this]
    positivity
  have h2 : P.real {ω : ℕ → Bool | ω 1 = false} ≤ P.real {ω | X 1 ω < 1 / (2 * C)} :=
    measureReal_mono hsub
  rw [P_false] at h2
  have h3 : C * (1 / (2 * C)) / Real.sqrt (1 : ℕ) = 1 / 2 := by
    simp only [Nat.cast_one, Real.sqrt_one]
    field_simp
  rw [h3] at h1
  linarith
