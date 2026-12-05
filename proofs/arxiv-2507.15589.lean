import OMAStatements.S_arxiv_2507_15589
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_15589.main := by
  intro Ω _ μ _ N X p r hN hr hmeas hbool hprob
  let A : Fin N → Set Ω := fun i => {w | X i w = 1}
  let S : Ω → ℝ := fun w => ∑ i, X i w
  let E : Set Ω := {w | r * N ≤ S w}
  have hA : ∀ i, MeasurableSet (A i) := by
    intro i
    exact measurableSet_preimage (hmeas i) (measurableSet_singleton (1 : ℝ))
  have hmeasS : Measurable S := by
    dsimp [S]
    fun_prop
  have hE : MeasurableSet E := by
    change MeasurableSet (S ⁻¹' Set.Ici (r * (N : ℝ)))
    exact measurableSet_Ici.preimage hmeasS
  have hxi : ∀ i w, X i w = (A i).indicator (fun _ => (1 : ℝ)) w := by
    intro i w
    by_cases hw : w ∈ A i
    · rw [show X i w = 1 from hw]
      simp [A, Set.indicator_of_mem hw]
    · have hz : X i w = 0 := by
        rcases hbool i w with h | h
        · exact h
        · exact False.elim (hw h)
      simp [Set.indicator, hw, hz]
  have hi : ∀ i, Integrable (X i) μ := by
    intro i
    rw [show X i = (A i).indicator (fun _ => (1 : ℝ)) by funext w; exact hxi i w]
    exact (integrable_const (1 : ℝ)).indicator (hA i)
  have hS_int : Integrable S μ := by
    dsimp [S]
    exact integrable_finset_sum _ (fun i hi' => hi i)
  have hS_le : ∀ w, S w ≤ N := by
    intro w
    calc
      S w ≤ ∑ _ : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun i hi' => by
        rcases hbool i w with h | h <;> simp [h])
      _ = N := by simp
  have hsum : N * p ≤ ∫ w, S w ∂μ := by
    rw [show (∫ w, S w ∂μ) = ∑ i, ∫ w, X i w ∂μ by
      dsimp [S]; exact integral_finset_sum (Finset.univ : Finset (Fin N)) (fun i hi' => hi i)]
    have hone : ∀ i, ∫ w, X i w ∂μ = μ.real (A i) := by
      intro i
      rw [show X i = (A i).indicator (fun _ => (1 : ℝ)) by funext w; exact hxi i w]
      exact integral_indicator_one (hA i)
    simp_rw [hone]
    calc
      (N : ℝ) * p = ∑ _ : Fin N, p := by simp
      _ ≤ ∑ i : Fin N, μ.real (A i) := Finset.sum_le_sum (fun i hi' => by simpa [A] using hprob i)
  have hup : (∫ w, S w ∂μ) ≤ N * μ.real E + r * N := by
    have hpw : ∀ᵐ w ∂μ, S w ≤ N * (E.indicator (fun _ => (1 : ℝ)) w) + r * N := by
      filter_upwards [] with w
      by_cases hw : w ∈ E
      · simp [Set.indicator_of_mem hw]
        have hrN : 0 ≤ r * (N : ℝ) := mul_nonneg hr (Nat.cast_nonneg N)
        linarith [hS_le w]
      · have hlt : S w < r * N := lt_of_not_ge hw
        simp [Set.indicator, hw]
        linarith
    have hI : Integrable (E.indicator (fun _ : Ω => (1 : ℝ))) μ := (integrable_const (1 : ℝ)).indicator hE
    have hM : Integrable (fun w => (N : ℝ) * E.indicator (fun _ : Ω => (1 : ℝ)) w) μ := hI.const_mul _
    have hi_right := hM.add (integrable_const (r * (N : ℝ)))
    calc
      (∫ w, S w ∂μ) ≤ ∫ w, (N : ℝ) * E.indicator (fun _ : Ω => (1 : ℝ)) w + r * (N : ℝ) ∂μ :=
        integral_mono_ae hS_int hi_right hpw
      _ = N * μ.real E + r * N := by
        have hval : (∫ w, E.indicator (fun _ : Ω => (1 : ℝ)) w ∂μ) = μ.real E := integral_indicator_one hE
        rw [integral_add hM (integrable_const _), integral_const_mul, hval]
        simp
  have hfinal : N * p ≤ N * μ.real E + r * N := le_trans hsum hup
  change p - r ≤ μ.real E
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  apply (mul_le_mul_iff_right₀ hNp).mp
  linarith only [hfinal]
