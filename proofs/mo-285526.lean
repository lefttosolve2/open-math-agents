import OMAStatements.S_mo_285526
import Mathlib

-- Problem mo-285526: the finite version of the selection property does not imply the uniform one.
-- Counterexample (from a comment by fedja on the question): n = 1, δ₀ = 1/10 and
-- M = {(t, y) : 0 ≤ t ≤ 1, (y - t + 1/2)^2 ≤ 1/100}. For finitely many t_k, the selection
-- y(t) = t - 1/2 ± 1/10 (switching continuously just to the right of 1/2, away from the t_k) has
-- |y(t_k)| ≥ 1/10. But any continuous selection has y(0) ≤ -2/5 and y(1) ≥ 2/5, hence a zero by the
-- intermediate value theorem.

namespace OMA.P_mo_285526

open OMA.S_mo_285526

abbrev E1 := EuclideanSpace ℝ (Fin 1)

theorem normE (x : E1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, Real.norm_eq_abs, abs_abs]

noncomputable def mkE (v : ℝ) : E1 := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => v)

@[simp] theorem mkE_apply (v : ℝ) : mkE v 0 = v := by simp [mkE]

theorem continuous_mkE : Continuous mkE := by unfold mkE; fun_prop

def M : Set (ℝ × E1) :=
  {z | 0 ≤ z.1 ∧ 0 ≤ 1 - z.1 ∧ 0 ≤ 1 / 100 - (z.2 0 - z.1 + 1 / 2) ^ 2}

theorem M_sub : M ⊆ Set.Icc 0 1 ×ˢ Set.univ := by
  rintro ⟨t, x⟩ ⟨h1, h2, -⟩
  exact ⟨⟨h1, by linarith⟩, Set.mem_univ _⟩

theorem M_compact : IsCompact M := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have hc : Continuous fun z : ℝ × E1 => z.2 0 := by fun_prop
    apply IsClosed.inter (isClosed_le continuous_const continuous_fst)
    apply IsClosed.inter (isClosed_le continuous_const (continuous_const.sub continuous_fst))
    exact isClosed_le (f := fun _ => (0 : ℝ))
      (g := fun z : ℝ × E1 => 1 / 100 - (z.2 0 - z.1 + 1 / 2) ^ 2) continuous_const (by fun_prop)
  · apply ((Metric.isBounded_Icc (0 : ℝ) 1).prod (Metric.isBounded_closedBall (x := (0 : E1)) (r := 2))).subset
    rintro ⟨t, x⟩ ⟨h1, h2, h3⟩
    refine ⟨⟨h1, by linarith⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, normE, abs_le]
    simp only at h1 h2 h3
    constructor <;> nlinarith

theorem M_semialg : IsSemialgebraic M := by
  refine ⟨1, fun _ => ∅, fun _ => ∅, fun _ => {MvPolynomial.X 0, 1 - MvPolynomial.X 0,
    MvPolynomial.C (1 / 100) - (MvPolynomial.X 1 - MvPolynomial.X 0 + MvPolynomial.C (1 / 2)) ^ 2}, ?_⟩
  ext z
  simp [M, evalAt]

theorem exists_eta (T : Finset ℝ) : ∃ η : ℝ, 0 < η ∧ ∀ t ∈ T, 1 / 2 < t → 1 / 2 + 2 * η ≤ t := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a T _ ih =>
    obtain ⟨η, hη, h⟩ := ih
    by_cases ha : 1 / 2 < a
    · refine ⟨min η ((a - 1 / 2) / 2), lt_min hη (by linarith), ?_⟩
      intro t ht hlt
      rcases Finset.mem_insert.mp ht with rfl | ht
      · have := min_le_right η ((t - 1 / 2) / 2); linarith
      · have := min_le_left η ((a - 1 / 2) / 2); have := h t ht hlt; linarith
    · refine ⟨η, hη, ?_⟩
      intro t ht hlt
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact absurd hlt ha
      · exact h t ht hlt

theorem finite_ok (T : Finset ℝ) : ∃ x, GoodSelection M (1 / 10) ↑T x := by
  obtain ⟨η, hη, hT⟩ := exists_eta T
  let g : ℝ → ℝ := fun t => max (-1) (min 1 ((t - 1 / 2 - η) / η))
  have hg1 : ∀ t, -1 ≤ g t := fun t => le_max_left _ _
  have hg2 : ∀ t, g t ≤ 1 := fun t => max_le (by norm_num) (min_le_left _ _)
  refine ⟨fun t => mkE (t - 1 / 2 + g t / 10), ?_, ?_, ?_⟩
  · apply Continuous.continuousOn
    apply continuous_mkE.comp
    have : Continuous g := by fun_prop
    fun_prop
  · intro t ht
    refine ⟨ht.1, by linarith [ht.2], ?_⟩
    simp only [mkE_apply]
    nlinarith [hg1 t, hg2 t]
  · intro t ht
    simp only [normE, mkE_apply]
    by_cases h : 1 / 2 < t
    · have h2 := hT t ht h
      have hr : 1 ≤ (t - 1 / 2 - η) / η := by rw [le_div_iff₀ hη]; linarith
      have : g t = 1 := by simp only [g]; rw [min_eq_left hr]; norm_num
      rw [this, abs_of_nonneg (by linarith)]
      linarith
    · have hr : (t - 1 / 2 - η) / η ≤ -1 := by rw [div_le_iff₀ hη]; linarith
      have : g t = -1 := by
        simp only [g]; rw [min_eq_right (by linarith)]; exact max_eq_left hr
      rw [this, abs_of_nonpos (by linarith)]
      linarith

theorem not_uniform : ¬ ∃ x, GoodSelection M (1 / 10) (Set.Icc 0 1) x := by
  rintro ⟨x, hc, hM, hn⟩
  let f : ℝ → ℝ := fun t => x t 0
  have hf : ContinuousOn f (Set.Icc 0 1) := by
    have : Continuous fun y : E1 => y 0 := by fun_prop
    exact this.comp_continuousOn hc
  have h0 := (hM 0 ⟨le_refl _, zero_le_one⟩).2.2
  have h1 := (hM 1 ⟨zero_le_one, le_refl _⟩).2.2
  simp only at h0 h1
  have hf0 : f 0 ≤ 0 := by simp only [f]; nlinarith
  have hf1 : 0 ≤ f 1 := by simp only [f]; nlinarith
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf ⟨hf0, hf1⟩
  have := hn t ht
  rw [normE] at this
  simp only [f] at hft
  rw [hft, abs_zero] at this
  norm_num at this

end OMA.P_mo_285526

theorem OMA.solution : type_of% @OMA.S_mo_285526.main := by
  intro h
  exact OMA.P_mo_285526.not_uniform (h 1 OMA.P_mo_285526.M (1 / 10) OMA.P_mo_285526.M_sub
    OMA.P_mo_285526.M_compact OMA.P_mo_285526.M_semialg (by norm_num)
    (fun T _ => OMA.P_mo_285526.finite_ok T))
