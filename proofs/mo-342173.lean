import OMAStatements.S_mo_342173
import Mathlib

/-!
The statement is false: `value` depends on `w` outside the support of `μ`.
Take `E = Bool`, `meas = count`, `μ = dirac false`, `f = g = 1`. The weights
`w 0 = 1` and `w' 0 = (5 at true, 1 at false)` (with `w 1 = w' 1 = 0`) agree
`μ`-a.e., so they give the same Lp classes, but `value` is 4 for `w` and 8 for `w'`.
-/

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342173.main) := by
  intro h
  have hint : ∀ u : Bool × Bool → ℝ,
      ∫ z, u z ∂((Measure.count : Measure Bool).prod Measure.count) =
        u (false, false) + u (false, true) + u (true, false) + u (true, true) := by
    intro u
    rw [integral_fintype Integrable.of_finite]
    simp [Measure.real_def, ← Set.singleton_prod_singleton, Measure.prod_prod, Fintype.sum_prod_type]
    ring
  have hac : (Measure.dirac false : Measure Bool) ≪ Measure.count := fun s hs => by
    rw [Measure.count_eq_zero_iff] at hs
    simp [hs]
  obtain ⟨F, hF⟩ := h Bool Measure.count (Measure.dirac false) hac (fun _ _ => 1)
    (fun _ _ _ => 1) (fun _ => ⟨measurable_const, fun _ => zero_le_one⟩)
    (fun _ _ => ⟨measurable_const, fun _ => zero_le_one⟩)
  let w : Fin 2 → Bool → ℝ := fun i _ => if i = 0 then 1 else 0
  let w' : Fin 2 → Bool → ℝ := fun i b => if i = 0 then (if b then 5 else 1) else 0
  have hw : ∀ i, MemLp (w i) 2 (Measure.dirac false) := fun _ => MemLp.of_discrete
  have hw' : ∀ i, MemLp (w' i) 2 (Measure.dirac false) := fun _ => MemLp.of_discrete
  have hs : ∀ᵐ x ∂(Measure.dirac false), w 0 x + w 1 x = 1 := by
    rw [ae_dirac_eq]
    simp [w]
  have hs' : ∀ᵐ x ∂(Measure.dirac false), w' 0 x + w' 1 x = 1 := by
    rw [ae_dirac_eq]
    simp [w']
  have heq : (fun i => (hw i).toLp (w i)) = fun i => (hw' i).toLp (w' i) := by
    funext i
    rw [MemLp.toLp_eq_toLp_iff, Filter.EventuallyEq, ae_dirac_eq]
    simp [w, w']
  have e := (hF w hw hs).symm.trans ((congrArg F heq).trans (hF w' hw' hs'))
  simp only [OMA.S_mo_342173.value, Fin.sum_univ_two, hint] at e
  norm_num [w, w'] at e
