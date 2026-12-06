import OMAStatements.S_mo_342173
import Mathlib

open MeasureTheory OMA.S_mo_342173 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342173.main) := by
  intro h
  obtain ⟨F, hF⟩ := h Bool (Measure.dirac false + Measure.dirac true) (Measure.dirac true)
    (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)) (fun _ => 1) (fun _ _ _ => 1)
    (fun _ => ⟨measurable_const, fun _ => zero_le_one⟩) (fun _ _ => ⟨measurable_const, fun _ => zero_le_one⟩)
  let w : Fin 2 → Bool → ℝ := fun i _ => if i = 0 then 1 else 0
  let v : Fin 2 → Bool → ℝ := fun i x => if x then w i x else 2
  have hw : ∀ i, MemLp (w i) 2 (Measure.dirac true) := fun _ => memLp_const _
  have he : ∀ i, w i =ᵐ[Measure.dirac true] v i := fun i => by
    simp [Filter.EventuallyEq, ae_dirac_eq, v]
  have hv : ∀ i, MemLp (v i) 2 (Measure.dirac true) := fun i => (hw i).ae_eq (he i)
  have e1 := hF w hw (by simp [ae_dirac_eq, w])
  have e2 := hF v hv (by simp [ae_dirac_eq, v, w])
  have : (fun i => (hw i).toLp (w i)) = fun i => (hv i).toLp (v i) := by
    funext i
    exact (MemLp.toLp_eq_toLp_iff _ _).2 (he i)
  rw [this, e2] at e1
  simp only [value, Measure.prod_add, Measure.add_prod, Measure.dirac_prod_dirac] at e1
  simp [integral_add_measure, Integrable.of_finite, Fin.sum_univ_two, v, w, measureReal_def] at e1
  norm_num at e1
