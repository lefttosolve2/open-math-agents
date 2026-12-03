import OMAStatements.S_mo_92533

namespace OMA.P_mo_92533

open MeasureTheory OMA.S_mo_92533

private lemma rot1_subsingleton : Subsingleton (Rot 1) := by
  constructor
  intro A B
  apply Subtype.ext
  ext i j
  fin_cases i; fin_cases j
  have hA : (A : Matrix (Fin 1) (Fin 1) ℝ).det = 1 := A.prop.2
  have hB : (B : Matrix (Fin 1) (Fin 1) ℝ).det = 1 := B.prop.2
  simp at hA hB
  change (A : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = (B : Matrix (Fin 1) (Fin 1) ℝ) 0 0
  rw [hA, hB]

theorem disproof : ¬ (type_of% @OMA.S_mo_92533.main) := by
  intro h
  haveI : Subsingleton (Rot 1) := rot1_subsingleton
  let μ : Measure (Rot 1) := Measure.dirac 1
  haveI : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  haveI : μ.IsMulLeftInvariant := by
    constructor
    intro g
    ext s _
    rw [Measure.map_apply (measurable_const_mul g) ‹MeasurableSet s›]
    have hpre : (g * ·) ⁻¹' s = s := by
      ext x
      have hg : g = 1 := Subsingleton.elim g 1
      simp [hg]
    rw [hpre]
  have hf_int : Integrable (fun _ : V 1 => (0 : ℂ)) := integrable_zero _ _ _
  have happrox : ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (c : Fin m → ℂ) (v : Fin m → V 1),
      (∫ x, ‖radial μ (fun _ => 0) x - ∑ j, c j * (0 : ℂ)‖) < ε := by
    intro ε hε
    refine ⟨0, Fin.elim0, Fin.elim0, ?_⟩
    simp [radial, hε]
  have hne := h 1 (by norm_num) μ (fun _ => 0) hf_int happrox 0
  apply hne
  simp [OMA.S_mo_92533.fourier]

end OMA.P_mo_92533

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_92533.main) :=
  OMA.P_mo_92533.disproof
