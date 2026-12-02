import OMAStatements.S_mo_234787
import Mathlib

namespace OMA.S_mo_234787.Aux
open MeasureTheory ProbabilityTheory OMA.S_mo_234787

theorem hP (F : Finset Ω) : P (F : Set Ω) = (F.card : ENNReal) / 36 := by
  have hm : MeasurableSet (F : Set Ω) := MeasurableSet.of_discrete
  rw [P, PMF.toMeasure_uniformOfFintype_apply _ hm]
  simp

theorem main_aux :
    IsProbabilityMeasure P ∧ IndepFun X₁ X₂ P ∧
      Measurable[MeasurableSpace.comap (fun ω => (X₁ ω, X₂ ω)) inferInstance] Y ∧
      IndepFun Y X₂ P ∧ ¬ Measurable[MeasurableSpace.comap X₁ inferInstance] Y := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact PMF.toMeasure.isProbabilityMeasure _
  · rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B _ _
    have e1 : X₁ ⁻¹' A = ((Finset.univ.filter (· ∈ A)) ×ˢ (Finset.univ : Finset (Fin 6)) : Finset Ω) := by
      ext ω; simp [X₁]
    have e2 : X₂ ⁻¹' B = ((Finset.univ : Finset (Fin 6)) ×ˢ (Finset.univ.filter (· ∈ B)) : Finset Ω) := by
      ext ω; simp [X₂]
    have e3 : X₁ ⁻¹' A ∩ X₂ ⁻¹' B = ((Finset.univ.filter (· ∈ A)) ×ˢ (Finset.univ.filter (· ∈ B)) : Finset Ω) := by
      ext ω; simp [X₁, X₂]
    rw [e3, e1, e2, hP, hP, hP]
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    push_cast
    generalize ((Finset.univ.filter (· ∈ A)).card : ENNReal) = x
    generalize ((Finset.univ.filter (· ∈ B)).card : ENNReal) = y
    have h6 : (6:ENNReal) * 6⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by simp)
    have h36 : (36:ENNReal)⁻¹ = 6⁻¹ * 6⁻¹ := by
      rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num
    simp only [div_eq_mul_inv, h36]
    have : x * 6 * (6⁻¹ * 6⁻¹) * (6 * y * (6⁻¹ * 6⁻¹)) = x * y * (6 * 6⁻¹) * (6 * 6⁻¹) * (6⁻¹ * 6⁻¹) := by ring
    rw [this, h6]; simp
  · exact (Measurable.of_discrete (f := fun p : Fin 6 × Fin 6 => decide (Even (p.1.val + p.2.val)))).comp
      (comap_measurable (fun ω : Ω => (X₁ ω, X₂ ω)))
  · rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro S B _ _
    have key : ∀ (S' : Finset Bool) (B' : Finset (Fin 6)),
        36 * (Finset.univ.filter (fun ω : Ω => Y ω ∈ S' ∧ X₂ ω ∈ B')).card =
          (Finset.univ.filter (fun ω : Ω => Y ω ∈ S')).card *
            (Finset.univ.filter (fun ω : Ω => X₂ ω ∈ B')).card := by
      decide
    have e1 : Y ⁻¹' S = ((Finset.univ.filter (fun ω : Ω => Y ω ∈ (Finset.univ.filter (· ∈ S)))) : Finset Ω) := by
      ext ω; simp
    have e2 : X₂ ⁻¹' B = ((Finset.univ.filter (fun ω : Ω => X₂ ω ∈ (Finset.univ.filter (· ∈ B)))) : Finset Ω) := by
      ext ω; simp
    have e3 : Y ⁻¹' S ∩ X₂ ⁻¹' B = ((Finset.univ.filter (fun ω : Ω => Y ω ∈ (Finset.univ.filter (· ∈ S)) ∧ X₂ ω ∈ (Finset.univ.filter (· ∈ B)))) : Finset Ω) := by
      ext ω; simp
    rw [e3, e1, e2, hP, hP, hP]
    have k := key (Finset.univ.filter (· ∈ S)) (Finset.univ.filter (· ∈ B))
    generalize (Finset.univ.filter (fun ω : Ω => Y ω ∈ (Finset.univ.filter (· ∈ S)) ∧ X₂ ω ∈ (Finset.univ.filter (· ∈ B)))).card = z at k ⊢
    generalize (Finset.univ.filter (fun ω : Ω => Y ω ∈ (Finset.univ.filter (· ∈ S)))).card = x at k ⊢
    generalize (Finset.univ.filter (fun ω : Ω => X₂ ω ∈ (Finset.univ.filter (· ∈ B)))).card = y at k ⊢
    have k' : (36:ENNReal) * z = x * y := by exact_mod_cast k
    have h36 : (36:ENNReal) ≠ 0 := by norm_num
    have h36' : (36:ENNReal) ≠ ⊤ := by norm_num
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    calc (36:ENNReal)⁻¹ * z = (36:ENNReal)⁻¹ * ((36:ENNReal)⁻¹ * (36 * z)) := by
          rw [← mul_assoc (36:ENNReal)⁻¹ 36 z, ENNReal.inv_mul_cancel h36 h36', one_mul]
      _ = (36:ENNReal)⁻¹ * ((36:ENNReal)⁻¹ * (x * y)) := by rw [k']
      _ = _ := by ring
  · intro hm
    have h : MeasurableSet[MeasurableSpace.comap X₁ inferInstance] (Y ⁻¹' {true}) := hm (measurableSet_singleton true)
    obtain ⟨A, -, hA⟩ := h
    have a0 : ((0 : Fin 6), (0 : Fin 6)) ∈ Y ⁻¹' {true} := by simp [Y]
    have a1 : ((0 : Fin 6), (1 : Fin 6)) ∈ X₁ ⁻¹' A := by
      have : ((0 : Fin 6), (0 : Fin 6)) ∈ X₁ ⁻¹' A := by rw [hA]; exact a0
      simpa [X₁] using this
    rw [hA] at a1
    simp [Y] at a1

end OMA.S_mo_234787.Aux

theorem OMA.solution : type_of% @OMA.S_mo_234787.main := OMA.S_mo_234787.Aux.main_aux
