import OMAStatements.S_mo_234787
import Mathlib

-- Independence on the uniform finite space reduces to counting on singletons:
-- `36 · #{f = a, g = b} = #{f = a} · #{g = b}`, checked by `decide`.
-- `Y` is not a function of `X₁`: `Y (0, 0) = true`, `Y (0, 1) = false`.

namespace OMA.P234787

open MeasureTheory ProbabilityTheory OMA.S_mo_234787
open scoped ENNReal

theorem count_eq {α : Type} [Fintype α] [DecidableEq α] (f : Ω → α) (a : α) :
    P (f ⁻¹' {a}) = (Finset.univ.filter fun ω => f ω = a).card / 36 := by
  classical
  unfold P
  rw [PMF.toMeasure_uniformOfFintype_apply _ (MeasurableSet.of_discrete), Fintype.card_subtype]
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Fintype.card_prod, Fintype.card_fin]
  congr 2

theorem indep {α β : Type} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Fintype β] [DecidableEq β] [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (f : Ω → α) (g : Ω → β)
    (h : ∀ a b, 36 * (Finset.univ.filter fun ω => f ω = a ∧ g ω = b).card =
      (Finset.univ.filter fun ω => f ω = a).card * (Finset.univ.filter fun ω => g ω = b).card) :
    IndepFun f g P := by
  have : IsProbabilityMeasure P := by unfold P; infer_instance
  rw [indepFun_iff_map_prod_eq_prod_map_map (Measurable.of_discrete.aemeasurable)
    (Measurable.of_discrete.aemeasurable), Measure.ext_iff_singleton]
  rintro ⟨a, b⟩
  rw [← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    Set.singleton_prod_singleton]
  have e : (fun ω => (f ω, g ω)) ⁻¹' {(a, b)} = (fun ω => (f ω, g ω)) ⁻¹' {(a, b)} := rfl
  rw [count_eq (fun ω => (f ω, g ω)) (a, b), count_eq f a, count_eq g b]
  have hc : (Finset.univ.filter fun ω => (f ω, g ω) = (a, b)).card =
      (Finset.univ.filter fun ω => f ω = a ∧ g ω = b).card := by
    congr 1; ext ω; simp
  rw [hc]
  have h' : ((36 : ℝ≥0∞) * ((Finset.univ.filter fun ω => f ω = a ∧ g ω = b).card : ℝ≥0∞)) =
      ((Finset.univ.filter fun ω => f ω = a).card : ℝ≥0∞) *
        (Finset.univ.filter fun ω => g ω = b).card := by
    exact_mod_cast h a b
  generalize ((Finset.univ.filter fun ω => f ω = a ∧ g ω = b).card : ℝ≥0∞) = x at h' ⊢
  generalize ((Finset.univ.filter fun ω => f ω = a).card : ℝ≥0∞) = y at h' ⊢
  generalize ((Finset.univ.filter fun ω => g ω = b).card : ℝ≥0∞) = z at h' ⊢
  calc x / 36 = (36 * x) * 36⁻¹ * 36⁻¹ := by
        rw [mul_comm 36 x, mul_assoc x, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
          mul_one, div_eq_mul_inv]
    _ = y * z * 36⁻¹ * 36⁻¹ := by rw [h']
    _ = y / 36 * (z / 36) := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring

end OMA.P234787

open OMA.P234787 MeasureTheory ProbabilityTheory OMA.S_mo_234787 in
theorem OMA.solution : type_of% @OMA.S_mo_234787.main := by
  refine ⟨by unfold P; infer_instance, indep X₁ X₂ (by decide), ?_, indep Y X₂ (by decide), ?_⟩
  · have hm : Measurable[MeasurableSpace.comap (fun ω => (X₁ ω, X₂ ω)) inferInstance]
        (fun ω => (X₁ ω, X₂ ω)) := comap_measurable _
    have hY : Y = (fun p : Fin 6 × Fin 6 => decide (Even (p.1.val + p.2.val))) ∘
        (fun ω => (X₁ ω, X₂ ω)) := rfl
    rw [hY]
    exact Measurable.of_discrete.comp hm
  · intro h
    have hs := h (MeasurableSet.of_discrete (s := ({true} : Set Bool)))
    obtain ⟨s, -, hs⟩ := (MeasurableSpace.measurableSet_comap).1 hs
    have h0 : ((0 : Fin 6), (0 : Fin 6)) ∈ X₁ ⁻¹' s := by
      rw [hs]; simp [Y]
    have h1 : ((0 : Fin 6), (1 : Fin 6)) ∈ X₁ ⁻¹' s := h0
    rw [hs] at h1
    simp [Y] at h1
