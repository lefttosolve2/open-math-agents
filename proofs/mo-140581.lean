import OMAStatements.S_mo_140581
import Mathlib

open MeasureTheory OMA.S_mo_140581

theorem OMA.solution : type_of% @OMA.S_mo_140581.main := by
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ {1}
  have hS : MeasurableSet S := MeasurableSet.univ.prod (measurableSet_singleton _)
  have hv : volume S = 0 := by
    change ((volume : Measure ℝ).prod volume) (Set.univ ×ˢ {1}) = 0
    rw [Measure.prod_prod]
    simp
  have hc : conv S = 1 := by
    unfold conv seg0 seg1
    rw [Measure.map_prod_map _ _ (by measurability) (by measurability),
      Measure.map_map (by measurability) (by measurability),
      Measure.map_apply (by measurability) hS]
    have hpre : ((fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1 + p.2) ∘
        Prod.map (fun x : ℝ => (x, (0 : ℝ))) (fun x : ℝ => (x, (1 : ℝ)))) ⁻¹' S = Set.univ := by
      ext p
      simp [S, Function.comp_def]
    rw [hpre, ← Set.univ_prod_univ, Measure.prod_prod]
    simp
  exact fun h => one_ne_zero (hc.symm.trans (h hv))
