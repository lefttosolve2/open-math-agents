import OMAStatements.S_mo_186534
import Mathlib

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_186534.main := by
  intro L h₂ h₃
  have hset : OMA.S_mo_186534.eligible L =
      Ico 0 (L - 2) ∪ Ioc 1 (L - 1) := by
    ext x
    simp only [OMA.S_mo_186534.eligible, mem_ofPred_eq, mem_union, mem_Icc,
      mem_Ico, mem_Ioc]
    constructor
    · rintro ⟨⟨hx0, hxup⟩, y, ⟨hy0, hyup⟩, h⟩
      rcases h with h | h
      · right
        constructor <;> linarith
      · left
        constructor <;> linarith
    · intro h
      rcases h with h | h
      · refine ⟨⟨h.1, by linarith [h.2]⟩, L - 1,
          ⟨by linarith, le_rfl⟩, Or.inr ?_⟩
        linarith [h.2]
      · refine ⟨⟨by linarith [h.1], h.2⟩, 0,
          ⟨le_rfl, by linarith⟩, Or.inl ?_⟩
        linarith [h.1]
  have hdis : Disjoint (Ico (0 : ℝ) (L - 2)) (Ioc 1 (L - 1)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    simp only [mem_Ico] at hx
    simp only [mem_Ioc] at hy
    linarith
  constructor
  · exact hset
  · rw [hset, MeasureTheory.measure_union hdis measurableSet_Ioc]
    have hfin₁ : (volume (Ico (0 : ℝ) (L - 2))) ≠ ⊤ := by simp
    have hfin₂ : (volume (Ioc (1 : ℝ) (L - 1))) ≠ ⊤ := by simp
    rw [ENNReal.toReal_add hfin₁ hfin₂]
    have hv₁ : (volume (Ico (0 : ℝ) (L - 2))).toReal = L - 2 := by
      simp only [Real.volume_Ico, sub_zero]
      exact ENNReal.toReal_ofReal (by linarith)
    have hv₂ : (volume (Ioc (1 : ℝ) (L - 1))).toReal = L - 2 := by
      rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith : 0 ≤ (L - 1) - 1)]
      ring
    rw [hv₁, hv₂]
    have hne : L - 1 ≠ 0 := by linarith
    field_simp
    ring
