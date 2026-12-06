import OMAStatements.S_mo_186534
import Mathlib

/-!
# Proof of mo-186534

Proves `eligible L = Set.Ico 0 (L - 2) ∪ Set.Ioc 1 (L - 1)` for `2 < L < 3`
by testing `y = L - 1` and `y = 0`, and computes the Lebesgue measure via
disjoint union `measure_union`.
-/

open OMA.S_mo_186534
open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_186534.main := by
  intro L h2 h3
  have helig : eligible L = Ico 0 (L - 2) ∪ Ioc 1 (L - 1) := by
    ext x
    simp only [eligible, mem_setOf_eq, mem_Icc, mem_union, mem_Ico, mem_Ioc]
    constructor
    · rintro ⟨⟨hx0, hxL⟩, y, ⟨hy0, hyL⟩, hlt | hlt⟩
      · right; exact ⟨by linarith, hxL⟩
      · left; exact ⟨hx0, by linarith⟩
    · rintro (⟨hx0, hxL⟩ | ⟨hx1, hxL⟩)
      · exact ⟨⟨hx0, by linarith⟩, L - 1, ⟨by linarith, le_rfl⟩, Or.inr (by linarith)⟩
      · exact ⟨⟨by linarith, hxL⟩, 0, ⟨le_rfl, by linarith⟩, Or.inl (by linarith)⟩
  refine ⟨helig, ?_⟩
  rw [helig]
  have hdisj : Disjoint (Ico 0 (L - 2)) (Ioc 1 (L - 1)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rw [mem_Ico] at hx1
    rw [mem_Ioc] at hx2
    linarith
  have hmeas : MeasurableSet (Ioc 1 (L - 1)) := measurableSet_Ioc
  rw [measure_union hdisj hmeas, Real.volume_Ico, Real.volume_Ioc]
  have hfin1 : ENNReal.ofReal ((L - 2) - 0) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfin2 : ENNReal.ofReal ((L - 1) - 1) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_add hfin1 hfin2,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring
