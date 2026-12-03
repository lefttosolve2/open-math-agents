import OMAStatements.S_mo_487307
import Mathlib

open MeasureTheory Set
open scoped ENNReal

noncomputable section

theorem OMA.solution : type_of% @OMA.S_mo_487307.main := by
  let Ω := Bool
  let m : MeasurableSpace Ω := ⊥
  letI : MeasurableSpace Ω := m
  have dich (s : Set Ω) (hs : MeasurableSet s) : s = ∅ ∨ s = univ := MeasurableSpace.measurableSet_bot_iff.mp hs
  let e : Ω ≃ Ω := Equiv.swap false true
  let T : Ω ≃ᵐ Ω :=
    { e with
      measurable_toFun := by
        intro s hs
        rcases dich s hs with rfl | rfl <;> simp
      measurable_invFun := by
        intro s hs
        rcases dich s hs with rfl | rfl <;> simp }
  have fixed : {x : Ω | T x = x} = ∅ := by
    ext x
    fin_cases x
    · simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false]
      constructor
      · intro h
        dsimp [T, e] at h
        cases h
      · intro h
        contradiction
    · simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false]
      constructor
      · intro h
        dsimp [T, e] at h
        cases h
      · intro h
        contradiction
  let μ : Measure Ω := Measure.dirac false
  refine ⟨Ω, m, μ, T, ?_, ?_, by rw [fixed]; simp, by rw [fixed]; simp, ?_⟩
  · intro h
    rcases h.countably_separated with ⟨E, hE, hmeas, hsep⟩
    have hh : false = true := hsep false (by simp) true (by simp) (by
      intro s hs
      rcases dich s (hmeas s hs) with rfl | rfl <;> simp)
    cases hh
  · intro s hs
    rcases dich s hs with rfl | rfl <;> simp
  · let f : Lp ℂ ∞ μ := Lp.const ∞ μ 1
    refine ⟨f, ?_, ?_⟩
    · intro hf
      have hh := congrArg (fun z : Lp ℂ ∞ μ => z false) hf
      simpa [f] using hh
    · intro g
      have mg := (MeasureTheory.Lp.stronglyMeasurable g).measurable
      have hs : MeasurableSet {x : Ω | g x = g false} := mg (measurableSet_singleton (g false))
      have hg (x : Ω) : g x = g false := by
        have hf : false ∈ {x : Ω | g x = g false} := rfl
        rcases dich _ hs with h | h
        · rw [h] at hf
          exact False.elim (by simpa using hf)
        · exact h.ge (mem_univ x)
      filter_upwards [] with x
      rw [hg x, hg (T.symm x), mul_comm]
