import OMAStatements.S_mo_71128
import Mathlib

open OMA.S_mo_71128

lemma run_append71 {S Op : Type} (step : S → Op → S) (s : S) (l1 l2 : List Op) :
    run step s (l1 ++ l2) = run step (run step s l1) l2 := by
  induction l1 generalizing s with
  | nil => rfl
  | cons o l ih => exact ih (step s o)

lemma time_append71 {S Op : Type} (step : S → Op → S) (time : S → Op → ℝ) (s : S)
    (l1 l2 : List Op) :
    totalTime step time s (l1 ++ l2)
      = totalTime step time s l1 + totalTime step time (run step s l1) l2 := by
  induction l1 generalizing s with
  | nil => simp [totalTime, run]
  | cons o l ih => simp only [List.cons_append, totalTime, run, ih]; ring

lemma bound_append71 {S Op : Type} (step : S → Op → S) (size : S → ℕ) (f : Op → ℕ → ℝ) (s : S)
    (l1 l2 : List Op) :
    totalBound step size f s (l1 ++ l2)
      = totalBound step size f s l1 + totalBound step size f (run step s l1) l2 := by
  induction l1 generalizing s with
  | nil => simp [totalBound, run]
  | cons o l ih => simp only [List.cons_append, totalBound, run, ih]; ring

theorem OMA.solution : type_of% @OMA.S_mo_71128.main := by
  intro S Op s₀ step time size f C D h
  let ex : S → List Op → ℝ := fun s l =>
    totalTime step time s l - C * totalBound step size f s l
  have hex : ∀ l, ex s₀ l ≤ D := fun l => by have := h l; simp only [ex]; linarith
  have hbdd : ∀ l, BddAbove (Set.range (ex (run step s₀ l))) := by
    intro l
    refine ⟨D - ex s₀ l, ?_⟩
    rintro _ ⟨l', rfl⟩
    have := hex (l ++ l')
    simp only [ex, time_append71, bound_append71] at this ⊢
    linarith
  refine ⟨fun s => sSup (Set.range (ex s)), ?_, ?_, ?_⟩
  · intro s
    by_cases hb : BddAbove (Set.range (ex s))
    · exact le_trans (by simp [ex, totalTime, totalBound]) (le_csSup hb ⟨[], rfl⟩)
    · show 0 ≤ sSup (Set.range (ex s))
      rw [Real.sSup_of_not_bddAbove hb]
  · exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨l, rfl⟩; exact hex l)
  · intro ops o
    have hb := hbdd ops
    have key : ∀ l', ex (step (run step s₀ ops) o) l' ≤ sSup (Set.range (ex (run step s₀ ops)))
        - (time (run step s₀ ops) o - C * f o (size (run step s₀ ops))) := by
      intro l'
      have := le_csSup hb ⟨o :: l', rfl⟩
      simp only [ex, totalTime, totalBound] at this ⊢
      linarith
    have := csSup_le (Set.range_nonempty (ex (step (run step s₀ ops) o)))
      (by rintro _ ⟨l, rfl⟩; exact key l)
    linarith
