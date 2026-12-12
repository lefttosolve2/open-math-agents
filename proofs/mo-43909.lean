import OMAStatements.S_mo_43909
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_43909.main := by
  intro C _ X Y f
  constructor
  · intro h
    refine IsPullback.of_isLimit' ⟨rfl⟩ (Limits.PullbackCone.IsLimit.mk _ (fun s => s.fst) (fun s => by simp) (fun s => by simp [← cancel_mono f, s.condition]) (fun s m h1 h2 => by simpa using h1))
  · intro h
    exact ⟨fun g k e => by
      have := h.isLimit.fac (Limits.PullbackCone.mk g k e) Limits.WalkingCospan.left
      have h2 := h.isLimit.fac (Limits.PullbackCone.mk g k e) Limits.WalkingCospan.right
      simp at this h2
      rw [← this, h2]⟩
