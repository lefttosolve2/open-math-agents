import OMAStatements.S_mo_296640
import Mathlib

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_296640.main) := by
  intro h
  have := h 1 one_pos (fun I => if I = ∅ then 1 else 0) ⟨fun I => by show (0:ℝ) ≤ (if I = ∅ then 1 else 0); split_ifs <;> norm_num, ?_⟩
  · obtain ⟨g, -, -, hint, hc⟩ := this
    have hne : (Finset.univ : Finset (Fin 1)).Nonempty := ⟨0, by simp⟩
    have h1 := hc Finset.univ hne
    simp at h1
    have hs : ∀ x y : OMA.S_mo_296640.Δ 1, x = y := by
      intro x y
      apply Subtype.ext; funext i
      have hx := x.2.2; have hy := y.2.2
      simp [Fin.sum_univ_one] at hx hy
      have : i = 0 := Subsingleton.elim _ _
      subst this; rw [hx, hy]
    set c := OMA.S_mo_296640.center 1 Finset.univ hne
    have : ∀ x, g x = 0 := fun x => by rw [hs x c]; exact h1
    simp [this] at hint
  · simp
