import OMAStatements.S_mo_296640
import Mathlib

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_296640.main) := by
  intro h
  classical
  let f : Finset (Fin 1) → ℝ := fun I => if I = ∅ then 1 else 0
  have hf : OMA.S_mo_296640.IsDistribution 1 f := by
    refine ⟨fun I => by simp only [f]; split_ifs <;> norm_num, ?_⟩
    rw [Fintype.sum_eq_single ∅]
    · simp [f]
    · intro I hI; simp [f, hI]
  obtain ⟨g, -, -, hint, hc⟩ := h 1 one_pos f hf
  have hsub : ∀ x y : OMA.S_mo_296640.Δ 1, x = y := by
    intro x y
    have hx := x.2.2
    have hy := y.2.2
    apply Subtype.ext
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp at hx hy
    rw [hx, hy]
  have hne : ({0} : Finset (Fin 1)).Nonempty := Finset.singleton_nonempty 0
  have hg0 : ∀ x, g x = 0 := by
    intro x
    rw [hsub x (OMA.S_mo_296640.center 1 {0} hne), hc {0} hne]
    simp [f]
  have : (fun x => g x) = fun _ => (0:ℝ) := funext hg0
  rw [this, integral_zero] at hint
  exact zero_ne_one hint
