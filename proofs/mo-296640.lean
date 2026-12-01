import OMAStatements.S_mo_296640
import Mathlib
open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_296640.main) := by
  intro hall
  classical
  letI : Subsingleton (OMA.S_mo_296640.Δ 1) := by
    constructor
    intro a b
    apply Subtype.ext
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    have ha : a.1 0 = 1 := by simpa [Fin.sum_univ_one] using a.2.2
    have hb : b.1 0 = 1 := by simpa [Fin.sum_univ_one] using b.2.2
    rw [ha, hb]
  let f : Finset (Fin 1) → ℝ := fun I => if I = ∅ then 1 else 0
  have hf : OMA.S_mo_296640.IsDistribution 1 f := by
    constructor
    · intro I
      by_cases h : I = ∅ <;> simp [f, h]
    · simp [f]
  let v : OMA.S_mo_296640.Δ 1 :=
    OMA.S_mo_296640.center 1 {0} (by simp)
  obtain ⟨g, hgcont, hgpos, hgint, hgmatch⟩ :=
    hall 1 (by omega) f hf
  have hgv : g v = 0 := by
    simpa [v, f] using hgmatch {0} (by simp)
  have hgzero : g = fun _ => 0 := by
    funext x
    simpa only [hgv] using congrArg g (Subsingleton.elim x v)
  rw [hgzero] at hgint
  simp at hgint
