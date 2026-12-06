import OMAStatements.S_mo_436283
import Mathlib

/-!
Take `t = 0` and for `s` the constant symmetric matrix whose only nonzero entry is the entry
`(1, 1)`. The first column of `s` vanishes, so `s` and `t` have the same tractions, hence the same
moments and the same resultants, although they differ at every point.
-/

theorem OMA.solution : type_of% @OMA.S_mo_436283.main := by
  intro D _
  obtain ⟨s, hs⟩ : ∃ s : OMA.S_mo_436283.Stress,
      ∀ p i j, s p i j = if i = 1 ∧ j = 1 then (1 : ℝ) else 0 :=
    ⟨fun _ => Matrix.of fun i j => if i = 1 ∧ j = 1 then (1 : ℝ) else 0, fun _ _ _ => rfl⟩
  have ht : OMA.S_mo_436283.traction s = OMA.S_mo_436283.traction (fun _ => 0) := by
    funext p i
    show s p i 0 = (0 : Matrix (Fin 3) (Fin 3) ℝ) i 0
    rw [hs]
    simp
  have hm : OMA.S_mo_436283.moment s = OMA.S_mo_436283.moment (fun _ => 0) := by
    funext p
    unfold OMA.S_mo_436283.moment
    rw [ht]
  refine ⟨s, fun _ => 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro p i j
    rw [hs, hs]
    by_cases hi : i = 1 <;> by_cases hj : j = 1 <;> simp [hi, hj]
  · intro p i j
    rfl
  · intro p h
    have h2 := congrFun (congrFun h 1) 1
    rw [hs] at h2
    simp at h2
  · unfold OMA.S_mo_436283.forceResultant
    rw [ht]
  · unfold OMA.S_mo_436283.momentResultant
    rw [hm]
