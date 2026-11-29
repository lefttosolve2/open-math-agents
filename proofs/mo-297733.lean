import OMAStatements.S_mo_297733
import Mathlib

namespace OMA.S_mo_297733.Aux

open OMA.S_mo_297733

theorem closed : ∀ T ∈ ({1, 2, 3, 7, 43} : Finset ℕ).powerset, T.Nonempty →
    (∏ x ∈ T, x + 1).Prime → (∏ x ∈ T, x + 1) ∈ ({1, 2, 3, 7, 43} : Finset ℕ) := by
  decide +kernel

theorem fwd (n : ℕ) (h : Reach n) : n ∈ ({1, 2, 3, 7, 43} : Finset ℕ) := by
  induction h with
  | base => decide
  | step T hne _ hp ih =>
    exact closed T (Finset.mem_powerset.2 ih) hne hp

end OMA.S_mo_297733.Aux

open OMA.S_mo_297733 in
theorem OMA.solution : type_of% @OMA.S_mo_297733.main := by
  intro n
  refine ⟨Aux.fwd n, fun h => ?_⟩
  have r1 : Reach 1 := Reach.base
  have r2 : Reach 2 := by
    simpa using Reach.step {1} (by simp) (by simpa using r1) (by decide)
  have r3 : Reach 3 := by
    simpa using Reach.step {2} (by simp) (by simpa using r2) (by decide)
  have r7 : Reach 7 := by
    have := Reach.step {2, 3} (by simp) (by simp; exact ⟨r2, r3⟩) (by decide)
    simpa using this
  have r43 : Reach 43 := by
    have := Reach.step {1, 2, 3, 7} (by simp) (by simp; exact ⟨r1, r2, r3, r7⟩) (by decide)
    simpa using this
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> assumption
