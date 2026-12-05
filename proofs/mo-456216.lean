import OMAStatements.S_mo_456216
import Mathlib

namespace OMA.P_mo_456216

open OMA.S_mo_456216
open scoped ENNReal

theorem solution : ∀ {X : Type*} [EMetricSpace X] (f g h : X → X),
    iterateDist f f = 0 ∧ iterateDist f g = iterateDist g f ∧
    iterateDist f h ≤ iterateDist f g + iterateDist g h ∧
    (iterateDist f g = 0 ↔ f = g) := by
  intro X _ f g h
  have hself : iterateDist f f = 0 := by simp [iterateDist]
  refine ⟨hself, ?_, ?_, ?_⟩
  · simp only [iterateDist, edist_comm]
  · refine iSup_le fun x => iSup_le fun n => ?_
    exact le_trans (edist_triangle ((f^[n]) x) ((g^[n]) x) ((h^[n]) x))
      (add_le_add (le_iSup₂_of_le x n le_rfl) (le_iSup₂_of_le x n le_rfl))
  · constructor
    · intro h0
      funext x
      have hle : edist (f x) (g x) ≤ 0 := by
        have h1 : edist ((f^[1]) x) ((g^[1]) x) ≤ ⨆ n : ℕ, edist ((f^[n]) x) ((g^[n]) x) :=
          le_iSup (fun n : ℕ => edist ((f^[n]) x) ((g^[n]) x)) 1
        have h2 : (⨆ n : ℕ, edist ((f^[n]) x) ((g^[n]) x)) ≤ iterateDist f g :=
          le_iSup (fun y => ⨆ n : ℕ, edist ((f^[n]) y) ((g^[n]) y)) x
        rw [h0] at h2
        simpa using le_trans h1 h2
      exact edist_le_zero.mp hle
    · rintro rfl
      exact hself

end OMA.P_mo_456216

theorem OMA.solution : type_of% @OMA.S_mo_456216.main :=
  OMA.P_mo_456216.solution
