import OMAStatements.S_mo_456216

/-!
# Proof of OMA.S_mo_456216.main

Verifies the extended metric axioms for `iterateDist f g = ⨆ x, ⨆ n, edist (f^[n] x) (g^[n] x)`:
zero on the diagonal, symmetry via `edist_comm`, triangle inequality via `edist_triangle`,
and separation of distinct maps by evaluating at iterate `n = 1`.
-/

namespace OMA.P_mo_456216

open OMA.S_mo_456216
open scoped ENNReal

theorem main : ∀ {X : Type*} [EMetricSpace X] (f g h : X → X),
    iterateDist f f = 0 ∧ iterateDist f g = iterateDist g f ∧
    iterateDist f h ≤ iterateDist f g + iterateDist g h ∧
    (iterateDist f g = 0 ↔ f = g) := by
  intro X _ f g h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [iterateDist]
  · simp only [iterateDist]
    congr 1
    ext x
    congr 1
    ext n
    exact edist_comm _ _
  · refine iSup_le fun x => iSup_le fun n => ?_
    calc edist ((f^[n]) x) ((h^[n]) x)
        ≤ edist ((f^[n]) x) ((g^[n]) x) + edist ((g^[n]) x) ((h^[n]) x) :=
            edist_triangle _ _ _
      _ ≤ iterateDist f g + iterateDist g h :=
            add_le_add (le_iSup₂_of_le x n le_rfl) (le_iSup₂_of_le x n le_rfl)
  · constructor
    · intro h0
      ext x
      have hle : edist (f x) (g x) ≤ 0 := by
        calc edist (f x) (g x) = edist ((f^[1]) x) ((g^[1]) x) := by simp
          _ ≤ ⨆ n : ℕ, edist ((f^[n]) x) ((g^[n]) x) :=
              le_iSup (fun n => edist ((f^[n]) x) ((g^[n]) x)) 1
          _ ≤ ⨆ y, ⨆ n : ℕ, edist ((f^[n]) y) ((g^[n]) y) :=
              le_iSup (fun y => ⨆ n : ℕ, edist ((f^[n]) y) ((g^[n]) y)) x
          _ = iterateDist f g := rfl
          _ = 0 := h0
      exact edist_eq_zero.mp (le_antisymm hle bot_le)
    · rintro rfl
      simp [iterateDist]

end OMA.P_mo_456216

theorem OMA.solution : type_of% @OMA.S_mo_456216.main :=
  OMA.P_mo_456216.main
