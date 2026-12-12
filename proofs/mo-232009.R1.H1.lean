import OMAReductions.R_mo_232009_R1
import Mathlib

/-!
# Proof of `mo-232009.R1.H1`

If `G` has chromatic number at most `t`, the one-bag tree decomposition with index type `Unit`,
empty graph `⊥` on `Unit`, and sole bag `Set.univ` witnesses the required decomposition.
-/

theorem OMA.solution : OMA.R_mo_232009_R1.H1 := by
  intro V _ G t _ hχ
  refine ⟨Unit, inferInstance, ⊥, fun _ => Set.univ, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨{ preconnected := fun u v => ?_, nonempty := ⟨()⟩ }, ?_⟩
      · rcases u with ⟨⟩
        rcases v with ⟨⟩
        exact SimpleGraph.Reachable.refl ()
      · intro u p hp
        cases p with
        | nil => exact hp.ne_nil rfl
        | cons hadj _ => exact False.elim hadj
    · intro v
      exact ⟨(), Set.mem_univ v⟩
    · intro u v _
      exact ⟨(), Set.mem_univ u, Set.mem_univ v⟩
    · intro _ _ _ _ _ _ _
      exact Set.mem_univ _
  · intro _
    rw [SimpleGraph.chromaticNumber_le_iff_colorable] at hχ ⊢
    rcases hχ with ⟨c⟩
    exact ⟨c.comp ⟨Subtype.val, fun h => h⟩⟩
