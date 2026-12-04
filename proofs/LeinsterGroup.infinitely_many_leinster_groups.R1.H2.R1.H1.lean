import OMAReductions.R_LeinsterGroup_infinitely_many_leinster_groups_R1_H2_R1
import Mathlib

-- Step LeinsterGroup.infinitely_many_leinster_groups.R1.H2.R1.H1: hypothesis H1 of reduction LeinsterGroup.infinitely_many_leinster_groups.R1.H2.R1

/-!
# LeinsterGroup.infinitely_many_leinster_groups.R1.H2.R1.H1

Bridge: arbitrarily large `p` with `2 ^ p - 1` prime make the set unbounded, hence infinite.
-/

theorem OMA.solution : OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R1_H2_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p, hp, -, -, hm⟩ := h N
  exact ⟨p, hm, hp⟩
