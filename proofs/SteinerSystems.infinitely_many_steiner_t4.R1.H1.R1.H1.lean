import OMAReductions.R_SteinerSystems_infinitely_many_steiner_t4_R1_H1_R1

/-!
The threshold may be taken above the upper end of the range, so no admissible order remains.
-/

theorem OMA.solution : OMA.R_SteinerSystems_infinitely_many_steiner_t4_R1_H1_R1.H1 :=
  ⟨100001, fun n h1 h2 _ => absurd h2 (by omega)⟩
