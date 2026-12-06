import OMAStatements.S_mo_344794
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_344794.main := by
  intro X Y _ _ hu L f hf r hr
  let s : Setoid X := {
    r := fun x y => dist x y < r
    iseqv := {
      refl := fun x => by simpa using hr
      symm := fun h => by rwa [dist_comm]
      trans := fun h1 h2 => lt_of_le_of_lt (hu _ _ _) (max_lt h1 h2) } }
  let c : X → X := fun x => (Quotient.mk s x).out
  have hc : ∀ x, dist (c x) x < r := fun x => Quotient.mk_out (s := s) x
  have hcc : ∀ x y, dist x y < r → c x = c y := by
    intro x y h
    simp only [c]
    rw [Quotient.sound (s := s) h]
  refine ⟨fun x => f (c x), ?_, fun x y h => by simp only [hcc x y h], fun x => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    by_cases h : dist x y < r
    · simp only [hcc x y h, dist_self]; positivity
    · push Not at h
      have h1 : dist (c x) (c y) ≤ dist x y := by
        calc dist (c x) (c y) ≤ max (dist (c x) x) (dist x (c y)) := hu _ _ _
          _ ≤ dist x y := by
            apply max_le (by linarith [hc x])
            calc dist x (c y) ≤ max (dist x y) (dist y (c y)) := hu _ _ _
              _ ≤ dist x y := max_le le_rfl (by rw [dist_comm]; linarith [hc y])
      calc dist (f (c x)) (f (c y)) ≤ L * dist (c x) (c y) := hf.dist_le_mul _ _
        _ ≤ L * dist x y := by gcongr
  · calc dist (f (c x)) (f x) ≤ L * dist (c x) x := hf.dist_le_mul _ _
      _ ≤ L * r := by gcongr; exact (hc x).le
