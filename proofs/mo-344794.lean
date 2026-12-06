import OMAStatements.S_mo_344794

theorem OMA.solution : type_of% @OMA.S_mo_344794.main := by
  intro X Y _ _ hU L f hf r hr
  let s : Setoid X :=
    { r := fun x y => dist x y < r
      iseqv :=
        { refl := fun x => by simp [hr]
          symm := fun {x y} h => by rw [dist_comm]; exact h
          trans := fun {x y z} h1 h2 => lt_of_le_of_lt (hU x y z) (max_lt h1 h2) } }
  let c : X → X := fun x => (Quotient.mk s x).out
  have hc : ∀ x, dist (c x) x < r := fun x => by
    have : s (c x) x := Quotient.exact (Quotient.out_eq (Quotient.mk s x))
    exact this
  have hcc : ∀ x y, dist x y < r → c x = c y := fun x y h => by
    simp only [c]
    congr 1
    exact Quotient.sound h
  refine ⟨fun x => f (c x), ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    by_cases h : dist x y < r
    · rw [hcc x y h, dist_self]; positivity
    · push_neg at h
      refine (hf.dist_le_mul _ _).trans ?_
      gcongr
      have h1 := hU (c x) x (c y)
      have h2 := hU x y (c y)
      have h3 := hc y
      rw [dist_comm] at h3
      have h4 := hc x
      calc dist (c x) (c y) ≤ max (dist (c x) x) (dist x (c y)) := h1
        _ ≤ dist x y := max_le (h4.le.trans h) (h2.trans (max_le le_rfl (h3.le.trans h)))
  · intro x y h; simp only [hcc x y h]
  · intro x
    refine (hf.dist_le_mul _ _).trans ?_
    gcongr
    exact (hc x).le
