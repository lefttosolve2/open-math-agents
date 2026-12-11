import OMAStatements.S_mo_214990

-- Crux: ∀ (A : OMA.S_mo_214990.GradedDGA), False.
-- At A.zero, d_zero and deg_d force its degree to equal its successor.

open OMA.S_mo_214990

private theorem gradedDGA_impossible (A : GradedDGA) : False := by
  have h := A.deg_d A.zero
  rw [A.d_zero] at h
  omega

private theorem mem_deconcat {α : Type} (w u v : List α) :
    (u, v) ∈ deconcat w ↔ u ++ v = w := by
  constructor
  · intro h
    obtain ⟨i, _, heq⟩ := List.mem_map.mp h
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact List.take_append_drop i w
  · rintro rfl
    refine List.mem_map.mpr ⟨u.length, List.mem_range.mpr ?_, ?_⟩
    · rw [List.length_append]
      omega
    · rw [List.take_left, List.drop_left]

private theorem mem_deconcat_pos {α : Type} (w u v : List α) :
    (u, v) ∈ deconcatPos w ↔ u ≠ [] ∧ v ≠ [] ∧ u ++ v = w := by
  constructor
  · intro h
    obtain ⟨j, hj, heq⟩ := List.mem_map.mp h
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have hj' := List.mem_range.mp hj
    refine ⟨List.length_pos_iff.mp ?_, List.length_pos_iff.mp ?_,
      List.take_append_drop (j + 1) w⟩
    · rw [List.length_take]
      omega
    · rw [List.length_drop]
      omega
  · rintro ⟨hu, hv, rfl⟩
    have hu' := List.length_pos_iff.mpr hu
    have hv' := List.length_pos_iff.mpr hv
    have hi : u.length - 1 + 1 = u.length := by omega
    refine List.mem_map.mpr ⟨u.length - 1, List.mem_range.mpr ?_, ?_⟩
    · rw [List.length_append]
      omega
    · rw [hi, List.take_left, List.drop_left]

theorem OMA.solution : type_of% @OMA.S_mo_214990.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A
    exact (gradedDGA_impossible A).elim
  · intro A
    exact (gradedDGA_impossible A).elim
  · intro α w
    refine ⟨?_, ?_, mem_deconcat w, mem_deconcat_pos w, ?_⟩
    · simp [deconcat, List.head?_map, List.head?_range, counit]
    · simp [deconcat, List.getLast?_map, List.getLast?_range, counit]
    · intro u v z
      constructor
      · intro h
        obtain ⟨⟨p, t⟩, hp, h⟩ := List.mem_flatMap.mp h
        obtain ⟨⟨a, b⟩, hab, heq⟩ := List.mem_map.mp h
        change (a, (b, t)) = (u, (v, z)) at heq
        cases heq
        have hw := (mem_deconcat w p z).mp hp
        rw [← (mem_deconcat p u v).mp hab, List.append_assoc] at hw
        exact List.mem_flatMap.mpr
          ⟨(u, v ++ z), (mem_deconcat w u (v ++ z)).mpr hw,
            List.mem_map.mpr ⟨(v, z), (mem_deconcat (v ++ z) v z).mpr rfl, rfl⟩⟩
      · intro h
        obtain ⟨⟨p, t⟩, hp, h⟩ := List.mem_flatMap.mp h
        obtain ⟨⟨a, b⟩, hab, heq⟩ := List.mem_map.mp h
        change (p, (a, b)) = (u, (v, z)) at heq
        cases heq
        have hw := (mem_deconcat w u t).mp hp
        rw [← (mem_deconcat t v z).mp hab, ← List.append_assoc] at hw
        exact List.mem_flatMap.mpr
          ⟨(u ++ v, z), (mem_deconcat w (u ++ v) z).mpr hw,
            List.mem_map.mpr ⟨(u, v), (mem_deconcat (u ++ v) u v).mpr rfl, rfl⟩⟩
  · intro A
    exact (gradedDGA_impossible A).elim
