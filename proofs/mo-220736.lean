import OMAStatements.S_mo_220736

open OMA.S_mo_220736

theorem OMA.solution : type_of% @OMA.S_mo_220736.main := by
  intro v e t s d n m
  unfold generate
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [Finset.mem_image]
    have hb : ∀ r, m r < bound n + 1 := by
      intro r
      by_cases hr : m r = 0
      · omega
      · obtain ⟨⟨i, hi⟩, -, -⟩ := h.1 r hr
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hi
        have h1 : m r ≤ ∑ r' : Trace e t, (if r' i = some a then m r' else 0) := by
          calc m r = (if r i = some a then m r else 0) := (if_pos ha).symm
            _ ≤ ∑ r' : Trace e t, (if r' i = some a then m r' else 0) :=
              Finset.single_le_sum (f := fun r' : Trace e t => if r' i = some a then m r' else 0)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
        rw [h.2 i a] at h1
        have h2 : n i a ≤ bound n := by
          unfold bound
          calc n i a ≤ ∑ a', n i a' :=
                Finset.single_le_sum (f := fun a' => n i a') (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
            _ ≤ ∑ i', ∑ a', n i' a' :=
                Finset.single_le_sum (f := fun i' => ∑ a', n i' a') (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
    exact ⟨fun r => ⟨m r, hb r⟩, Finset.mem_univ _, rfl⟩
