import OMAStatements.S_oeis_a328179

open OMA.S_oeis_a328179 Finset Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a328179.main := fun g => by
  have leastCover (n : ℕ) := sInf_mem (s := {k | ∃ t, Covers n t ∧ t.card = k}) (by
    refine ⟨_, primesLE (2 * n), ⟨fun _ => prime_of_mem_primesLE, ?_⟩, rfl⟩
    intro m hm hb he
    obtain ⟨p, q, hp, hq, h⟩ := g m hm he
    simp only [mem_primesLE]
    exact ⟨p, ⟨by omega, hp⟩, q, ⟨by omega, hq⟩, h⟩)
  refine ⟨fun n hn => ?_, fun n _ => ?_⟩
  · obtain ⟨s, hs, h⟩ := leastCover n
    unfold a
    obtain ⟨p, hp, -⟩ := hs.2 4 le_rfl (by omega) ⟨2, rfl⟩
    exact h ▸ card_pos.2 ⟨p, hp⟩
  · obtain ⟨s, hs, h⟩ := leastCover (n + 1)
    exact Nat.sInf_le ⟨s, ⟨hs.1, fun m hm hb he => hs.2 m hm (by omega) he⟩, h⟩
