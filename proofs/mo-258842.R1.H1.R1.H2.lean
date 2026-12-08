import OMAReductions.R_mo_258842_R1_H1_R1

-- Step mo-258842.R1.H1.R1.H2: hypothesis H2 of reduction mo-258842.R1.H1.R1
-- Credit: @nunukim
-- Enumerate the ordinals below the countable ordinal `α` by `u : ℕ → Ordinal`, compare nodes by
-- `u i < u j`, and let level `j` be stage `u j` of the generation hierarchy.

open Cardinal Ordinal in
theorem OMA.solution : OMA.R_mo_258842_R1_H1_R1.H2 := by
  intro α hα
  rcases eq_or_ne α 0 with rfl | h0
  · exact ⟨fun _ _ => False, fun _ => ∅, ⟨fun a => ⟨a, fun _ h => h.elim⟩⟩,
      fun j s hs => hs.elim, fun β hβ => absurd hβ (not_lt_of_ge zero_le)⟩
  have hc : (Set.Iio α).Countable := by
    have h1 : α.card < ℵ_ 1 := Cardinal.lt_ord.1 (by rwa [Cardinal.ord_aleph])
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
    exact Order.lt_succ_iff.1 (by rwa [Cardinal.succ_aleph0])
  have hne : (Set.Iio α).Nonempty := ⟨0, pos_iff_ne_zero.2 h0⟩
  obtain ⟨u, hu⟩ := hc.exists_eq_range hne
  have hr : ∀ k, k < α → ∃ i, u i = k := fun k hk => by
    have : k ∈ Set.range u := hu ▸ hk
    exact this
  have hlt : ∀ j, u j < α := fun j => by
    have : u j ∈ Set.Iio α := hu ▸ Set.mem_range_self j
    exact this
  refine ⟨fun i j => u i < u j, fun j => MeasurableSpace.generateMeasurableRec
      {s | ∃ i : ℕ, s = {z : ℕ → Bool | z i = true}} (u j),
    InvImage.wf u wellFounded_lt, ?_, ?_⟩
  · intro j s hs
    unfold MeasurableSpace.generateMeasurableRec at hs
    rcases hs with ((hs | rfl) | ⟨t, ht, rfl⟩) | ⟨f, rfl⟩
    · exact Or.inr (Or.inl hs)
    · exact Or.inl rfl
    · obtain ⟨k, hk, hkt⟩ := Set.mem_iUnion₂.1 ht
      obtain ⟨i, rfl⟩ := hr k (hk.trans (hlt j))
      exact Or.inr (Or.inr (Or.inl ⟨i, t, hk, hkt, rfl⟩))
    · have : ∀ n, ∃ i, u i < u j ∧ (f n).1 ∈ MeasurableSpace.generateMeasurableRec
          {s | ∃ i : ℕ, s = {z : ℕ → Bool | z i = true}} (u i) := fun n => by
        obtain ⟨k, hk, hkt⟩ := Set.mem_iUnion₂.1 (f n).2
        obtain ⟨i, rfl⟩ := hr k (hk.trans (hlt j))
        exact ⟨i, hk, hkt⟩
      choose idx h1 h2 using this
      exact Or.inr (Or.inr (Or.inr ⟨idx, fun n => (f n).1, fun n => ⟨h1 n, h2 n⟩, rfl⟩))
  · intro β hβ
    obtain ⟨j, rfl⟩ := hr β hβ
    exact ⟨j, rfl⟩
