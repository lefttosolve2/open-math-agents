import OMAReductions.R_mo_258842_R1_H1_R1

-- Step mo-258842.R1.H1.R1.H2: hypothesis H2 of reduction mo-258842.R1.H1.R1
-- Credit: @aren209
-- H2 := ∀ α : Ordinal.{0}, α < (ω₁ : Ordinal.{0}) →
--     ∃ rel : ℕ → ℕ → Prop, ∃ level : ℕ → Set (Set (ℕ → Bool)), WellFounded rel ∧
--       (∀ j s, s ∈ level j → s = ∅ ∨ (∃ i : ℕ, s = {z | z i = true}) ∨
--         (∃ i t, rel i j ∧ t ∈ level i ∧ s = tᶜ) ∨
--         (∃ idx : ℕ → ℕ, ∃ terms : ℕ → Set (ℕ → Bool),
--           (∀ n, rel (idx n) j ∧ terms n ∈ level (idx n)) ∧ s = ⋃ n, terms n)) ∧
--       ∀ β < α, ∃ j, level j = MeasurableSpace.generateMeasurableRec
--         {s | ∃ i : ℕ, s = {z | z i = true}} β

theorem OMA.solution : OMA.R_mo_258842_R1_H1_R1.H2 := by
  intro α hα
  by_cases hα0 : α = 0
  · subst hα0
    refine ⟨fun _ _ => False, fun _ => ∅, ?_, ?_, ?_⟩
    · exact ⟨fun _ => Acc.intro _ fun _ h => False.elim h⟩
    · intro _ _ hs
      exact False.elim hs
    · intro β hβ
      have h0 : (0 : Ordinal.{0}) ≤ β := zero_le
      exact False.elim (h0.not_gt hβ)
  · have hα_pos : 0 < α := pos_iff_ne_zero.mpr hα0
    have hcard : α.card ≤ Cardinal.aleph0 :=
      Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp hα)
    have hcount : Countable (Set.Iio α) := by
      rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal]
      simpa [Cardinal.lift_aleph0] using Cardinal.lift_le.{1, 0}.mpr hcard
    have : Nonempty (Set.Iio α) := ⟨⟨0, hα_pos⟩⟩
    obtain ⟨u, hu⟩ := exists_surjective_nat (Set.Iio α)
    let rel : ℕ → ℕ → Prop := fun i j => (u i).1 < (u j).1
    let genBase : Set (Set (ℕ → Bool)) := {s | ∃ i : ℕ, s = {z | z i = true}}
    let level : ℕ → Set (Set (ℕ → Bool)) :=
      fun j => MeasurableSpace.generateMeasurableRec genBase (u j).1
    refine ⟨rel, level, InvImage.wf (fun j => (u j).1) wellFounded_lt, ?_, ?_⟩
    · intro j s hs
      change s ∈ MeasurableSpace.generateMeasurableRec genBase (u j).1 at hs
      rw [MeasurableSpace.generateMeasurableRec] at hs
      rcases hs with ((h_base | h_empty) | h_compl) | h_range
      · rcases h_base with ⟨i, hi⟩
        exact Or.inr (Or.inl ⟨i, hi⟩)
      · rw [Set.mem_singleton_iff] at h_empty
        exact Or.inl h_empty
      · rcases h_compl with ⟨t, htS, rfl⟩
        obtain ⟨γ, hγ_lt, ht_rec⟩ := Set.mem_iUnion₂.mp htS
        obtain ⟨i, hi⟩ := hu ⟨γ, hγ_lt.trans (u j).2⟩
        refine Or.inr (Or.inr (Or.inl ⟨i, t, ?_, ?_, rfl⟩))
        · dsimp only [rel]
          rw [hi]
          exact hγ_lt
        · dsimp only [level]
          rw [hi]
          exact ht_rec
      · rcases h_range with ⟨f, rfl⟩
        have hstep : ∀ n : ℕ, ∃ i : ℕ, rel i j ∧ (f n).1 ∈ level i := by
          intro n
          obtain ⟨γ, hγ_lt, hmem⟩ := Set.mem_iUnion₂.mp (f n).2
          obtain ⟨i, hi⟩ := hu ⟨γ, hγ_lt.trans (u j).2⟩
          exact ⟨i, by dsimp only [rel]; rw [hi]; exact hγ_lt,
            by dsimp only [level]; rw [hi]; exact hmem⟩
        exact Or.inr (Or.inr (Or.inr ⟨fun n => Classical.choose (hstep n), fun n => (f n).1,
          fun n => Classical.choose_spec (hstep n), rfl⟩))
    · intro β hβ
      obtain ⟨j, hj⟩ := hu ⟨β, hβ⟩
      exact ⟨j, by dsimp only [level]; rw [hj]⟩
