import OMAStatements.S_mo_220368
import Mathlib

open MeasureTheory Set

private def traceSpace {Ω : Type} (M : MeasurableSpace Ω) (E : Set Ω)
    (hE : MeasurableSet[M] E) : MeasurableSpace Ω where
  MeasurableSet' s := MeasurableSet[M] (s ∩ E)
  measurableSet_empty := by simp
  measurableSet_compl s hs := by
    rw [show sᶜ ∩ E = E \ (s ∩ E) by ext; simp; tauto]
    exact hE.diff hs
  measurableSet_iUnion _ hs := Set.iUnion_inter _ _ ▸ MeasurableSet.iUnion hs

theorem OMA.solution : type_of% @OMA.S_mo_220368.main := by
  intro Ω m f S T hS hT _ hlim
  let M : MeasurableSpace Ω := ⨆ n, (hS n).measurableSpace
  have hle (n : ℕ) : S n ≤ T := fun ω => hlim ω ▸ le_iSup (fun n => S n ω) n
  refine le_antisymm (iSup_le fun n => (hS n).measurableSpace_mono hT (hle n)) fun A hA => ?_
  have hsucc (k : ℕ) (x : WithTop ℕ) : (k : WithTop ℕ) < x ↔ ((k + 1 : ℕ) : WithTop ℕ) ≤ x := by
    cases x with
    | top => simp
    | coe v =>
      exact ⟨fun h => WithTop.coe_le_coe.mpr (Nat.lt_iff_add_one_le.mp (WithTop.coe_lt_coe.mp h)),
        fun h => WithTop.coe_lt_coe.mpr (Nat.lt_iff_add_one_le.mpr (WithTop.coe_le_coe.mp h))⟩
  have ht (k : ℕ) : {ω | (k : WithTop ℕ) < T ω} = ⋃ n, {ω | (k : WithTop ℕ) < S n ω} := by
    ext ω; simp only [mem_setOf_eq, mem_iUnion]
    exact ⟨fun h => by by_contra! hn; exact not_le_of_gt h (hlim ω ▸ iSup_le hn),
      fun ⟨n, hn⟩ => hn.trans_le (hle n ω)⟩
  let E : Set Ω := {ω | T ω = ⊤}
  have hE : MeasurableSet[M] E := by
    have heq : E = ⋂ k : ℕ, {ω | (k : WithTop ℕ) < T ω} := by
      ext ω; simp only [E, mem_setOf_eq, mem_iInter]
      refine ⟨fun h k => by simp [h], fun h => ?_⟩
      cases htval : T ω with
      | top => rfl
      | coe t => exact absurd (htval ▸ h t) (by simp)
    rw [heq]
    exact MeasurableSet.iInter fun k => ht k ▸ MeasurableSet.iUnion fun n =>
      le_iSup (fun n => (hS n).measurableSpace) n _ ((hS n).measurableSet_gt' k)
  have htr : (⨆ k, f k) ≤ traceSpace M E hE := iSup_le fun k B hB => by
    change MeasurableSet[M] (B ∩ E)
    have hloc : MeasurableSet[M] (B ∩ {ω | (k : WithTop ℕ) < T ω}) := by
      rw [ht k, inter_iUnion]
      refine MeasurableSet.iUnion fun n => le_iSup (fun n => (hS n).measurableSpace) n _ ?_
      have hB' : MeasurableSet[(isStoppingTime_const f (k + 1)).measurableSpace] B := by
        rw [IsStoppingTime.measurableSpace_const]; exact f.mono (Nat.le_succ k) _ hB
      have hp := ((isStoppingTime_const f (k + 1)).min (hS n)).measurableSpace_mono (hS n)
        (fun _ => min_le_right _ _) _ ((isStoppingTime_const f (k + 1)).measurableSet_inter_le (hS n) B hB')
      convert hp using 2; ext ω; exact hsucc k (S n ω)
    have heq : (B ∩ {ω | (k : WithTop ℕ) < T ω}) ∩ E = B ∩ E := by
      ext ω; simp only [mem_inter_iff, mem_setOf_eq, E]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun ⟨hb, he⟩ => ⟨⟨hb, by simp [he]⟩, he⟩⟩
    rw [← heq]; exact hloc.inter hE
  have hpiece (n : ℕ) : MeasurableSet[M] (A ∩ {ω | T ω ≤ S n ω}) :=
    le_iSup (fun n => (hS n).measurableSpace) n _ <|
      (hT.min (hS n)).measurableSpace_mono (hS n) (fun _ => min_le_right _ _) _
        (hT.measurableSet_inter_le (hS n) A hA)
  have hdec : A = (⋃ n, A ∩ {ω | T ω ≤ S n ω}) ∪ (A ∩ E) := by
    ext ω; simp only [mem_union, mem_iUnion, mem_inter_iff, mem_setOf_eq, E]
    refine ⟨fun hAω => ?_, fun h => by rcases h with ⟨_, hAω, _⟩ | ⟨hAω, _⟩ <;> exact hAω⟩
    cases htval : T ω with
    | top => exact Or.inr ⟨hAω, rfl⟩
    | coe t =>
      refine Or.inl ?_
      rcases t with _ | t
      · exact ⟨0, hAω, bot_le⟩
      · have hlt : ω ∈ {ω | (t : WithTop ℕ) < T ω} := by
          simp only [mem_setOf_eq, htval]
          exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self t)
        rw [ht t] at hlt
        obtain ⟨n, hn⟩ := mem_iUnion.mp hlt
        exact ⟨n, hAω, (hsucc t (S n ω)).mp hn⟩
  rw [hdec]
  exact (MeasurableSet.iUnion hpiece).union (htr _ ((hT.measurableSet A).mp hA).1)
