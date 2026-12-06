import OMAStatements.S_mo_480978

open OMA.S_mo_480978

private lemma play_eq_iff_mem_candidates {n : ℕ} (h : Hist n) (d : Deal n) :
    play d h.length = h ↔ d ∈ candidates h := by
  induction h with
  | nil =>
    simp [play, candidates]
  | cons r h' ih =>
    simp only [List.length_cons, play, candidates, Set.mem_ofPred_eq, List.cons.injEq]
    constructor
    · rintro ⟨hrec, hplay⟩
      have hmem : d ∈ candidates h' := ih.mp hplay
      refine ⟨hmem, ?_⟩
      rw [hplay] at hrec
      exact hrec
    · rintro ⟨hmem, hrec⟩
      have hplay : play d h'.length = h' := ih.mpr hmem
      refine ⟨?_, hplay⟩
      rw [hplay]
      exact hrec

theorem OMA.solution : type_of% @OMA.S_mo_480978.main := by
  intro n _ h i x _ _ _ b
  unfold survival
  have hset_all : {d : Deal n | play d h.length = h} = candidates h := by
    ext d
    exact play_eq_iff_mem_candidates h d
  have hset_win : ∀ c : Bool,
      {d : Deal n | play d h.length = h ∧ win h d i c} =
        candidates h ∩ {d : Deal n | win h d i c} := by
    intro c
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, play_eq_iff_mem_candidates]
  rw [hset_all, hset_win b, hset_win (strategy h i x)]
  refine ENNReal.div_le_div_right ?_ _
  unfold strategy vote
  by_cases hle :
      mass i x (candidates h ∩ {d | win h d i false}) ≤
        mass i x (candidates h ∩ {d | win h d i true})
  · simp only [hle, decide_true]
    cases b
    · exact hle
    · exact le_rfl
  · simp only [hle, decide_false]
    cases b
    · exact le_rfl
    · exact (not_le.mp hle).le
