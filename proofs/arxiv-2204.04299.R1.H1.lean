import OMAReductions.R_arxiv_2204_04299_R1

/- Credit: @bigdegenenergy -/

open OMA.S_arxiv_2204_04299

section

-- The neighbor sets of the matchings at a fixed vertex are disjoint singletons.
private theorem matchingUnion_card {n k : ℕ} (M : Fin k → SimpleGraph (Fin n))
    (hm : ∀ i v, ∃! w, (M i).Adj v w)
    (hd : Pairwise fun i j => Disjoint (M i) (M j)) (v : Fin n) :
    ((⨆ i, M i).neighborSet v).ncard = k := by
  have hs (i : Fin k) : ((M i).neighborSet v).ncard = 1 := by
    obtain ⟨w, hw, hu⟩ := hm i v
    have hset : (M i).neighborSet v = {w} := by
      ext x
      change (M i).Adj v x ↔ x ∈ ({w} : Set (Fin n))
      rw [Set.mem_singleton_iff]
      exact ⟨hu x, fun h => h.symm ▸ hw⟩
    simp [hset]
  rw [SimpleGraph.neighborSet_iSup, Set.ncard_iUnion_of_finite]
  · simp [hs, finsum_eq_sum_of_fintype]
  · exact fun _ => Set.toFinite _
  · intro i j hij
    exact SimpleGraph.disjoint_neighborSet.mpr (hd hij) v

-- Color the edge from v to its circular successor by the parity of v.
private theorem cycleWithFactors {n : ℕ} (he : Even n) (hn : 4 ≤ n) :
    ∃ C : SimpleGraph (Fin n), IsRealization C (fun _ => 2) ∧
      HasDisjointOneFactors C 2 := by
  obtain ⟨m, hm⟩ := he
  let R (i : Fin 2) (v w : Fin n) : Prop :=
    v.val % 2 = i.val ∧ (v.val + 1 = w.val ∨ (v.val + 1 = n ∧ w.val = 0))
  let M (i : Fin 2) : SimpleGraph (Fin n) :=
    { Adj := fun v w => R i v w ∨ R i w v
      symm := ⟨by
        intro v w h
        exact h.elim Or.inr Or.inl⟩
      loopless := ⟨by
        intro v h
        have hv := v.isLt
        rcases h with h | h <;> dsimp [R] at h <;> omega⟩ }
  have hf (i : Fin 2) (v : Fin n) : ∃! w, (M i).Adj v w := by
    have hv := v.isLt
    have hi := i.isLt
    by_cases hp : v.val % 2 = i.val
    · let w : Fin n := ⟨if v.val + 1 = n then 0 else v.val + 1, by split <;> omega⟩
      refine ⟨w, Or.inl ?_, ?_⟩
      · dsimp [R, w]
        split <;> omega
      · intro x hx
        change R i v x ∨ R i x v at hx
        dsimp [R] at hx
        apply Fin.ext
        dsimp [w]
        split <;> omega
    · let w : Fin n := ⟨if v.val = 0 then n - 1 else v.val - 1, by split <;> omega⟩
      refine ⟨w, Or.inr ?_, ?_⟩
      · dsimp [R, w]
        split <;> omega
      · intro x hx
        change R i v x ∨ R i x v at hx
        dsimp [R] at hx
        apply Fin.ext
        dsimp [w]
        split <;> omega
  have hd : Pairwise fun i j => Disjoint (M i) (M j) := by
    intro i j hij
    rw [← SimpleGraph.disjoint_neighborSet]
    intro v
    rw [Set.disjoint_left]
    intro w hi hj
    change R i v w ∨ R i w v at hi
    change R j v w ∨ R j w v at hj
    dsimp [R] at hi hj
    apply hij
    apply Fin.ext
    omega
  exact ⟨⨆ i, M i, matchingUnion_card M hf hd,
    ⟨M, fun i => ⟨le_iSup M i, hf i⟩, hd⟩⟩

theorem OMA.solution : OMA.R_arxiv_2204_04299_R1.H1 := by
  intro n he hg k
  constructor
  · rintro ⟨G, hG, M, hM, hdis⟩
    let U : SimpleGraph (Fin n) := ⨆ i, M i
    have hle : U ≤ G := iSup_le fun i => (hM i).1
    have hcount (v : Fin n) : ((G \ U).neighborSet v).ncard + k = 2 := by
      have hu : (U.neighborSet v).ncard = k :=
        matchingUnion_card M (fun i => (hM i).2) hdis v
      have hg2 : (G.neighborSet v).ncard = 2 := hG v
      rw [SimpleGraph.neighborSet_sdiff, ← hu, ← hg2]
      exact Set.ncard_sdiff_add_ncard_of_subset (fun _ h => hle h)
    refine ⟨fun v => by have := hcount v; omega, ⟨G \ U, ?_⟩⟩
    intro v
    change ((G \ U).neighborSet v).ncard = 2 - k
    have := hcount v
    omega
  · rintro ⟨hk, _⟩
    by_cases hn : n = 0
    · subst n
      refine ⟨⊥, fun v => Fin.elim0 v, ⟨fun _ => ⊥, ?_, ?_⟩⟩
      · exact fun _ => ⟨le_rfl, fun v => Fin.elim0 v⟩
      · exact fun _ _ _ => disjoint_bot_left
    · let v : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      have hkn := hk v
      obtain ⟨G, hG⟩ := hg
      have hproper : G.neighborSet v ≠ Set.univ := by
        intro h
        have hv : v ∈ G.neighborSet v := h.symm ▸ Set.mem_univ v
        exact G.irrefl hv
      have hlt : 2 < n := by simpa [hG v] using Set.ncard_lt_card hproper
      have hfour : 4 ≤ n := by obtain ⟨m, hm⟩ := he; omega
      obtain ⟨C, hC, M, hM, hd⟩ := cycleWithFactors he hfour
      refine ⟨C, hC, ⟨fun i => M (Fin.castLE hkn i), fun i => hM _, ?_⟩⟩
      intro i j hij
      exact hd (fun e => hij (Fin.ext (congrArg (fun x : Fin 2 => x.val) e)))

end
