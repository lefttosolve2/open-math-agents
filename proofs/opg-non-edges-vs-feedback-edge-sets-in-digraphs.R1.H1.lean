import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1

-- Credit: @dogaozden

open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs in
theorem OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1.H1_holds : OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1.H1 := by
  intro V _ _ G _ hshort h0
  have htot : ∀ u v : V, u ≠ v → G.Adj u v ∨ G.Adj v u := by
    intro u v huv
    by_contra hne
    push_neg at hne
    have hmem : (u, v) ∈ Finset.univ.filter
        (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, huv, hne.1, hne.2⟩
    have hpos := Finset.card_pos.2 ⟨_, hmem⟩
    unfold orderedNonEdges at h0
    omega
  have hacyc : ∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle G c := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro c hcyc
      by_cases hm : m ≤ 3
      · exact hshort m c hm hcyc
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
      obtain ⟨_, hinj, hadj⟩ := hcyc
      let d : ℕ → V := fun i => if hi : i < k + 4 then c ⟨i, hi⟩ else c 0
      have hd : ∀ i (hi : i < k + 4), d i = c ⟨i, hi⟩ := fun i hi => dif_pos hi
      have hdinj : ∀ i j, i < k + 4 → j < k + 4 → d i = d j → i = j := by
        intro i j hi hj h
        rw [hd i hi, hd j hj] at h
        exact Fin.mk.inj_iff.1 (hinj h)
      have hstep : ∀ i, i + 1 < k + 4 → G.Adj (d i) (d (i + 1)) := by
        intro i hi
        have := hadj ⟨i, by omega⟩
        rw [finRotate_apply] at this
        have hv : ((⟨i, by omega⟩ : Fin (k + 4)) + 1).val = i + 1 := by
          rw [Fin.val_add_one]
          split_ifs with hl
          · exact absurd (congrArg Fin.val hl) (by simp; omega)
          · rfl
        rw [hd i (by omega), hd (i + 1) hi]
        convert this using 2
        exact Fin.ext hv.symm
      have hlast : G.Adj (d (k + 3)) (d 0) := by
        have := hadj ⟨k + 3, by omega⟩
        rw [finRotate_apply] at this
        have hv : ((⟨k + 3, by omega⟩ : Fin (k + 4)) + 1).val = 0 := by
          rw [Fin.val_add_one]
          split_ifs with hl
          · rfl
          · exact absurd (Fin.ext (by simp)) hl
        rw [hd (k + 3) (by omega), hd 0 (by omega)]
        convert this using 2
        exact Fin.ext hv.symm
      have h02 : d 0 ≠ d 2 := fun h => absurd (hdinj 0 2 (by omega) (by omega) h) (by omega)
      rcases htot (d 0) (d 2) h02 with h | h
      · -- shortcut: drop c 1
        let f : ℕ → ℕ := fun t => if t = 0 then 0 else t + 1
        let c' : Fin (k + 3) → V := fun j => d (f j.val)
        apply ih (k + 3) (by omega) c'
        refine ⟨by omega, ?_, ?_⟩
        · intro j1 j2 hj
          have := hdinj (f j1.val) (f j2.val) (by simp only [f]; split_ifs <;> omega)
            (by simp only [f]; split_ifs <;> omega) hj
          apply Fin.ext
          simp only [f] at this
          split_ifs at this <;> omega
        · intro j
          rw [finRotate_apply]
          simp only [c']
          rw [Fin.val_add_one]
          split_ifs with hl
          · have hj : j.val = k + 2 := by rw [hl]; simp
            simp only [f, hj]
            simpa using hlast
          · by_cases hj0 : j.val = 0
            · simp only [f, hj0]
              simpa using h
            · have hj1 : j.val + 1 < k + 3 := by
                have := j.isLt
                have : j.val ≠ k + 2 := fun e => hl (Fin.ext (by simp [e]))
                omega
              simp only [f, hj0]
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
              exact hstep (j.val + 1) (by omega)
      · -- directed triangle c 0 → c 1 → c 2 → c 0
        let t : Fin 3 → V := fun i => d i.val
        apply hshort 3 t le_rfl
        refine ⟨by norm_num, ?_, ?_⟩
        · intro i j hij
          exact Fin.ext (hdinj i.val j.val (by omega) (by omega) hij)
        · intro i
          fin_cases i
          · exact hstep 0 (by omega)
          · exact hstep 1 (by omega)
          · exact h
  refine ⟨∅, by simp, ?_, by simp⟩
  intro m c ⟨hm, hinj, hadj⟩
  exact hacyc m c ⟨hm, hinj, fun i => (hadj i).1⟩
