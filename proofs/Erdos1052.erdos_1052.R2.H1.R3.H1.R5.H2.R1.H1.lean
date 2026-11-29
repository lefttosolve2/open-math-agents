import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H2_R1.H1 := by
  classical
  intro A f
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro inj noLoop
    rcases A.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨q, pred⟩ : ∃ q : ℕ, ∀ x ∈ A, f x = p → x = q := by
      by_cases h : ∃ y ∈ A, f y = p
      · obtain ⟨y, hy, eq⟩ := h
        exact ⟨y, fun x hx he => inj hx hy (he.trans eq.symm)⟩
      · exact ⟨p, fun x hx he => (h ⟨x, hx, he⟩).elim⟩
    let R := (((A.erase p).erase (f p)).erase q)
    have memR {x : ℕ} : x ∈ R ↔ x ≠ q ∧ x ≠ f p ∧ x ≠ p ∧ x ∈ A := by
      simp only [R, Finset.mem_erase]
    have sub : R ⊆ A := fun x hx => (memR.mp hx).2.2.2
    have smaller : R ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨sub, by
      intro eq
      have h := memR.mp (eq.symm ▸ hp : p ∈ R)
      exact h.2.2.1 rfl⟩
    obtain ⟨B, hB, disj, count⟩ := ih R smaller
      (inj.mono (by exact_mod_cast sub)) (fun x hx => noLoop x (sub hx))
    have kept {x : ℕ} (hx : x ∈ B) := memR.mp (hB hx)
    have fresh : p ∉ B := fun hpB => (kept hpB).2.2.1 rfl
    refine ⟨insert p B, Finset.insert_subset hp (hB.trans sub), ?_, ?_⟩
    · apply Finset.disjoint_left.mpr
      intro x hx him
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp him
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rcases Finset.mem_insert.mp hx with eq | hx
        · exact noLoop _ hp eq
        · exact (kept hx).2.1 rfl
      · rcases Finset.mem_insert.mp hx with eq | hx
        · exact (kept hy).1 (pred y (sub (hB hy)) eq)
        · exact Finset.disjoint_left.mp disj hx (Finset.mem_image_of_mem f hy)
    · have cost (S : Finset ℕ) (x : ℕ) : S.card ≤ (S.erase x).card + 1 := by
        by_cases hx : x ∈ S
        · rw [Finset.card_erase_of_mem hx]
          have := Finset.card_pos.mpr ⟨x, hx⟩
          omega
        · simp [Finset.erase_eq_of_notMem hx]
      have := cost A p
      have := cost (A.erase p) (f p)
      have := cost ((A.erase p).erase (f p)) q
      dsimp [R] at count
      rw [Finset.card_insert_of_notMem fresh]
      omega
