import OMAStatements.S_arxiv_1810_13406

open OMA.S_arxiv_1810_13406 Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_13406.main := by
  intro E V edges src dst label n h
  classical
  let I := vertexIdeal edges src dst label n
  let q := Ideal.Quotient.mk I
  let p (s : Finset E) := q (edgeProduct label s)
  let cut (k : ℕ) := edges.filter fun e => src e ≤ k ∧ k < dst e
  let through (k : ℕ) := edges.filter fun e => src e ≤ k ∧ k+1 < dst e
  have pu (s t : Finset E) (hd : Disjoint s t) : p (s ∪ t) = p s * p t := by
    simp only [p, edgeProduct, Finset.prod_union hd, map_mul]
  have first : cut 0 = outgoing edges src 0 := by
    ext e
    simp only [cut, outgoing, mem_filter]
    constructor
    · exact fun ⟨he,hs,_⟩ => ⟨he, Nat.eq_zero_of_le_zero hs⟩
    · rintro ⟨he,hs⟩
      exact ⟨he, hs.le, hs ▸ (h e he).1⟩
  have last : cut n = incoming edges dst (n+1) := by
    ext e
    simp only [cut, incoming, mem_filter]
    constructor
    · rintro ⟨he, _, hdst⟩
      have hh := (h e he).2
      exact ⟨he, by omega⟩
    · rintro ⟨he, hdst⟩
      have hh := (h e he).1
      exact ⟨he, by omega, by omega⟩
  have step (k : ℕ) (hk : k < n) : p (cut k) = p (cut (k+1)) := by
    have hp₁ : cut k = through k ∪ incoming edges dst (k+1) := by
      ext e
      simp only [cut, through, incoming, mem_filter, mem_union]
      constructor
      · rintro ⟨he, hs, hd⟩
        by_cases hh : dst e = k+1
        · exact Or.inr ⟨he,hh⟩
        · exact Or.inl ⟨he,hs,by omega⟩
      · rintro (⟨he,hs,hd⟩ | ⟨he,hd⟩)
        · exact ⟨he,hs,by omega⟩
        · have hh := (h e he).1
          exact ⟨he,by omega,by omega⟩
    have hp₂ : cut (k+1) = through k ∪ outgoing edges src (k+1) := by
      ext e
      simp only [cut, through, outgoing, mem_filter, mem_union]
      constructor
      · rintro ⟨he, hs, hd⟩
        by_cases hh : src e = k+1
        · exact Or.inr ⟨he,hh⟩
        · exact Or.inl ⟨he,by omega,hd⟩
      · rintro (⟨he,hs,hd⟩ | ⟨he,hs⟩)
        · exact ⟨he,by omega,hd⟩
        · have hh := (h e he).1
          exact ⟨he,by omega,by omega⟩
    have hd₁ : Disjoint (through k) (incoming edges dst (k+1)) := by
      rw [Finset.disjoint_left]
      intro e he he'
      have h₁ := (mem_filter.mp he).2.2
      have h₂ := (mem_filter.mp he').2
      omega
    have hd₂ : Disjoint (through k) (outgoing edges src (k+1)) := by
      rw [Finset.disjoint_left]
      intro e he he'
      have h₁ := (mem_filter.mp he).2.1
      have h₂ := (mem_filter.mp he').2
      omega
    have he : p (incoming edges dst (k+1)) = p (outgoing edges src (k+1)) := by
      apply Ideal.Quotient.eq.mpr
      apply Ideal.subset_span
      exact ⟨k+1, Nat.succ_pos k, Nat.succ_le_of_lt hk, rfl⟩
    rw [hp₁, hp₂, pu _ _ hd₁, pu _ _ hd₂, he]
  have ht (k : ℕ) (hk : k ≤ n) : p (cut 0) = p (cut k) := by
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (Nat.le_of_succ_le hk)).trans (step k (Nat.lt_of_succ_le hk))
  have he := ht n le_rfl
  rw [first, last] at he
  exact he
