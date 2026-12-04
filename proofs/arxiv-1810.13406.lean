import OMAStatements.S_arxiv_1810_13406

open OMA.S_arxiv_1810_13406

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_13406.main := by
  classical
  intro E V edges src dst label n ordered
  let cut (t : ℕ) := edges.filter (fun e => src e ≤ t ∧ t < dst e)
  let q := Ideal.Quotient.mk (vertexIdeal edges src dst label n)
  have first_cut : cut 0 = outgoing edges src 0 := by
    ext e
    simp only [cut, outgoing, Finset.mem_filter]
    by_cases he : e ∈ edges
    · have bounds := ordered e he
      simp only [he, true_and]
      omega
    · simp [he]
  have last_cut : cut n = incoming edges dst (n + 1) := by
    ext e
    simp only [cut, incoming, Finset.mem_filter]
    by_cases he : e ∈ edges
    · have bounds := ordered e he
      simp only [he, true_and]
      omega
    · simp [he]
  have quotient_product_union (s r : Finset E) (disjoint : Disjoint s r) :
      q (edgeProduct label (s ∪ r)) = q (edgeProduct label s) * q (edgeProduct label r) := by
    simp only [edgeProduct, Finset.prod_union disjoint, map_mul]
  have step (t : ℕ) (ht : t + 1 ≤ n) :
      q (edgeProduct label (cut t)) = q (edgeProduct label (cut (t + 1))) := by
    let common := edges.filter (fun e => src e ≤ t ∧ t + 1 < dst e)
    have before : cut t = common ∪ incoming edges dst (t + 1) := by
      ext e
      simp only [cut, common, incoming, Finset.mem_union, Finset.mem_filter]
      by_cases he : e ∈ edges
      · have bounds := ordered e he
        simp only [he, true_and]
        omega
      · simp [he]
    have after : cut (t + 1) = common ∪ outgoing edges src (t + 1) := by
      ext e
      simp only [cut, common, outgoing, Finset.mem_union, Finset.mem_filter]
      by_cases he : e ∈ edges
      · have bounds := ordered e he
        simp only [he, true_and]
        omega
      · simp [he]
    have disjoint_in : Disjoint common (incoming edges dst (t + 1)) := by
      apply Finset.disjoint_left.mpr
      intro e hc hi
      simp only [common, incoming, Finset.mem_filter] at hc hi
      omega
    have disjoint_out : Disjoint common (outgoing edges src (t + 1)) := by
      apply Finset.disjoint_left.mpr
      intro e hc ho
      simp only [common, outgoing, Finset.mem_filter] at hc ho
      omega
    have vertex_relation :
        q (edgeProduct label (incoming edges dst (t + 1))) =
          q (edgeProduct label (outgoing edges src (t + 1))) := by
      apply Ideal.Quotient.eq.mpr
      apply Ideal.subset_span
      exact ⟨t + 1, Nat.zero_lt_succ t, ht, rfl⟩
    rw [before, after, quotient_product_union _ _ disjoint_in,
      quotient_product_union _ _ disjoint_out, vertex_relation]
  have sweep (t : ℕ) (ht : t ≤ n) :
      q (edgeProduct label (cut 0)) = q (edgeProduct label (cut t)) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      exact (ih (Nat.le_of_succ_le ht)).trans (step t ht)
  rw [← first_cut, ← last_cut]
  exact sweep n (Nat.le_refl n)
