import OMAStatements.S_mo_446259

open OMA.S_mo_446259

private noncomputable def chainLen {n : ℕ} (p : Finset (Equiv.Perm (Fin n)))
    (v : Fin n) : ℕ := by
  classical
  exact 1 + (Finset.univ.filter (fun u => before p u v)).attach.sup
    (fun u => chainLen p u.val)
termination_by v.val
decreasing_by
  exact (Finset.mem_filter.mp u.property).2.1

private theorem recurrence {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) (v : Fin n) :
    chainLen p v = 1 + (Finset.univ.filter (fun u => before p u v)).sup (chainLen p) := by
  classical
  rw [chainLen, Finset.sup_attach]

private theorem attained {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) (v : Fin n) :
    ∃ t : List (Fin n), (v :: t).Pairwise (fun b a => before p a b) ∧
      (v :: t).length = chainLen p v := by
  classical
  induction v using (measure (fun v : Fin n => v.val)).wf.induction with
  | h v ih =>
    let pred := Finset.univ.filter (fun u => before p u v)
    by_cases h : pred.Nonempty
    · obtain ⟨u, hu, he⟩ := pred.exists_mem_eq_sup h (chainLen p)
      have huv := (Finset.mem_filter.mp hu).2
      obtain ⟨t, ht, hlen⟩ := ih u huv.1
      refine ⟨u :: t, List.pairwise_cons.mpr ⟨?_, ht⟩, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact huv
        · have hau := (List.pairwise_cons.mp ht).1 a ha
          exact ⟨hau.1.trans huv.1, fun q hq => (hau.2 q hq).trans (huv.2 q hq)⟩
      · rw [List.length_cons, hlen, recurrence p v]
        change chainLen p u + 1 = 1 + pred.sup (chainLen p)
        rw [he, Nat.add_comm]
    · refine ⟨[], by simp, ?_⟩
      rw [recurrence]
      change ([v] : List (Fin n)).length = 1 + pred.sup (chainLen p)
      simp [Finset.not_nonempty_iff_eq_empty.mp h]

private theorem bounded {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) (v : Fin n)
    (t : List (Fin n)) (h : (v :: t).Pairwise (fun b a => before p a b)) :
    (v :: t).length ≤ chainLen p v := by
  classical
  induction t generalizing v with
  | nil => rw [recurrence]; simp
  | cons u t ih =>
    have huv := (List.pairwise_cons.mp h).1 u (by simp)
    have htail := ih u (List.pairwise_cons.mp h).2
    have he : chainLen p u ≤
        (Finset.univ.filter (fun a => before p a v)).sup (chainLen p) :=
      Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
    rw [recurrence, List.length_cons]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_446259.main := by
  classical
  intro n p
  refine ⟨chainLen p, recurrence p, ?_⟩
  have bound (t : List (Fin n)) (ht : t.Pairwise (fun b a => before p a b)) :
      t.length ≤ Finset.univ.sup (chainLen p) := by
    cases t with
    | nil => simp
    | cons v t =>
      exact (bounded p v t ht).trans (Finset.le_sup (Finset.mem_univ _))
  by_cases h : (Finset.univ : Finset (Fin n)).Nonempty
  · obtain ⟨v, _, hv⟩ := Finset.univ.exists_mem_eq_sup h (chainLen p)
    obtain ⟨t, ht, he⟩ := attained p v
    exact ⟨v :: t, ht, he.trans hv.symm, fun s hs => (bound s hs).trans_eq (he.trans hv.symm).symm⟩
  · have hz : Finset.univ.sup (chainLen p) = 0 := by
      simp [Finset.not_nonempty_iff_eq_empty.mp h]
    exact ⟨[], by simp, hz.symm, fun t ht => (bound t ht).trans_eq hz⟩
