import OMAReductions.R_Erdos940_erdos_940_variants_large_integers_R1_H3_R1

/-!
Proof of `OMA.R_Erdos940_erdos_940_variants_large_integers_R1_H3_R1.H1`.
-/

theorem OMA.solution : OMA.R_Erdos940_erdos_940_variants_large_integers_R1_H3_R1.H1 := by
  intro h r hr he
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp he
  obtain ⟨n, hn, havoid⟩ := h r hr N
  obtain ⟨S, hcard, hfull, hsum⟩ := hN n hn
  rcases Quotient.exists_rep S with ⟨l, rfl⟩
  change l.length ≤ r at hcard
  let l' : List ℕ := l ++ List.replicate (r - l.length) 0
  have hl' : l'.length = r := by
    simp [l', Nat.add_sub_of_le hcard]
  let v : Fin r → ℕ := fun i => l'[i.val]'(hl'.symm ▸ i.isLt)
  have hv_full : ∀ i : Fin r, r.Full (v i) := by
    intro i
    have hmem : v i ∈ l' := List.getElem_mem _
    rcases List.mem_append.mp hmem with hmeml | hmem0
    · exact hfull _ (Multiset.mem_coe.mpr hmeml)
    · rw [List.eq_of_mem_replicate hmem0]
      exact Nat.Full.zero_right r
  have hv_sum : ∑ i : Fin r, v i = n := by
    have h1 : ∑ i : Fin r, v i = ∑ i : Fin l'.length, l'[i.val] := by
      refine Fintype.sum_equiv (finCongr hl'.symm) _ _ ?_
      intro i
      rfl
    rw [h1, ← List.sum_ofFn, List.ofFn_getElem]
    rw [hsum]
    simp [l']
  exact havoid v hv_full hv_sum
