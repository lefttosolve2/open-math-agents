import FormalConjectures.ErdosProblems.«1182»
open SimpleGraph Finset Fintype
abbrev C := cycleGraph 5
theorem OMA.solution : type_of% @Erdos1182.erdos_1182.variants.brandt := by
  refine Filter.eventually_atTop.2 ⟨99, fun n hn => csSup_le' fun q ⟨_, hq⟩ => ?_⟩
  by_contra! h
  have (L : Fin (83*n) → Fin n × Fin n) : ∃ c : Fin n → Fin 5,
      (∀ x, #{y | c x = c y} ≤ #(range (5*n/12))) ∧ ∀ t, ¬C.Adj (c (L t).1) (c (L t).2) := by
    let E := Sum.elim (fun t => s((L t).1,(L t).2)) fun v => s(⟨0,by omega⟩,v)
    have g : sInf _ = _ := hq (fromEdgeSet (Set.range E))
      (.of_isUniversal fun w h => (fromEdgeSet_adj _).2 ⟨⟨.inr w, rfl⟩, h⟩) (by
        simp
        exact (Set.ncard_le_ncard Set.sdiff_subset).trans ((Finite.card_range_le E).trans (by simp; omega)))
    obtain ⟨⟨T⟩⟩ | ⟨⟨f⟩⟩ := (g ▸ Nat.sInf_mem (Nat.nonempty_of_pos_sInf (by omega))) (C.comap (Fin.ofNat 5 ·))
    · cases (by decide : ∀ i j l, C.Adj i j → C.Adj j l → ¬C.Adj i l) _ _ _
        (T.1.2 (a := 0) (b := 1) (by simp)) (T.1.2 (b := 2) (by simp)) (T.1.2 (by simp))
    · refine ⟨(Fin.ofNat 5 <| f ·), fun x => (card_le_card_of_injOn (fun y => (f y : ℕ)/5) (fun y _ => ?_) fun y hy z hz h => f.injective ?_), fun t h => (f.1.2 ((fromEdgeSet_adj _).2 ⟨⟨.inl t, rfl⟩, fun e => by simp [e] at h⟩)).2 h⟩ <;> simp [Fin.ext_iff] at * <;> omega
  choose c k d using this
  have ⟨z, hz⟩ := exists_lt_card_fiber_of_nsmul_lt_card c (b := (49/50*(n*n):ℝ)^(83*n)) (by
    simp [pow_mul]
    rw [← mul_pow]
    exact pow_lt_pow_left₀ (by rw [mul_pow, ← mul_assoc]; exact mul_lt_of_lt_one_left (by positivity) (by norm_num)) (by positivity) (by omega))
  have ⟨L, l⟩ := card_pos.1 (Nat.cast_pos.1 (hz.trans_le' (by positivity)))
  simp at l
  subst l
  have a := hz.trans_le (Nat.cast_le.2 (card_le_card (t := piFinset fun _ =>
    {p : _ × _ | ¬C.Adj (c L p.1) (c L p.2)}) fun M e => by
      simp at e ⊢
      exact e ▸ d M))
  rw [card_piFinset_const, Nat.cast_pow] at a
  have a := lt_of_pow_lt_pow_left₀ _ (by positivity) a
  let v : Fin 5 → ℤ := ![1,1,-1,-1,0]
  have hv : ∀ i j, ∑ l, v (i-l) * v (j-l) = 7*(if i = j then 1 else 0) + 1 - 4*if ¬C.Adj i j then 1 else 0 := by decide
  have s : 0 ≤ ∑ p : _ × _, ∑ l, v (c L p.1 - l) * v (c L p.2 - l) := by
    simp_rw [sum_prod_type, Fin.sum_univ_five, sum_add_distrib, ← Finset.sum_mul_sum, ← sq]
    positivity
  simp_rw [hv, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_boole] at s
  have b := sum_le_card_nsmul univ _ _ fun x _ => k L x
  simp_rw [card_filter, ← sum_prod_type'] at b
  simp at s b
  have := Nat.div_mul_le_self (5*n) 12
  rify at *
  nlinarith
