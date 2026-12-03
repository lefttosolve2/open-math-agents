import OMAStatements.S_arxiv_2209_04597

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_04597.main := by
  intro C d hne hpos hcop hd hdiv
  classical
  have hfactor : ∀ j : ℕ, ∏ c ∈ C, (if c ∣ j then (c : ℤ) - 1 else -1) =
      ∑ t ∈ C.powerset, (∏ c ∈ t, (if c ∣ j then (c : ℤ) else 0)) * ∏ c ∈ C \ t, (-1 : ℤ) := by
    intro j
    rw [← Finset.prod_add]
    refine Finset.prod_congr rfl (fun c _ => ?_)
    split_ifs <;> ring
  simp_rw [hfactor]
  rw [Finset.sum_comm]
  have hinner : ∀ t ∈ C.powerset, ∑ j ∈ Finset.range d,
      (∏ c ∈ t, (if c ∣ j then (c : ℤ) else 0)) * ∏ c ∈ C \ t, (-1 : ℤ) =
      (d : ℤ) * ∏ c ∈ C \ t, (-1 : ℤ) := by
    intro t ht
    rw [← Finset.sum_mul]
    congr 1
    have ht' : t ⊆ C := Finset.mem_powerset.1 ht
    set m : ℕ := ∏ c ∈ t, c with hm
    have hm0 : 0 < m := Finset.prod_pos (fun c hc => hpos c (ht' hc))
    have hiff : ∀ j : ℕ, (∀ c ∈ t, c ∣ j) ↔ m ∣ j := by
      intro j
      constructor
      · intro h
        have hZ : (∏ c ∈ t, (c : ℤ)) ∣ (j : ℤ) := by
          apply Finset.prod_dvd_of_coprime
          · intro a ha b hb hab
            exact Nat.isCoprime_iff_coprime.2 (hcop (ht' ha) (ht' hb) hab)
          · intro c hc; exact Int.natCast_dvd_natCast.2 (h c hc)
        rw [← Nat.cast_prod] at hZ
        exact Int.natCast_dvd_natCast.1 hZ
      · intro h c hc
        exact (Finset.dvd_prod_of_mem (fun c => c) hc).trans h
    have hmd : m ∣ d := (hiff d).1 (fun c hc => hdiv c (ht' hc))
    have hrw : ∀ j : ℕ, (∏ c ∈ t, (if c ∣ j then (c : ℤ) else 0)) =
        if m ∣ j then (m : ℤ) else 0 := by
      intro j
      rw [Finset.prod_ite_zero]
      by_cases h : m ∣ j
      · rw [if_pos ((hiff j).2 h), if_pos h, hm]
        push_cast
        rfl
      · rw [if_neg (mt (hiff j).1 h), if_neg h]
    simp_rw [hrw]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    obtain ⟨q, hq⟩ := hmd
    have hcount : ((Finset.range d).filter (fun j => m ∣ j)).card = q := by
      have hset : (Finset.range d).filter (fun j => m ∣ j) =
          (Finset.range q).map ⟨(m * ·), mul_right_injective₀ hm0.ne'⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨hj, ⟨i, rfl⟩⟩
          refine ⟨i, ?_, rfl⟩
          rw [hq] at hj
          exact lt_of_mul_lt_mul_left hj (Nat.zero_le m)
        · rintro ⟨i, hi, rfl⟩
          refine ⟨?_, dvd_mul_right m i⟩
          rw [hq]
          exact Nat.mul_lt_mul_of_pos_left hi hm0
      rw [hset, Finset.card_map, Finset.card_range]
    rw [hcount, hq]
    push_cast
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have hzero : ∑ t ∈ C.powerset, ∏ c ∈ C \ t, (-1 : ℤ) = 0 := by
    have h := Finset.prod_add (fun _ : ℕ => (1 : ℤ)) (fun _ => (-1 : ℤ)) C
    simp only [Finset.prod_const_one, one_mul] at h
    rw [← h]
    obtain ⟨c, hc⟩ := hne
    exact Finset.prod_eq_zero hc (by ring)
  rw [hzero, mul_zero]
