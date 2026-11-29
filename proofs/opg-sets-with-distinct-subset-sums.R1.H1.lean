import OMAReductions.R_opg_sets_with_distinct_subset_sums_R1

-- Credit: @dogaozden

theorem OMA.R_opg_sets_with_distinct_subset_sums_R1.H1_holds :
    OMA.R_opg_sets_with_distinct_subset_sums_R1.H1 := by
  intro n S hS _ hsup
  have key : ∀ T : Finset ℕ, (∀ x ∈ T, (T.filter (· < x)).sum id < x) →
      2 ^ T.card ≤ T.sum id + 1 ∧ ∀ b : ℕ, (∀ x ∈ T, x ≤ b) → T.sum id ≤ 2 * b := by
    intro T
    induction T using Finset.induction_on_max with
    | empty => intro _; simp
    | insert a s hlt ih =>
      intro hT
      have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
      have hfa : (insert a s).filter (· < a) = s := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hy, h⟩
          · exact absurd h (lt_irrefl _)
          · exact hy
        · intro hy; exact ⟨Or.inr hy, hlt y hy⟩
      have hs : ∀ x ∈ s, (s.filter (· < x)).sum id < x := by
        intro x hx
        have hfx : (insert a s).filter (· < x) = s.filter (· < x) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hy, h⟩
            · exact absurd (h.trans (hlt x hx)) (lt_irrefl _)
            · exact ⟨hy, h⟩
          · rintro ⟨hy, h⟩; exact ⟨Or.inr hy, h⟩
        have := hT x (Finset.mem_insert_of_mem hx)
        rwa [hfx] at this
      have hsa : s.sum id < a := by
        have := hT a (Finset.mem_insert_self a s)
        rwa [hfa] at this
      obtain ⟨ih1, _⟩ := ih hs
      rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
      refine ⟨?_, fun b hb => ?_⟩
      · simp only [id] at ih1 hsa ⊢
        rw [pow_succ]
        omega
      · have := hb a (Finset.mem_insert_self a s)
        simp only [id] at hsa ⊢
        omega
  obtain ⟨k1, k2⟩ := key S hsup
  have hb : ∀ x ∈ S, x ≤ n := fun x hx => (Finset.mem_Icc.1 (hS hx)).2
  have hpow : 2 ^ S.card ≤ 2 * n + 1 := k1.trans (by have := k2 n hb; omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [h0]; push_cast
    have := div_nonneg hlogn hlog2.le
    linarith
  · have heven : 2 ^ S.card ≤ 2 * n := by
      obtain ⟨j, hj⟩ : ∃ j, S.card = j + 1 := ⟨S.card - 1, by omega⟩
      rw [hj, pow_succ] at hpow ⊢
      omega
    have hn : 1 ≤ n := by
      have : 2 ≤ 2 ^ S.card := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ S.card := Nat.pow_le_pow_right (by norm_num) hpos
      omega
    have hreal : ((2 : ℝ) ^ S.card) ≤ 2 * (n : ℝ) := by exact_mod_cast heven
    have hlog : (S.card : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log n := by
      rw [← Real.log_pow, ← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) hreal
    rw [div_add_one hlog2.ne', le_div_iff₀ hlog2]
    linarith
