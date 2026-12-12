import OMAReductions.R_Erdos317_erdos_317_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos317_erdos_317_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos317_erdos_317_R2_H2_R1.H1
  intro weight reserved n m hn x hx hx'
  have grid (r : ℕ) (hr : 2^r ≤ n) (q : ℤ) (hq : 0 ≤ q) (hu : q ≤ 2^r) :
      ∃ b : Fin n → Bool, (∀ k, b k = true → reserved r (k.val + 1)) ∧
        weight n b = (q : ℚ) / 2^r := by
    induction r generalizing q with
    | zero =>
      simp only [pow_zero] at hr hu
      let i : Fin n := ⟨0, hr⟩
      interval_cases q
      · exact ⟨fun _ => false, by simp, by simp [weight]⟩
      · refine ⟨fun k => decide (k = i), ?_, ?_⟩
        · intro k hk
          have : k = i := of_decide_eq_true hk
          subst k
          exact ⟨0, le_rfl, rfl⟩
        · simp [weight, ite_div, i]
    | succ r ih =>
      rw [pow_succ] at hu
      have hlt : (2 : ℕ)^r < 2^(r+1) := by
        rw [pow_succ]
        have : 0 < (2 : ℕ)^r := by positivity
        omega
      obtain ⟨b, hb, eb⟩ := ih (hlt.le.trans hr) (q / 2) (by omega) (by omega)
      have extend (k : Fin n) (hk : b k = true) : reserved (r+1) (k.val + 1) := by
        obtain ⟨j,hj,e⟩ := hb k hk
        exact ⟨j, Nat.le_succ_of_le hj, e⟩
      by_cases even : q = q / 2 * 2
      · refine ⟨b, extend, ?_⟩
        have e : (q : ℚ) = ((q / 2 : ℤ) : ℚ) * 2 := by exact_mod_cast even
        rw [eb, pow_succ, e]
        ring
      have odd : q = q / 2 * 2 + 1 := by omega
      let i : Fin n := ⟨2^(r+1) - 1, by omega⟩
      have hi : i.val + 1 = 2^(r+1) := by dsimp [i]; omega
      have off : b i = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨j,hj,e⟩ := hb i h
        have : (2 : ℕ)^j ≤ 2^r := Nat.pow_le_pow_right (by decide) hj
        omega
      refine ⟨fun k => if k = i then true else b k, ?_, ?_⟩
      · intro k hk
        dsimp only at hk
        split at hk
        · subst k
          exact ⟨r+1, le_rfl, hi⟩
        · exact extend k hk
      · have add (k : Fin n) :
            (if (if k = i then true else b k) then (1 : ℚ) else 0) / ((k : ℚ) + 1) =
            (if b k then (1 : ℚ) else 0) / ((k : ℚ) + 1) +
              (if k = i then 1 / ((k : ℚ) + 1) else 0) := by
          by_cases h : k = i
          · subst k
            simp [off]
          · simp [h]
        have ei : (i.val : ℚ) + 1 = 2^(r+1) := by exact_mod_cast hi
        have e : (q : ℚ) = ((q / 2 : ℤ) : ℚ) * 2 + 1 := by exact_mod_cast odd
        unfold weight at eb ⊢
        simp only [add, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          if_true, eb, ei]
        rw [pow_succ, e]
        ring
  apply grid m hn
  · exact Int.floor_nonneg.mpr (by positivity)
  · rw [← Int.cast_le (R := ℚ)]
    refine (Int.floor_le _).trans ?_
    push_cast
    exact mul_le_of_le_one_right (by positivity) hx'
