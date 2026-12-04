import OMAStatements.S_mo_446718

/-- Fibonacci-Sylvester greedy expansion with all denominators above `M`. -/
theorem OMA.greedy_446718 : ∀ a : ℕ, ∀ b M : ℕ, 0 < b → 0 < M → a * M < b →
    ∃ S : Finset ℕ, (∀ n ∈ S, M < n) ∧ (a : ℚ) / (b : ℚ) = ∑ n ∈ S, 1 / (n : ℚ) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b M hb hM hab
    rcases Nat.eq_zero_or_pos a with h0 | ha
    · subst h0
      exact ⟨∅, by simp, by simp⟩
    obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have h1 := Nat.div_add_mod (b + c) (c + 1)
    have h2 := Nat.mod_lt (b + c) (Nat.succ_pos c)
    set n := (b + c) / (c + 1) with hn
    have hle : b ≤ (c + 1) * n := by linarith
    have hlt : (c + 1) * n ≤ b + c := Nat.le.intro h1
    have hMn : M < n := by
      have : (c + 1) * M < (c + 1) * n := lt_of_lt_of_le hab hle
      exact Nat.lt_of_mul_lt_mul_left this
    have hnpos : 0 < n := lt_trans hM hMn
    have hcb : c + 1 ≤ b := by
      have : (c + 1) * 1 ≤ (c + 1) * M := Nat.mul_le_mul_left _ hM
      linarith
    have ha' : (c + 1) * n - b < c + 1 := by omega
    have hab' : ((c + 1) * n - b) * n < b * n :=
      Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le ha' hcb) hnpos
    obtain ⟨S, hS, hsum⟩ := ih _ ha' (b * n) n (Nat.mul_pos hb hnpos) hnpos hab'
    have hnS : n ∉ S := fun h => lt_irrefl _ (hS n h)
    refine ⟨insert n S, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hMn
      · exact lt_trans hMn (hS k hk)
    · rw [Finset.sum_insert hnS, ← hsum, Nat.cast_sub hle]
      have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
      have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hnpos.ne'
      push_cast
      field_simp
      ring

theorem OMA.solution : type_of% @OMA.S_mo_446718.main := by
  intro r hr
  have hex : ∃ N : ℕ, r < ∑ i ∈ Finset.range N, 1 / ((i : ℚ) + 1) := by
    have h := Real.tendsto_sum_range_one_div_nat_succ_atTop
    obtain ⟨N, hN⟩ := (h.eventually_gt_atTop (r : ℝ)).exists
    refine ⟨N, ?_⟩
    have hc : ((∑ i ∈ Finset.range N, 1 / ((i : ℚ) + 1) : ℚ) : ℝ)
        = ∑ i ∈ Finset.range N, 1 / ((i : ℝ) + 1) := by
      push_cast
      rfl
    rw [← hc] at hN
    exact_mod_cast hN
  have hfind := Nat.find_spec hex
  have hmin := fun k => Nat.find_min hex (m := k)
  rcases Nat.exists_eq_succ_of_ne_zero (n := Nat.find hex) (by
    intro h0
    rw [h0] at hfind
    simp at hfind
    exact absurd hfind (not_lt.mpr hr.le)) with ⟨m, hm⟩
  rw [hm] at hfind
  have hge : ∑ i ∈ Finset.range m, 1 / ((i : ℚ) + 1) ≤ r :=
    not_lt.mp (hmin m (by omega))
  rw [Finset.sum_range_succ] at hfind
  set H := ∑ i ∈ Finset.range m, 1 / ((i : ℚ) + 1) with hH
  set q := r - H with hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q < 1 / ((m : ℚ) + 1) := by linarith
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
  have hcast : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
    have := Int.toNat_of_nonneg hnum
    exact_mod_cast this
  have hqa : ((q.num.toNat : ℕ) : ℚ) / (q.den : ℚ) = q := by
    rw [hcast]
    exact Rat.num_div_den q
  have hden : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hlt : q.num.toNat * (m + 1) < q.den := by
    have hm1 : (0 : ℚ) < (m : ℚ) + 1 := by positivity
    have h3 : ((q.num.toNat : ℕ) : ℚ) / (q.den : ℚ) < 1 / ((m : ℚ) + 1) := by
      rw [hqa]; exact hq1
    rw [div_lt_div_iff₀ hden hm1] at h3
    have h4 : ((q.num.toNat : ℕ) : ℚ) * ((m : ℚ) + 1) < (q.den : ℚ) := by linarith
    exact_mod_cast h4
  obtain ⟨T, hT, hsum⟩ := OMA.greedy_446718 q.num.toNat q.den (m + 1) q.den_pos (Nat.succ_pos m) hlt
  refine ⟨(Finset.range m).image Nat.succ ∪ T, ?_, ?_⟩
  · intro n hn
    rcases Finset.mem_union.mp hn with h | h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact Nat.succ_pos i
    · exact lt_trans (Nat.succ_pos m) (hT n h)
  · have hdisj : Disjoint ((Finset.range m).image Nat.succ) T := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
      have := hT _ h2
      have := Finset.mem_range.mp hi
      omega
    rw [Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => Nat.succ_injective h),
      ← hsum, hqa]
    have : ∑ x ∈ Finset.range m, 1 / ((Nat.succ x : ℕ) : ℚ) = H := by
      rw [hH]
      apply Finset.sum_congr rfl
      intro i _
      push_cast
      rfl
    rw [this, hq]
    ring
