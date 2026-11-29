import OMAStatements.S_oeis_a140356

/-!
For every n ≥ 4, every term summand n m = 1 / C(n, m) - triangle n m is at most 0,
and the m = 2 term is at most 1 - 2! = -1, so rowSum n ≤ -1 and cannot tend to 0.
-/

open OMA.S_oeis_a140356 Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a140356.main) := by
  intro hlim
  have hev : ∀ᶠ n in atTop, (-1 / 2 : ℝ) < rowSum n :=
    hlim.eventually (Ioi_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let n : ℕ := max N 4
  have hnN : N ≤ n := le_max_left N 4
  have hn4 : 4 ≤ n := le_max_right N 4
  have hgt : (-1 / 2 : ℝ) < rowSum n := hN n hnN
  have hterm_le : ∀ m ∈ Finset.range (n + 1), summand n m ≤ 0 := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hchoose_pos : (1 : ℝ) ≤ (n.choose m : ℝ) := by
      exact_mod_cast Nat.choose_pos hmn
    have hinv_le : 1 / (n.choose m : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hchoose_pos
    have htri_ge : (1 : ℝ) ≤ (triangle n m : ℝ) := by
      unfold triangle
      split_ifs
      · exact_mod_cast Nat.factorial_pos m
      · exact_mod_cast Nat.factorial_pos (n - m)
    unfold summand
    linarith
  have h2_mem : 2 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have h2_le : summand n 2 ≤ -1 := by
    have hchoose_pos : (1 : ℝ) ≤ (n.choose 2 : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
    have hinv_le : 1 / (n.choose 2 : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hchoose_pos
    have htri2 : triangle n 2 = 2 := by
      unfold triangle
      rw [if_pos (by omega : 2 ≤ n / 2)]
      norm_num
    unfold summand
    rw [htri2]
    norm_num at hinv_le ⊢
    linarith
  have hsum_le : rowSum n ≤ -1 := by
    unfold rowSum
    calc ∑ m ∈ Finset.range (n + 1), summand n m
        = summand n 2 + ∑ m ∈ (Finset.range (n + 1)).erase 2, summand n m :=
          (Finset.add_sum_erase _ _ h2_mem).symm
      _ ≤ summand n 2 + ∑ _m ∈ (Finset.range (n + 1)).erase 2, (0 : ℝ) :=
          add_le_add le_rfl (Finset.sum_le_sum fun m hm => hterm_le m (Finset.mem_of_mem_erase hm))
      _ = summand n 2 := by simp
      _ ≤ -1 := h2_le
  linarith
