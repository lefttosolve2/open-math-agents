import OMAStatements.S_arxiv_2506_23498
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_23498.main := by
  intro b hpos hb ε hε
  have htail : ∃ N : ℕ, ∑' k, b (k + N) < ε / 4 := by
    have h := tendsto_sum_nat_add b
    have h2 := (tendsto_order.1 h).2 (ε / 4) (by positivity)
    exact h2.exists
  obtain ⟨N, hN⟩ := htail
  apply Set.Finite.subset (Set.finite_Iic (⌈2 * (N : ℝ) / ε⌉₊))
  rintro m ⟨hm0, hm⟩
  simp only [Set.mem_Iic]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hfin : ({j | 1 / (2 * (m : ℝ)) < b j} : Set ℕ).Finite := by
    have hpos' : (0 : ℝ) < 1 / (2 * (m : ℝ)) := by positivity
    have h1 := hb.tendsto_atTop_zero.eventually (gt_mem_nhds hpos')
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 h1
    apply Set.Finite.subset (Finset.range J).finite_toSet
    intro j hj
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hcon
    have hJj := hJ j (not_lt.1 hcon)
    have hj' : 1 / (2 * (m : ℝ)) < b j := hj
    linarith
  rw [Set.ncard_eq_toFinset_card _ hfin] at hm
  have hTmem : ∀ j ∈ hfin.toFinset, 1 / (2 * (m : ℝ)) < b j := by
    intro j hj
    exact (Set.Finite.mem_toFinset hfin).1 hj
  generalize hfin.toFinset = T at hm hTmem
  have hsplit : (T.filter (fun j => j < N)).card + (T.filter (fun j => ¬ j < N)).card = T.card :=
    Finset.card_filter_add_card_filter_not (fun j => j < N)
  have h1 : (T.filter (fun j => j < N)).card ≤ N := by
    calc (T.filter (fun j => j < N)).card ≤ (Finset.range N).card := by
          apply Finset.card_le_card
          intro j hj
          have := (Finset.mem_filter.1 hj).2
          exact Finset.mem_range.2 this
      _ = N := Finset.card_range N
  have hT₂mem : ∀ j ∈ T.filter (fun j => ¬ j < N), N ≤ j ∧ 1 / (2 * (m : ℝ)) < b j := by
    intro j hj
    have hj' := Finset.mem_filter.1 hj
    exact ⟨not_lt.1 hj'.2, hTmem j hj'.1⟩
  generalize T.filter (fun j => ¬ j < N) = T₂ at hsplit hT₂mem
  generalize T.filter (fun j => j < N) = T₁ at hsplit h1
  have h2 : (T₂.card : ℝ) * (1 / (2 * (m : ℝ))) ≤ ∑ j ∈ T₂, b j := by
    have h := Finset.card_nsmul_le_sum T₂ b (1 / (2 * (m : ℝ)))
      (fun j hj => (hT₂mem j hj).2.le)
    rw [nsmul_eq_mul] at h
    exact h
  have h3 : ∑ j ∈ T₂, b j ≤ ∑' k, b (k + N) := by
    have hsum : Summable (fun k => b (k + N)) := (summable_nat_add_iff N).2 hb
    have himg : ∑ j ∈ T₂, b j = ∑ k ∈ T₂.image (fun j => j - N), b (k + N) := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [Nat.sub_add_cancel (hT₂mem j hj).1]
      · intro x hx y hy h
        have hx' := (hT₂mem x (Finset.mem_coe.1 hx)).1
        have hy' := (hT₂mem y (Finset.mem_coe.1 hy)).1
        simp only at h
        omega
    rw [himg]
    exact hsum.sum_le_tsum _ (fun j _ => (hpos _).le)
  have h4 : (T₂.card : ℝ) < (m : ℝ) * ε / 2 := by
    have h5 : (T₂.card : ℝ) * (1 / (2 * (m : ℝ))) < ε / 4 := lt_of_le_of_lt (h2.trans h3) hN
    have h6 : (T₂.card : ℝ) * (1 / (2 * (m : ℝ))) = (T₂.card : ℝ) / (2 * (m : ℝ)) := by ring
    rw [h6, div_lt_iff₀ (by positivity)] at h5
    linarith
  have hcard : (T.card : ℝ) = (T₁.card : ℝ) + (T₂.card : ℝ) := by
    exact_mod_cast hsplit.symm
  have h1R : (T₁.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
  have h7 : (m : ℝ) * ε / 2 < (N : ℝ) := by linarith
  have h8 : (m : ℝ) < 2 * (N : ℝ) / ε := by
    rw [lt_div_iff₀ hε]
    linarith
  have h9 : (m : ℝ) < (⌈2 * (N : ℝ) / ε⌉₊ : ℝ) := lt_of_lt_of_le h8 (Nat.le_ceil _)
  have h10 : m < ⌈2 * (N : ℝ) / ε⌉₊ := by exact_mod_cast h9
  exact h10.le
