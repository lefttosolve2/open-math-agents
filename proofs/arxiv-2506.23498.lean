import OMAStatements.S_arxiv_2506_23498

-- Proof against a statement another account has sent (pull request 142439); not merged yet.
-- Pick N with sum_{j >= N} b_j < eps/4. If |S_m| >= m eps, then S_m has at least m eps - N
-- elements j >= N, each with b_j > 1/(2m), so (m eps - N)/(2m) < eps/4, i.e. m < 2N/eps.

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_23498.main := by
  classical
  intro b hb hsum ε hε
  have htail : Filter.Tendsto (fun N => ∑' j, b (j + N)) Filter.atTop (nhds 0) :=
    tendsto_sum_nat_add b
  obtain ⟨N, hN⟩ := (htail.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 4))).exists
  apply (Set.finite_lt_nat (⌈2 * (N : ℝ) / ε⌉₊ + 1)).subset
  rintro m ⟨hm0, hmS⟩
  simp only [Set.mem_setOf_eq]
  by_contra hge
  push_neg at hge
  have hmR : (2 * (N : ℝ) / ε) + 1 ≤ m := by
    have h1 := Nat.le_ceil (2 * (N : ℝ) / ε)
    have h2 : ((⌈2 * (N : ℝ) / ε⌉₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hge
    push_cast at h2
    linarith
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  set S : Set ℕ := {j | 1 / (2 * (m : ℝ)) < b j} with hS
  have hSfin : S.Finite := by
    by_contra hinf
    rw [Set.Infinite.ncard hinf] at hmS
    push_cast at hmS
    nlinarith
  set T := hSfin.toFinset with hT
  have hcard : S.ncard = T.card := Set.ncard_eq_toFinset_card S hSfin
  -- elements of T at or beyond N
  set A := T.filter (fun j => N ≤ j) with hA
  have hAcard : (T.card : ℝ) - N ≤ A.card := by
    have h1 : T ⊆ A ∪ Finset.range N := by
      intro j hj
      by_cases hjN : N ≤ j
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, hjN⟩)
      · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le A (Finset.range N))
    rw [Finset.card_range] at h2
    have : (T.card : ℝ) ≤ A.card + N := by exact_mod_cast h2
    linarith
  have hAsum : (A.card : ℝ) * (1 / (2 * (m : ℝ))) ≤ ∑ j ∈ A, b j := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro j hj
    have hjT := (Finset.mem_filter.mp hj).1
    rw [hT, Set.Finite.mem_toFinset] at hjT
    exact le_of_lt hjT
  have hAtail : ∑ j ∈ A, b j ≤ ∑' j, b (j + N) := by
    have hshift : ∑ j ∈ A, b j = ∑ j ∈ A.image (fun j => j - N), b (j + N) := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [Nat.sub_add_cancel (Finset.mem_filter.mp hj).2]
      · intro x hx y hy hxy
        have := (Finset.mem_filter.mp hx).2
        have := (Finset.mem_filter.mp hy).2
        simp only at hxy
        omega
    rw [hshift]
    exact Summable.sum_le_tsum _ (fun j _ => (hb _).le) ((summable_nat_add_iff N).mpr hsum)
  have hmain : ((m : ℝ) * ε - N) * (1 / (2 * (m : ℝ))) < ε / 4 := by
    have hmS' : (m : ℝ) * ε ≤ T.card := by rw [← hcard]; exact hmS
    have hpos : (0 : ℝ) < 1 / (2 * (m : ℝ)) := by positivity
    calc ((m : ℝ) * ε - N) * (1 / (2 * (m : ℝ)))
        ≤ (A.card : ℝ) * (1 / (2 * (m : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ hpos.le; linarith
      _ ≤ ∑' j, b (j + N) := hAsum.trans hAtail
      _ < ε / 4 := hN
  have hmε : 2 * (N : ℝ) < (m : ℝ) * ε := by
    have := mul_le_mul_of_nonneg_right hmR hε.le
    rw [add_mul, div_mul_cancel₀ _ hε.ne'] at this
    linarith
  have : ((m : ℝ) * ε - N) * (1 / (2 * (m : ℝ))) = ε / 2 - N / (2 * m) := by
    field_simp
  rw [this] at hmain
  have hNm : (N : ℝ) / (2 * m) < ε / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  linarith
