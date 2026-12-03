import OMAStatements.S_arxiv_2506_23498
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_23498.main := by
  intro b hb hs ε hε
  obtain ⟨J, hJ⟩ : ∃ J, ∑' j, b j - ∑ i ∈ Finset.range J, b i < ε / 4 := by
    have := (hs.hasSum.tendsto_sum_nat).eventually
      (Ioi_mem_nhds (show ∑' j, b j - ε / 4 < ∑' j, b j by linarith))
    obtain ⟨J, hJ⟩ := this.exists
    exact ⟨J, by simp only at hJ; linarith⟩
  apply (Set.finite_Iic (⌈2 * (J : ℝ) / ε⌉₊)).subset
  rintro m ⟨hm, hmε⟩
  simp only [Set.mem_Iic]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hδ : (0 : ℝ) < 1 / (2 * (m : ℝ)) := by positivity
  have hfin : ({j | 1 / (2 * (m : ℝ)) < b j} : Set ℕ).Finite := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((hs.tendsto_atTop_zero).eventually (Iio_mem_nhds hδ))
    apply (Set.finite_lt_nat N).subset
    intro j hj
    by_contra h
    simp only [Set.mem_setOf_eq, not_lt] at h
    exact absurd (hN j h) (not_lt.mpr (le_of_lt hj))
  have hcard := Set.ncard_eq_toFinset_card _ hfin
  set Tf := hfin.toFinset with hTf
  set F := Tf.filter (fun j => J ≤ j) with hF
  have h1 : Tf.card ≤ J + F.card := by
    calc Tf.card ≤ (Finset.range J ∪ F).card := by
          apply Finset.card_le_card
          intro j hj
          by_cases h : j < J
          · exact Finset.mem_union_left _ (Finset.mem_range.mpr h)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, by omega⟩)
      _ ≤ (Finset.range J).card + F.card := Finset.card_union_le _ _
      _ = J + F.card := by rw [Finset.card_range]
  have h2 : (F.card : ℝ) * (1 / (2 * (m : ℝ))) ≤ ∑ j ∈ F, b j := by
    have := Finset.card_nsmul_le_sum F b (1 / (2 * (m : ℝ))) (fun j hj => by
      have hj' := (Finset.mem_filter.mp hj).1
      rw [hTf, Set.Finite.mem_toFinset] at hj'
      exact le_of_lt hj')
    simpa [nsmul_eq_mul] using this
  have h3 : ∑ j ∈ F, b j ≤ ∑' j, b j - ∑ i ∈ Finset.range J, b i := by
    have hdisj : Disjoint (Finset.range J) F := by
      rw [Finset.disjoint_left]
      intro j hj hjF
      have := (Finset.mem_filter.mp hjF).2
      rw [Finset.mem_range] at hj
      omega
    have := hs.sum_le_tsum (Finset.range J ∪ F) (fun j _ => (hb j).le)
    rw [Finset.sum_union hdisj] at this
    linarith
  have h4 : (F.card : ℝ) ≤ m * ε / 2 := by
    have hlt : (F.card : ℝ) * (1 / (2 * (m : ℝ))) < ε / 4 := by linarith
    have e : (F.card : ℝ) = ((F.card : ℝ) * (1 / (2 * (m : ℝ)))) * (2 * m) := by
      field_simp
    rw [e]
    nlinarith
  have h5 : (m : ℝ) * ε ≤ J + m * ε / 2 := by
    rw [hcard] at hmε
    have : ((Tf.card : ℕ) : ℝ) ≤ J + F.card := by exact_mod_cast h1
    linarith
  have h6 : (m : ℝ) ≤ 2 * J / ε := by
    rw [le_div_iff₀ hε]
    linarith
  exact_mod_cast h6.trans (Nat.le_ceil _)
