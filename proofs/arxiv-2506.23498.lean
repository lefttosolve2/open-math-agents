import OMAStatements.S_arxiv_2506_23498
import Mathlib

-- Lemma lem:warmup2 of arXiv:2506.23498. Choose N with ∑' b - ∑_{j<N} b j < ε/4. The indices j ≥ N in
-- S_m form a finite set T with |T|/(2m) ≤ ∑_{j ∈ T} b j ≤ ∑' b - ∑_{j<N} b j < ε/4, so
-- |S_m| ≤ N + |T| < N + ε m / 2, and |S_m| ≥ ε m forces m < 2N/ε.

namespace OMA.Proof_arxiv_2506_23498

open Filter Topology

theorem main_proof : ∀ b : ℕ → ℝ, (∀ j, 0 < b j) → Summable b → ∀ ε : ℝ, 0 < ε →
    {m : ℕ | 0 < m ∧ (m : ℝ) * ε ≤ ({j | 1 / (2 * (m : ℝ)) < b j} : Set ℕ).ncard}.Finite := by
  intro b hb hs ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hs.hasSum.tendsto_sum_nat).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 4)))
  have hN' := hN N le_rfl
  rw [Real.dist_eq, abs_lt] at hN'
  have hbnd : ∀ m : ℕ, 0 < m →
      (({j | 1 / (2 * (m : ℝ)) < b j} : Set ℕ).ncard : ℝ) < N + m * ε / 2 := by
    intro m hm
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm
    set c : ℝ := 1 / (2 * (m : ℝ))
    have hc : 0 < c := by positivity
    -- S_m is finite
    obtain ⟨J, hJ⟩ := eventually_atTop.1 ((hs.tendsto_atTop_zero).eventually (gt_mem_nhds hc))
    have hfin : ({j | c < b j} : Set ℕ).Finite :=
      (Set.finite_Iio J).subset fun j hj => by
        by_contra h; simp only [Set.mem_Iio, not_lt] at h; exact absurd (hJ j h) (not_lt.2 hj.le)
    set S := hfin.toFinset
    set T := S.filter (fun j => N ≤ j)
    have hST : S ⊆ Finset.range N ∪ T := by
      intro j hj
      by_cases h : N ≤ j
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hj, h⟩)
      · exact Finset.mem_union_left _ (Finset.mem_range.2 (by omega))
    have hcard : S.card ≤ N + T.card := by
      calc S.card ≤ (Finset.range N ∪ T).card := Finset.card_le_card hST
        _ ≤ (Finset.range N).card + T.card := Finset.card_union_le _ _
        _ = N + T.card := by rw [Finset.card_range]
    -- the sum over T
    have hdisj : Disjoint (Finset.range N) T := by
      rw [Finset.disjoint_left]
      intro j hj hjT
      have := (Finset.mem_filter.1 hjT).2
      rw [Finset.mem_range] at hj; omega
    have hsumT : ∑ j ∈ T, b j < ε / 4 := by
      have h1 : ∑ j ∈ Finset.range N ∪ T, b j ≤ ∑' j, b j :=
        hs.sum_le_tsum _ (fun j _ => (hb j).le)
      rw [Finset.sum_union hdisj] at h1
      linarith [hN'.1]
    have hTc : (T.card : ℝ) * c ≤ ∑ j ∈ T, b j := by
      have := Finset.card_nsmul_le_sum T b c (fun j hj => by
        have := (Finset.mem_filter.1 hj).1
        rw [Set.Finite.mem_toFinset] at this; exact this.le)
      simpa [nsmul_eq_mul] using this
    have hT : (T.card : ℝ) < m * ε / 2 := by
      have h2 : (T.card : ℝ) * c < ε / 4 := lt_of_le_of_lt hTc hsumT
      have : (T.card : ℝ) = (T.card : ℝ) * c * (2 * m) := by
        simp only [c]; field_simp
      rw [this]; nlinarith
    rw [Set.ncard_eq_toFinset_card _ hfin]
    have : (S.card : ℝ) ≤ N + T.card := by exact_mod_cast hcard
    linarith
  refine (Set.finite_Iio (⌈2 * (N : ℝ) / ε⌉₊ + 1)).subset ?_
  rintro m ⟨hm, hme⟩
  have h1 := hbnd m hm
  simp only [Set.mem_Iio]
  have h2 : (m : ℝ) * ε / 2 < N := by linarith
  have h3 : (m : ℝ) < 2 * N / ε := by rw [lt_div_iff₀ hε]; linarith
  have h4 := Nat.le_ceil (2 * (N : ℝ) / ε)
  have : (m : ℝ) < ⌈2 * (N : ℝ) / ε⌉₊ + 1 := by linarith
  exact_mod_cast this

end OMA.Proof_arxiv_2506_23498

open OMA.Proof_arxiv_2506_23498 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_23498.main := main_proof
