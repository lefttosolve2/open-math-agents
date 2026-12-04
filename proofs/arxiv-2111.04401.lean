import OMAStatements.S_arxiv_2111_04401

open OMA.S_arxiv_2111_04401

namespace OMA.P_arxiv_2111_04401
end OMA.P_arxiv_2111_04401

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_04401.main := by
  intro n m cells B smooth hcells hpoly hsmooth hsum
  intro wB wQ
  have hwBdef : wB = fun x => ∑ i ∈ smooth, B i x := rfl
  have hwB : ContDiffOn ℝ 1 wB (Set.Icc 0 1) := by
    rw [hwBdef]; exact ContDiffOn.sum hsmooth
  have hpB : PolynomialOnCells cells wB := by
    intro j
    choose p hp using fun i => hpoly i j
    refine ⟨∑ i ∈ smooth, p i, fun x hx => ?_⟩
    simp only [Polynomial.eval_finsetSum, hwBdef]
    exact Finset.sum_congr rfl fun i _ => hp i hx
  have hQ : ∀ x ∈ Set.Icc (0:ℝ) 1, wQ x = ∑ i ∈ smoothᶜ, B i x := by
    intro x hx
    have := hsum x hx
    rw [← Finset.sum_add_sum_compl smooth] at this
    show 1 - ∑ i ∈ smooth, B i x = _
    linarith
  have hsupp : ∀ (s : Finset (Fin n)),
      tsupport ((Set.Icc (0:ℝ) 1).indicator (fun x => ∑ i ∈ s, B i x)) ⊆
        ⋃ i ∈ s, tsupport ((Set.Icc (0:ℝ) 1).indicator (B i)) := by
    intro s
    unfold tsupport
    rw [← Finset.closure_biUnion]
    apply closure_mono
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hcon
    apply hx
    simp only [Set.mem_iUnion, Function.mem_support, not_exists] at hcon
    by_cases hxI : x ∈ Set.Icc (0:ℝ) 1
    · rw [Set.indicator_of_mem hxI]
      apply Finset.sum_eq_zero
      intro i hi
      have := hcon i hi
      rw [Set.indicator_of_mem hxI] at this
      push_neg at this
      exact this
    · exact Set.indicator_of_notMem hxI _
  refine ⟨hwB, contDiffOn_const.sub hwB, hpB, ?_, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨p, hp⟩ := hpB j
    refine ⟨1 - p, fun x hx => ?_⟩
    show 1 - wB x = Polynomial.eval x (1 - p)
    rw [Polynomial.eval_sub, Polynomial.eval_one, hp hx]
  · intro x hx
    have := hsupp smooth hx
    simpa using this
  · intro x hx
    have e : (Set.Icc (0:ℝ) 1).indicator wQ =
        (Set.Icc (0:ℝ) 1).indicator (fun x => ∑ i ∈ smoothᶜ, B i x) :=
      Set.indicator_congr hQ
    rw [e] at hx
    have := hsupp smoothᶜ hx
    simpa using this
  · intro x _
    show wB x + (1 - wB x) = 1
    ring
