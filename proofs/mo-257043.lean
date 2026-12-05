import OMAStatements.S_mo_257043

-- Problem: Randomized algorithm to verify the uniqueness of non-negative solution to a linear system
-- Upstream: formal-conjectures statements/mo-257043.lean:0 (declaration OMA.S_mo_257043.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_257043 in
theorem OMA.solution : type_of% @OMA.S_mo_257043.main := by
  intro m n A y xs _ _ _ hxs hAx
  -- vectors vanishing off the support: `A *ᵥ w` is a sum over the support
  have hsumeq : ∀ w : Fin n → ℝ, (∀ j, xs j = 0 → w j = 0) →
      ∀ r, A.mulVec w r = ∑ i : supp xs, A r i * w i := by
    intro w hw r
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_coe_sort (supp xs) (fun i => A r i * w i)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    simp [hw j hj]
  have hcols : ∀ g : supp xs → ℝ, ∀ r,
      (∑ i, g i • cols A xs i) r = ∑ i : supp xs, A r i * g i := by
    intro g r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cols]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  constructor
  · intro hdep
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨g, hg, i0, hi0⟩ := hdep
    let v : Fin n → ℝ := fun j => if h : j ∈ supp xs then g ⟨j, h⟩ else 0
    have hv0 : ∀ j, xs j = 0 → v j = 0 := by
      intro j hj
      have : j ∉ supp xs := by simp [supp, hj]
      simp [v, this]
    have hvsupp : ∀ i : supp xs, v i = g i := by
      intro i
      simp [v, i.2]
    have hAv : A.mulVec v = 0 := by
      funext r
      rw [hsumeq v hv0 r]
      have := congrFun hg r
      rw [hcols g r] at this
      simpa [hvsupp] using this
    have key : ∀ j, ∀ᶠ ε in nhds (0:ℝ), 0 ≤ xs j + ε * v j := by
      intro j
      by_cases hj : xs j = 0
      · exact Filter.Eventually.of_forall (fun ε => by simp [hv0 j hj, hj])
      · have hpos : 0 < xs j + 0 * v j := by
          simpa using lt_of_le_of_ne (hxs j) (Ne.symm hj)
        have hc : Continuous (fun ε : ℝ => xs j + ε * v j) := by fun_prop
        exact ((hc.tendsto 0).eventually (lt_mem_nhds hpos)).mono fun _ h => h.le
    have hall : ∀ᶠ ε in nhds (0:ℝ), ∀ j, 0 ≤ xs j + ε * v j := Filter.eventually_all.2 key
    obtain ⟨ε, hε, hεpos⟩ :=
      ((hall.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))).exists
    refine ⟨xs + ε • v, ?_, ?_, ?_⟩
    · intro j
      simpa using hε j
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAv, smul_zero, add_zero, hAx]
    · intro h
      have h2 : ε • v = 0 := by
        have := congrArg (fun z => z - xs) h
        simpa using this
      have h3 : v = 0 := by
        rcases smul_eq_zero.1 h2 with h4 | h4
        · exact absurd h4 (ne_of_gt hεpos)
        · exact h4
      apply hi0
      rw [← hvsupp i0, h3]
      rfl
  · intro hli
    have hd0 : dvec xs ⬝ᵥ xs = 0 := by
      simp only [dotProduct, dvec]
      apply Finset.sum_eq_zero
      intro j _
      split_ifs with h
      · simp [h]
      · simp
    rw [hd0]
    constructor
    · intro huniq x hx hAx'
      rw [huniq x hx hAx', hd0]
    · intro hle x hx hAx'
      have h0 : dvec xs ⬝ᵥ x ≤ 0 := hle x hx hAx'
      have hterm_nonneg : ∀ j ∈ Finset.univ, 0 ≤ dvec xs j * x j := by
        intro j _
        apply mul_nonneg _ (hx j)
        simp only [dvec]
        split_ifs <;> norm_num
      have hsum0 : ∑ j, dvec xs j * x j = 0 :=
        le_antisymm h0 (Finset.sum_nonneg hterm_nonneg)
      have hoff : ∀ j, xs j = 0 → x j = 0 := by
        intro j hj
        have := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).1 hsum0 j (Finset.mem_univ _)
        simpa [dvec, hj] using this
      let w : Fin n → ℝ := x - xs
      have hw0 : ∀ j, xs j = 0 → w j = 0 := by
        intro j hj
        simp [w, hj, hoff j hj]
      have hAw : A.mulVec w = 0 := by
        simp only [w]
        rw [Matrix.mulVec_sub, hAx, hAx', sub_self]
      let g : supp xs → ℝ := fun i => w i
      have hg : ∑ i, g i • cols A xs i = 0 := by
        funext r
        rw [hcols g r]
        have := congrFun hAw r
        rw [hsumeq w hw0 r] at this
        simpa [g] using this
      have hgi := (Fintype.linearIndependent_iff.1 hli) g hg
      funext j
      by_cases hj : xs j = 0
      · rw [hj, hoff j hj]
      · have hjs : j ∈ supp xs := by simp [supp, hj]
        have := hgi ⟨j, hjs⟩
        simp only [g, w, Pi.sub_apply] at this
        linarith
