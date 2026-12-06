import OMAStatements.S_mo_257043

/-!
Proof sketch. Let I be the support of x*.

* If the columns indexed by I are linearly dependent, pick a nonzero g on I with
  sum g_j A_j = 0 and extend it by zero to v. Then A v = 0, and for small t > 0 the vector
  x* + t v is non-negative (coordinates in I are positive, the others are unchanged),
  solves A x = y and differs from x*.
* The objective satisfies d . x* = 0 and d . x >= 0 for x >= 0. If the columns on I are
  independent and d . x <= d . x* = 0 for every non-negative solution x, then x vanishes
  outside I, so x - x* is supported on I with A (x - x*) = 0, hence x = x*. The converse
  direction is immediate since then every non-negative solution equals x*.
-/

namespace OMA.S_mo_257043

theorem sum_cols_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (xs w : Fin n → ℝ)
    (hw : ∀ i, xs i = 0 → w i = 0) :
    (∑ j : supp xs, w j • cols A xs j) = A.mulVec w := by
  funext r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cols, Matrix.mulVec, dotProduct]
  rw [Finset.sum_coe_sort (supp xs) (fun i => w i * A r i)]
  rw [Finset.sum_subset (Finset.subset_univ (supp xs))]
  · exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  · intro i _ hi
    have : xs i = 0 := by
      by_contra h
      exact hi (by simp [supp, h])
    simp [hw i this]

end OMA.S_mo_257043

open OMA.S_mo_257043 in
theorem OMA.solution : type_of% @OMA.S_mo_257043.main := by
  intro m n A y xs _ _ _ hxs hA
  refine ⟨?_, ?_⟩
  · intro hdep
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨g, hg, j0, hj0⟩ := hdep
    let v : Fin n → ℝ := fun i => if h : i ∈ supp xs then g ⟨i, h⟩ else 0
    have hv0 : ∀ i, xs i = 0 → v i = 0 := by
      intro i hi
      have : i ∉ supp xs := by simp [supp, hi]
      simp [v, this]
    have hvg : ∀ j : supp xs, v j = g j := by
      intro j
      simp [v, j.2]
    have hAv : A.mulVec v = 0 := by
      rw [← sum_cols_eq A xs v hv0]
      simp only [hvg]
      exact hg
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i, 0 ≤ xs i + t * v i := by
      rw [Filter.eventually_all]
      intro i
      by_cases hi : xs i = 0
      · exact Filter.Eventually.of_forall (fun t => by simp [hi, hv0 i hi])
      · have hpos : 0 < xs i := lt_of_le_of_ne (hxs i) (Ne.symm hi)
        have ht : Filter.Tendsto (fun t : ℝ => xs i + t * v i) (nhds 0) (nhds (xs i)) := by
          have : Filter.Tendsto (fun t : ℝ => xs i + t * v i) (nhds 0)
              (nhds (xs i + 0 * v i)) :=
            tendsto_const_nhds.add (Filter.tendsto_id.mul tendsto_const_nhds)
          simpa using this
        exact nhdsWithin_le_nhds ((ht.eventually (lt_mem_nhds hpos)).mono
          (fun t h => le_of_lt h))
    obtain ⟨t, ht, htpos⟩ := (hev.and self_mem_nhdsWithin).exists
    refine ⟨xs + t • v, ?_, ?_, ?_⟩
    · intro i
      simpa using ht i
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAv, hA]
      simp
    · intro h
      have h1 : (xs + t • v) j0 = xs j0 := by rw [h]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_eq_left] at h1
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact (ne_of_gt (Set.mem_Ioi.mp htpos)) h2
      · exact hj0 (by rw [← hvg j0]; exact h2)
  · intro hind
    constructor
    · intro huniq x hx hAx
      rw [huniq x hx hAx]
    · intro hmax x hx hAx
      have hd := hmax x hx hAx
      have hdxs : dvec xs ⬝ᵥ xs = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        by_cases hi : xs i = 0 <;> simp [dvec, hi]
      have hnn : ∀ i ∈ Finset.univ, 0 ≤ dvec xs i * x i := by
        intro i _
        exact mul_nonneg (by unfold dvec; split_ifs <;> norm_num) (hx i)
      have hsum : ∑ i, dvec xs i * x i = 0 := by
        apply le_antisymm
        · have : dvec xs ⬝ᵥ x ≤ 0 := hdxs ▸ hd
          exact this
        · exact Finset.sum_nonneg hnn
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum
      have hw : ∀ i, xs i = 0 → (x - xs) i = 0 := by
        intro i hi
        have := hz i (Finset.mem_univ i)
        simp [dvec, hi] at this
        simp [this, hi]
      have hAw : A.mulVec (x - xs) = 0 := by
        rw [Matrix.mulVec_sub, hAx, hA, sub_self]
      have hsum0 := sum_cols_eq A xs (x - xs) hw
      rw [hAw] at hsum0
      rw [Fintype.linearIndependent_iff] at hind
      have hall := hind (fun j => (x - xs) j) hsum0
      funext i
      by_cases hi : xs i = 0
      · have := hw i hi
        simp only [Pi.sub_apply] at this
        linarith
      · have hmem : i ∈ supp xs := by simp [supp, hi]
        have := hall ⟨i, hmem⟩
        simp only [Pi.sub_apply] at this
        linarith
