import OMAStatements.S_mo_257043
import Mathlib

open OMA.S_mo_257043

theorem OMA.mo257043_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (xs z : Fin n → ℝ)
    (hz : ∀ j, j ∉ supp xs → z j = 0) (r : Fin m) :
    A.mulVec z r = ∑ i : supp xs, z i * A r i := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_coe_sort (supp xs) (fun i => z i * A r i)]
  rw [← Finset.sum_subset (Finset.subset_univ (supp xs))]
  · exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  · intro j _ hj
    rw [hz j hj, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_257043.main := by
  intro m n A y xs _ _ _ hxs hAxs
  refine ⟨fun hdep => ?_, fun hind => ?_⟩
  · obtain ⟨g, hg, i0, hi0⟩ := Fintype.not_linearIndependent_iff.mp hdep
    let e : Fin n → ℝ := fun j => if h : j ∈ supp xs then g ⟨j, h⟩ else 0
    have he0 : ∀ j, j ∉ supp xs → e j = 0 := fun j hj => dif_neg hj
    have hAe : A.mulVec e = 0 := by
      funext r
      rw [OMA.mo257043_sum A xs e he0 r]
      have h2 := congrFun hg r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cols, Pi.zero_apply] at h2
      rw [Pi.zero_apply, ← h2]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have : e i = g i := by
        show (if h : (i : Fin n) ∈ supp xs then g ⟨i, h⟩ else 0) = g i
        rw [dif_pos i.2]
      rw [this]
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, ∀ j, 0 ≤ xs j + t * e j := by
      rw [Filter.eventually_all]
      intro j
      by_cases hj : xs j = 0
      · have : e j = 0 := he0 j (by simp [supp, hj])
        exact Filter.Eventually.of_forall (fun t => by rw [hj, this]; simp)
      · have hpos : 0 < xs j := lt_of_le_of_ne (hxs j) (Ne.symm hj)
        have hc : Continuous (fun t : ℝ => xs j + t * e j) := by fun_prop
        have ht := hc.tendsto 0
        simp only [zero_mul, add_zero] at ht
        exact nhdsWithin_le_nhds ((ht.eventually (lt_mem_nhds hpos)).mono (fun t ht => ht.le))
    obtain ⟨t, ht, htne⟩ := (hev.and self_mem_nhdsWithin).exists
    refine ⟨xs + t • e, fun j => ?_, ?_, ?_⟩
    · simpa using ht j
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAe, smul_zero, add_zero, hAxs]
    · intro heq
      have h3 := congrFun heq i0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_eq_left] at h3
      have : e i0 = g i0 := by
        show (if h : (i0 : Fin n) ∈ supp xs then g ⟨i0, h⟩ else 0) = g i0
        rw [dif_pos i0.2]
      rw [this] at h3
      rcases mul_eq_zero.mp h3 with h | h
      · exact htne h
      · exact hi0 h
  · have hd0 : dvec xs ⬝ᵥ xs = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      unfold dvec
      by_cases h : xs i = 0 <;> simp [h]
    constructor
    · intro huniq x hx hAx
      rw [huniq x hx hAx]
    · intro hmax x hx hAx
      have hle := hmax x hx hAx
      rw [hd0] at hle
      have hoff : ∀ j, xs j = 0 → x j = 0 := by
        have hnn : ∀ j ∈ Finset.univ, 0 ≤ dvec xs j * x j := by
          intro j _
          unfold dvec
          by_cases h : xs j = 0 <;> simp [h, hx j]
        have hsum : ∑ j, dvec xs j * x j = 0 := le_antisymm hle (Finset.sum_nonneg hnn)
        intro j hj
        have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum j (Finset.mem_univ j)
        unfold dvec at this
        simpa [hj] using this
      let z : Fin n → ℝ := x - xs
      have hz0 : ∀ j, j ∉ supp xs → z j = 0 := by
        intro j hj
        have hj' : xs j = 0 := by simpa [supp] using hj
        show x j - xs j = 0
        rw [hoff j hj', hj', sub_zero]
      have hAz : ∀ r, ∑ i : supp xs, z i * A r i = 0 := by
        intro r
        rw [← OMA.mo257043_sum A xs z hz0 r]
        show A.mulVec (x - xs) r = 0
        rw [Matrix.mulVec_sub, hAx, hAxs, sub_self, Pi.zero_apply]
      have hzI : ∀ i : supp xs, z i = 0 := by
        refine Fintype.linearIndependent_iff.mp hind (fun i => z i) ?_
        funext r
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cols, Pi.zero_apply]
        exact hAz r
      funext j
      have : z j = 0 := by
        by_cases hj : j ∈ supp xs
        · exact hzI ⟨j, hj⟩
        · exact hz0 j hj
      exact sub_eq_zero.mp this
