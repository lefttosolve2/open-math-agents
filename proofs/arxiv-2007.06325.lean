import OMAStatements.S_arxiv_2007_06325

open Set OMA.S_arxiv_2007_06325
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_06325.main := by
  classical
  intro n U V ε _ hvert
  let E := EuclideanSpace ℝ (Fin n)
  let P := convexHull ℝ (U : Set E)
  let Q := convexHull ℝ (V : Set E)
  change (P ⊆ Q ∧ Q ⊆ (1 + ε) • P) ↔
    ((V : Set E) ⊆ (1 + ε) • P ∧ ∀ u ∈ U, ∃ v ∈ Q, Covers U u v)
  constructor
  · rintro ⟨hpq, hscale⟩
    refine ⟨(subset_convexHull ℝ (V : Set E)).trans hscale, ?_⟩
    intro u hu
    exact ⟨u, hpq (subset_convexHull ℝ (U : Set E) hu),
      subset_convexHull ℝ _ (mem_insert u _)⟩
  · rintro ⟨hscale, hcover⟩
    have hconvQ : Convex ℝ Q := convex_convexHull ℝ _
    have hconvP : Convex ℝ P := convex_convexHull ℝ _
    refine ⟨?_, convexHull_min hscale (hconvP.smul _)⟩
    suffices hs : (U : Set E) ⊆ Q from convexHull_min hs hconvQ
    by_contra h
    obtain ⟨u₀, hu₀, hout⟩ := Set.not_subset.mp h
    have hclosed : IsClosed Q := (V.finite_toSet.isCompact_convexHull ℝ).isClosed
    obtain ⟨L, c, hLQ, hc⟩ := geometric_hahn_banach_closed_point hconvQ hclosed hout
    obtain ⟨u, hu, hmax⟩ := U.exists_max_image L ⟨u₀, hu₀⟩
    obtain ⟨v, hv, huv⟩ := hcover u hu
    have hLv : L v < L u := (hLQ v hv).trans (hc.trans_le (hmax u₀ hu₀))
    let T := (U : Set E) \ {u}
    change u ∈ convexHull ℝ (insert v T) at huv
    rcases T.eq_empty_or_nonempty with hT | hT
    · rw [hT, insert_empty_eq, convexHull_singleton] at huv
      exact hLv.ne (congrArg L (mem_singleton_iff.mp huv).symm)
    · rw [convexHull_insert hT] at huv
      obtain ⟨v', hv', z, hz, hseg⟩ := mem_convexJoin.mp huv
      have hv'e : v' = v := mem_singleton_iff.mp hv'
      subst v'
      obtain ⟨a, b, ha, hb, hab, hrep⟩ := hseg
      have ha' : 0 < a := by
        by_contra! hzero
        have ea : a = 0 := le_antisymm hzero ha
        have eb : b = 1 := by linarith
        have he : z = u := by simpa [ea, eb] using hrep
        rw [he] at hz
        exact hvert u hu hz
      have hzL : L z ≤ L u := by
        have hs : T ⊆ {p | L p ≤ L u} := fun p hp => hmax p hp.1
        exact convexHull_min hs (convex_halfSpace_le L.toLinearMap.isLinear (L u)) hz
      have hlrep : a * L v + b * L z = L u := by
        simpa using congrArg L hrep
      have hlt := mul_lt_mul_of_pos_left hLv ha'
      have hle := mul_le_mul_of_nonneg_left hzL hb
      nlinarith [congrArg (fun y : ℝ => y * L u) hab]
