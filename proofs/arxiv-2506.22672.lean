import OMAStatements.S_arxiv_2506_22672

open scoped BigOperators InnerProductSpace

namespace OMA.S_arxiv_2506_22672

private lemma diff_mem_roots {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (F : Flag (V := V)) (hqk : QuasiKahler F) (hgs : GriffithsSemipositive F)
    {x y : V} (hx : x ∈ F.positive) (hy : y ∈ F.positive)
    (hxy : x + y ∈ F.roots) (hxyw : F.centralWeight (x + y) ≠ 0) :
    x - y ∈ F.roots := by
  classical
  by_contra hdiff
  have hcurv := F.curvature_eq x hx y hy hxy hxyw hdiff
  have hnonneg : 0 ≤ (F.curvature x x y y).re := by
    let u : V → ℂ := fun z => if z = x then 1 else 0
    let v : V → ℂ := fun z => if z = y then 1 else 0
    have hsum := hgs u v
    have hcollapse :
        (∑ a ∈ F.positive, ∑ b ∈ F.positive, ∑ c ∈ F.positive, ∑ d ∈ F.positive,
          F.curvature a b c d * u a * star (u b) * v c * star (v d)) =
        F.curvature x x y y := by
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single y]
          · rw [Finset.sum_eq_single y]
            · simp [u, v]
            · intro d _ hdy
              simp [v, hdy]
            · intro hnot
              exact (hnot hy).elim
          · intro c _ hcy
            refine Finset.sum_eq_zero fun d _ => ?_
            simp [v, hcy]
          · intro hnot
            exact (hnot hy).elim
        · intro b _ hbx
          refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
          simp [u, hbx]
        · intro hnot
          exact (hnot hx).elim
      · intro a _ hax
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
          Finset.sum_eq_zero fun d _ => ?_
        simp [u, hax]
      · intro hnot
        exact (hnot hx).elim
    rwa [hcollapse] at hsum
  have hmx : 0 < F.metric x := F.metric_pos x (F.positive_roots x hx).1 (F.positive_roots x hx).2
  have hmy : 0 < F.metric y := F.metric_pos y (F.positive_roots y hy).1 (F.positive_roots y hy).2
  have hdiag_lt : diagonalFactor F.positive F.metric x y < 1 := by
    unfold diagonalFactor
    by_cases hpos : x + y ∈ F.positive
    · rw [if_pos hpos, hqk x hx y hy hpos]
      exact (div_lt_one (by linarith)).mpr (by linarith)
    · rw [if_neg hpos]
      norm_num
  have hbpos : 0 < F.bracketSquare x y := F.bracket_pos x hx y hy hxy hxyw
  have hneg : (diagonalFactor F.positive F.metric x y - 1) * F.bracketSquare x y * F.metric y < 0 := by
    have h1 : 0 < F.bracketSquare x y * F.metric y := mul_pos hbpos hmy
    nlinarith
  linarith

private lemma contradiction_of_pos_diff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (F : Flag (V := V)) (hqk : QuasiKahler F) (hgs : GriffithsSemipositive F)
    {x y : V} (hx : x ∈ F.positive) (hy : y ∈ F.positive) (hp : x - y ∈ F.positive)
    (hx_len : lengthSquared x = F.shortLengthSquared)
    (hy_len : lengthSquared y = F.shortLengthSquared)
    (hxy_inner : 2 * ⟪x, y⟫_ℝ = -F.shortLengthSquared) : False := by
  have hadd : y + (x - y) = x := by abel
  have hadd_r : y + (x - y) ∈ F.roots := by rw [hadd]; exact (F.positive_roots x hx).1
  have hadd_w : F.centralWeight (y + (x - y)) ≠ 0 := by rw [hadd]; exact (F.positive_roots x hx).2
  have hsub_r : y - (x - y) ∈ F.roots := diff_mem_roots F hqk hgs hy hp hadd_r hadd_w
  have hsub_eq : y - (x - y) = (2 : ℝ) • y - x := by
    rw [two_smul]
    abel
  have hlen : lengthSquared (y - (x - y)) = 7 * F.shortLengthSquared := by
    rw [hsub_eq]
    unfold lengthSquared at hx_len hy_len ⊢
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    have hcomm : ⟪y, x⟫_ℝ = ⟪x, y⟫_ℝ := real_inner_comm x y
    linarith
  have hle := (F.root_bounds (y - (x - y)) hsub_r).2
  linarith [F.short_pos]

private lemma contradiction_of_triple {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (F : Flag (V := V)) (hqk : QuasiKahler F) (hgs : GriffithsSemipositive F)
    {x y : V} (hx : x ∈ F.positive) (hy : y ∈ F.positive)
    (hx_len : lengthSquared x = F.shortLengthSquared)
    (hy_len : lengthSquared y = F.shortLengthSquared)
    (hxy_inner : 2 * ⟪x, y⟫_ℝ = -F.shortLengthSquared)
    (hdiff_r : x - y ∈ F.roots) (hdiff_w : F.centralWeight (x - y) ≠ 0) : False := by
  rcases F.orientation (x - y) hdiff_r hdiff_w with hpos | hneg
  · exact contradiction_of_pos_diff F hqk hgs hx hy hpos hx_len hy_len hxy_inner
  · have hneg' : y - x ∈ F.positive := by simpa [neg_sub] using hneg
    have hcomm : 2 * ⟪y, x⟫_ℝ = -F.shortLengthSquared := by rw [real_inner_comm]; exact hxy_inner
    exact contradiction_of_pos_diff F hqk hgs hy hx hneg' hy_len hx_len hcomm

end OMA.S_arxiv_2506_22672

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_22672.main := by
  intro V _ _ F hqk hgs a ha b hb hab_r hab_w
  by_contra hab_not
  have hc : -(a + b) ∈ F.positive := by
    rcases F.orientation (a + b) hab_r hab_w with hpos | hneg
    · exact (hab_not hpos).elim
    · exact hneg
  set c : V := -(a + b)
  have hsum0 : a + b + c = 0 := by dsimp only [c]; abel
  have hbc_eq : b + c = -a := by dsimp only [c]; abel
  have hca_eq : c + a = -b := by dsimp only [c]; abel
  have hbc_r : b + c ∈ F.roots := by rw [hbc_eq]; exact F.roots_neg a (F.positive_roots a ha).1
  have hca_r : c + a ∈ F.roots := by rw [hca_eq]; exact F.roots_neg b (F.positive_roots b hb).1
  have hbc_w : F.centralWeight (b + c) ≠ 0 := by
    rw [hbc_eq, map_neg, neg_ne_zero]
    exact (F.positive_roots a ha).2
  have hca_w : F.centralWeight (c + a) ≠ 0 := by
    rw [hca_eq, map_neg, neg_ne_zero]
    exact (F.positive_roots b hb).2
  have hab_d : a - b ∈ F.roots := OMA.S_arxiv_2506_22672.diff_mem_roots F hqk hgs ha hb hab_r hab_w
  have hbc_d : b - c ∈ F.roots := OMA.S_arxiv_2506_22672.diff_mem_roots F hqk hgs hb hc hbc_r hbc_w
  have hca_d : c - a ∈ F.roots := OMA.S_arxiv_2506_22672.diff_mem_roots F hqk hgs hc ha hca_r hca_w
  have hinner0 : ⟪a, a⟫_ℝ + ⟪b, b⟫_ℝ + ⟪c, c⟫_ℝ + 2 * (⟪a, b⟫_ℝ + ⟪b, c⟫_ℝ + ⟪c, a⟫_ℝ) = 0 := by
    have h0 : ⟪a + b + c, a + b + c⟫_ℝ = 0 := by rw [hsum0, inner_zero_left]
    rw [inner_add_left, inner_add_left, inner_add_right, inner_add_right, inner_add_right,
      inner_add_right, inner_add_right, inner_add_right] at h0
    have hba : ⟪b, a⟫_ℝ = ⟪a, b⟫_ℝ := real_inner_comm a b
    have hcb : ⟪c, b⟫_ℝ = ⟪b, c⟫_ℝ := real_inner_comm b c
    have hac : ⟪a, c⟫_ℝ = ⟪c, a⟫_ℝ := real_inner_comm c a
    linarith
  have hsub_ab : OMA.S_arxiv_2506_22672.lengthSquared (a - b) =
      ⟪a, a⟫_ℝ + ⟪b, b⟫_ℝ - 2 * ⟪a, b⟫_ℝ := by
    unfold OMA.S_arxiv_2506_22672.lengthSquared
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm b a]
    ring
  have hsub_bc : OMA.S_arxiv_2506_22672.lengthSquared (b - c) =
      ⟪b, b⟫_ℝ + ⟪c, c⟫_ℝ - 2 * ⟪b, c⟫_ℝ := by
    unfold OMA.S_arxiv_2506_22672.lengthSquared
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm c b]
    ring
  have hsub_ca : OMA.S_arxiv_2506_22672.lengthSquared (c - a) =
      ⟪c, c⟫_ℝ + ⟪a, a⟫_ℝ - 2 * ⟪c, a⟫_ℝ := by
    unfold OMA.S_arxiv_2506_22672.lengthSquared
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm a c]
    ring
  have ha_b := F.root_bounds a (F.positive_roots a ha).1
  have hb_b := F.root_bounds b (F.positive_roots b hb).1
  have hc_b := F.root_bounds c (F.positive_roots c hc).1
  have hab_b := F.root_bounds (a - b) hab_d
  have hbc_b := F.root_bounds (b - c) hbc_d
  have hca_b := F.root_bounds (c - a) hca_d
  unfold OMA.S_arxiv_2506_22672.lengthSquared at ha_b hb_b hc_b
  have ha_len : OMA.S_arxiv_2506_22672.lengthSquared a = F.shortLengthSquared := by
    unfold OMA.S_arxiv_2506_22672.lengthSquared; linarith
  have hb_len : OMA.S_arxiv_2506_22672.lengthSquared b = F.shortLengthSquared := by
    unfold OMA.S_arxiv_2506_22672.lengthSquared; linarith
  have hc_len : OMA.S_arxiv_2506_22672.lengthSquared c = F.shortLengthSquared := by
    unfold OMA.S_arxiv_2506_22672.lengthSquared; linarith
  have hab_in : 2 * ⟪a, b⟫_ℝ = -F.shortLengthSquared := by linarith
  have hbc_in : 2 * ⟪b, c⟫_ℝ = -F.shortLengthSquared := by linarith
  by_cases hwab : F.centralWeight (a - b) ≠ 0
  · exact OMA.S_arxiv_2506_22672.contradiction_of_triple F hqk hgs ha hb ha_len hb_len hab_in
      hab_d hwab
  · push Not at hwab
    have hwbc : F.centralWeight (b - c) ≠ 0 := by
      intro h0
      have h1 : F.centralWeight a = F.centralWeight b := by
        rw [map_sub] at hwab; linarith
      have h2 : F.centralWeight b = F.centralWeight c := by
        rw [map_sub] at h0; linarith
      have h3 : F.centralWeight a + F.centralWeight b + F.centralWeight c = 0 := by
        have := congrArg F.centralWeight hsum0
        simpa [map_add] using this
      exact (F.positive_roots a ha).2 (by linarith)
    exact OMA.S_arxiv_2506_22672.contradiction_of_triple F hqk hgs hb hc hb_len hc_len hbc_in
      hbc_d hwbc
