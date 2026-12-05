import OMAStatements.S_mo_300048

-- Problem: Triangulations of convex surfaces
-- Upstream: formal-conjectures statements/mo-300048.lean:0 (declaration OMA.S_mo_300048.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_300048

private lemma linear_le_on_convexHull (l : Space →ₗ[ℝ] ℝ) (b : ℝ) (A : Set Space)
    (hA : ∀ x ∈ A, l x ≤ b) : ∀ x ∈ convexHull ℝ A, l x ≤ b := by
  have hconv : Convex ℝ {x : Space | l x ≤ b} := by
    intro x hx y hy c d hc hd hcd
    change l (c • x + d • y) ≤ b
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hx' : l x ≤ b := hx
    have hy' : l y ≤ b := hy
    have h1 : c * l x ≤ c * b := mul_le_mul_of_nonneg_left hx' hc
    have h2 : d * l y ≤ d * b := mul_le_mul_of_nonneg_left hy' hd
    have hsum : c * b + d * b = b := by rw [← add_mul, hcd, one_mul]
    linarith
  exact convexHull_min hA hconv

private lemma linear_eq_on_convexHull (l : Space →ₗ[ℝ] ℝ) (b : ℝ) (A : Set Space)
    (hA : ∀ x ∈ A, l x = b) : ∀ x ∈ convexHull ℝ A, l x = b := by
  have hconv : Convex ℝ {x : Space | l x = b} := by
    intro x hx y hy c d _ _ hcd
    change l (c • x + d • y) = b
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hx' : l x = b := hx
    have hy' : l y = b := hy
    rw [hx', hy', ← add_mul, hcd, one_mul]
  exact convexHull_min hA hconv

theorem OMA.solution : type_of% @OMA.S_mo_300048.main := by
  intro V _ _ p _ F _ _ hsecond o ho hplane hcones i j
  constructor
  · rintro ⟨hij, s, hs, his, hjs⟩
    obtain ⟨u, hu, hsu⟩ := hsecond s hs i his j hjs hij
    obtain ⟨l1, b1, ho1, heq1, hlt1⟩ := hplane s hs
    obtain ⟨l2, b2, ho2, heq2, hlt2⟩ := hplane u hu
    have hiu : i ∈ u := by
      have : i ∈ s ∩ u := by rw [hsu]; simp
      exact (Finset.mem_inter.mp this).2
    have hju : j ∈ u := by
      have : j ∈ s ∩ u := by rw [hsu]; simp
      exact (Finset.mem_inter.mp this).2
    refine ⟨hij, l1 + l2, b1 + b2, ?_, ?_, ?_, ?_⟩
    · intro h0
      have hlo : (l1 + l2) o = 0 := by rw [h0]; rfl
      have hli : (l1 + l2) (p i) = 0 := by rw [h0]; rfl
      simp only [LinearMap.add_apply, heq1 i his, heq2 i hiu] at hlo hli
      linarith
    · simp [heq1 i his, heq2 i hiu]
    · simp [heq1 j hjs, heq2 j hju]
    · intro k hki hkj
      have hknot : k ∉ s ∩ u := by
        rw [hsu]
        simp [hki, hkj]
      have hle1 : l1 (p k) ≤ b1 := by
        by_cases hks : k ∈ s
        · exact le_of_eq (heq1 k hks)
        · exact le_of_lt (hlt1 k hks)
      have hle2 : l2 (p k) ≤ b2 := by
        by_cases hku : k ∈ u
        · exact le_of_eq (heq2 k hku)
        · exact le_of_lt (hlt2 k hku)
      simp only [LinearMap.add_apply]
      by_cases hks : k ∈ s
      · have hku : k ∉ u := fun h => hknot (Finset.mem_inter.mpr ⟨hks, h⟩)
        have := hlt2 k hku
        linarith
      · have := hlt1 k hks
        linarith
  · rintro ⟨hij, l, b, hlne, hli, hlj, hlk⟩
    refine ⟨hij, ?_⟩
    have hle_all : ∀ k : V, l (p k) ≤ b := by
      intro k
      by_cases hki : k = i
      · subst hki; exact le_of_eq hli
      · by_cases hkj : k = j
        · subst hkj; exact le_of_eq hlj
        · exact le_of_lt (hlk k hki hkj)
    have hle_hull : ∀ x ∈ convexHull ℝ (Set.range p), l x ≤ b := by
      apply linear_le_on_convexHull l b (Set.range p)
      rintro _ ⟨k, rfl⟩
      exact hle_all k
    have hlo : l o < b := by
      have hexv : ∃ v : Space, l v ≠ 0 := by
        by_contra hall
        apply hlne
        ext v
        by_contra hv
        exact hall ⟨v, hv⟩
      obtain ⟨v, hv⟩ := hexv
      have hexw : ∃ w : Space, 0 < l w := by
        rcases lt_or_gt_of_ne hv with hlt | hgt
        · exact ⟨-v, by rw [map_neg]; linarith⟩
        · exact ⟨v, hgt⟩
      obtain ⟨w, hlw⟩ := hexw
      have hwne : w ≠ 0 := fun h => by rw [h, map_zero] at hlw; linarith
      have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hwne
      have hnhds : convexHull ℝ (Set.range p) ∈ nhds o := mem_interior_iff_mem_nhds.mp ho
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      let δ : ℝ := ε / (2 * ‖w‖)
      have hδpos : 0 < δ := by positivity
      have hmem : o + δ • w ∈ Metric.ball o ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (le_of_lt hδpos)]
        have hcalc : δ * ‖w‖ = ε / 2 := by
          dsimp only [δ]
          field_simp [ne_of_gt hwnorm]
        linarith
      have hle_pt : l (o + δ • w) ≤ b := hle_hull _ (hball hmem)
      rw [map_add, map_smul, smul_eq_mul] at hle_pt
      nlinarith
    let m : Space := (1 / 2 : ℝ) • p i + (1 / 2 : ℝ) • p j
    have hlm : l m = b := by
      dsimp only [m]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hli, hlj]
      ring
    have hdne : m - o ≠ 0 := by
      intro h0
      have : l (m - o) = 0 := by rw [h0, map_zero]
      rw [map_sub, hlm] at this
      linarith
    obtain ⟨s, hs, t, htpos, hq⟩ := hcones (m - o) hdne
    have hsub_range : p '' (↑s : Set V) ⊆ Set.range p := by
      rintro _ ⟨k, _, rfl⟩
      exact ⟨k, rfl⟩
    have hq_hull : o + t • (m - o) ∈ convexHull ℝ (Set.range p) :=
      convexHull_mono hsub_range hq
    have hlq : l (o + t • (m - o)) ≤ b := hle_hull _ hq_hull
    rw [map_add, map_smul, map_sub, smul_eq_mul, hlm] at hlq
    have htle : t ≤ 1 := by nlinarith
    obtain ⟨ls, bs, hlso, hlseq, hlslt⟩ := hplane s hs
    have hlsq : ls (o + t • (m - o)) = bs := by
      apply linear_eq_on_convexHull ls bs (p '' (↑s : Set V)) _ _ hq
      rintro _ ⟨k, hk, rfl⟩
      exact hlseq k hk
    rw [map_add, map_smul, map_sub, smul_eq_mul] at hlsq
    have hls_le : ∀ k : V, ls (p k) ≤ bs := by
      intro k
      by_cases hk : k ∈ s
      · exact le_of_eq (hlseq k hk)
      · exact le_of_lt (hlslt k hk)
    have hlsm_eq : ls m = (1 / 2 : ℝ) * ls (p i) + (1 / 2 : ℝ) * ls (p j) := by
      dsimp only [m]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have his : i ∈ s := by
      by_contra hni
      have h1 := hlslt i hni
      have h2 := hls_le j
      nlinarith
    have hjs : j ∈ s := by
      by_contra hnj
      have h1 := hls_le i
      have h2 := hlslt j hnj
      nlinarith
    exact ⟨s, hs, his, hjs⟩
