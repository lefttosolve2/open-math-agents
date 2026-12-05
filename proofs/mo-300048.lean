import OMAStatements.S_mo_300048

open OMA.S_mo_300048 in
theorem OMA.solution : type_of% @OMA.S_mo_300048.main := by
  intro V _ _ p hp F hvertices hF hsecond o ho hplane hcones i j
  -- convex hull bounds
  have hullle : ∀ (S : Set V) (l : Space →ₗ[ℝ] ℝ) (b : ℝ), (∀ k ∈ S, l (p k) ≤ b) →
      ∀ x ∈ convexHull ℝ (p '' S), l x ≤ b := by
    intro S l b h x hx
    have : convexHull ℝ (p '' S) ⊆ {w | l w ≤ b} := by
      apply convexHull_min _ (convex_halfSpace_le l.isLinear b)
      rintro _ ⟨k, hk, rfl⟩; exact h k hk
    exact this hx
  have hulleq : ∀ (S : Set V) (l : Space →ₗ[ℝ] ℝ) (b : ℝ), (∀ k ∈ S, l (p k) = b) →
      ∀ x ∈ convexHull ℝ (p '' S), l x = b := by
    intro S l b h x hx
    have : convexHull ℝ (p '' S) ⊆ {w | l w = b} := by
      apply convexHull_min _ (convex_hyperplane l.isLinear b)
      rintro _ ⟨k, hk, rfl⟩; exact h k hk
    exact this hx
  constructor
  · rintro ⟨hij, s, hs, his, hjs⟩
    refine ⟨hij, ?_⟩
    obtain ⟨u, hu, hsu⟩ := hsecond s hs i his j hjs hij
    obtain ⟨l1, b1, ho1, he1, hl1⟩ := hplane s hs
    obtain ⟨l2, b2, ho2, he2, hl2⟩ := hplane u hu
    have hiu : i ∈ u := by
      have : i ∈ s ∩ u := by rw [hsu]; simp
      exact (Finset.mem_inter.1 this).2
    have hju : j ∈ u := by
      have : j ∈ s ∩ u := by rw [hsu]; simp
      exact (Finset.mem_inter.1 this).2
    refine ⟨l1 + l2, b1 + b2, ?_, ?_, ?_, ?_⟩
    · intro h0
      have : (l1 + l2) o = 0 := by rw [h0]; rfl
      have h1 := he1 i his; have h2 := he2 i hiu
      have : (l1 + l2) (p i) = 0 := by rw [h0]; rfl
      simp only [LinearMap.add_apply] at *
      linarith
    · simp only [LinearMap.add_apply]; rw [he1 i his, he2 i hiu]
    · simp only [LinearMap.add_apply]; rw [he1 j hjs, he2 j hju]
    · intro k hki hkj
      simp only [LinearMap.add_apply]
      by_cases hks : k ∈ s
      · have hku : k ∉ u := by
          intro hku
          have : k ∈ s ∩ u := Finset.mem_inter.2 ⟨hks, hku⟩
          rw [hsu] at this; simp at this; tauto
        rw [he1 k hks]; linarith [hl2 k hku]
      · have h1 := hl1 k hks
        by_cases hku : k ∈ u
        · rw [he2 k hku]; linarith
        · linarith [hl2 k hku]
  · rintro ⟨hij, l, b, hl0, hli, hlj, hlk⟩
    refine ⟨hij, ?_⟩
    have hle : ∀ k, l (p k) ≤ b := by
      intro k
      by_cases hki : k = i
      · rw [hki, hli]
      by_cases hkj : k = j
      · rw [hkj, hlj]
      exact (hlk k hki hkj).le
    -- l o < b
    have hlo : l o < b := by
      obtain ⟨v, hv⟩ : ∃ v, l v ≠ 0 := by
        by_contra h; exact hl0 (LinearMap.ext fun x => by by_contra hx; exact h ⟨x, hx⟩)
      set w := (l v) • v with hw
      have hlw : 0 < l w := by
        rw [hw, map_smul, smul_eq_mul]; exact mul_self_pos.2 hv
      have hcont : Continuous (fun τ : ℝ => o + τ • w) := by fun_prop
      have ht : Filter.Tendsto (fun τ : ℝ => o + τ • w) (nhdsWithin 0 (Set.Ioi 0)) (nhds o) := by
        have := hcont.tendsto 0
        simp at this
        exact this.mono_left nhdsWithin_le_nhds
      have hev := ht.eventually (mem_interior_iff_mem_nhds.1 ho)
      obtain ⟨τ, hτ, hτpos⟩ := (hev.and self_mem_nhdsWithin).exists
      have := hullle Set.univ l b (fun k _ => hle k) _ (by rw [Set.image_univ]; exact hτ)
      rw [map_add, map_smul, smul_eq_mul] at this
      have : 0 < τ * l w := mul_pos hτpos hlw
      linarith
    set m : Space := (1/2 : ℝ) • (p i + p j) with hm
    have hlm : l m = b := by
      rw [hm, map_smul, map_add, hli, hlj, smul_eq_mul]; ring
    have hd : m - o ≠ 0 := by
      intro h
      have : m = o := sub_eq_zero.1 h
      rw [this] at hlm; linarith
    obtain ⟨s, hs, t, ht, hq⟩ := hcones (m - o) hd
    obtain ⟨ls, bs, hos, hes, hls⟩ := hplane s hs
    have hlsle : ∀ k, ls (p k) ≤ bs := by
      intro k
      by_cases hk : k ∈ s
      · exact (hes k hk).le
      · exact (hls k hk).le
    have h1 := hulleq (↑s) ls bs (fun k hk => hes k hk) _ hq
    have h2 := hullle (↑s) l b (fun k _ => hle k) _ hq
    simp only [map_add, map_smul, map_sub, smul_eq_mul] at h1 h2
    have hlsm : ls m = (ls (p i) + ls (p j)) / 2 := by
      rw [hm, map_smul, map_add, smul_eq_mul]; ring
    have hi := hlsle i
    have hj := hlsle j
    have key : ls m = bs := by
      have ht1 : t ≤ 1 := by
        rw [hlm] at h2
        nlinarith
      have hlsm_le : ls m ≤ bs := by rw [hlsm]; linarith
      nlinarith
    have hi' : ls (p i) = bs := by rw [hlsm] at key; linarith
    have hj' : ls (p j) = bs := by rw [hlsm] at key; linarith
    refine ⟨s, hs, ?_, ?_⟩
    · by_contra h; linarith [hls i h]
    · by_contra h; linarith [hls j h]
