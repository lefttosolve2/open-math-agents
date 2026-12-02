import OMAStatements.S_mo_348458

open OMA.S_mo_348458 OMA.S_mo_348458.LexTriangle OMA.S_mo_348458.LexSharp in
theorem OMA.solution : type_of% @OMA.S_mo_348458.main := by
  refine ⟨?_, ?_⟩
  · intro n S c b K t hb hbK ht hS hc hopt σ hKc hcK x hx z hz
    obtain ⟨hxS, hxl⟩ := hx
    have hx0 : x (σ 0) ≤ z (σ 0) := hxl 0 z hz (fun j hj => absurd hj (Fin.not_lt_zero j))
    have hsum := hopt σ x ⟨hxS, hxl⟩ z hz
    have hxn := hS x hxS
    have hzn := hS z hz
    set s := Finset.univ.erase (σ 0) with hs
    have e1 : ∑ i, x i = x (σ 0) + ∑ i ∈ s, x i :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    have e2 : ∑ i, z i = z (σ 0) + ∑ i ∈ s, z i :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    have e3 : ∑ i, c i * x i = c (σ 0) * x (σ 0) + ∑ i ∈ s, c i * x i :=
      (Finset.add_sum_erase _ (fun i => c i * x i) (Finset.mem_univ _)).symm
    have e4 : ∑ i, c i * z i = c (σ 0) * z (σ 0) + ∑ i ∈ s, c i * z i :=
      (Finset.add_sum_erase _ (fun i => c i * z i) (Finset.mem_univ _)).symm
    have h5 : ∑ i ∈ s, c i * x i ≤ K * ∑ i ∈ s, x i := by
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i hi
      exact mul_le_mul_of_nonneg_right (hcK i (Finset.ne_of_mem_erase hi)) (hxn i)
    have h6 : b * ∑ i ∈ s, z i ≤ ∑ i ∈ s, c i * z i := by
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i _
      exact mul_le_mul_of_nonneg_right (hc i) (hzn i)
    have h7 : 0 ≤ ∑ i ∈ s, z i := Finset.sum_nonneg (fun i _ => hzn i)
    rw [e3, e4]
    rw [e1, e2] at hsum
    have hK0 : 0 ≤ K := by linarith
    have ht0 : 0 ≤ t := by linarith
    have htKb : 0 ≤ t * K - b := by nlinarith
    nlinarith [mul_nonneg hb.le (sub_nonneg.2 h5),
      mul_nonneg (mul_nonneg ht0 hK0) (sub_nonneg.2 h6),
      mul_nonneg (mul_nonneg hb.le hK0) (sub_nonneg.2 hsum),
      mul_nonneg (mul_nonneg hb.le (sub_nonneg.2 hKc)) (sub_nonneg.2 hx0),
      mul_nonneg (mul_nonneg (hzn (σ 0)) (sub_nonneg.2 hKc)) htKb,
      mul_nonneg (mul_nonneg (mul_nonneg (hzn (σ 0)) ht0) hK0) (sub_nonneg.2 hbK)]
  · intro b K M t C hb hbK hKM ht hC hCb
    have h3' : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = t * K - C * b := ⟨_, rfl⟩
    have hs : 0 < s := by rw [hs_def]; linarith
    have hCMK : 0 ≤ C * (M + K) := mul_nonneg hC (by linarith)
    have hden : 0 < 2 * (C * (M + K) + 1) + 4 * s := by linarith
    obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = s / (2 * (C * (M + K) + 1) + 4 * s) := ⟨_, rfl⟩
    have hu : u * (2 * (C * (M + K) + 1) + 4 * s) = s := by
      rw [hu_def]; exact div_mul_cancel₀ _ hden.ne'
    have hu0 : 0 < u := by rw [hu_def]; exact div_pos hs hden
    have hu1 : u < 1 / 2 := by
      by_contra h; push_neg at h
      nlinarith [mul_le_mul_of_nonneg_right h hden.le]
    have h12 : 0 < 1 - 2 * u := by linarith
    have ht0 : 0 < t := by linarith
    have hA0 : A t 0 = t := by simp [A]
    have hA1 : A t 1 = 0 := by simp [A]
    have hA2 : A t 2 = 0 := by simp [A]
    have hB0 : B t 0 = 0 := by simp [B]
    have hB1 : B t 1 = t := by simp [B]
    have hB2 : B t 2 = 0 := by simp [B]
    have hD0 : D u 0 = u := by simp [D]
    have hD1 : D u 1 = u := by simp [D]
    have hD2 : D u 2 = 1 - 2 * u := by simp [D]
    have hAmem : A t ∈ P t u := subset_convexHull ℝ _ (by simp)
    have hBmem : B t ∈ P t u := subset_convexHull ℝ _ (by simp)
    have hDmem : D u ∈ P t u := subset_convexHull ℝ _ (by simp)
    have hsub : P t u ⊆ {x : Point | (1 - 2 * u) * (x 0 + x 1) + (t - 2 * u) * x 2 =
        t * (1 - 2 * u) ∧ u * x 2 ≤ (1 - 2 * u) * x 0 ∧ u * x 2 ≤ (1 - 2 * u) * x 1 ∧
        0 ≤ x 2} := by
      apply convexHull_min
      · intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · rw [Set.mem_setOf_eq, hA0, hA1, hA2]
          refine ⟨by ring, by rw [mul_zero]; exact mul_nonneg h12.le ht0.le, by simp, le_refl _⟩
        · rw [Set.mem_setOf_eq, hB0, hB1, hB2]
          refine ⟨by ring, by simp, by rw [mul_zero]; exact mul_nonneg h12.le ht0.le, le_refl _⟩
        · rw [Set.mem_setOf_eq, hD0, hD1, hD2]
          refine ⟨by ring, le_of_eq (by ring), le_of_eq (by ring), h12.le⟩
      · intro x hx y hy a c ha hc hac
        obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
        obtain ⟨hy1, hy2, hy3, hy4⟩ := hy
        rw [Set.mem_setOf_eq]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine ⟨by linear_combination a * hx1 + c * hy1 + t * (1 - 2 * u) * hac,
          by linarith [mul_nonneg ha (sub_nonneg.2 hx2), mul_nonneg hc (sub_nonneg.2 hy2)],
          by linarith [mul_nonneg ha (sub_nonneg.2 hx3), mul_nonneg hc (sub_nonneg.2 hy3)],
          by linarith [mul_nonneg ha hx4, mul_nonneg hc hy4]⟩
    have hnn : ∀ z ∈ P t u, ∀ i, 0 ≤ z i := by
      intro z hz i
      obtain ⟨h1, h2, h3, h4⟩ := hsub hz
      rcases h3' i with rfl | rfl | rfl
      · by_contra hneg; push_neg at hneg
        linarith [mul_nonneg hu0.le h4, mul_neg_of_pos_of_neg h12 hneg]
      · by_contra hneg; push_neg at hneg
        linarith [mul_nonneg hu0.le h4, mul_neg_of_pos_of_neg h12 hneg]
      · exact h4
    have hBchar : ∀ z ∈ P t u, z 0 ≤ 0 → z = B t := by
      intro z hz h0
      obtain ⟨h1, h2, h3, h4⟩ := hsub hz
      have hz2 : z 2 = 0 := by
        rcases h4.lt_or_eq with hlt | heq
        · linarith [mul_pos hu0 hlt, mul_nonpos_of_nonneg_of_nonpos h12.le h0]
        · exact heq.symm
      have hz0 : z 0 = 0 := le_antisymm h0 (hnn z hz 0)
      have hz1 : z 1 = t := by
        rw [hz0, hz2] at h1
        exact mul_left_cancel₀ h12.ne' (by linarith)
      funext i
      rcases h3' i with rfl | rfl | rfl
      · rw [hz0, hB0]
      · rw [hz1, hB1]
      · rw [hz2, hB2]
    have hAchar : ∀ z ∈ P t u, z 1 ≤ 0 → z = A t := by
      intro z hz h0
      obtain ⟨h1, h2, h3, h4⟩ := hsub hz
      have hz2 : z 2 = 0 := by
        rcases h4.lt_or_eq with hlt | heq
        · linarith [mul_pos hu0 hlt, mul_nonpos_of_nonneg_of_nonpos h12.le h0]
        · exact heq.symm
      have hz1 : z 1 = 0 := le_antisymm h0 (hnn z hz 1)
      have hz0 : z 0 = t := by
        rw [hz1, hz2] at h1
        exact mul_left_cancel₀ h12.ne' (by linarith)
      funext i
      rcases h3' i with rfl | rfl | rfl
      · rw [hz0, hA0]
      · rw [hz1, hA1]
      · rw [hz2, hA2]
    have hBex : ∀ σ : Equiv.Perm (Fin 3), (∀ i, σ i = 1 → ∃ j < i, σ j = 0) →
        LexMin (P t u) σ (B t) := by
      intro σ hσ
      show OrderedMin (P t u) σ (B t)
      unfold OrderedMin
      refine ⟨hBmem, ?_⟩
      intro i z hz hagree
      rcases h3' (σ i) with hi | hi | hi
      · rw [hi, hB0]; exact hnn z hz 0
      · obtain ⟨j, hj, hj0⟩ := hσ i hi
        have hzj := hagree j hj
        rw [hj0, hB0] at hzj
        rw [hBchar z hz hzj.le]
      · rw [hi, hB2]; exact hnn z hz 2
    have hAex : ∀ σ : Equiv.Perm (Fin 3), (∀ i, σ i = 0 → ∃ j < i, σ j = 1) →
        LexMin (P t u) σ (A t) := by
      intro σ hσ
      show OrderedMin (P t u) σ (A t)
      unfold OrderedMin
      refine ⟨hAmem, ?_⟩
      intro i z hz hagree
      rcases h3' (σ i) with hi | hi | hi
      · obtain ⟨j, hj, hj0⟩ := hσ i hi
        have hzj := hagree j hj
        rw [hj0, hA1] at hzj
        rw [hAchar z hz hzj.le]
      · rw [hi, hA1]; exact hnn z hz 1
      · rw [hi, hA2]; exact hnn z hz 2
    have hBun : ∀ σ x, LexMin (P t u) σ x → (σ 0 = 0 ∨ (σ 0 = 2 ∧ σ 1 = 0)) → x = B t := by
      intro σ x hx hσ
      obtain ⟨hxm, hxl⟩ := hx
      rcases hσ with h0 | ⟨h0, h1⟩
      · have := hxl 0 (B t) hBmem (fun j hj => absurd hj (Fin.not_lt_zero j))
        rw [h0, hB0] at this
        exact hBchar x hxm this
      · have h2 := hxl 0 (A t) hAmem (fun j hj => absurd hj (Fin.not_lt_zero j))
        rw [h0, hA2] at h2
        have hx2 : x 2 = 0 := le_antisymm h2 (hnn x hxm 2)
        have := hxl 1 (B t) hBmem (by
          intro j hj
          have hj0 : j = 0 := (Fin.lt_one_iff j).1 hj
          subst hj0; rw [h0, hB2, hx2])
        rw [h1, hB0] at this
        exact hBchar x hxm this
    have hAun : ∀ σ x, LexMin (P t u) σ x → (σ 0 = 1 ∨ (σ 0 = 2 ∧ σ 1 = 1)) → x = A t := by
      intro σ x hx hσ
      obtain ⟨hxm, hxl⟩ := hx
      rcases hσ with h0 | ⟨h0, h1⟩
      · have := hxl 0 (A t) hAmem (fun j hj => absurd hj (Fin.not_lt_zero j))
        rw [h0, hA1] at this
        exact hAchar x hxm this
      · have h2 := hxl 0 (A t) hAmem (fun j hj => absurd hj (Fin.not_lt_zero j))
        rw [h0, hA2] at h2
        have hx2 : x 2 = 0 := le_antisymm h2 (hnn x hxm 2)
        have := hxl 1 (A t) hAmem (by
          intro j hj
          have hj0 : j = 0 := (Fin.lt_one_iff j).1 hj
          subst hj0; rw [h0, hA2, hx2])
        rw [h1, hA1] at this
        exact hAchar x hxm this
    have hcase : ∀ σ : Equiv.Perm (Fin 3), (σ 0 = 0 ∨ (σ 0 = 2 ∧ σ 1 = 0)) ∨
        (σ 0 = 1 ∨ (σ 0 = 2 ∧ σ 1 = 1)) := by
      intro σ
      rcases h3' (σ 0) with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · rcases h3' (σ 1) with h' | h' | h'
        · exact Or.inl (Or.inr ⟨h, h'⟩)
        · exact Or.inr (Or.inr ⟨h, h'⟩)
        · exact absurd (σ.injective (h.trans h'.symm)) (by decide)
    have hcostD : cost (weights b K M) (D u) = M * u + K * u + b * (1 - 2 * u) := by
      simp only [cost, weights, Fin.sum_univ_three, hD0, hD1, hD2]
      simp
    have hcostA : cost (weights b K M) (A t) = M * t := by
      simp only [cost, weights, Fin.sum_univ_three, hA0, hA1, hA2]
      simp
    have hcostB : cost (weights b K M) (B t) = K * t := by
      simp only [cost, weights, Fin.sum_univ_three, hB0, hB1, hB2]
      simp
    have hCD : C * cost (weights b K M) (D u) < t * K := by
      rw [hcostD]
      linarith [mul_pos hs hu0, mul_nonneg (mul_nonneg hC hb.le) hu0.le]
    refine ⟨u, hu0, hu1, hnn, hDmem, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Fin.sum_univ_three, hD0, hD1, hD2]; ring
    · intro z hz
      obtain ⟨h1, h2, h3, h4⟩ := hsub hz
      have hz2le : t * z 2 ≤ t * (1 - 2 * u) := by linarith
      have hz2 : z 2 ≤ 1 - 2 * u := le_of_mul_le_mul_left hz2le ht0
      simp only [Fin.sum_univ_three]
      by_contra hlt; push_neg at hlt
      linarith [mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 hz2), mul_pos h12 (sub_pos.2 hlt)]
    · rw [hcostD]
      linarith [mul_pos (by linarith : (0:ℝ) < M) hu0, mul_pos (by linarith : (0:ℝ) < K) hu0,
        mul_pos hb h12]
    · intro σ
      rcases hcase σ with hσ | hσ
      · refine ⟨B t, hBex σ ?_, fun y hy => hBun σ y hy hσ⟩
        rcases hσ with h0 | ⟨h0, h1⟩
        · intro i hi
          refine ⟨0, lt_of_le_of_ne (Fin.zero_le i) (fun h => ?_), h0⟩
          rw [← h, h0] at hi; exact absurd hi (by decide)
        · intro i hi
          rcases h3' i with rfl | rfl | rfl
          · rw [h0] at hi; exact absurd hi (by decide)
          · rw [h1] at hi; exact absurd hi (by decide)
          · exact ⟨1, by decide, h1⟩
      · refine ⟨A t, hAex σ ?_, fun y hy => hAun σ y hy hσ⟩
        rcases hσ with h0 | ⟨h0, h1⟩
        · intro i hi
          refine ⟨0, lt_of_le_of_ne (Fin.zero_le i) (fun h => ?_), h0⟩
          rw [← h, h0] at hi; exact absurd hi (by decide)
        · intro i hi
          rcases h3' i with rfl | rfl | rfl
          · rw [h0] at hi; exact absurd hi (by decide)
          · rw [h1] at hi; exact absurd hi (by decide)
          · exact ⟨1, by decide, h1⟩
    · intro σ x hx
      rcases hcase σ with hσ | hσ
      · rw [hBun σ x hx hσ]
        refine ⟨by simp only [Fin.sum_univ_three, hB0, hB1, hB2]; ring, ?_⟩
        rw [hcostB]; linarith
      · rw [hAun σ x hx hσ]
        refine ⟨by simp only [Fin.sum_univ_three, hA0, hA1, hA2]; ring, ?_⟩
        rw [hcostA]; nlinarith [mul_le_mul_of_nonneg_right hKM ht0.le]
