import OMAStatements.S_mo_278171

open Set

namespace OMA.P_mo_278171

theorem hcw {n : ℕ} (p : Fin n → ℝ × ℝ) (s : Set (Fin n)) (q : ℝ × ℝ) :
    OMA.S_mo_278171.HasConvexWeights p s q ↔ q ∈ convexHull ℝ (p '' s) := by
  classical
  constructor
  · rintro ⟨w, hw0, hws, hw1, hq⟩
    have hsum : ∑ i ∈ Finset.univ.filter (· ∈ s), w i = 1 := by
      rw [Finset.sum_filter, ← hw1]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rfl
      · exact (hws i h).symm
    have hsum2 : ∑ i ∈ Finset.univ.filter (· ∈ s), w i • p i = q := by
      rw [Finset.sum_filter, ← hq]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rfl
      · rw [hws i h, zero_smul]
    have := Finset.centerMass_mem_convexHull (Finset.univ.filter (· ∈ s)) (s := p '' s) (w := w) (z := p)
      (fun i _ => hw0 i) (by rw [hsum]; exact one_pos)
      (fun i hi => mem_image_of_mem p (by simpa using hi))
    rwa [Finset.centerMass, hsum, inv_one, one_smul, hsum2] at this
  · intro hq
    refine convexHull_min (t := {q | OMA.S_mo_278171.HasConvexWeights p s q}) ?_ ?_ hq
    · rintro _ ⟨i, hi, rfl⟩
      refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp only; split_ifs <;> norm_num, ?_, ?_, ?_⟩
      · intro j hj
        dsimp only
        rw [if_neg]
        rintro rfl
        exact hj hi
      · simp
      · simp
    · rintro x ⟨w1, h10, h1s, h11, rfl⟩ y ⟨w2, h20, h2s, h21, rfl⟩ a b ha hb hab
      refine ⟨fun i => a * w1 i + b * w2 i, fun i => by have := h10 i; have := h20 i; positivity,
        fun i hi => by simp [h1s i hi, h2s i hi], ?_, ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h11, h21]
        simpa using hab
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

theorem box {H : Set (ℝ × ℝ)} (hH : Convex ℝ H) {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ u ∈ ({-ε, ε} : Set ℝ), ∀ v ∈ ({-ε, ε} : Set ℝ), (u, v) ∈ H) :
    ∀ x y : ℝ, |x| ≤ ε → |y| ≤ ε → (x, y) ∈ H := by
  have seg : ∀ a b c d : ℝ × ℝ, a ∈ H → b ∈ H → ∀ t : ℝ, |t| ≤ ε → c = a → d = b →
      ((ε - t) / (2 * ε)) • c + ((ε + t) / (2 * ε)) • d ∈ H := by
    intro a b c d ha hb t ht hc hd
    subst hc hd
    have h1 := abs_le.mp ht
    apply hH ha hb
    · apply div_nonneg <;> linarith
    · apply div_nonneg <;> linarith
    · field_simp
      ring
  have hx : ∀ x : ℝ, |x| ≤ ε → ∀ v ∈ ({-ε, ε} : Set ℝ), (x, v) ∈ H := by
    intro x hx v hv
    have := seg (-ε, v) (ε, v) _ _ (hc _ (by simp) v hv) (hc _ (by simp) v hv) x hx rfl rfl
    convert this using 1
    ext <;> simp <;> field_simp <;> ring
  intro x y hxe hye
  have := seg (x, -ε) (x, ε) _ _ (hx x hxe _ (by simp)) (hx x hxe _ (by simp)) y hye rfl rfl
  convert this using 1
  ext <;> simp <;> field_simp <;> ring

theorem key {n : ℕ} (p : Fin n → ℝ × ℝ) :
    (ConvexIndependent ℝ p ∧ (0 : ℝ × ℝ) ∈ interior (convexHull ℝ (range p))) ↔
      (∀ i, ¬ OMA.S_mo_278171.HasConvexWeights p (univ \ {i}) (p i)) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ ({-ε, ε} : Set ℝ), ∀ v ∈ ({-ε, ε} : Set ℝ),
          OMA.S_mo_278171.HasConvexWeights p univ (u, v) := by
  simp only [hcw, image_univ]
  apply and_congr
  · rw [convexIndependent_iff_notMem_convexHull_sdiff]
    constructor
    · intro h i
      exact h i univ
    · intro h i s hs
      exact h i (convexHull_mono (image_mono (sdiff_subset_sdiff_left (subset_univ s))) hs)
  · constructor
    · intro h
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h
      obtain ⟨δ, hδ, hball⟩ := h
      refine ⟨δ / 2, by positivity, fun u hu v hv => hball ?_⟩
      rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      have hu' : |u| = δ / 2 := by
        rcases hu with rfl | rfl <;> simp [abs_of_pos (half_pos hδ)]
      have hv' : |v| = δ / 2 := by
        rcases hv with rfl | rfl <;> simp [abs_of_pos (half_pos hδ)]
      rw [hu', hv', max_self]
      linarith
    · rintro ⟨ε, hε, hc⟩
      rw [mem_interior]
      refine ⟨Metric.ball 0 ε, ?_, Metric.isOpen_ball, Metric.mem_ball_self hε⟩
      rintro ⟨x, y⟩ hxy
      rw [mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hxy
      exact box (convex_convexHull ℝ _) hε hc x y (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hxy))
        (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hxy))

end OMA.P_mo_278171

theorem OMA.solution : type_of% @OMA.S_mo_278171.main := by
  intro n r θ
  exact OMA.P_mo_278171.key _
