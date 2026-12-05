import OMAStatements.S_mo_435446

open Metric Filter Set Topology

lemma OMA.lip_infEDist {E : Type*} [PseudoEMetricSpace E] (A : Set E) (T : E → E) (L : NNReal)
    (hA : A.Nonempty) (hT : LipschitzWith L T) (c : E) :
    infEDist (T c) (T '' A) ≤ (L : ENNReal) * infEDist c A := by
  by_cases hL : L = 0
  · subst hL
    obtain ⟨a, ha⟩ := hA
    have h1 := hT c a
    simp at h1
    refine (infEDist_le_edist_of_mem (mem_image_of_mem T ha)).trans ?_
    simp [h1]
  · unfold infEDist
    rw [ENNReal.mul_iInf_of_ne (by simpa using hL) (by simp)]
    refine le_iInf fun a => ?_
    rw [ENNReal.mul_iInf_of_ne (by simpa using hL) (by simp)]
    refine le_iInf fun ha => ?_
    exact (iInf₂_le (T a) (mem_image_of_mem T ha)).trans (hT c a)

lemma OMA.part1 : (∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (A : Set E) (T : E → E) (L : NNReal),
      A.Nonempty → LipschitzWith L T →
      closure (convexHull ℝ (T '' A)) ⊆ T '' closure (convexHull ℝ A) →
      OMA.S_mo_435446.nonconvexity (T '' A) ≤ (L : ENNReal) * OMA.S_mo_435446.nonconvexity A) := by
  intro E _ _ A T L hA hT hsub
  unfold OMA.S_mo_435446.nonconvexity
  apply hausdorffEDist_le_of_infEDist
  · intro x hx
    obtain ⟨c, hc, rfl⟩ := hsub hx
    refine (OMA.lip_infEDist A T L hA hT c).trans ?_
    gcongr
    exact infEDist_le_hausdorffEDist_of_mem hc
  · intro x hx
    rw [infEDist_zero_of_mem (subset_closure (subset_convexHull ℝ _ hx))]
    exact zero_le

noncomputable def OMA.Xs (n : ℕ) : Set ℝ := insert 0 (range (fun k : ℕ => 1 / ((k : ℝ) + n + 1)))

lemma OMA.Xs_sub (n : ℕ) : OMA.Xs n ⊆ Icc 0 (1 / ((n:ℝ) + 1)) := by
  rintro x (rfl | ⟨k, rfl⟩)
  · constructor
    · rfl
    · positivity
  · constructor
    · positivity
    · apply one_div_le_one_div_of_le (by positivity)
      have : (0:ℝ) ≤ k := by positivity
      linarith

lemma OMA.Xs_closed (n : ℕ) : IsClosed (OMA.Xs n) := by
  apply IsCompact.isClosed
  apply Filter.Tendsto.isCompact_insert_range
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat n)
  refine h.congr (fun k => ?_)
  simp [add_assoc]

lemma OMA.Xs_anti : Antitone OMA.Xs := by
  apply antitone_nat_of_succ_le
  intro n
  rintro x (rfl | ⟨k, rfl⟩)
  · exact mem_insert _ _
  · refine mem_insert_of_mem _ ⟨k + 1, ?_⟩
    simp only
    push_cast
    ring_nf

lemma OMA.Xs_nonconvex (n : ℕ) : ¬ Convex ℝ (OMA.Xs n) := by
  intro hc
  have hoc := (convex_iff_ordConnected.mp hc)
  have h0 : (0:ℝ) ∈ OMA.Xs n := mem_insert _ _
  have h1 : 1 / ((n:ℝ) + 1) ∈ OMA.Xs n := mem_insert_of_mem _ ⟨0, by simp⟩
  set c : ℝ := (1 / ((n:ℝ) + 1) + 1 / ((n:ℝ) + 2)) / 2 with hcdef
  have hn : (0:ℝ) ≤ n := by positivity
  have hlt1 : 1 / ((n:ℝ) + 2) < 1 / ((n:ℝ) + 1) := by
    apply one_div_lt_one_div_of_lt (by positivity); linarith
  have hpos : 0 < 1 / ((n:ℝ) + 2) := by positivity
  have hmem : c ∈ OMA.Xs n := hoc.out h0 h1 ⟨by rw [hcdef]; linarith, by rw [hcdef]; linarith⟩
  rcases hmem with h | ⟨k, hk⟩
  · rw [hcdef] at h; linarith
  · simp only at hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [Nat.cast_zero, zero_add] at hk; rw [hcdef] at hk; linarith
    · have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk0
      have : 1 / ((k:ℝ) + n + 1) ≤ 1 / ((n:ℝ) + 2) := by
        apply one_div_le_one_div_of_le (by positivity); linarith
      rw [hcdef] at hk; linarith

lemma OMA.Xs_nc (n : ℕ) : OMA.S_mo_435446.nonconvexity (OMA.Xs n) ≤ ENNReal.ofReal (1 / ((n:ℝ) + 1)) := by
  unfold OMA.S_mo_435446.nonconvexity
  have hsub : closure (convexHull ℝ (OMA.Xs n)) ⊆ Icc 0 (1 / ((n:ℝ) + 1)) :=
    closure_minimal (convexHull_min (OMA.Xs_sub n) (convex_Icc _ _)) isClosed_Icc
  apply hausdorffEDist_le_of_infEDist
  · intro x hx
    have hx' := hsub hx
    refine (infEDist_le_edist_of_mem (mem_insert 0 _)).trans ?_
    rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg hx'.1]
    exact ENNReal.ofReal_le_ofReal hx'.2
  · intro x hx
    rw [infEDist_zero_of_mem (subset_closure (subset_convexHull ℝ _ hx))]
    exact zero_le

theorem OMA.solution : type_of% @OMA.S_mo_435446.main := by
  refine ⟨OMA.part1, univ, id, OMA.Xs, mapsTo_id _, OMA.Xs_anti,
    fun n => ⟨subset_univ _, OMA.Xs_closed n, OMA.Xs_nonconvex n, mapsTo_id _⟩, ?_⟩
  have h : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n:ℝ) + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) OMA.Xs_nc
