import OMAStatements.S_mo_394427

-- A compactness criterion for realizing a minimal-stick knot with unit sticks.
-- Credit: @para1lel

namespace OMA.R_mo_394427_R1

open Set Filter OMA.S_mo_394427
open scoped Topology

private noncomputable abbrev edgePoint {n : ℕ} (v : Fin (n + 3) → Space) (i : Fin (n + 3))
    (t : ℝ) : Space := AffineMap.lineMap (v i) (v (i + 1)) t

private theorem ambientIsotopic_trans {A B C : Set Space}
    (hab : AmbientIsotopic A B) (hbc : AmbientIsotopic B C) : AmbientIsotopic A C := by
  obtain ⟨g, hg0, hg1, hg, hginv⟩ := hab
  obtain ⟨h, hh0, hh1, hh, hhinv⟩ := hbc
  refine ⟨fun t ↦ (g t).trans (h t), ?_, ?_, ?_, ?_⟩
  · change (g 0).trans (h 0) = Homeomorph.refl Space
    rw [hg0, hh0]
    rfl
  · change (fun x ↦ h 1 (g 1 x)) '' A = C
    rw [← image_image, hg1, hh1]
  · exact hh.comp (continuous_fst.prodMk hg)
  · exact hginv.comp (continuous_fst.prodMk hhinv)

private theorem simple_of_separation {n : ℕ} {v w : Fin (n + 3) → Space} {δ : ℝ}
    (hv : IsSimple v) (hδ : 0 < δ)
    (hsep : ∀ (i j : Fin (n + 3)) (s t : ℝ), s ∈ Icc 0 1 → t ∈ Icc 0 1 →
      δ * dist (edgePoint v i s) (edgePoint v j t) ≤
        dist (edgePoint w i s) (edgePoint w j t)) : IsSimple w := by
  have coincides {i j : Fin (n + 3)} {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
      (heq : edgePoint w i s = edgePoint w j t) : edgePoint v i s = edgePoint v j t := by
    by_contra hne
    have hpos := mul_pos hδ (dist_pos.mpr hne)
    have hle := hsep i j s t hs ht
    rw [heq, dist_self] at hle
    exact (not_lt_of_ge hle) hpos
  refine ⟨?_, ?_⟩
  · intro i j hij
    have h := coincides (i := i) (j := j) (s := 0) (t := 0) (by simp) (by simp)
    exact hv.1 (by simpa using h (by simpa using hij))
  · intro i j hij x hx
    have hedge (k : Fin (n + 3)) : edge w k = edgePoint w k '' Icc 0 1 :=
      segment_eq_image_lineMap ℝ _ _
    obtain ⟨s, hs, hsw⟩ := (hedge i ▸ hx.1)
    obtain ⟨t, ht, htw⟩ := (hedge j ▸ hx.2)
    have hvt : edgePoint v i s = edgePoint v j t := coincides hs ht (hsw.trans htw.symm)
    have he (k : Fin (n + 3)) (a : ℝ) (ha : a ∈ Icc 0 1) :
        edgePoint v k a ∈ edge v k := by
      rw [edge, segment_eq_image_lineMap]
      exact mem_image_of_mem _ ha
    have heJ : edgePoint v i s ∈ edge v j := hvt.symm ▸ he j t ht
    have hvx := hv.2 i j hij ⟨he i s hs, heJ⟩
    have endpoint (k : Fin (n + 3)) (a : ℝ) (ha : edgePoint w k a = x)
        (hav : edgePoint v k a ∈ ({v k, v (k + 1)} : Set Space)) :
        x ∈ ({w k, w (k + 1)} : Set Space) := by
      have hk : k ≠ k + 1 := by
        intro h
        have h' : k + 0 = k + 1 := by simpa only [add_zero] using h
        exact zero_ne_one (add_left_cancel h')
      have hline : Function.Injective (edgePoint v k) :=
        AffineMap.lineMap_injective ℝ (fun h ↦ hk (hv.1 h))
      rcases mem_insert_iff.mp hav with h | h
      · have ha0 : a = 0 := hline (by simpa using h)
        simp [ha0] at ha
        exact mem_insert_iff.mpr (Or.inl ha.symm)
      · have ha1 : a = 1 := hline (by simpa using mem_singleton_iff.mp h)
        simp [ha1] at ha
        exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr ha.symm))
    exact ⟨endpoint i s hsw hvx.1, endpoint j t htw (hvt ▸ hvx.2)⟩

private theorem tendsto_edgePoint {n : ℕ} {a : ℕ → Fin (n + 3) → Space}
    {w : Fin (n + 3) → Space} (hw : Tendsto a atTop (𝓝 w))
    (i : Fin (n + 3)) (t : ℝ) :
    Tendsto (fun k ↦ edgePoint (a k) i t) atTop (𝓝 (edgePoint w i t)) := by
  have heval (j : Fin (n + 3)) := tendsto_pi_nhds.mp hw j
  simpa only [edgePoint, AffineMap.lineMap_apply_module] using
    ((heval i).const_smul (1 - t)).add ((heval (i + 1)).const_smul t)

/-- A minimal-stick polygon admits arbitrarily accurate unit-length approximations in
its ambient isotopy class. The positions and inverse distortion are uniformly bounded.
The distance bound prevents collisions and edge overlaps even at the limit. -/
def H1 : Prop :=
  ∀ (n : ℕ) (v : Fin (n + 3) → Space), IsSimple v →
    (∀ m < n, ∀ w : Fin (m + 3) → Space, IsSimple w →
      ¬ AmbientIsotopic (trace v) (trace w)) →
    ∃ R δ : ℝ, 0 < δ ∧ ∀ k : ℕ, ∃ w : Fin (n + 3) → Space,
      AmbientIsotopic (trace v) (trace w) ∧ (∀ i, w i ∈ Metric.closedBall 0 R) ∧
      (∀ (i j : Fin (n + 3)) (s t : ℝ), s ∈ Icc 0 1 → t ∈ Icc 0 1 →
        δ * dist (AffineMap.lineMap (v i) (v (i + 1)) s) (AffineMap.lineMap (v j) (v (j + 1)) t) ≤
          dist (AffineMap.lineMap (w i) (w (i + 1)) s) (AffineMap.lineMap (w j) (w (j + 1)) t)) ∧
      ∀ i, |dist (w i) (w (i + 1)) - 1| ≤ 1 / ((k : ℝ) + 1)

/-- The ambient isotopy type of a simple polygon is locally constant under vertex
perturbations through simple polygons of the same size. -/
def H2 : Prop :=
  ∀ (n : ℕ) (v : Fin (n + 3) → Space), IsSimple v →
    ∃ U : Set (Fin (n + 3) → Space), U ∈ 𝓝 v ∧
      ∀ w ∈ U, IsSimple w → AmbientIsotopic (trace w) (trace v)

theorem main : H1 → H2 → type_of% @OMA.S_mo_394427.main := by
  intro hApprox hLocal n v hv hMin
  obtain ⟨R, δ, hδ, hApprox⟩ := hApprox n v hv hMin
  choose a haIso haBall haSep haError using hApprox
  have hcompact : IsCompact (Set.pi Set.univ fun _ : Fin (n + 3) ↦
      Metric.closedBall (0 : Space) R) :=
    isCompact_univ_pi (fun _ ↦ isCompact_closedBall _ _)
  obtain ⟨w, _, φ, hφ, hw⟩ := hcompact.isSeqCompact
    (fun k ↦ mem_pi.mpr (fun i _ ↦ haBall k i))
  have hwSep (i j : Fin (n + 3)) (s t : ℝ) (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
      δ * dist (edgePoint v i s) (edgePoint v j t) ≤
        dist (edgePoint w i s) (edgePoint w j t) := by
    exact ge_of_tendsto ((tendsto_edgePoint hw i s).dist (tendsto_edgePoint hw j t))
      (Eventually.of_forall (fun k ↦ haSep (φ k) i j s t hs ht))
  have hwSimple := simple_of_separation hv hδ hwSep
  obtain ⟨U, hU, hIso⟩ := hLocal n w hwSimple
  have hEventually : ∀ᶠ k in atTop, a (φ k) ∈ U := hw hU
  obtain ⟨k, hk⟩ := hEventually.exists
  refine ⟨w, hwSimple, ambientIsotopic_trans (haIso (φ k))
    (hIso _ hk (simple_of_separation hv hδ (haSep (φ k)))), ?_⟩
  intro i
  have hDist := (tendsto_pi_nhds.mp hw i).dist (tendsto_pi_nhds.mp hw (i + 1))
  have hError : Tendsto (fun k ↦ |dist (a (φ k) i) (a (φ k) (i + 1)) - 1|)
      atTop (𝓝 |dist (w i) (w (i + 1)) - 1|) := (hDist.sub tendsto_const_nhds).abs
  have hBound := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have hzero := le_of_tendsto_of_tendsto hError hBound
    (Eventually.of_forall (fun k ↦ haError (φ k) i))
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))

end OMA.R_mo_394427_R1
