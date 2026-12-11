import OMAStatements.S_mo_382345

-- Credit: @para1lel
-- The high-side case is the Stehling finiteness theorem for normal tilings;
-- see https://arxiv.org/abs/1911.12752, Theorem 2.

namespace OMA.R_mo_382345_R1

open Set OMA.S_mo_382345

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private abbrev tile (P Q : Set Plane) (b : ℕ → Bool) (f : ℕ → Plane ≃ᵢ Plane) (i : ℕ) :=
  f i '' cond (b i) P Q

private abbrev Covers (T : ℕ → Set Plane) : Prop :=
  (⋃ i, T i) = univ ∧ ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))

private abbrev NormalGeometry (T : ℕ → Set Plane) : Prop :=
  (∀ i, IsCompact (T i) ∧ Convex ℝ (T i)) ∧
  (∃ r R : ℝ, 0 < r ∧ ∀ i, ∃ c : Plane,
    Metric.ball c r ⊆ T i ∧ T i ⊆ Metric.closedBall c R) ∧
  ∀ K : Set Plane, IsCompact K → {i | (T i ∩ K).Nonempty}.Finite

private theorem polygon_geometry {n : ℕ} {P : Set Plane} (hP : IsConvexPolygon n P) :
    IsCompact P ∧ Convex ℝ P ∧ (interior P).Nonempty := by
  obtain ⟨hn, v, _, hv, rfl⟩ := hP
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  have hij : i ≠ j := by intro h; have he := congrArg Fin.val h; change 0 = 1 at he; omega
  have hjk : j ≠ k := by intro h; have he := congrArg Fin.val h; change 1 = 2 at he; omega
  have hik : i ≠ k := by intro h; have he := congrArg Fin.val h; change 0 = 2 at he; omega
  have hNotBetween (a b c : Fin n) (hab : a ≠ b) (hcb : c ≠ b) :
      ¬ Wbtw ℝ (v a) (v b) (v c) := by
    intro h
    apply hv b
    have hsub : ({v a, v c} : Set Plane) ⊆ v '' {i | i ≠ b} := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨⟨a, hab, rfl⟩, ⟨c, hcb, rfl⟩⟩
    apply convexHull_mono hsub
    rw [convexHull_pair]
    exact h.mem_segment
  have hInd : AffineIndependent ℝ ![v i, v j, v k] := by
    apply affineIndependent_iff_not_collinear_set.mpr
    intro h
    rcases h.wbtw_or_wbtw_or_wbtw with h | h | h
    · exact hNotBetween i j k hij hjk.symm h
    · exact hNotBetween j k i hjk hik h
    · exact hNotBetween k i j hik.symm hij.symm h
  have hspan : affineSpan ℝ (range (![v i, v j, v k] : Fin 3 → Plane)) = ⊤ := by
    apply hInd.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    simp
  have hsub : range (![v i, v j, v k] : Fin 3 → Plane) ⊆ range v := by
    rintro _ ⟨a, rfl⟩
    fin_cases a
    · exact mem_range_self i
    · exact mem_range_self j
    · exact mem_range_self k
  have hSpanHull : affineSpan ℝ (convexHull ℝ (range v)) = ⊤ :=
    top_unique (hspan ▸ affineSpan_mono ℝ (hsub.trans (subset_convexHull ℝ _)))
  refine ⟨(finite_range v).isCompact_convexHull ℝ, convex_convexHull ℝ _, ?_⟩
  exact (convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top.mpr hSpanHull

private theorem tile_radii {P : Set Plane} (hC : IsCompact P) (hI : (interior P).Nonempty) :
    ∃ (c : Plane) (r R : ℝ), 0 < r ∧ Metric.ball c r ⊆ P ∧ P ⊆ Metric.closedBall c R := by
  obtain ⟨c, hc⟩ := hI
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall c
  exact ⟨c, r, R, hr, hball, hR⟩

private theorem transport_radii {P : Set Plane} (f : Plane ≃ᵢ Plane) {c : Plane} {r R : ℝ}
    (hi : Metric.ball c r ⊆ P) (ho : P ⊆ Metric.closedBall c R) :
    Metric.ball (f c) r ⊆ f '' P ∧ f '' P ⊆ Metric.closedBall (f c) R := by
  rw [← f.image_ball, ← f.image_closedBall]
  exact ⟨image_mono hi, image_mono ho⟩

private theorem locally_finite_of_radii {T : ℕ → Set Plane} (h : Covers T)
    {r R : ℝ} (hr : 0 < r) (c : ℕ → Plane)
    (hi : ∀ i, Metric.ball (c i) r ⊆ T i) (ho : ∀ i, T i ⊆ Metric.closedBall (c i) R)
    {K : Set Plane} (hK : IsCompact K) : {i | (T i ∩ K).Nonempty}.Finite := by
  classical
  let I := {i | (T i ∩ K).Nonempty}
  obtain ⟨D, hD⟩ := hK.isBounded.subset_closedBall (0 : Plane)
  have hcenters (i : I) : c i ∈ Metric.closedBall (0 : Plane) (D + R) := by
    obtain ⟨x, hxi, hxK⟩ := i.property
    have hR := Metric.mem_closedBall.mp (ho i hxi)
    have hd := Metric.mem_closedBall.mp (hD hxK)
    exact Metric.mem_closedBall.mpr (by linarith [dist_triangle (c i) x 0, dist_comm (c i) x])
  obtain ⟨S, _, hS, hCover⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_closedBall (0 : Plane) (D + R)).totallyBounded (r / 2) (by positivity)
  have hNear (i : I) : ∃ s : S, c i ∈ Metric.ball (s : Plane) (r / 2) := by
    have hmem := hCover (hcenters i)
    simp only [mem_iUnion] at hmem
    obtain ⟨s, hs, hnear⟩ := hmem
    exact ⟨⟨s, hs⟩, hnear⟩
  choose locate hlocate using hNear
  have hinj : Function.Injective locate := by
    intro i j hij
    apply Subtype.ext
    by_contra hn
    have hdi := Metric.mem_ball.mp (hlocate i)
    have hdj := Metric.mem_ball.mp (hlocate j)
    rw [← hij] at hdj
    have hdist : dist (c i) (c j) < r := by
      linarith [dist_triangle_right (c i) (c j) (locate i : Plane)]
    have hmem (k : ℕ) : Metric.ball (c k) r ⊆ interior (T k) :=
      interior_maximal (hi k) Metric.isOpen_ball
    exact (Set.disjoint_left.mp (h.2 i j hn))
      (hmem i (Metric.mem_ball_self hr)) (hmem j (Metric.mem_ball.mpr hdist))
  let _ : Finite S := finite_coe_iff.mpr hS
  exact finite_coe_iff.mp (Finite.of_injective locate hinj)

private theorem normal_geometry {n m : ℕ} {P Q : Set Plane} (hP : IsConvexPolygon n P)
    (hQ : IsConvexPolygon m Q) (b : ℕ → Bool) (f : ℕ → Plane ≃ᵢ Plane)
    (h : Covers (tile P Q b f)) : NormalGeometry (tile P Q b f) := by
  obtain ⟨hPc, hPv, hPi⟩ := polygon_geometry hP
  obtain ⟨hQc, hQv, hQi⟩ := polygon_geometry hQ
  obtain ⟨p, rp, Rp, hrp, hp, hpR⟩ := tile_radii hPc hPi
  obtain ⟨q, rq, Rq, hrq, hq, hqR⟩ := tile_radii hQc hQi
  let r := min rp rq
  let R := max Rp Rq
  let c : ℕ → Plane := fun i ↦ f i (cond (b i) p q)
  have hr : 0 < r := lt_min hrp hrq
  have hR (i : ℕ) : Metric.ball (c i) r ⊆ tile P Q b f i ∧
      tile P Q b f i ⊆ Metric.closedBall (c i) R := by
    cases hbi : b i
    · simpa [c, tile, hbi] using transport_radii (f i)
        ((Metric.ball_subset_ball (min_le_right rp rq)).trans hq)
        (hqR.trans (Metric.closedBall_subset_closedBall (le_max_right Rp Rq)))
    · simpa [c, tile, hbi] using transport_radii (f i)
        ((Metric.ball_subset_ball (min_le_left rp rq)).trans hp)
        (hpR.trans (Metric.closedBall_subset_closedBall (le_max_left Rp Rq)))
  have ht (i : ℕ) : IsCompact (cond (b i) P Q) ∧ Convex ℝ (cond (b i) P Q) := by
    cases b i
    · exact ⟨hQc, hQv⟩
    · exact ⟨hPc, hPv⟩
  refine ⟨fun i ↦ ⟨(ht i).1.image (f i).continuous, ?_⟩,
    ⟨r, R, hr, fun i ↦ ⟨c i, hR i⟩⟩,
    fun K hK ↦ locally_finite_of_radii h hr c (fun i ↦ (hR i).1) (fun i ↦ (hR i).2) hK⟩
  exact (ht i).2.affine_image (f i).toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap

/-- Stehling's hexagon finiteness assertion for a normal tiling by two prototypes
that both have at least six sides. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (P Q : Set Plane), 6 ≤ n → 6 ≤ m → IsConvexPolygon n P → IsConvexPolygon m Q →
    ∀ (b : ℕ → Bool) (f : ℕ → Plane ≃ᵢ Plane),
      Covers (tile P Q b f) → NormalGeometry (tile P Q b f) →
      {i | 6 < cond (b i) n m}.Finite

/-- The uniformly bounded-side assertion with a triangular, quadrilateral or pentagonal partner. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ (n m : ℕ) (P Q : Set Plane), m < 6 →
    IsConvexPolygon n P → IsConvexPolygon m Q →
    ∀ (b : ℕ → Bool) (f : ℕ → Plane ≃ᵢ Plane),
      Covers (tile P Q b f) → NormalGeometry (tile P Q b f) →
      {i | b i = true}.Infinite → {i | b i = false}.Infinite → n ≤ N

theorem main : H1 → H2 → type_of% @OMA.S_mo_382345.main := by
  intro hHex ⟨N, hSmall⟩
  refine ⟨max 6 N, ?_⟩
  intro n m P Q hP hQ hTiles
  obtain ⟨b, f, hCover, hDisj, hBig, hPartner⟩ := hTiles
  have h : Covers (tile P Q b f) := ⟨hCover, hDisj⟩
  have hNormal := normal_geometry hP hQ b f h
  by_cases hm : m < 6
  · exact (hSmall n m P Q hm hP hQ b f h hNormal hBig hPartner).trans (le_max_right _ _)
  have hn : n ≤ 6 := by
    by_contra! hn
    have hFinite := hHex n m P Q hn.le (le_of_not_gt hm) hP hQ b f h hNormal
    apply hBig
    refine hFinite.subset fun i hi ↦ ?_
    change b i = true at hi
    change 6 < cond (b i) n m
    simpa only [hi, cond_true] using hn
  exact hn.trans (le_max_left _ _)

end OMA.R_mo_382345_R1
