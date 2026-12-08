import OMAStatements.S_mo_467162
import Mathlib.Analysis.Normed.Module.Connected

-- Reduction mo-467162.R1 of Planar compact connected set whose boundary has a finite length is arcwise connected
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- `main` proves the problem-specific part: a compact connected planar set whose boundary has finite
-- length is locally connected (radial projection of boundary points of the components of
-- `K ∩ closedBall p ρ` that cross the annulus `ρ / 2 < |z - p| < ρ`, plus boundary bumping).
-- What is left are two classical theorems of continuum theory, not in Mathlib:
-- H1 (Mazurkiewicz–Moore–Menger) locally connected continua are path-connected;
-- H2 (arc lemma) every path between distinct points contains an arc.

namespace OMA.R_mo_467162_R1

open Set Metric MeasureTheory Topology

/-- Mazurkiewicz–Moore–Menger theorem (plane case): a compact, connected, locally connected
subset of the Euclidean plane is path-connected. -/
def H1 : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K → IsConnected K →
    LocallyConnectedSpace K → IsPathConnected K

/-- Arc lemma (plane case): a path between two distinct points of the Euclidean plane
contains an arc, i.e. an injective path with the same endpoints and image inside the path. -/
def H2 : Prop :=
  ∀ (x y : EuclideanSpace ℝ (Fin 2)) (γ : Path x y), x ≠ y →
    ∃ p : Path x y, Function.Injective p ∧ Set.range p ⊆ Set.range γ

/-- Connected components of a closed set are closed. -/
theorem isClosed_cc {F : Set (EuclideanSpace ℝ (Fin 2))} (hF : IsClosed F)
    (a : EuclideanSpace ℝ (Fin 2)) : IsClosed (connectedComponentIn F a) := by
  by_cases ha : a ∈ F
  · refine isClosed_of_closure_subset ?_
    exact (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn ha))
      (closure_minimal (connectedComponentIn_subset F a) hF)
  · rw [connectedComponentIn_eq_empty ha]
    exact isClosed_empty

/-- Two connected components of a set are equal or disjoint. -/
theorem cc_eq_or_disjoint (F : Set (EuclideanSpace ℝ (Fin 2))) (a b : EuclideanSpace ℝ (Fin 2)) :
    connectedComponentIn F a = connectedComponentIn F b ∨
      Disjoint (connectedComponentIn F a) (connectedComponentIn F b) := by
  by_cases h : (connectedComponentIn F a ∩ connectedComponentIn F b).Nonempty
  · obtain ⟨z, hza, hzb⟩ := h
    left
    rw [connectedComponentIn_eq hza, connectedComponentIn_eq hzb]
  · right
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h)

/-- Boundary bumping: if the continuum `K` leaves the closed ball `closedBall p ρ`, every
component of `K ∩ closedBall p ρ` reaches the sphere of radius `ρ`. -/
theorem bump {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hconn : IsConnected K)
    (p : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) (hout : ∃ w ∈ K, ρ < dist w p)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ K ∩ closedBall p ρ) :
    ∃ b ∈ connectedComponentIn (K ∩ closedBall p ρ) a, dist b p = ρ := by
  by_contra hcon
  push_neg at hcon
  set F := K ∩ closedBall p ρ with hFdef
  have hFc : IsCompact F := hK.inter_right isClosed_closedBall
  have : CompactSpace F := isCompact_iff_compactSpace.mp hFc
  set x0 : F := ⟨a, ha⟩ with hx0
  let T : Set F := {z | dist (z : EuclideanSpace ℝ (Fin 2)) p = ρ}
  have hTc : IsClosed T :=
    isClosed_eq (continuous_subtype_val.dist continuous_const) continuous_const
  have hdisj : T ∩ ⋂ s : {s : Set F // IsClopen s ∧ x0 ∈ s}, s.1 = ∅ := by
    rw [← connectedComponent_eq_iInter_isClopen x0]
    ext z
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hzT hz
    apply hcon z.1 _ hzT
    rw [connectedComponentIn_eq_image ha]
    exact ⟨z, hz, rfl⟩
  obtain ⟨u, hu⟩ := hTc.isCompact.elim_finite_subfamily_closed
    (fun s : {s : Set F // IsClopen s ∧ x0 ∈ s} => s.1) (fun s => s.2.1.isClosed) hdisj
  have hWc : IsClopen (⋂ s ∈ u, (s : {s : Set F // IsClopen s ∧ x0 ∈ s}).1) :=
    isClopen_biInter_finset (fun s _ => s.2.1)
  set W := ⋂ s ∈ u, (s : {s : Set F // IsClopen s ∧ x0 ∈ s}).1 with hWdef
  have hx0W : x0 ∈ W := mem_iInter₂.mpr (fun s _ => s.2.2)
  have hWT : ∀ z ∈ W, dist (z : EuclideanSpace ℝ (Fin 2)) p ≠ ρ := by
    intro z hz hzT
    have : z ∈ T ∩ W := ⟨hzT, hz⟩
    rw [hu] at this
    exact this
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hWc.isOpen
  obtain ⟨Cl, hCl, hClW⟩ := isClosed_induced_iff.mp hWc.isClosed
  have memW : ∀ z (hz : z ∈ F), (⟨z, hz⟩ : F) ∈ W ↔ z ∈ O := by
    intro z hz
    rw [← hOW]
    rfl
  have memW' : ∀ z (hz : z ∈ F), (⟨z, hz⟩ : F) ∈ W ↔ z ∈ Cl := by
    intro z hz
    rw [← hClW]
    rfl
  obtain ⟨w, hwK, hwρ⟩ := hout
  have hFclosed : IsClosed F := hK.isClosed.inter isClosed_closedBall
  have key := hconn.isPreconnected (O ∩ ball p ρ) (Cl ∩ F)ᶜ (hO.inter isOpen_ball)
    (hCl.inter hFclosed).isOpen_compl ?_ ?_ ?_
  · obtain ⟨z, hzK, ⟨hzO, hzb⟩, hzn⟩ := key
    have hzF : z ∈ F := ⟨hzK, ball_subset_closedBall hzb⟩
    exact hzn ⟨(memW' z hzF).mp ((memW z hzF).mpr hzO), hzF⟩
  · intro z hzK
    by_cases hz : z ∈ Cl ∩ F
    · left
      have hzW : (⟨z, hz.2⟩ : F) ∈ W := (memW' z hz.2).mpr hz.1
      refine ⟨(memW z hz.2).mp hzW, ?_⟩
      exact mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp hz.2.2) (hWT ⟨z, hz.2⟩ hzW))
    · right
      exact hz
  · refine ⟨a, ha.1, (memW a ha).mp hx0W, ?_⟩
    exact mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp ha.2) (hWT x0 hx0W))
  · refine ⟨w, hwK, ?_⟩
    rintro ⟨-, -, hw2⟩
    exact absurd (mem_closedBall.mp hw2) (not_le.mpr hwρ)

/-- Intermediate values of the distance to `p` along a component. -/
theorem ivt {F : Set (EuclideanSpace ℝ (Fin 2))} {a b p : EuclideanSpace ℝ (Fin 2)}
    (hb : b ∈ connectedComponentIn F a) {t : ℝ} (h1 : dist a p ≤ t) (h2 : t ≤ dist b p)
    (ha : a ∈ F) : ∃ z ∈ connectedComponentIn F a, dist z p = t := by
  have hc : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 2) => dist z p)
      (connectedComponentIn F a) := (continuous_id.dist continuous_const).continuousOn
  obtain ⟨z, hz, hzt⟩ := isPreconnected_connectedComponentIn.intermediate_value
    (mem_connectedComponentIn ha) hb hc ⟨h1, h2⟩
  exact ⟨z, hz, hzt⟩

/-- A component of `K ∩ closedBall p ρ` that meets the sphere of radius `t < ρ`, while another
component also meets it, contains a boundary point of `K` on that sphere. -/
theorem cross {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (p : EuclideanSpace ℝ (Fin 2)) {ρ t : ℝ} (ht0 : 0 ≤ t) (htρ : t < ρ)
    (a a' : EuclideanSpace ℝ (Fin 2))
    (hdisj : Disjoint (connectedComponentIn (K ∩ closedBall p ρ) a)
      (connectedComponentIn (K ∩ closedBall p ρ) a'))
    (hz : ∃ z ∈ connectedComponentIn (K ∩ closedBall p ρ) a, dist z p = t)
    (hz' : ∃ z ∈ connectedComponentIn (K ∩ closedBall p ρ) a', dist z p = t) :
    ∃ x ∈ connectedComponentIn (K ∩ closedBall p ρ) a ∩ frontier K, dist x p = t := by
  set F := K ∩ closedBall p ρ with hFdef
  set D := connectedComponentIn F a with hD
  by_contra hcon
  push_neg at hcon
  have hFclosed : IsClosed F := hK.isClosed.inter isClosed_closedBall
  have hDclosed : IsClosed D := isClosed_cc hFclosed a
  have hint : ∀ x ∈ D, dist x p = t → x ∈ interior D := by
    intro x hxD hxt
    have hxK : x ∈ K := (connectedComponentIn_subset F a hxD).1
    have hxint : x ∈ interior K := by
      by_contra hni
      exact hcon x ⟨hxD, ⟨subset_closure hxK, hni⟩⟩ hxt
    obtain ⟨η, hη, hηK⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
    have hη' : 0 < min η (ρ - t) := lt_min hη (by linarith)
    have hsub : ball x (min η (ρ - t)) ⊆ F := by
      intro y hy
      refine ⟨interior_subset (hηK (ball_subset_ball (min_le_left _ _) hy)), ?_⟩
      rw [mem_closedBall]
      have h1 : dist y x < ρ - t := lt_of_lt_of_le (mem_ball.mp hy) (min_le_right _ _)
      have h2 := dist_triangle y x p
      linarith
    have hballD : ball x (min η (ρ - t)) ⊆ D := by
      rw [hD, connectedComponentIn_eq hxD]
      exact (convex_ball x _).isPreconnected.subset_connectedComponentIn (mem_ball_self hη') hsub
    exact mem_interior.mpr ⟨_, hballD, isOpen_ball, mem_ball_self hη'⟩
  have hsph : IsPreconnected (sphere p t) := by
    refine (isConnected_sphere ?_ p ht0).isPreconnected
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  obtain ⟨z, hzD, hzt⟩ := hz
  obtain ⟨z', hzD', hzt'⟩ := hz'
  obtain ⟨y, -, hyint, hyD⟩ := hsph (interior D) Dᶜ isOpen_interior hDclosed.isOpen_compl
    (fun y hy => by
      by_cases hyD : y ∈ D
      · exact Or.inl (hint y hyD (mem_sphere.mp hy))
      · exact Or.inr hyD)
    ⟨z, mem_sphere.mpr hzt, hint z hzD hzt⟩
    ⟨z', mem_sphere.mpr hzt', fun h => hdisj.ne_of_mem h hzD' rfl⟩
  exact hyD (interior_subset hyint)

/-- Radial projection: if the distances to `p` of points of `S` fill `Ioo α β`, then
`S` has one-dimensional Hausdorff measure at least `β - α`. -/
theorem hm_lower (S : Set (EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2)) (α β : ℝ)
    (h : Ioo α β ⊆ (fun z => dist z p) '' S) :
    ENNReal.ofReal (β - α) ≤ μH[1] S := by
  have hL : LipschitzWith 1 (fun z : EuclideanSpace ℝ (Fin 2) => dist z p) :=
    LipschitzWith.dist_left p
  have h1 := hL.hausdorffMeasure_image_le zero_le_one S
  calc ENNReal.ofReal (β - α) = (μH[1] : Measure ℝ) (Ioo α β) := by
        rw [hausdorffMeasure_real, Real.volume_Ioo]
    _ ≤ μH[1] ((fun z => dist z p) '' S) := measure_mono h
    _ ≤ μH[1] S := by simpa using h1

/-- The key step: a compact connected planar set whose boundary has finite length is
connected im kleinen: the component of `p` in `K ∩ closedBall p ρ` is a neighbourhood of `p`
in `K`. Otherwise infinitely many components of `K ∩ closedBall p ρ` cross the annulus
`ρ / 2 < dist z p < ρ`, each containing boundary points of `K` at every radius in between. -/
theorem nbhd {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hconn : IsConnected K)
    (hfin : μH[1] (frontier K) < ⊤) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ K) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ ε > 0, ∀ z ∈ K, dist z p < ε → z ∈ connectedComponentIn (K ∩ closedBall p ρ) p := by
  by_contra hcon
  push_neg at hcon
  set F := K ∩ closedBall p ρ with hFdef
  have hFclosed : IsClosed F := hK.isClosed.inter isClosed_closedBall
  set 𝒟 : Set (Set (EuclideanSpace ℝ (Fin 2))) :=
    {D | ∃ a ∈ F, dist a p ≤ ρ / 2 ∧ D = connectedComponentIn F a} with h𝒟
  have hinf : 𝒟.Infinite := by
    intro hfin𝒟
    have hWc : IsClosed (⋃ D ∈ 𝒟 \ {connectedComponentIn F p}, D) :=
      (hfin𝒟.subset sdiff_subset).isClosed_biUnion (by
        rintro D ⟨⟨a, -, -, rfl⟩, -⟩
        exact isClosed_cc hFclosed a)
    have hpW : p ∉ ⋃ D ∈ 𝒟 \ {connectedComponentIn F p}, D := by
      intro hpW'
      obtain ⟨D, hD, hpD⟩ := mem_iUnion₂.mp hpW'
      obtain ⟨⟨a, -, -, rfl⟩, hDC⟩ := hD
      exact hDC (connectedComponentIn_eq hpD)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hWc.isOpen_compl p hpW
    obtain ⟨z, hzK, hzd, hzC⟩ := hcon (min ε (ρ / 2)) (lt_min hε (half_pos hρ))
    have hzd2 : dist z p ≤ ρ / 2 := (lt_of_lt_of_le hzd (min_le_right _ _)).le
    have hzF : z ∈ F := ⟨hzK, mem_closedBall.mpr (by linarith)⟩
    apply hball (mem_ball.mpr (lt_of_lt_of_le hzd (min_le_left _ _)))
    refine mem_iUnion₂.mpr ⟨connectedComponentIn F z, ⟨⟨z, hzF, hzd2, rfl⟩, ?_⟩,
      mem_connectedComponentIn hzF⟩
    intro h
    apply hzC
    rw [← (mem_singleton_iff.mp h)]
    exact mem_connectedComponentIn hzF
  have hout : ∃ w ∈ K, ρ < dist w p := by
    by_contra hno
    push_neg at hno
    have hFK : F = K := Set.inter_eq_left.mpr (fun w hw => mem_closedBall.mpr (hno w hw))
    obtain ⟨z, hzK, -, hzC⟩ := hcon 1 one_pos
    apply hzC
    rw [hFK, hconn.isPreconnected.connectedComponentIn hp]
    exact hzK
  have hbig : ∀ D ∈ 𝒟, ENNReal.ofReal (ρ / 2) ≤ μH[1] (D ∩ frontier K) := by
    rintro D ⟨a, haF, hap, rfl⟩
    obtain ⟨D', hD'𝒟, hD'ne⟩ := hinf.nontrivial.exists_ne (connectedComponentIn F a)
    obtain ⟨a', ha'F, ha'p, rfl⟩ := hD'𝒟
    have hdisj : Disjoint (connectedComponentIn F a) (connectedComponentIn F a') :=
      (cc_eq_or_disjoint F a a').resolve_left (Ne.symm hD'ne)
    obtain ⟨b, hb, hbρ⟩ := bump hK hconn p ρ hout haF
    obtain ⟨b', hb', hb'ρ⟩ := bump hK hconn p ρ hout ha'F
    have key := hm_lower (connectedComponentIn F a ∩ frontier K) p (ρ / 2) ρ ?_
    · rwa [show ρ - ρ / 2 = ρ / 2 by ring] at key
    intro t ht
    obtain ⟨z, hz, hzt⟩ := ivt hb (le_trans hap ht.1.le) (by rw [hbρ]; exact ht.2.le) haF
    obtain ⟨z', hz', hz't⟩ := ivt hb' (le_trans ha'p ht.1.le) (by rw [hb'ρ]; exact ht.2.le) ha'F
    obtain ⟨x, hx, hxt⟩ := cross hK p (by linarith [ht.1]) ht.2 a a' hdisj ⟨z, hz, hzt⟩
      ⟨z', hz', hz't⟩
    exact ⟨x, hx, hxt⟩
  have hne : ENNReal.ofReal (ρ / 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hne hfin.ne
  obtain ⟨S, hS𝒟, hScard⟩ := hinf.exists_subset_card_eq N
  have hdisjS : (S : Set (Set (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint
      (fun D => D ∩ frontier K) := by
    intro D hD D' hD' hne'
    obtain ⟨a, -, -, rfl⟩ := hS𝒟 hD
    obtain ⟨a', -, -, rfl⟩ := hS𝒟 hD'
    exact ((cc_eq_or_disjoint F a a').resolve_left hne').mono inter_subset_left inter_subset_left
  have hmeas : ∀ D ∈ S, MeasurableSet (D ∩ frontier K) := by
    intro D hD
    obtain ⟨a, -, -, rfl⟩ := hS𝒟 hD
    exact ((isClosed_cc hFclosed a).inter isClosed_frontier).measurableSet
  have hsum := measure_biUnion_finset (μ := μH[1]) hdisjS hmeas
  have hle : ∑ D ∈ S, μH[1] (D ∩ frontier K) ≤ μH[1] (frontier K) := by
    rw [← hsum]
    exact measure_mono (iUnion₂_subset fun D _ => inter_subset_right)
  have hge : (N : ENNReal) * ENNReal.ofReal (ρ / 2) ≤ ∑ D ∈ S, μH[1] (D ∩ frontier K) := by
    calc (N : ENNReal) * ENNReal.ofReal (ρ / 2) = ∑ D ∈ S, ENNReal.ofReal (ρ / 2) := by
          rw [Finset.sum_const, hScard, nsmul_eq_mul]
      _ ≤ ∑ D ∈ S, μH[1] (D ∩ frontier K) :=
          Finset.sum_le_sum fun D hD => hbig D (hS𝒟 hD)
  exact absurd (hge.trans hle) (not_le.mpr hN)

/-- A compact connected planar set whose boundary has finite length is locally connected. -/
theorem locConn {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (hconn : IsConnected K)
    (hfin : μH[1] (frontier K) < ⊤) : LocallyConnectedSpace K := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hU
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨ε, hε, hεC⟩ := nbhd hK hconn hfin x.2 (half_pos hr)
  set C := connectedComponentIn (K ∩ closedBall (x : EuclideanSpace ℝ (Fin 2)) (r / 2)) x
    with hC
  refine ⟨Subtype.val ⁻¹' C, ?_, ?_, ?_⟩
  · rw [Metric.mem_nhds_iff]
    refine ⟨ε, hε, fun z hz => hεC z z.2 ?_⟩
    rw [mem_ball, Subtype.dist_eq] at hz
    exact hz
  · have h1 : Subtype.val '' (Subtype.val ⁻¹' C : Set K) = C := by
      rw [Subtype.image_preimage_coe]
      exact Set.inter_eq_right.mpr (fun z hz => (connectedComponentIn_subset _ _ hz).1)
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, h1]
    exact isPreconnected_connectedComponentIn
  · intro z hz
    apply hrU
    rw [mem_ball, Subtype.dist_eq]
    have := (connectedComponentIn_subset _ _ hz).2
    rw [mem_closedBall] at this
    linarith

theorem main : H1 → H2 → type_of% @OMA.S_mo_467162.main := by
  intro h1 h2 K hK hconn hfin x hx y hy hxy
  have hlc : LocallyConnectedSpace K := locConn hK hconn hfin
  have hpc : IsPathConnected K := h1 K hK hconn hlc
  have hj : JoinedIn K x y := hpc.joinedIn x hx y hy
  obtain ⟨p, hpinj, hprange⟩ := h2 x y hj.somePath hxy
  refine ⟨p, hpinj, hprange.trans ?_⟩
  rintro _ ⟨t, rfl⟩
  exact hj.somePath_mem t

end OMA.R_mo_467162_R1
