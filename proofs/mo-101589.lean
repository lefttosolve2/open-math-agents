import OMAStatements.S_mo_101589
import Mathlib

-- Problem: MathOverflow 101589, "Convexified threshold of a function": both minimization
--   problems (continuous and discrete) are attained.
-- Upstream: statements/mo-101589.lean (declaration OMA.S_mo_101589.main)
-- Credit: @timlantin (AI-assisted: proof found and formalized with Claude Code)
--
-- Proof idea.
-- Discrete part: the cost of a polygon depends only on the set of indices `i` with `p i` in
-- it, and there are finitely many such index sets, so a minimum over the realized ones exists.
-- Continuous part (Blaschke selection): a binary function with convex support is the indicator
-- of a convex set `S`, and the objective only sees `S ∩ D`, `D` the disc.  Replacing `S ∩ D` by
-- its closure changes it by a subset of its frontier, which is Lebesgue-null for a convex set.
-- So it suffices to minimize over the empty set and over the nonempty compact convex subsets of
-- a closed ball `B ⊇ D`.  In the Hausdorff metric these form a compact set (the nonempty
-- compact subsets of `B` are compact, and convexity is a closed condition).  The objective is
-- continuous on it: if convex `K'` tends to `K`, then the indicator of `K'` converges to that of
-- `K` at every point off the frontier of `K` (points outside `K` by the distance to `K`,
-- interior points by a Hahn–Banach separation argument), and dominated convergence applies.

namespace OMA.P101589
open OMA.S_mo_101589 MeasureTheory Metric Set Filter Topology TopologicalSpace

abbrev E := ℝ × ℝ

lemma hfin (K K' : NonemptyCompacts E) : hausdorffEDist (K : Set E) K' ≠ ⊤ :=
  hausdorffEDist_ne_top_of_nonempty_of_bounded K.nonempty K'.nonempty K.isCompact.isBounded
    K'.isCompact.isBounded

/-- If a closed convex set `K'` comes `r/2`-close to every point of a set containing the ball
`ball x r`, then it contains `x`. -/
lemma mem_of_ball_subset {K K' : Set E} (hK' : Convex ℝ K') (hK'c : IsClosed K') {x : E} {r : ℝ}
    (hr : 0 < r) (hball : ball x r ⊆ K) (hclose : ∀ p ∈ K, ∃ k ∈ K', dist p k < r / 2) :
    x ∈ K' := by
  by_contra hx
  obtain ⟨ℓ, s, hxs, hs⟩ := geometric_hahn_banach_point_closed hK' hK'c hx
  have hℓ : 0 < ‖ℓ‖ := by
    rw [norm_pos_iff]
    rintro rfl
    obtain ⟨k, hk, -⟩ := hclose x (hball (mem_ball_self hr))
    have h1 := hs k hk
    simp at hxs h1
    linarith
  obtain ⟨w, hw1, hw2⟩ := ℓ.exists_lt_apply_of_lt_opNorm (half_lt_self hℓ)
  obtain ⟨w', hw'1, hw'2⟩ : ∃ w' : E, ‖w'‖ < 1 ∧ ‖ℓ‖ / 2 < ℓ w' := by
    rcases le_total 0 (ℓ w) with h | h
    · exact ⟨w, hw1, by rwa [Real.norm_of_nonneg h] at hw2⟩
    · refine ⟨-w, by simpa using hw1, ?_⟩
      rw [Real.norm_of_nonpos h] at hw2
      simpa using hw2
  have hqx : (x - r • w') - x = -(r • w') := by abel
  have hqK : x - r • w' ∈ K := hball (by
    rw [mem_ball, dist_eq_norm, hqx, norm_neg, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hw'1)
  obtain ⟨k, hk, hdk⟩ := hclose _ hqK
  have h1 := hs k hk
  have h2 : ℓ k - ℓ (x - r • w') ≤ ‖ℓ‖ * (r / 2) := by
    have h0 := ℓ.le_opNorm (k - (x - r • w'))
    rw [map_sub, Real.norm_eq_abs] at h0
    have h3 : ‖k - (x - r • w')‖ ≤ r / 2 := by
      rw [← dist_eq_norm, dist_comm]; exact hdk.le
    calc ℓ k - ℓ (x - r • w') ≤ |ℓ k - ℓ (x - r • w')| := le_abs_self _
      _ ≤ ‖ℓ‖ * ‖k - (x - r • w')‖ := h0
      _ ≤ ‖ℓ‖ * (r / 2) := by gcongr
  have h4 : ℓ (x - r • w') = ℓ x - r * ℓ w' := by simp
  have h5 : r * (‖ℓ‖ / 2) < r * ℓ w' := mul_lt_mul_of_pos_left hw'2 hr
  nlinarith

/-- Convexity is a closed condition in the Hausdorff metric. -/
lemma isClosed_convex : IsClosed {K : NonemptyCompacts E | Convex ℝ (K : Set E)} := by
  rw [← closure_subset_iff_isClosed]
  intro K hK
  rw [Metric.mem_closure_iff] at hK
  intro a ha b hb s t hs ht hst
  have hKc : IsClosed (K : Set E) := K.isCompact.isClosed
  rw [hKc.mem_iff_infDist_zero K.nonempty]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) infDist_nonneg
  obtain ⟨K', hK', hd⟩ := hK (ε / 2) (half_pos hε)
  rw [NonemptyCompacts.dist_eq] at hd
  obtain ⟨a', ha', hda⟩ := exists_dist_lt_of_hausdorffDist_lt ha hd (hfin K K')
  obtain ⟨b', hb', hdb⟩ := exists_dist_lt_of_hausdorffDist_lt hb hd (hfin K K')
  have hz' : s • a' + t • b' ∈ (K' : Set E) := hK' ha' hb' hs ht hst
  have h1 : infDist (s • a' + t • b') (K : Set E) ≤ ε / 2 :=
    (infDist_le_hausdorffDist_of_mem hz' (hfin K' K)).trans
      (by rw [hausdorffDist_comm]; exact hd.le)
  have h2 : dist (s • a + t • b) (s • a' + t • b') ≤ ε / 2 := by
    have e : (s • a + t • b) - (s • a' + t • b') = s • (a - a') + t • (b - b') := by
      module
    rw [dist_eq_norm, e]
    calc ‖s • (a - a') + t • (b - b')‖ ≤ ‖s • (a - a')‖ + ‖t • (b - b')‖ := norm_add_le _ _
      _ = s * dist a a' + t * dist b b' := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht,
          dist_eq_norm, dist_eq_norm]
      _ ≤ s * (ε / 2) + t * (ε / 2) := by gcongr
      _ = ε / 2 := by rw [← add_mul, hst, one_mul]
  have h3 := infDist_le_infDist_add_dist (s := (K : Set E)) (x := s • a + t • b)
    (y := s • a' + t • b')
  linarith

/-- Off the frontier of `K`, indicators of convex sets Hausdorff-close to `K` agree with that
of `K`. -/
lemma eventually_ind_eq (K : NonemptyCompacts E) {q : E} (hq : q ∉ frontier (K : Set E)) :
    ∀ᶠ K' : NonemptyCompacts E in 𝓝[{K | Convex ℝ (K : Set E)}] K,
      (K' : Set E).indicator (fun _ => (1 : ℝ)) q = (K : Set E).indicator (fun _ => (1 : ℝ)) q := by
  have hKc : IsClosed (K : Set E) := K.isCompact.isClosed
  by_cases hqK : q ∈ (K : Set E)
  · have hint : q ∈ interior (K : Set E) := by
      by_contra h
      exact hq ⟨subset_closure hqK, h⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    obtain ⟨r, hr, hball⟩ := hint
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds K (half_pos hr)] with K' hK' hconv
    have hd : hausdorffDist (K : Set E) K' < r / 2 := by
      rw [← NonemptyCompacts.dist_eq, dist_comm]; exact hK'
    have : q ∈ (K' : Set E) :=
      mem_of_ball_subset hconv K'.isCompact.isClosed hr hball
        (fun p hp => exists_dist_lt_of_hausdorffDist_lt hp hd (hfin K K'))
    rw [indicator_of_mem this, indicator_of_mem hqK]
  · have hd : 0 < infDist q (K : Set E) := (hKc.notMem_iff_infDist_pos K.nonempty).1 hqK
    refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [Metric.ball_mem_nhds K hd] with K' hK'
    have : q ∉ (K' : Set E) := by
      intro h
      have h1 := infDist_le_hausdorffDist_of_mem h (hfin K' K)
      rw [← NonemptyCompacts.dist_eq] at h1
      have h2 : dist K' K < infDist q (K : Set E) := hK'
      linarith
    rw [indicator_of_notMem this, indicator_of_notMem hqK]

def D (R : ℝ) : Set E := {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R}

lemma measurableSet_D (R : ℝ) : MeasurableSet (D R) :=
  (isOpen_lt (by fun_prop) continuous_const).measurableSet

lemma convex_D (R : ℝ) : Convex ℝ (D R) := by
  have h1 : ConvexOn ℝ univ (fun q : E => q.1 ^ 2 + q.2 ^ 2) :=
    ((even_two.convexOn_pow (𝕜 := ℝ)).comp_linearMap (LinearMap.fst ℝ ℝ ℝ)).add
      ((even_two.convexOn_pow (𝕜 := ℝ)).comp_linearMap (LinearMap.snd ℝ ℝ ℝ))
  have := h1.convex_lt R
  simpa [D] using this

lemma D_subset (R : ℝ) : D R ⊆ closedBall (0 : E) (|R| + 1) := by
  intro q hq
  have hq' : q.1 ^ 2 + q.2 ^ 2 < R := hq
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  have := le_abs_self R
  refine max_le ?_ ?_
  · rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (q.1 - 1), sq_nonneg (q.1 + 1), sq_nonneg q.2]
  · rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (q.2 - 1), sq_nonneg (q.2 + 1), sq_nonneg q.1]

/-- The objective is continuous on the compact convex sets, for the Hausdorff metric. -/
lemma continuousOn_obj (R : ℝ) (f : E → ℝ) (hf : Integrable f) :
    ContinuousOn (fun K : NonemptyCompacts E =>
      objective R f ((K : Set E).indicator (fun _ => (1 : ℝ))))
      {K | Convex ℝ (K : Set E)} := by
  intro K hK
  unfold ContinuousWithinAt
  simp only [objective]
  change Tendsto (fun K' : NonemptyCompacts E =>
      ∫ q in D R, |f q - (K' : Set E).indicator (fun _ => (1 : ℝ)) q|) _
    (𝓝 (∫ q in D R, |f q - (K : Set E).indicator (fun _ => (1 : ℝ)) q|))
  refine tendsto_integral_filter_of_dominated_convergence (fun q => |f q| + 1) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun K' => ?_
    exact ((hf.aestronglyMeasurable.restrict).sub
      (measurable_const.indicator K'.isCompact.measurableSet).aestronglyMeasurable).norm
  · refine Eventually.of_forall fun K' => Eventually.of_forall fun q => ?_
    rw [Real.norm_eq_abs, abs_abs]
    have h1 : |(K' : Set E).indicator (fun _ => (1 : ℝ)) q| ≤ 1 := by
      by_cases h : q ∈ (K' : Set E) <;> simp [h]
    exact (abs_sub _ _).trans (by linarith)
  · refine hf.abs.restrict.add ?_
    exact (continuousOn_const.integrableOn_compact (isCompact_closedBall (0 : E) (|R| + 1))).mono_set
      (D_subset R)
  · have h0 : ∀ᵐ q : E, q ∉ frontier (K : Set E) :=
      measure_eq_zero_iff_ae_notMem.1 (Convex.addHaar_frontier volume hK)
    refine ae_restrict_of_ae (h0.mono fun q hq => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ind_eq K hq] with K' h
    rw [h]

/-- For convex `S`, replacing `S` by the closure of `S ∩ D` does not change the objective. -/
lemma obj_closure (R : ℝ) (f : E → ℝ) {S : Set E} (hS : Convex ℝ S) :
    objective R f ((closure (S ∩ D R)).indicator (fun _ => (1 : ℝ))) =
      objective R f (S.indicator (fun _ => (1 : ℝ))) := by
  have hA : Convex ℝ (S ∩ D R) := hS.inter (convex_D R)
  have h0 : ∀ᵐ q : E, q ∉ frontier (S ∩ D R) :=
    measure_eq_zero_iff_ae_notMem.1 (Convex.addHaar_frontier volume hA)
  simp only [objective]
  refine setIntegral_congr_ae (measurableSet_D R) (h0.mono fun q hq hqD => ?_)
  by_cases hqS : q ∈ S
  · have hmem : q ∈ closure (S ∩ D R) := subset_closure ⟨hqS, hqD⟩
    rw [indicator_of_mem hmem, indicator_of_mem hqS]
  · have : q ∉ closure (S ∩ D R) := fun h =>
      hq (show q ∈ closure (S ∩ D R) \ interior (S ∩ D R) from
        ⟨h, fun hi => hqS (interior_subset hi).1⟩)
    rw [indicator_of_notMem this, indicator_of_notMem hqS]

theorem part1 (R : ℝ) (f : E → ℝ) (hf : Integrable f) :
    ∃ c : ℝ × ℝ → ℝ, IsConvexBinary c ∧
      ∀ t : ℝ × ℝ → ℝ, IsConvexBinary t → objective R f c ≤ objective R f t := by
  have hcomp : IsCompact ({K : NonemptyCompacts E | Convex ℝ (K : Set E)} ∩
      {K : NonemptyCompacts E | (K : Set E) ⊆ closedBall (0 : E) (|R| + 1)}) :=
    (NonemptyCompacts.isCompact_subsets_of_isCompact (isCompact_closedBall _ _)).inter_left
      isClosed_convex
  have hne : ({K : NonemptyCompacts E | Convex ℝ (K : Set E)} ∩
      {K : NonemptyCompacts E | (K : Set E) ⊆ closedBall (0 : E) (|R| + 1)}).Nonempty := by
    refine ⟨{0}, ?_, ?_⟩
    · simp [convex_singleton]
    · have : (0 : ℝ) ≤ |R| + 1 := by positivity
      simp [this]
  obtain ⟨K0, hK0, hmin⟩ := hcomp.exists_isMinOn hne
    ((continuousOn_obj R f hf).mono inter_subset_left)
  have key : ∀ S : Set E, Convex ℝ S →
      objective R f ((∅ : Set E).indicator (fun _ => (1 : ℝ))) ≤
          objective R f (S.indicator (fun _ => (1 : ℝ))) ∨
        objective R f ((K0 : Set E).indicator (fun _ => (1 : ℝ))) ≤
          objective R f (S.indicator (fun _ => (1 : ℝ))) := by
    intro S hS
    by_cases hA : S ∩ D R = ∅
    · left
      refine le_of_eq ?_
      simp only [objective]
      refine setIntegral_congr_fun (measurableSet_D R) (fun q hq => ?_)
      have : q ∉ S := fun h => by
        have : q ∈ S ∩ D R := ⟨h, hq⟩
        rw [hA] at this
        exact this
      simp [this]
    · right
      have hsub : closure (S ∩ D R) ⊆ closedBall (0 : E) (|R| + 1) :=
        closure_minimal (inter_subset_right.trans (D_subset R)) isClosed_closedBall
      have hcpt : IsCompact (closure (S ∩ D R)) :=
        Metric.isCompact_of_isClosed_isBounded isClosed_closure (isBounded_closedBall.subset hsub)
      have hK1 : (⟨⟨closure (S ∩ D R), hcpt⟩,
          (nonempty_iff_ne_empty.2 hA).closure⟩ : NonemptyCompacts E) ∈
          ({K : NonemptyCompacts E | Convex ℝ (K : Set E)} ∩
            {K : NonemptyCompacts E | (K : Set E) ⊆ closedBall (0 : E) (|R| + 1)}) :=
        ⟨(hS.inter (convex_D R)).closure, hsub⟩
      have h1 := isMinOn_iff.1 hmin _ hK1
      rw [← obj_closure R f hS]
      exact h1
  have hbin : ∀ A : Set E, Convex ℝ A → IsConvexBinary (A.indicator (fun _ => (1 : ℝ))) := by
    intro A hA
    refine ⟨fun q => ?_, ?_⟩
    · by_cases h : q ∈ A <;> simp [h]
    · have : Function.support (A.indicator fun _ => (1 : ℝ)) = A := by
        ext q; simp
      rw [this]; exact hA
  have hrep : ∀ t : E → ℝ, IsConvexBinary t →
      t = (Function.support t).indicator (fun _ => (1 : ℝ)) := by
    intro t ht
    funext q
    rcases ht.1 q with h | h <;> simp [Set.indicator, Function.mem_support, h]
  rcases le_total (objective R f ((∅ : Set E).indicator (fun _ => (1 : ℝ))))
    (objective R f ((K0 : Set E).indicator (fun _ => (1 : ℝ)))) with h | h
  · refine ⟨_, hbin _ convex_empty, fun t ht => ?_⟩
    rw [hrep t ht]
    rcases key _ ht.2 with h' | h'
    · exact h'
    · exact h.trans h'
  · refine ⟨_, hbin _ hK0.1, fun t ht => ?_⟩
    rw [hrep t ht]
    rcases key _ ht.2 with h' | h'
    · exact h.trans h'
    · exact h'

theorem part2 (N : ℕ) (p : Fin N → ℝ × ℝ) (v : Fin N → ℝ) :
    ∃ S : Finset (ℝ × ℝ), ∀ T : Finset (ℝ × ℝ),
      discreteCost p v (convexHull ℝ (S : Set (ℝ × ℝ))) ≤
        discreteCost p v (convexHull ℝ (T : Set (ℝ × ℝ))) := by
  classical
  let φ : Finset E → Finset (Fin N) := fun T =>
    Finset.univ.filter (fun i => p i ∈ convexHull ℝ (T : Set E))
  let h : Finset (Fin N) → ℝ := fun s =>
    (∑ i ∈ s, (1 - v i)) + ∑ i ∈ Finset.univ.filter (fun i => i ∉ s), v i
  have hc : ∀ T : Finset E, discreteCost p v (convexHull ℝ (T : Set E)) = h (φ T) := by
    intro T
    simp only [discreteCost, h, φ, Finset.mem_filter, Finset.mem_univ, true_and]
  have : Nonempty (Set.range φ) := ⟨⟨φ ∅, ∅, rfl⟩⟩
  obtain ⟨⟨_, S, rfl⟩, hS⟩ := Finite.exists_min (fun s : Set.range φ => h s.1)
  exact ⟨S, fun T => by rw [hc, hc]; exact hS ⟨φ T, T, rfl⟩⟩

end OMA.P101589

theorem OMA.solution : type_of% @OMA.S_mo_101589.main :=
  ⟨fun R f hf _ _ => OMA.P101589.part1 R f hf,
   fun N p v _ _ => OMA.P101589.part2 N p v⟩
