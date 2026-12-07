import OMAStatements.S_mo_126897

/-!
# Counterexample: connected subsets do not determine topology of complete locally connected metric spaces

We disprove `OMA.S_mo_126897.main` using the countable hedgehog `X = Option (ℕ × Set.Ioc (0 : ℝ) 1)`
with two ray-weighted path metrics:
- `d₁` with uniform ray weight `w₁ n = 1`, and
- `d₂` with growing ray weight `w₂ n = n + 1`.

Both `(X, d₁)` and `(X, d₂)` are complete, connected, and locally connected metric spaces.
Moreover, a subset `s ⊆ X` is connected in either topology if and only if it is nonempty,
ray-convex (and anchored at the apex if `none ∈ s`, or contained in a single ray if `none ∉ s`).
Yet `X \ {some (n, 1 / (n + 1))}` is open in `d₂` (where every excluded point has distance `1`
from `none`) and not open in `d₁` (where the excluded points converge to `none`).
-/

open Set Filter Metric

namespace OMA.P_mo_126897

private abbrev X : Type := Option (ℕ × Set.Ioc (0 : ℝ) 1)

private noncomputable def rval (w : ℕ → ℝ) : X → ℝ
  | none => 0
  | some (n, t) => w n * t.1

private lemma rval_nonneg {w : ℕ → ℝ} (hw : ∀ n, 1 ≤ w n) (x : X) : 0 ≤ rval w x := by
  rcases x with _ | ⟨n, t⟩
  · simp [rval]
  · have := hw n
    have := t.2.1
    dsimp [rval]
    positivity

private noncomputable def hdist (w : ℕ → ℝ) : X → X → ℝ
  | none, none => 0
  | none, some (m, t) => w m * t.1
  | some (n, t), none => w n * t.1
  | some (n, t), some (m, s) =>
      if n = m then w n * |t.1 - s.1| else w n * t.1 + w m * s.1

private lemma hdist_nonneg {w : ℕ → ℝ} (hw : ∀ n, 1 ≤ w n) (x y : X) : 0 ≤ hdist w x y := by
  rcases x with _ | ⟨n, t⟩ <;> rcases y with _ | ⟨m, s⟩
  · simp [hdist]
  · have := hw m; have := s.2.1; dsimp [hdist]; positivity
  · have := hw n; have := t.2.1; dsimp [hdist]; positivity
  · dsimp [hdist]; split_ifs
    · have := hw n; positivity
    · have := hw n; have := hw m; have := t.2.1; have := s.2.1; positivity

private lemma hdist_self (w : ℕ → ℝ) (x : X) : hdist w x x = 0 := by
  rcases x with _ | ⟨n, t⟩ <;> simp [hdist]

private lemma hdist_comm (w : ℕ → ℝ) (x y : X) : hdist w x y = hdist w y x := by
  rcases x with _ | ⟨n, t⟩ <;> rcases y with _ | ⟨m, s⟩
  · rfl
  · rfl
  · rfl
  · dsimp [hdist]
    split_ifs with h1 h2 h2
    · subst h1; simp [abs_sub_comm]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · ring

private lemma hdist_eq_zero {w : ℕ → ℝ} (hw : ∀ n, 1 ≤ w n) (x y : X)
    (h : hdist w x y = 0) : x = y := by
  rcases x with _ | ⟨n, t⟩ <;> rcases y with _ | ⟨m, s⟩
  · rfl
  · have h1 := hw m
    have h2 := s.2.1
    dsimp [hdist] at h
    nlinarith
  · have h1 := hw n
    have h2 := t.2.1
    dsimp [hdist] at h
    nlinarith
  · dsimp [hdist] at h
    split_ifs at h with hnm
    · subst hnm
      have hwn : 0 < w n := lt_of_lt_of_le zero_lt_one (hw n)
      have habs : |t.1 - s.1| = 0 := (mul_eq_zero.mp h).resolve_left hwn.ne'
      have hts : t = s := Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp habs))
      rw [hts]
    · have := hw n; have := hw m; have := t.2.1; have := s.2.1
      nlinarith

private lemma abs_rval_sub_le_hdist {w : ℕ → ℝ} (hw : ∀ n, 1 ≤ w n) (x y : X) :
    |rval w x - rval w y| ≤ hdist w x y := by
  rcases x with _ | ⟨n, t⟩ <;> rcases y with _ | ⟨m, s⟩
  · simp [rval, hdist]
  · dsimp [rval, hdist]
    have h1 := hw m; have h2 := s.2.1
    rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  · dsimp [rval, hdist]
    have h1 := hw n; have h2 := t.2.1
    rw [sub_zero, abs_of_nonneg (by positivity)]
  · dsimp [rval, hdist]
    split_ifs with hnm
    · subst hnm
      have hwn : 0 ≤ w n := le_trans zero_le_one (hw n)
      rw [← mul_sub, abs_mul, abs_of_nonneg hwn]
    · have h1 := hw n; have h2 := hw m; have h3 := t.2.1; have h4 := s.2.1
      rw [abs_le]
      constructor <;> nlinarith

private lemma hdist_triangle {w : ℕ → ℝ} (hw : ∀ n, 1 ≤ w n) (x y z : X) :
    hdist w x z ≤ hdist w x y + hdist w y z := by
  have hxy := abs_rval_sub_le_hdist hw x y
  have hyz := abs_rval_sub_le_hdist hw y z
  rcases x with _ | ⟨n, t⟩ <;> rcases z with _ | ⟨k, r⟩
  · have h1 := hdist_nonneg hw none y
    have h2 := hdist_nonneg hw y none
    change (0 : ℝ) ≤ hdist w none y + hdist w y none
    linarith
  · have hdz : hdist w none (some (k, r)) = |rval w none - rval w (some (k, r))| := by
      dsimp [rval, hdist]
      have := hw k; have := r.2.1
      rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    rw [hdz]
    exact le_trans (abs_sub_le (rval w none) (rval w y) (rval w (some (k, r)))) (add_le_add hxy hyz)
  · have hdx : hdist w (some (n, t)) none = |rval w (some (n, t)) - rval w none| := by
      dsimp [rval, hdist]
      have := hw n; have := t.2.1
      rw [sub_zero, abs_of_nonneg (by positivity)]
    rw [hdx]
    exact le_trans (abs_sub_le (rval w (some (n, t))) (rval w y) (rval w none)) (add_le_add hxy hyz)
  · by_cases hnk : n = k
    · subst hnk
      have hdxz : hdist w (some (n, t)) (some (n, r)) =
          |rval w (some (n, t)) - rval w (some (n, r))| := by
        dsimp [rval, hdist]
        have hwn : 0 ≤ w n := le_trans zero_le_one (hw n)
        rw [if_pos rfl, ← mul_sub, abs_mul, abs_of_nonneg hwn]
      rw [hdxz]
      exact le_trans (abs_sub_le (rval w (some (n, t))) (rval w y) (rval w (some (n, r))))
        (add_le_add hxy hyz)
    · have hdxz : hdist w (some (n, t)) (some (k, r)) =
          rval w (some (n, t)) + rval w (some (k, r)) := by
        dsimp [rval, hdist]
        rw [if_neg hnk]
      rw [hdxz]
      rcases y with _ | ⟨m, s⟩
      · have h1 : hdist w (some (n, t)) none = rval w (some (n, t)) := rfl
        have h2 : hdist w none (some (k, r)) = rval w (some (k, r)) := rfl
        linarith
      · by_cases hnm : n = m
        · rcases hnm with rfl
          have h2 : hdist w (some (n, s)) (some (k, r)) =
              rval w (some (n, s)) + rval w (some (k, r)) := by
            dsimp [rval, hdist]; rw [if_neg hnk]
          have h1' : rval w (some (n, t)) - rval w (some (n, s)) ≤ hdist w (some (n, t)) (some (n, s)) :=
            (abs_le.mp hxy).2
          linarith
        · have h1 : hdist w (some (n, t)) (some (m, s)) =
              rval w (some (n, t)) + rval w (some (m, s)) := by
            dsimp [rval, hdist]; rw [if_neg hnm]
          have h2' : rval w (some (k, r)) - rval w (some (m, s)) ≤ hdist w (some (m, s)) (some (k, r)) :=
            (abs_le.mp (by rw [abs_sub_comm]; exact hyz)).2
          linarith

private noncomputable def hedgehogMetric (w : ℕ → ℝ) (hw : ∀ n, 1 ≤ w n) : MetricSpace X where
  dist := hdist w
  dist_self := hdist_self w
  dist_comm := hdist_comm w
  dist_triangle := hdist_triangle hw
  eq_of_dist_eq_zero := @fun x y h => hdist_eq_zero hw x y h

private noncomputable def clamp01 (t : ℝ) : ℝ := max 0 (min t 1)

private lemma clamp01_nonneg (t : ℝ) : 0 ≤ clamp01 t := le_max_left 0 _

private lemma clamp01_le_one (t : ℝ) : clamp01 t ≤ 1 :=
  max_le zero_le_one (min_le_right t 1)

private lemma abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  have h1 := le_abs_self (a - b)
  have h2 := neg_le_abs (a - b)
  rw [abs_le]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

private lemma abs_min_one_sub_le (a b : ℝ) : |min a 1 - min b 1| ≤ |a - b| := by
  have h1 := le_abs_self (a - b)
  have h2 := neg_le_abs (a - b)
  rw [abs_le]
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

private lemma abs_clamp01_sub_le (t s : ℝ) : |clamp01 t - clamp01 s| ≤ |t - s| :=
  (abs_max_zero_sub_le _ _).trans (abs_min_one_sub_le t s)

private noncomputable def rayMap (n : ℕ) (t : ℝ) : X :=
  if h : 0 < clamp01 t then some (n, ⟨clamp01 t, h, clamp01_le_one t⟩) else none

private lemma rayMap_zero (n : ℕ) : rayMap n 0 = none := by
  simp [rayMap, clamp01]

private lemma rayMap_val {n : ℕ} {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    rayMap n t = some (n, ⟨t, ht0, ht1⟩) := by
  have hc : clamp01 t = t := by
    dsimp [clamp01]
    rw [min_eq_left ht1, max_eq_right ht0.le]
  have hc0 : 0 < clamp01 t := hc.symm ▸ ht0
  simp only [rayMap, dif_pos hc0]
  congr 2
  exact Subtype.ext hc

private lemma continuous_rayMap (w : ℕ → ℝ) (hw : ∀ n, 1 ≤ w n) (n : ℕ) :
    @Continuous ℝ X inferInstance (hedgehogMetric w hw).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (rayMap n) := by
  let : MetricSpace X := hedgehogMetric w hw
  rw [Metric.continuous_iff]
  intro t ε hε
  have hwn : 0 < w n := lt_of_lt_of_le zero_lt_one (hw n)
  refine ⟨ε / w n, div_pos hε hwn, fun s hs => ?_⟩
  have hdist_eq : dist (rayMap n s) (rayMap n t) = w n * |clamp01 s - clamp01 t| := by
    change hdist w (rayMap n s) (rayMap n t) = _
    dsimp [rayMap]
    by_cases h1 : 0 < clamp01 s <;> by_cases h2 : 0 < clamp01 t
    · rw [dif_pos h1, dif_pos h2]; dsimp [hdist]; rw [if_pos rfl]
    · have hc2 : clamp01 t = 0 := le_antisymm (not_lt.mp h2) (clamp01_nonneg t)
      rw [dif_pos h1, dif_neg h2]; dsimp [hdist]
      rw [hc2, sub_zero, abs_of_nonneg h1.le]
    · have hc1 : clamp01 s = 0 := le_antisymm (not_lt.mp h1) (clamp01_nonneg s)
      rw [dif_neg h1, dif_pos h2]; dsimp [hdist]
      rw [hc1, zero_sub, abs_neg, abs_of_nonneg h2.le]
    · have hc1 : clamp01 s = 0 := le_antisymm (not_lt.mp h1) (clamp01_nonneg s)
      have hc2 : clamp01 t = 0 := le_antisymm (not_lt.mp h2) (clamp01_nonneg t)
      rw [dif_neg h1, dif_neg h2]; dsimp [hdist]; rw [hc1, hc2, sub_self, abs_zero, mul_zero]
  rw [hdist_eq]
  have hcs : |clamp01 s - clamp01 t| ≤ |s - t| := abs_clamp01_sub_le s t
  have hst : |s - t| < ε / w n := by simpa [Real.dist_eq] using hs
  calc w n * |clamp01 s - clamp01 t| ≤ w n * |s - t| := mul_le_mul_of_nonneg_left hcs hwn.le
    _ < w n * (ε / w n) := mul_lt_mul_of_pos_left hst hwn
    _ = ε := mul_div_cancel₀ _ hwn.ne'

private lemma hedgehog_complete (w : ℕ → ℝ) (hw : ∀ n, 1 ≤ w n) :
    @CompleteSpace X (hedgehogMetric w hw).toPseudoMetricSpace.toUniformSpace := by
  let : MetricSpace X := hedgehogMetric w hw
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  by_cases h0 : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, dist (u k) none < ε
  · refine ⟨none, Metric.tendsto_atTop.mpr fun ε hε => h0 ε hε⟩
  · push Not at h0
    rcases h0 with ⟨ε, hε, hN⟩
    rcases Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε) with ⟨K₀, hK₀⟩
    rcases hN K₀ with ⟨k₀, hk₀, hk₀_dist⟩
    have huk₀_ne : u k₀ ≠ none := by
      intro heq
      rw [heq, dist_self] at hk₀_dist
      linarith
    cases huk₀ : u k₀ with
    | none => exact absurd huk₀ huk₀_ne
    | some p₀ =>
      rcases p₀ with ⟨n₀, t₀⟩
      have ht₀_val : ε ≤ w n₀ * t₀.1 := by
        rw [huk₀] at hk₀_dist
        change ε ≤ hdist w (some (n₀, t₀)) none at hk₀_dist
        exact hk₀_dist
      have hsame : ∀ k ≥ K₀, ∃ t : Set.Ioc (0 : ℝ) 1, u k = some (n₀, t) ∧ ε / 2 ≤ w n₀ * t.1 := by
        intro k hk
        have hdk : dist (u k) (u k₀) < ε / 2 := hK₀ k hk k₀ hk₀
        rw [huk₀] at hdk
        cases huk : u k with
        | none =>
          rw [huk] at hdk
          change hdist w none (some (n₀, t₀)) < ε / 2 at hdk
          dsimp [hdist] at hdk
          linarith
        | some p =>
          rcases p with ⟨m, s⟩
          rw [huk] at hdk
          have hm : m = n₀ := by
            by_contra hne
            have hdeq : dist (some (m, s)) (some (n₀, t₀)) = w m * s.1 + w n₀ * t₀.1 := by
              change hdist w _ _ = _; dsimp [hdist]; rw [if_neg hne]
            have := hw m; have := s.2.1
            have : 0 ≤ w m * s.1 := by positivity
            linarith
          rcases hm with rfl
          refine ⟨s, rfl, ?_⟩
          have hdeq : dist (some (m, s)) (some (m, t₀)) = w m * |s.1 - t₀.1| := by
            change hdist w _ _ = _; dsimp [hdist]; rw [if_pos rfl]
          have habs : w m * (t₀.1 - s.1) ≤ w m * |s.1 - t₀.1| := by
            have hwn : 0 ≤ w m := le_trans zero_le_one (hw m)
            exact mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact le_abs_self _) hwn
          linarith
      let r : ℕ → ℝ := fun k => match u k with | none => 0 | some (_, t) => t.1
      have hr_cauchy : CauchySeq r := by
        rw [Metric.cauchySeq_iff]
        intro δ hδ
        rcases Metric.cauchySeq_iff.mp hu δ hδ with ⟨K₁, hK₁⟩
        refine ⟨max K₀ K₁, fun i hi j hj => ?_⟩
        rcases hsame i (le_trans (le_max_left _ _) hi) with ⟨ti, hti, _⟩
        rcases hsame j (le_trans (le_max_left _ _) hj) with ⟨tj, htj, _⟩
        have hri : r i = ti.1 := by simp [r, hti]
        have hrj : r j = tj.1 := by simp [r, htj]
        have hdij : dist (u i) (u j) < δ :=
          hK₁ i (le_trans (le_max_right _ _) hi) j (le_trans (le_max_right _ _) hj)
        have hdeq : dist (u i) (u j) = w n₀ * |ti.1 - tj.1| := by
          rw [hti, htj]; change hdist w _ _ = _; dsimp [hdist]; rw [if_pos rfl]
        rw [Real.dist_eq, hri, hrj]
        have h1 : |ti.1 - tj.1| ≤ w n₀ * |ti.1 - tj.1| := by
          have := hw n₀; nlinarith [abs_nonneg (ti.1 - tj.1)]
        linarith
      rcases cauchySeq_tendsto_of_complete hr_cauchy with ⟨L, hL⟩
      have hwn : 0 < w n₀ := lt_of_lt_of_le zero_lt_one (hw n₀)
      have hL_ge : ε / (2 * w n₀) ≤ L := by
        refine ge_of_tendsto hL (eventually_atTop.mpr ⟨K₀, fun k hk => ?_⟩)
        rcases hsame k hk with ⟨tk, htk, htk_ge⟩
        have hrk : r k = tk.1 := by simp [r, htk]
        rw [hrk, div_le_iff₀ (by positivity)]
        linarith
      have hL_le : L ≤ 1 := by
        refine le_of_tendsto hL (eventually_atTop.mpr ⟨K₀, fun k hk => ?_⟩)
        rcases hsame k hk with ⟨tk, htk, _⟩
        have hrk : r k = tk.1 := by simp [r, htk]
        rw [hrk]
        exact tk.2.2
      have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
      refine ⟨some (n₀, ⟨L, hL_pos, hL_le⟩), Metric.tendsto_atTop.mpr fun δ hδ => ?_⟩
      rcases Metric.tendsto_atTop.mp hL (δ / w n₀) (div_pos hδ hwn) with ⟨K₁, hK₁⟩
      refine ⟨max K₀ K₁, fun k hk => ?_⟩
      rcases hsame k (le_trans (le_max_left _ _) hk) with ⟨tk, htk, _⟩
      have hdist_k : dist (u k) (some (n₀, ⟨L, hL_pos, hL_le⟩)) = w n₀ * |r k - L| := by
        have hrk : r k = tk.1 := by simp [r, htk]
        rw [htk, hrk]
        change hdist w _ _ = _
        dsimp [hdist]; rw [if_pos rfl]
      rw [hdist_k]
      have hlk : |r k - L| < δ / w n₀ := by
        simpa [Real.dist_eq] using hK₁ k (le_trans (le_max_right _ _) hk)
      calc w n₀ * |r k - L| < w n₀ * (δ / w n₀) := mul_lt_mul_of_pos_left hlk hwn
        _ = δ := mul_div_cancel₀ _ hwn.ne'

private lemma hedgehog_connected (w : ℕ → ℝ) (hw : ∀ n, 1 ≤ w n) :
    @ConnectedSpace X (hedgehogMetric w hw).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  let : MetricSpace X := hedgehogMetric w hw
  have hpre : IsPreconnected (⋃ n : ℕ, rayMap n '' Icc (0 : ℝ) 1) := by
    rw [← sUnion_range (f := fun n : ℕ => rayMap n '' Icc (0 : ℝ) 1)]
    refine isPreconnected_sUnion none _ ?_ ?_
    · rintro _ ⟨n, rfl⟩
      exact ⟨0, left_mem_Icc.mpr zero_le_one, rayMap_zero n⟩
    · rintro _ ⟨n, rfl⟩
      exact (isConnected_Icc zero_le_one).isPreconnected.image (rayMap n)
        (continuous_rayMap w hw n).continuousOn
  have huniv : (⋃ n : ℕ, rayMap n '' Icc (0 : ℝ) 1) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_image, mem_Icc, mem_univ, iff_true]
    rcases x with _ | ⟨n, t⟩
    · exact ⟨0, 0, ⟨le_refl 0, zero_le_one⟩, rayMap_zero 0⟩
    · exact ⟨n, t.1, ⟨t.2.1.le, t.2.2⟩, rayMap_val t.2.1 t.2.2⟩
  rw [huniv] at hpre
  exact connectedSpace_iff_univ.mpr ⟨⟨none, mem_univ none⟩, hpre⟩

private lemma hedgehog_locallyConnected (w : ℕ → ℝ) (hw : ∀ n, 1 ≤ w n) :
    @LocallyConnectedSpace X
      (hedgehogMetric w hw).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  let : MetricSpace X := hedgehogMetric w hw
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro x U hU
  rcases Metric.mem_nhds_iff.mp hU with ⟨r, hr, hball⟩
  rcases x with _ | ⟨n₀, t₀⟩
  · refine ⟨Metric.ball none r, hball, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_⟩
    refine ⟨⟨none, Metric.mem_ball_self hr⟩, ?_⟩
    have heq : Metric.ball (none : X) r = ⋃ n : ℕ, rayMap n '' (Iio (r / w n) ∩ Icc (0 : ℝ) 1) := by
      ext y
      simp only [Metric.mem_ball, mem_iUnion, mem_image, mem_inter_iff, mem_Iio, mem_Icc]
      constructor
      · intro hy
        rcases y with _ | ⟨n, t⟩
        · have hwn : 0 < w 0 := lt_of_lt_of_le zero_lt_one (hw 0)
          exact ⟨0, 0, ⟨div_pos hr hwn, le_refl 0, zero_le_one⟩, rayMap_zero 0⟩
        · have hwn : 0 < w n := lt_of_lt_of_le zero_lt_one (hw n)
          change hdist w (some (n, t)) none < r at hy
          dsimp [hdist] at hy
          refine ⟨n, t.1, ⟨(lt_div_iff₀' hwn).mpr hy, t.2.1.le, t.2.2⟩, rayMap_val t.2.1 t.2.2⟩
      · rintro ⟨n, t, ⟨htr, ht0, ht1⟩, rfl⟩
        have hwn : 0 < w n := lt_of_lt_of_le zero_lt_one (hw n)
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · rw [rayMap_zero]; simpa using hr
        · rw [rayMap_val ht_pos ht1]
          change hdist w _ _ < r
          dsimp [hdist]
          exact (lt_div_iff₀' hwn).mp htr
    rw [heq, ← sUnion_range (f := fun n : ℕ => rayMap n '' (Iio (r / w n) ∩ Icc (0 : ℝ) 1))]
    refine isPreconnected_sUnion none _ ?_ ?_
    · rintro _ ⟨n, rfl⟩
      have hwn : 0 < w n := lt_of_lt_of_le zero_lt_one (hw n)
      exact ⟨0, ⟨div_pos hr hwn, le_refl 0, zero_le_one⟩, rayMap_zero n⟩
    · rintro _ ⟨n, rfl⟩
      have hord : Set.OrdConnected (Iio (r / w n) ∩ Icc (0 : ℝ) 1) :=
        Set.OrdConnected.inter Set.ordConnected_Iio Set.ordConnected_Icc
      exact hord.isPreconnected.image (rayMap n) (continuous_rayMap w hw n).continuousOn
  · have hwn₀ : 0 < w n₀ := lt_of_lt_of_le zero_lt_one (hw n₀)
    let ρ : ℝ := min r (w n₀ * t₀.1)
    have hρ_pos : 0 < ρ := lt_min hr (mul_pos hwn₀ t₀.2.1)
    have hρ_le_r : ρ ≤ r := min_le_left _ _
    have hρ_le_w : ρ ≤ w n₀ * t₀.1 := min_le_right _ _
    refine ⟨Metric.ball (some (n₀, t₀)) ρ, (Metric.ball_subset_ball hρ_le_r).trans hball,
      Metric.isOpen_ball, Metric.mem_ball_self hρ_pos, ?_⟩
    refine ⟨⟨some (n₀, t₀), Metric.mem_ball_self hρ_pos⟩, ?_⟩
    have heq : Metric.ball (some (n₀, t₀) : X) ρ =
        rayMap n₀ '' (Ioo (t₀.1 - ρ / w n₀) (t₀.1 + ρ / w n₀) ∩ Ioc (0 : ℝ) 1) := by
      ext y
      simp only [Metric.mem_ball, mem_image, mem_inter_iff, mem_Ioo, mem_Ioc]
      constructor
      · intro hy
        rcases y with _ | ⟨m, s⟩
        · change hdist w none (some (n₀, t₀)) < ρ at hy
          dsimp [hdist] at hy
          linarith
        · have hm : m = n₀ := by
            by_contra hne
            have hdeq : dist (some (m, s)) (some (n₀, t₀)) = w m * s.1 + w n₀ * t₀.1 := by
              change hdist w _ _ = _; dsimp [hdist]; rw [if_neg hne]
            have := hw m; have := s.2.1
            have : 0 ≤ w m * s.1 := by positivity
            linarith
          rcases hm with rfl
          have hdeq : dist (some (m, s)) (some (m, t₀)) = w m * |s.1 - t₀.1| := by
            change hdist w _ _ = _; dsimp [hdist]; rw [if_pos rfl]
          have habs : |s.1 - t₀.1| < ρ / w m := (lt_div_iff₀' hwn₀).mpr (hdeq ▸ hy)
          rcases abs_sub_lt_iff.mp habs with ⟨h1, h2⟩
          exact ⟨s.1, ⟨⟨by linarith, by linarith⟩, s.2.1, s.2.2⟩, rayMap_val s.2.1 s.2.2⟩
      · rintro ⟨s, ⟨⟨hlo, hhi⟩, hs0, hs1⟩, rfl⟩
        rw [rayMap_val hs0 hs1]
        have hdeq : dist (some (n₀, ⟨s, hs0, hs1⟩)) (some (n₀, t₀)) = w n₀ * |s - t₀.1| := by
          change hdist w _ _ = _; dsimp [hdist]; rw [if_pos rfl]
        rw [hdeq, ← lt_div_iff₀' hwn₀, abs_sub_lt_iff]
        constructor <;> linarith
    rw [heq]
    have hord : Set.OrdConnected (Ioo (t₀.1 - ρ / w n₀) (t₀.1 + ρ / w n₀) ∩ Ioc (0 : ℝ) 1) :=
      Set.OrdConnected.inter Set.ordConnected_Ioo Set.ordConnected_Ioc
    exact hord.isPreconnected.image (rayMap n₀) (continuous_rayMap w hw n₀).continuousOn

private lemma isOpen_upper (w : ℕ → ℝ) (hw : ∀ n, 1 ≤ w n) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    @IsOpen X (hedgehogMetric w hw).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      {y | ∃ r : Set.Ioc (0 : ℝ) 1, y = some (n, r) ∧ t < r.1} := by
  let : MetricSpace X := hedgehogMetric w hw
  rw [Metric.isOpen_iff]
  rintro y ⟨r, rfl, htr⟩
  have hwn : 0 < w n := lt_of_lt_of_le zero_lt_one (hw n)
  refine ⟨w n * (r.1 - t), mul_pos hwn (sub_pos.mpr htr), fun z hz => ?_⟩
  rcases z with _ | ⟨m, r'⟩
  · change hdist w none (some (n, r)) < w n * (r.1 - t) at hz
    dsimp [hdist] at hz
    have : 0 < w n * t := mul_pos hwn ht
    linarith
  · by_cases hmn : m = n
    · rcases hmn with rfl
      change hdist w (some (m, r')) (some (m, r)) < w m * (r.1 - t) at hz
      dsimp [hdist] at hz; rw [if_pos rfl] at hz
      have h1 : w m * (r.1 - r'.1) ≤ w m * |r'.1 - r.1| :=
        mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact le_abs_self _) hwn.le
      have : t < r'.1 := by nlinarith
      exact ⟨r', rfl, this⟩
    · change hdist w (some (m, r')) (some (n, r)) < w n * (r.1 - t) at hz
      dsimp [hdist] at hz; rw [if_neg hmn] at hz
      have := hw m; have := r'.2.1
      have : 0 ≤ w m * r'.1 := by positivity
      have : 0 < w n * t := mul_pos hwn ht
      linarith

private lemma isOpen_lower (w : ℕ → ℝ) (hw : ∀ n, 1 ≤ w n) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    @IsOpen X (hedgehogMetric w hw).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      {y | y = none ∨ ∃ (m : ℕ) (r : Set.Ioc (0 : ℝ) 1), y = some (m, r) ∧ (m ≠ n ∨ r.1 < t)} := by
  let : MetricSpace X := hedgehogMetric w hw
  rw [Metric.isOpen_iff]
  intro y hy
  have hwn : 0 < w n := lt_of_lt_of_le zero_lt_one (hw n)
  rcases hy with rfl | ⟨m, r, rfl, hmr⟩
  · refine ⟨w n * t, mul_pos hwn ht, fun z hz => ?_⟩
    rcases z with _ | ⟨m, r'⟩
    · exact Or.inl rfl
    · by_cases hmn : m = n
      · rcases hmn with rfl
        change hdist w (some (m, r')) none < w m * t at hz
        dsimp [hdist] at hz
        have : r'.1 < t := by nlinarith
        exact Or.inr ⟨m, r', rfl, Or.inr this⟩
      · exact Or.inr ⟨m, r', rfl, Or.inl hmn⟩
  · by_cases hmn : m = n
    · rcases hmn with rfl
      have hrt : r.1 < t := hmr.resolve_left (fun h => h rfl)
      refine ⟨w m * (t - r.1), mul_pos hwn (sub_pos.mpr hrt), fun z hz => ?_⟩
      rcases z with _ | ⟨k, r'⟩
      · exact Or.inl rfl
      · by_cases hkn : k = m
        · rcases hkn with rfl
          change hdist w (some (k, r')) (some (k, r)) < w k * (t - r.1) at hz
          dsimp [hdist] at hz; rw [if_pos rfl] at hz
          have h1 : w k * (r'.1 - r.1) ≤ w k * |r'.1 - r.1| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hwn.le
          have : r'.1 < t := by nlinarith
          exact Or.inr ⟨k, r', rfl, Or.inr this⟩
        · exact Or.inr ⟨k, r', rfl, Or.inl hkn⟩
    · have hwm : 0 < w m := lt_of_lt_of_le zero_lt_one (hw m)
      refine ⟨w m * r.1, mul_pos hwm r.2.1, fun z hz => ?_⟩
      rcases z with _ | ⟨k, r'⟩
      · exact Or.inl rfl
      · by_cases hkm : k = m
        · rcases hkm with rfl
          exact Or.inr ⟨k, r', rfl, Or.inl hmn⟩
        · change hdist w (some (k, r')) (some (m, r)) < w m * r.1 at hz
          dsimp [hdist] at hz; rw [if_neg hkm] at hz
          have := hw k; have := r'.2.1; have : 0 ≤ w k * r'.1 := by positivity
          linarith

private def HedgehogConnPred (s : Set X) : Prop :=
  s.Nonempty ∧
  (∀ (n : ℕ) (t₁ t₂ : ℝ) (h₁ : t₁ ∈ Set.Ioc (0 : ℝ) 1) (h₂ : t₂ ∈ Set.Ioc (0 : ℝ) 1),
    some (n, ⟨t₁, h₁⟩) ∈ s → some (n, ⟨t₂, h₂⟩) ∈ s →
    ∀ t : ℝ, t₁ ≤ t → t ≤ t₂ → ∃ h : t ∈ Set.Ioc (0 : ℝ) 1, some (n, ⟨t, h⟩) ∈ s) ∧
  (none ∈ s → ∀ (n : ℕ) (t₁ : ℝ) (h₁ : t₁ ∈ Set.Ioc (0 : ℝ) 1),
    some (n, ⟨t₁, h₁⟩) ∈ s → ∀ t : ℝ, 0 < t → t ≤ t₁ →
    ∃ h : t ∈ Set.Ioc (0 : ℝ) 1, some (n, ⟨t, h⟩) ∈ s) ∧
  (none ∉ s → ∀ n₁ t₁ n₂ t₂, some (n₁, t₁) ∈ s → some (n₂, t₂) ∈ s → n₁ = n₂)

private lemma isConnected_hedgehog_iff (w : ℕ → ℝ) (hw : ∀ n, 1 ≤ w n) (s : Set X) :
    @IsConnected X (hedgehogMetric w hw).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace s ↔
      HedgehogConnPred s := by
  let : MetricSpace X := hedgehogMetric w hw
  constructor
  · rintro ⟨hne, hpre⟩
    refine ⟨hne, ?_, ?_, ?_⟩
    · intro n t₁ t₂ h₁ h₂ hm₁ hm₂ t ht₁ ht₂
      have ht_mem : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le h₁.1 ht₁, le_trans ht₂ h₂.2⟩
      refine ⟨ht_mem, ?_⟩
      by_contra hnot
      let U₁ : Set X := {y | ∃ r : Set.Ioc (0 : ℝ) 1, y = some (n, r) ∧ t < r.1}
      let U₂ : Set X := {y | y = none ∨ ∃ (m : ℕ) (r : Set.Ioc (0 : ℝ) 1), y = some (m, r) ∧ (m ≠ n ∨ r.1 < t)}
      have hU₁ : IsOpen U₁ := isOpen_upper w hw n ht_mem.1
      have hU₂ : IsOpen U₂ := isOpen_lower w hw n ht_mem.1
      rcases eq_or_lt_of_le ht₁ with rfl | ht₁_lt
      · exact absurd hm₁ hnot
      rcases eq_or_lt_of_le ht₂ with rfl | ht₂_lt
      · exact absurd hm₂ hnot
      have hsub : s ⊆ U₁ ∪ U₂ := by
        intro z hz
        rcases z with _ | ⟨m, r⟩
        · exact Or.inr (Or.inl rfl)
        · by_cases hmn : m = n
          · rcases hmn with rfl
            rcases lt_trichotomy r.1 t with hlt | heq | hgt
            · exact Or.inr (Or.inr ⟨m, r, rfl, Or.inr hlt⟩)
            · have hr_eq : r = ⟨t, ht_mem⟩ := Subtype.ext heq
              subst hr_eq
              exact absurd hz hnot
            · exact Or.inl ⟨r, rfl, hgt⟩
          · exact Or.inr (Or.inr ⟨m, r, rfl, Or.inl hmn⟩)
      have hne1 : (s ∩ U₁).Nonempty := ⟨some (n, ⟨t₂, h₂⟩), hm₂, ⟨t₂, h₂⟩, rfl, ht₂_lt⟩
      have hne2 : (s ∩ U₂).Nonempty :=
        ⟨some (n, ⟨t₁, h₁⟩), hm₁, Or.inr ⟨n, ⟨t₁, h₁⟩, rfl, Or.inr ht₁_lt⟩⟩
      rcases hpre U₁ U₂ hU₁ hU₂ hsub hne1 hne2 with ⟨z, _, ⟨r, rfl, htr⟩, hz2⟩
      rcases hz2 with hz2 | ⟨m, r', hreq, hm_or⟩
      · cases hz2
      · rcases Option.some.inj hreq with hpair
        have hm : m = n := congrArg Prod.fst hpair.symm
        have hr : r' = r := congrArg Prod.snd hpair.symm
        subst hm; subst hr
        rcases hm_or with hne | hlt
        · exact hne rfl
        · linarith
    · intro hnone n t₁ h₁ hm₁ t ht0 ht₁
      have ht_mem : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht0, le_trans ht₁ h₁.2⟩
      refine ⟨ht_mem, ?_⟩
      by_contra hnot
      let U₁ : Set X := {y | ∃ r : Set.Ioc (0 : ℝ) 1, y = some (n, r) ∧ t < r.1}
      let U₂ : Set X := {y | y = none ∨ ∃ (m : ℕ) (r : Set.Ioc (0 : ℝ) 1), y = some (m, r) ∧ (m ≠ n ∨ r.1 < t)}
      have hU₁ : IsOpen U₁ := isOpen_upper w hw n ht_mem.1
      have hU₂ : IsOpen U₂ := isOpen_lower w hw n ht_mem.1
      rcases eq_or_lt_of_le ht₁ with rfl | ht₁_lt
      · exact absurd hm₁ hnot
      have hsub : s ⊆ U₁ ∪ U₂ := by
        intro z hz
        rcases z with _ | ⟨m, r⟩
        · exact Or.inr (Or.inl rfl)
        · by_cases hmn : m = n
          · rcases hmn with rfl
            rcases lt_trichotomy r.1 t with hlt | heq | hgt
            · exact Or.inr (Or.inr ⟨m, r, rfl, Or.inr hlt⟩)
            · have hr_eq : r = ⟨t, ht_mem⟩ := Subtype.ext heq
              subst hr_eq
              exact absurd hz hnot
            · exact Or.inl ⟨r, rfl, hgt⟩
          · exact Or.inr (Or.inr ⟨m, r, rfl, Or.inl hmn⟩)
      have hne1 : (s ∩ U₁).Nonempty := ⟨some (n, ⟨t₁, h₁⟩), hm₁, ⟨t₁, h₁⟩, rfl, ht₁_lt⟩
      have hne2 : (s ∩ U₂).Nonempty := ⟨none, hnone, Or.inl rfl⟩
      rcases hpre U₁ U₂ hU₁ hU₂ hsub hne1 hne2 with ⟨z, _, ⟨r, rfl, htr⟩, hz2⟩
      rcases hz2 with hz2 | ⟨m, r', hreq, hm_or⟩
      · cases hz2
      · rcases Option.some.inj hreq with hpair
        have hm : m = n := congrArg Prod.fst hpair.symm
        have hr : r' = r := congrArg Prod.snd hpair.symm
        subst hm; subst hr
        rcases hm_or with hne | hlt
        · exact hne rfl
        · linarith
    · intro hnone n₁ t₁ n₂ t₂ hm₁ hm₂
      by_contra hne
      let V₁ : Set X := {y | ∃ r : Set.Ioc (0 : ℝ) 1, y = some (n₁, r)}
      let V₂ : Set X := {y | ∃ (m : ℕ) (r : Set.Ioc (0 : ℝ) 1), y = some (m, r) ∧ m ≠ n₁}
      have hV₁ : IsOpen V₁ := by
        rw [Metric.isOpen_iff]
        rintro y ⟨r, rfl⟩
        have hwn : 0 < w n₁ := lt_of_lt_of_le zero_lt_one (hw n₁)
        refine ⟨w n₁ * r.1, mul_pos hwn r.2.1, fun z hz => ?_⟩
        rcases z with _ | ⟨m, r'⟩
        · change hdist w none (some (n₁, r)) < w n₁ * r.1 at hz
          dsimp [hdist] at hz
          linarith
        · by_cases hm : m = n₁
          · rcases hm with rfl; exact ⟨r', rfl⟩
          · change hdist w (some (m, r')) (some (n₁, r)) < w n₁ * r.1 at hz
            dsimp [hdist] at hz; rw [if_neg hm] at hz
            have := hw m; have := r'.2.1; have : 0 ≤ w m * r'.1 := by positivity
            linarith
      have hV₂ : IsOpen V₂ := by
        rw [Metric.isOpen_iff]
        rintro y ⟨m, r, rfl, hmn⟩
        have hwm : 0 < w m := lt_of_lt_of_le zero_lt_one (hw m)
        refine ⟨w m * r.1, mul_pos hwm r.2.1, fun z hz => ?_⟩
        rcases z with _ | ⟨k, r'⟩
        · change hdist w none (some (m, r)) < w m * r.1 at hz
          dsimp [hdist] at hz
          linarith
        · by_cases hk : k = m
          · rcases hk with rfl; exact ⟨k, r', rfl, hmn⟩
          · change hdist w (some (k, r')) (some (m, r)) < w m * r.1 at hz
            dsimp [hdist] at hz; rw [if_neg hk] at hz
            have := hw k; have := r'.2.1; have : 0 ≤ w k * r'.1 := by positivity
            linarith
      have hsub : s ⊆ V₁ ∪ V₂ := by
        intro z hz
        rcases z with _ | ⟨m, r⟩
        · exact absurd hz hnone
        · by_cases hm : m = n₁
          · rcases hm with rfl; exact Or.inl ⟨r, rfl⟩
          · exact Or.inr ⟨m, r, rfl, hm⟩
      have hne1 : (s ∩ V₁).Nonempty := ⟨some (n₁, t₁), hm₁, t₁, rfl⟩
      have hne2 : (s ∩ V₂).Nonempty := ⟨some (n₂, t₂), hm₂, n₂, t₂, rfl, Ne.symm hne⟩
      rcases hpre V₁ V₂ hV₁ hV₂ hsub hne1 hne2 with ⟨z, _, ⟨r₁, rfl⟩, m, r₂, hreq, hm⟩
      exact hm (congrArg Prod.fst (Option.some.inj hreq)).symm
  · rintro ⟨hne, hseg, hzero, hray⟩
    refine ⟨hne, ?_⟩
    by_cases hnone : none ∈ s
    · let F : X → Set X := fun y => match y with
        | none => ({none} : Set X)
        | some (n, t) => rayMap n '' Set.Icc (0 : ℝ) t.1
      have hEq : s = ⋃₀ (F '' s) := by
        ext z
        simp only [mem_sUnion, mem_image, exists_exists_and_eq_and]
        constructor
        · intro hz
          refine ⟨z, hz, ?_⟩
          cases z with
          | none => exact rfl
          | some p =>
            rcases p with ⟨n, t⟩
            exact ⟨t.1, ⟨t.2.1.le, le_refl _⟩, rayMap_val t.2.1 t.2.2⟩
        · rintro ⟨y, hy, hz⟩
          cases y with
          | none =>
            have hzn : z = none := hz
            rwa [hzn]
          | some p =>
            rcases p with ⟨n, t⟩
            rcases hz with ⟨r, ⟨hr0, hrt⟩, rfl⟩
            rcases eq_or_lt_of_le hr0 with rfl | hr_pos
            · rwa [rayMap_zero]
            · rcases hzero hnone n t.1 t.2 hy r hr_pos hrt with ⟨hr_mem, hmem⟩
              rw [rayMap_val hr_mem.1 hr_mem.2]
              exact hmem
      rw [hEq]
      refine isPreconnected_sUnion none _ ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        cases y with
        | none => exact rfl
        | some p =>
          rcases p with ⟨n, t⟩
          exact ⟨0, ⟨le_refl 0, t.2.1.le⟩, rayMap_zero n⟩
      · rintro _ ⟨y, hy, rfl⟩
        cases y with
        | none => exact isPreconnected_singleton
        | some p =>
          rcases p with ⟨n, t⟩
          exact (isConnected_Icc t.2.1.le).isPreconnected.image (rayMap n)
            (continuous_rayMap w hw n).continuousOn
    · rcases hne with ⟨y₀, hy₀⟩
      cases y₀ with
      | none => exact absurd hy₀ hnone
      | some p₀ =>
        rcases p₀ with ⟨n₀, t₀⟩
        let F : X → Set X := fun y => match y with
          | none => ∅
          | some (n, t) => rayMap n '' Set.Icc (min t₀.1 t.1) (max t₀.1 t.1)
        have hEq : s = ⋃₀ (F '' s) := by
          ext z
          simp only [mem_sUnion, mem_image, exists_exists_and_eq_and]
          constructor
          · intro hz
            refine ⟨z, hz, ?_⟩
            cases z with
            | none => exact absurd hz hnone
            | some p =>
              rcases p with ⟨n, t⟩
              exact ⟨t.1, ⟨min_le_right _ _, le_max_right _ _⟩, rayMap_val t.2.1 t.2.2⟩
          · rintro ⟨y, hy, hz⟩
            cases y with
            | none => exact absurd hy hnone
            | some p =>
              rcases p with ⟨n, t⟩
              have hn : n₀ = n := hray hnone n₀ t₀ n t hy₀ hy
              subst hn
              rcases hz with ⟨r, ⟨hrlo, hrhi⟩, rfl⟩
              have hlo_pos : 0 < min t₀.1 t.1 := lt_min t₀.2.1 t.2.1
              have hr_pos : 0 < r := lt_of_lt_of_le hlo_pos hrlo
              have hhi_le : max t₀.1 t.1 ≤ 1 := max_le t₀.2.2 t.2.2
              have hr_le : r ≤ 1 := le_trans hrhi hhi_le
              rw [rayMap_val hr_pos hr_le]
              rcases le_total t₀.1 t.1 with hle | hle
              · rw [min_eq_left hle] at hrlo
                rw [max_eq_right hle] at hrhi
                rcases hseg n₀ t₀.1 t.1 t₀.2 t.2 hy₀ hy r hrlo hrhi with ⟨hm, hz'⟩
                exact hz'
              · rw [min_eq_right hle] at hrlo
                rw [max_eq_left hle] at hrhi
                rcases hseg n₀ t.1 t₀.1 t.2 t₀.2 hy hy₀ r hrlo hrhi with ⟨hm, hz'⟩
                exact hz'
        rw [hEq]
        refine isPreconnected_sUnion (some (n₀, t₀)) _ ?_ ?_
        · rintro _ ⟨y, hy, rfl⟩
          cases y with
          | none => exact absurd hy hnone
          | some p =>
            rcases p with ⟨n, t⟩
            have hn : n₀ = n := hray hnone n₀ t₀ n t hy₀ hy
            subst hn
            exact ⟨t₀.1, ⟨min_le_left _ _, le_max_left _ _⟩, rayMap_val t₀.2.1 t₀.2.2⟩
        · rintro _ ⟨y, hy, rfl⟩
          cases y with
          | none => exact absurd hy hnone
          | some p =>
            rcases p with ⟨n, t⟩
            exact (isConnected_Icc min_le_max).isPreconnected.image (rayMap n)
              (continuous_rayMap w hw n).continuousOn

end OMA.P_mo_126897

/-- Disproof of `OMA.S_mo_126897.main`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126897.main) := by
  intro hmain
  let w₁ : ℕ → ℝ := fun _ => 1
  let w₂ : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hw₁ : ∀ n, 1 ≤ w₁ n := fun _ => le_refl 1
  have hw₂ : ∀ n, 1 ≤ w₂ n := fun n => by dsimp [w₂]; linarith
  let d₁ := OMA.P_mo_126897.hedgehogMetric w₁ hw₁
  let d₂ := OMA.P_mo_126897.hedgehogMetric w₂ hw₂
  have htop := hmain OMA.P_mo_126897.X d₁ d₂
    (OMA.P_mo_126897.hedgehog_complete w₁ hw₁)
    (OMA.P_mo_126897.hedgehog_connected w₁ hw₁)
    (OMA.P_mo_126897.hedgehog_locallyConnected w₁ hw₁)
    (OMA.P_mo_126897.hedgehog_complete w₂ hw₂)
    (OMA.P_mo_126897.hedgehog_connected w₂ hw₂)
    (OMA.P_mo_126897.hedgehog_locallyConnected w₂ hw₂)
    (fun s => (OMA.P_mo_126897.isConnected_hedgehog_iff w₁ hw₁ s).trans
      (OMA.P_mo_126897.isConnected_hedgehog_iff w₂ hw₂ s).symm)
  let S : Set OMA.P_mo_126897.X :=
    {y | ∀ (n : ℕ) (h : (1 / ((n : ℝ) + 1)) ∈ Set.Ioc (0 : ℝ) 1),
      y ≠ some (n, ⟨1 / ((n : ℝ) + 1), h⟩)}
  have hS_open2 : @IsOpen OMA.P_mo_126897.X
      d₂.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace S := by
    let : MetricSpace OMA.P_mo_126897.X := d₂
    rw [Metric.isOpen_iff]
    intro y hy
    rcases y with _ | ⟨m, t⟩
    · refine ⟨1 / 2, by norm_num, fun z hz n hn hzeq => ?_⟩
      subst hzeq
      change OMA.P_mo_126897.hdist w₂ (some (n, ⟨1 / ((n : ℝ) + 1), hn⟩)) none < 1 / 2 at hz
      dsimp [OMA.P_mo_126897.hdist, w₂] at hz
      have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
      have hmul : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1 := mul_one_div_cancel hpos
      linarith
    · have ht_ne : t.1 ≠ 1 / ((m : ℝ) + 1) := by
        intro heq
        have hm_mem : (1 / ((m : ℝ) + 1)) ∈ Set.Ioc (0 : ℝ) 1 := by
          constructor
          · positivity
          · rw [div_le_one (by positivity)]; linarith
        exact hy m hm_mem (congrArg (fun r => some (m, r)) (Subtype.ext heq))
      have hwm : 0 < w₂ m := lt_of_lt_of_le zero_lt_one (hw₂ m)
      let δ := min (w₂ m * t.1) (w₂ m * |t.1 - 1 / ((m : ℝ) + 1)|)
      have hδ : 0 < δ := lt_min (mul_pos hwm t.2.1) (mul_pos hwm (abs_pos.mpr (sub_ne_zero.mpr ht_ne)))
      refine ⟨δ, hδ, fun z hz n hn hzeq => ?_⟩
      subst hzeq
      by_cases hnm : n = m
      · rcases hnm with rfl
        change OMA.P_mo_126897.hdist w₂ (some (n, ⟨1 / ((n : ℝ) + 1), hn⟩)) (some (n, t)) < δ at hz
        dsimp [OMA.P_mo_126897.hdist] at hz; rw [if_pos rfl] at hz
        have hle : δ ≤ w₂ n * |t.1 - 1 / ((n : ℝ) + 1)| := min_le_right _ _
        rw [abs_sub_comm] at hle
        linarith
      · change OMA.P_mo_126897.hdist w₂ (some (n, ⟨1 / ((n : ℝ) + 1), hn⟩)) (some (m, t)) < δ at hz
        dsimp [OMA.P_mo_126897.hdist] at hz; rw [if_neg hnm] at hz
        have hle : δ ≤ w₂ m * t.1 := min_le_left _ _
        have hwn : 0 ≤ w₂ n := le_trans zero_le_one (hw₂ n)
        have : 0 ≤ w₂ n * (1 / ((n : ℝ) + 1)) := by positivity
        linarith
  have hS_open1 : @IsOpen OMA.P_mo_126897.X
      d₁.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace S := by
    rw [htop]
    exact hS_open2
  have hS_not_open1 : ¬ @IsOpen OMA.P_mo_126897.X
      d₁.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace S := by
    let : MetricSpace OMA.P_mo_126897.X := d₁
    intro hopen
    have hnone : (none : OMA.P_mo_126897.X) ∈ S := by rintro _ _ ⟨⟩
    rcases Metric.isOpen_iff.mp hopen none hnone with ⟨ε, hε, hball⟩
    rcases exists_nat_one_div_lt hε with ⟨n, hn⟩
    have hn_mem : (1 / ((n : ℝ) + 1)) ∈ Set.Ioc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one (by positivity)]; linarith
    have hmem_ball : some (n, ⟨1 / ((n : ℝ) + 1), hn_mem⟩) ∈
        Metric.ball (none : OMA.P_mo_126897.X) ε := by
      change OMA.P_mo_126897.hdist w₁ _ _ < ε
      dsimp [OMA.P_mo_126897.hdist, w₁]
      simpa using hn
    exact hball hmem_ball n hn_mem rfl
  exact hS_not_open1 hS_open1
