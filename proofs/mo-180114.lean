import OMAStatements.S_mo_180114
import Mathlib

-- Problem mo-180114: the answer on MathOverflow uses rational times and piecewise linear paths;
-- here the countable set is built from countable dense subsets D_N of C([0, N], ℝ) (which is
-- separable). Its points are (q, g) with q rational, h ∈ D_N and g(u) = h(min(u, N)) - h(0).
-- Given (t, f) and ε > 0, pick a rational q slightly above t (so f varies by < ε/4 on [t, q]),
-- N ≥ q, and h ∈ D_N uniformly ε/8-close to f on [0, N]; then the stopped paths differ by at most
-- ε/2 and |t - q| < ε/4.

open NNReal OMA.S_mo_180114

theorem OMA.solution : type_of% @OMA.S_mo_180114.main := by
  classical
  choose D hDc hDd using fun N : ℕ =>
    TopologicalSpace.exists_countable_dense C(Set.Icc (0 : ℝ≥0) (N : ℝ≥0), ℝ)
  let F : (Σ N : ℕ, ℚ × D N) → Ω := fun x =>
    (Real.toNNReal x.2.1,
      ⟨⟨fun u => (x.2.2 : C(Set.Icc (0 : ℝ≥0) (x.1 : ℝ≥0), ℝ))
            (Set.projIcc 0 (x.1 : ℝ≥0) (by positivity) u) -
          (x.2.2 : C(Set.Icc (0 : ℝ≥0) (x.1 : ℝ≥0), ℝ))
            (Set.projIcc 0 (x.1 : ℝ≥0) (by positivity) 0),
        by fun_prop⟩, by simp⟩)
  haveI : ∀ N, Countable (D N) := fun N => (hDc N).to_subtype
  refine ⟨Set.range F, Set.countable_range F, ?_⟩
  rintro ⟨t, f, hf0⟩ ε hε
  -- continuity of f at t
  obtain ⟨δ, hδ, hfδ⟩ := Metric.continuous_iff.1 f.continuous t (ε / 4) (by linarith)
  -- a rational q with t < q < t + min δ (ε/4)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
    (show (t : ℝ) < t + min δ (ε / 4) by have := lt_min hδ (by linarith : 0 < ε / 4); linarith)
  have ht0 : (0 : ℝ) ≤ t := t.2
  have hq0 : (0 : ℝ) ≤ q := by linarith
  set N : ℕ := ⌈(q : ℝ)⌉₊ with hNdef
  have hqN : (q : ℝ) ≤ N := Nat.le_ceil _
  have hN0 : (0 : ℝ≥0) ≤ (N : ℝ≥0) := by positivity
  -- approximate f on [0, N]
  obtain ⟨h, hhD, hh⟩ := (hDd N).exists_dist_lt (f.restrict (Set.Icc (0 : ℝ≥0) (N : ℝ≥0)))
    (by linarith : (0 : ℝ) < ε / 8)
  have hpt : ∀ x : Set.Icc (0 : ℝ≥0) (N : ℝ≥0), |f x - h x| < ε / 8 := by
    intro x
    have := (ContinuousMap.dist_lt_iff (by linarith)).1 hh x
    simpa [Real.dist_eq] using this
  refine ⟨F ⟨N, q, ⟨h, hhD⟩⟩, ⟨_, rfl⟩, ?_⟩
  have hqq : ((Real.toNNReal q : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq0
  -- pointwise bound for g on [0, N]
  have hg : ∀ u : ℝ≥0, (u : ℝ) ≤ N →
      |f u - (h (Set.projIcc 0 (N : ℝ≥0) hN0 u) - h (Set.projIcc 0 (N : ℝ≥0) hN0 0))| < ε / 4 := by
    intro u hu
    have hu' : u ∈ Set.Icc (0 : ℝ≥0) (N : ℝ≥0) := ⟨bot_le, by exact_mod_cast hu⟩
    have e1 : Set.projIcc 0 (N : ℝ≥0) hN0 u = ⟨u, hu'⟩ := Set.projIcc_of_mem _ hu'
    have e0 : Set.projIcc 0 (N : ℝ≥0) hN0 0 = ⟨0, le_rfl, hN0⟩ := Set.projIcc_left _
    rw [e1, e0]
    have a1 := hpt ⟨u, hu'⟩
    have a2 := hpt ⟨0, le_rfl, hN0⟩
    simp only [hf0] at a2
    have : |f u - (h ⟨u, hu'⟩ - h ⟨0, le_rfl, hN0⟩)|
        ≤ |f u - h ⟨u, hu'⟩| + |0 - h ⟨0, le_rfl, hN0⟩| := by
      calc _ = |(f u - h ⟨u, hu'⟩) - (0 - h ⟨0, le_rfl, hN0⟩)| := by ring_nf
        _ ≤ _ := abs_sub _ _
    simp only [ContinuousMap.restrict_apply] at a1
    linarith
  unfold d
  simp only [F]
  rw [hqq]
  have hsup : (⨆ u : ℝ≥0, |f (min t u) -
      (h (Set.projIcc 0 (N : ℝ≥0) hN0 (min (Real.toNNReal q) u)) -
        h (Set.projIcc 0 (N : ℝ≥0) hN0 0))|) ≤ ε / 2 := by
    apply ciSup_le
    intro u
    have hb : ((min (Real.toNNReal q) u : ℝ≥0) : ℝ) ≤ N := by
      have : ((min (Real.toNNReal q) u : ℝ≥0) : ℝ) ≤ ((Real.toNNReal q : ℝ≥0) : ℝ) := by
        exact_mod_cast min_le_left _ _
      rw [hqq] at this
      linarith
    have k1 := hg _ hb
    rcases le_total u t with hut | htu
    · have e : min t u = min (Real.toNNReal q) u := by
        rw [min_eq_right hut, min_eq_right]
        have : (u : ℝ) ≤ q := by have : (u : ℝ) ≤ t := by exact_mod_cast hut
                                 linarith
        rw [← NNReal.coe_le_coe, hqq]; exact this
      rw [e]; linarith [k1]
    · rw [min_eq_left htu]
      have hm : dist (min (Real.toNNReal q) u) t < δ := by
        rw [NNReal.dist_eq]
        have h1 : (t : ℝ) ≤ ((min (Real.toNNReal q) u : ℝ≥0) : ℝ) := by
          have : t ≤ min (Real.toNNReal q) u := le_min (by
            rw [← NNReal.coe_le_coe, hqq]; linarith) htu
          exact_mod_cast this
        have h2 : ((min (Real.toNNReal q) u : ℝ≥0) : ℝ) ≤ q := by
          have : ((min (Real.toNNReal q) u : ℝ≥0) : ℝ) ≤ ((Real.toNNReal q : ℝ≥0) : ℝ) := by
            exact_mod_cast min_le_left _ _
          rwa [hqq] at this
        rw [abs_lt]; constructor <;> linarith [min_le_left δ (ε / 4)]
      have k2 := hfδ _ hm
      rw [Real.dist_eq] at k2
      have : |f t - (h (Set.projIcc 0 (N : ℝ≥0) hN0 (min (Real.toNNReal q) u)) -
          h (Set.projIcc 0 (N : ℝ≥0) hN0 0))|
          ≤ |f (min (Real.toNNReal q) u) - f t| + |f (min (Real.toNNReal q) u) -
            (h (Set.projIcc 0 (N : ℝ≥0) hN0 (min (Real.toNNReal q) u)) -
              h (Set.projIcc 0 (N : ℝ≥0) hN0 0))| := by
        rw [abs_sub_comm (f _) (f t)]
        calc _ = |(f t - f (min (Real.toNNReal q) u)) + (f (min (Real.toNNReal q) u) -
            (h (Set.projIcc 0 (N : ℝ≥0) hN0 (min (Real.toNNReal q) u)) -
              h (Set.projIcc 0 (N : ℝ≥0) hN0 0)))| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      linarith
  have htq : |(t : ℝ) - q| < ε / 4 := by
    rw [abs_lt]; constructor <;> linarith [min_le_right δ (ε / 4)]
  exact lt_of_le_of_lt (add_le_add_right hsup _) (by linarith)
