import OMAStatements.S_mo_346865

/-!
# Every real function is Lipschitz on an infinite set containing one of its accumulation points

*Step 1.* There are a point `a` and a constant `K` such that points `x ≠ a` arbitrarily close to `a`
satisfy `|f x - f a| ≤ K |x - a|`. Otherwise the difference quotients at every point tend to
infinity in absolute value. Cover `ℝ` by the countably many sets `A n q` of points `a` in a short
interval around the rational `q` with `|x - a| < |f x - f a|` whenever `0 < |x - a| < 1/(n+1)`.
On `A n q` the function `f` is injective and expanding, so its inverse `g` is `1`-Lipschitz on
`f '' A n q`, and by the blow-up of the quotients `g` has derivative `0` within `f '' A n q` at
every point of that set. Hence `A n q = g '' (f '' A n q)` is a null set, and `ℝ` would be null.

*Step 2.* Choose `y k → a` with `|f (y k) - f a| ≤ K |y k - a|` and
`|y (k+1) - a| < |y k - a| / 3`. Then `f` is `2K`-Lipschitz on `{a} ∪ {y k}`.
-/

open MeasureTheory Set

namespace MO346865

theorem key (f : ℝ → ℝ) : ∃ (K : ℕ) (a : ℝ), ∀ n : ℕ, ∃ x : ℝ,
    0 < |x - a| ∧ |x - a| < 1 / ((n : ℝ) + 1) ∧ |f x - f a| ≤ K * |x - a| := by
  by_contra hcon
  push Not at hcon
  have hcover : (univ : Set ℝ) ⊆ ⋃ n : ℕ, ⋃ q : ℚ,
      ({a | ∀ x, 0 < |x - a| → |x - a| < 1 / ((n : ℝ) + 1) → |x - a| < |f x - f a|} ∩
        Ioo ((q : ℝ) - 1 / (2 * ((n : ℝ) + 1))) ((q : ℝ) + 1 / (2 * ((n : ℝ) + 1)))) := by
    intro a _
    obtain ⟨n, hn⟩ := hcon 1 a
    have hr : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    obtain ⟨q, hq1, hq2⟩ :=
      exists_rat_btwn (show a - 1 / (2 * ((n : ℝ) + 1)) < a by linarith)
    refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨q, ⟨?_, ?_, ?_⟩⟩⟩
    · intro x h1 h2
      have h3 := hn x h1 h2
      simpa using h3
    · linarith
    · linarith
  have hnull : ∀ (n : ℕ) (q : ℚ), volume
      ({a | ∀ x, 0 < |x - a| → |x - a| < 1 / ((n : ℝ) + 1) → |x - a| < |f x - f a|} ∩
        Ioo ((q : ℝ) - 1 / (2 * ((n : ℝ) + 1))) ((q : ℝ) + 1 / (2 * ((n : ℝ) + 1)))) = 0 := by
    intro n q
    set s : Set ℝ :=
      {a | ∀ x, 0 < |x - a| → |x - a| < 1 / ((n : ℝ) + 1) → |x - a| < |f x - f a|} ∩
        Ioo ((q : ℝ) - 1 / (2 * ((n : ℝ) + 1))) ((q : ℝ) + 1 / (2 * ((n : ℝ) + 1))) with hs
    have hexp : ∀ a ∈ s, ∀ b ∈ s, |a - b| ≤ |f a - f b| := by
      intro a ha b hb
      rcases eq_or_ne a b with h | h
      · rw [h]; simp
      · have h1 : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr h)
        have h2 : |a - b| < 1 / ((n : ℝ) + 1) := by
          have e : 1 / ((n : ℝ) + 1) = 2 * (1 / (2 * ((n : ℝ) + 1))) := by field_simp
          rw [e, abs_lt]
          constructor <;> linarith [ha.2.1, ha.2.2, hb.2.1, hb.2.2]
        exact (hb.1 a h1 h2).le
    have hinj : InjOn f s := by
      intro a ha b hb hab
      have h1 := hexp a ha b hb
      rw [hab, sub_self, abs_zero] at h1
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)
    have hleft := hinj.leftInvOn_invFunOn
    have himg : Function.invFunOn f s '' (f '' s) = s := by
      ext a
      constructor
      · rintro ⟨u, ⟨b, hb, rfl⟩, rfl⟩
        rw [hleft hb]; exact hb
      · intro ha
        exact ⟨f a, ⟨a, ha, rfl⟩, hleft ha⟩
    have hderiv : ∀ u ∈ f '' s, HasFDerivWithinAt (Function.invFunOn f s)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (0 : ℝ)) (f '' s) u := by
      rintro u ⟨a, ha, rfl⟩
      apply HasDerivWithinAt.hasFDerivWithinAt
      rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / c)
      obtain ⟨m, hm⟩ := hcon K a
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (f a) hpos)] with v hvB hvball
      obtain ⟨b, hb, rfl⟩ := hvB
      rw [hleft hb, hleft ha]
      simp only [smul_zero, sub_zero, Real.norm_eq_abs]
      rcases eq_or_ne b a with h | h
      · rw [h]; simp
      · have h1 : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr h)
        have h2 := hexp b hb a ha
        have h3 : |f b - f a| < 1 / ((m : ℝ) + 1) := by
          have h4 := Metric.mem_ball.mp hvball
          rwa [Real.dist_eq] at h4
        have h4 := hm b h1 (lt_of_le_of_lt h2 h3)
        have h5 : 1 ≤ c * K := by
          have h6 := (div_lt_iff₀ hc).mp hK
          linarith
        calc |b - a| = 1 * |b - a| := (one_mul _).symm
          _ ≤ (c * K) * |b - a| := mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
          _ = c * (K * |b - a|) := by ring
          _ ≤ c * |f b - f a| := mul_le_mul_of_nonneg_left h4.le hc.le
    have hz := MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume hderiv
      (fun u _ => by simp)
    rw [himg] at hz
    exact hz
  have h0 : volume (univ : Set ℝ) = 0 :=
    measure_mono_null hcover (measure_iUnion_null fun n => measure_iUnion_null fun q => hnull n q)
  rw [Real.volume_univ] at h0
  exact ENNReal.top_ne_zero h0

end MO346865

theorem OMA.solution : type_of% @OMA.S_mo_346865.main := by
  intro f
  obtain ⟨K, a, hgood⟩ := MO346865.key f
  choose x hx1 hx2 hx3 using hgood
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  let y : ℕ → ℝ := fun k => (Nat.rec (x 0) (fun _ t => x ⌈3 / |t - a|⌉₊) k : ℝ)
  have y_succ : ∀ k, y (k + 1) = x ⌈3 / |y k - a|⌉₊ := fun k => rfl
  have hyx : ∀ k, ∃ n, y k = x n := by
    intro k
    cases k with
    | zero => exact ⟨0, rfl⟩
    | succ k => exact ⟨_, y_succ k⟩
  have hy1 : ∀ k, 0 < |y k - a| := by
    intro k
    obtain ⟨n, hn⟩ := hyx k
    rw [hn]; exact hx1 n
  have hy2 : ∀ k, |f (y k) - f a| ≤ K * |y k - a| := by
    intro k
    obtain ⟨n, hn⟩ := hyx k
    rw [hn]; exact hx3 n
  have hy3 : ∀ k, |y (k + 1) - a| < |y k - a| / 3 := by
    intro k
    have hd := hy1 k
    have hc : 3 / |y k - a| ≤ (⌈3 / |y k - a|⌉₊ : ℝ) := Nat.le_ceil _
    have h1 : 3 ≤ (⌈3 / |y k - a|⌉₊ : ℝ) * |y k - a| := by rwa [div_le_iff₀ hd] at hc
    have e : |y k - a| * ((⌈3 / |y k - a|⌉₊ : ℝ) + 1)
        = (⌈3 / |y k - a|⌉₊ : ℝ) * |y k - a| + |y k - a| := by ring
    rw [y_succ]
    calc |x ⌈3 / |y k - a|⌉₊ - a| < 1 / ((⌈3 / |y k - a|⌉₊ : ℝ) + 1) := hx2 _
      _ ≤ |y k - a| / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
  have hy4 : ∀ k l, k < l → |y l - a| < |y k - a| / 3 := by
    intro k l hkl
    induction l, hkl using Nat.le_induction with
    | base => exact hy3 k
    | succ l _ ih =>
      have h1 := hy3 l
      have h2 := hy1 l
      linarith
  have hd : ∀ k, |y k - a| ≤ |y 0 - a| * (1 / 3) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc |y (k + 1) - a| ≤ |y k - a| / 3 := (hy3 k).le
        _ ≤ |y 0 - a| * (1 / 3) ^ k / 3 := by linarith
        _ = |y 0 - a| * (1 / 3) ^ (k + 1) := by ring
  have hyinj : Function.Injective y := by
    intro k l hkl
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := hy4 k l h
      have h2 := hy1 k
      rw [hkl] at h1 h2
      linarith
    · have h1 := hy4 l k h
      have h2 := hy1 l
      rw [hkl] at h1
      linarith
  have hP1 : ∀ k, |f a - f (y k)| ≤ 2 * K * |a - y k| := by
    intro k
    have h1 := hy2 k
    have h2 := hy1 k
    rw [abs_sub_comm (f a), abs_sub_comm a]
    nlinarith
  have hP2 : ∀ k l, k < l → |f (y k) - f (y l)| ≤ 2 * K * |y k - y l| := by
    intro k l hkl
    have h1 := hy2 k
    have h2 := hy2 l
    have h3 := hy4 k l hkl
    have h4 := hy1 k
    have h5 := hy1 l
    have h6 : |f (y k) - f (y l)| ≤ |f (y k) - f a| + |f (y l) - f a| := by
      have h7 := abs_sub_le (f (y k)) (f a) (f (y l))
      rw [abs_sub_comm (f a) (f (y l))] at h7
      exact h7
    have h7 : |y k - a| ≤ |y k - y l| + |y l - a| := abs_sub_le (y k) (y l) a
    nlinarith
  refine ⟨insert a (range y), ?_, ⟨a, mem_insert a _, ?_⟩, ((2 * K : ℕ) : NNReal), ?_⟩
  · exact (infinite_range_of_injective hyinj).mono (subset_insert a _)
  · rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    have h0 := hy1 0
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε h0) (by norm_num : (1 / 3 : ℝ) < 1)
    have h1 : |y k - a| < ε := by
      have h2 := hd k
      have h3 : |y 0 - a| * (1 / 3) ^ k < ε := by
        rw [lt_div_iff₀ h0] at hk
        linarith
      linarith
    refine ⟨y k, ⟨hball ?_, mem_insert_of_mem a ⟨k, rfl⟩⟩, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]; exact h1
    · intro h
      have h2 := hy1 k
      rw [h] at h2
      simp at h2
  · apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [Real.dist_eq, Real.dist_eq]
    push_cast
    rcases hu with rfl | ⟨k, rfl⟩ <;> rcases hv with rfl | ⟨l, rfl⟩
    · simp
    · exact hP1 l
    · rw [abs_sub_comm (f (y k)), abs_sub_comm (y k)]; exact hP1 k
    · rcases lt_trichotomy k l with h | h | h
      · exact hP2 k l h
      · rw [h]; simp
      · rw [abs_sub_comm (f (y k)), abs_sub_comm (y k)]; exact hP2 l k h
