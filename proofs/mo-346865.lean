import OMAStatements.S_mo_346865

-- Credit: @faddat

open MeasureTheory Set Filter Topology in
theorem OMA.aux_key (f : ℝ → ℝ) :
    ∃ a K : ℝ, ∀ δ > 0, ∃ x, 0 < |x - a| ∧ |x - a| < δ ∧ |f x - f a| ≤ K * |x - a| := by
  by_contra hcon
  push Not at hcon
  let T : ℕ → ℚ → Set ℝ := fun n q =>
    {a | (∀ x, |x - a| < 1 / ((n : ℝ) + 1) → |x - a| ≤ |f x - f a|) ∧
      |a - q| < 1 / (2 * ((n : ℝ) + 1))}
  have hT0 : ∀ n q, volume (T n q) = 0 := by
    intro n q
    have hexp : ∀ a ∈ T n q, ∀ b ∈ T n q, |b - a| ≤ |f b - f a| := by
      intro a ha b hb
      apply ha.1
      have h1 := ha.2
      have h2 := hb.2
      have h3 : |b - a| ≤ |b - q| + |a - q| := by
        have := abs_sub_le b q a
        rwa [abs_sub_comm (q : ℝ) a] at this
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h4 : 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := by
        field_simp
        ring
      linarith
    have hinj : InjOn f (T n q) := by
      intro a ha b hb hab
      have h := hexp a ha b hb
      rw [hab, sub_self, abs_zero] at h
      have h' := abs_nonpos_iff.mp h
      linarith
    have hgf : ∀ a ∈ T n q, Function.invFunOn f (T n q) (f a) = a :=
      fun a ha => hinj.leftInvOn_invFunOn ha
    have himg : Function.invFunOn f (T n q) '' (f '' T n q) = T n q := by
      ext a
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        rw [hgf b hb]
        exact hb
      · intro ha
        exact ⟨f a, ⟨a, ha, rfl⟩, hgf a ha⟩
    rw [← himg]
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => 0)
    · rintro _ ⟨a, ha, rfl⟩
      rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      obtain ⟨δ, hδ, hδ'⟩ := hcon a (1 / c)
      have hmem : Metric.ball (f a) δ ∈ 𝓝 (f a) := Metric.ball_mem_nhds _ hδ
      filter_upwards [mem_nhdsWithin_of_mem_nhds hmem, self_mem_nhdsWithin] with v hv hvE
      obtain ⟨b, hb, rfl⟩ := hvE
      rw [hgf b hb, hgf a ha]
      simp only [zero_apply, sub_zero, Real.norm_eq_abs]
      rw [Metric.mem_ball, Real.dist_eq] at hv
      have h1 := hexp a ha b hb
      rcases eq_or_ne b a with rfl | hne
      · simp
      · have hpos : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr hne)
        have h2 := hδ' b hpos (lt_of_le_of_lt h1 hv)
        rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hc] at h2
        linarith
    · intro x _
      simp
  have hcov : (univ : Set ℝ) ⊆ ⋃ n, ⋃ q, T n q := by
    intro a _
    obtain ⟨δ, hδ, hδ'⟩ := hcon a 1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    have hpos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a - 1 / (2 * ((n : ℝ) + 1)) < a by linarith)
    refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨q, ?_, ?_⟩⟩
    · intro x hx
      rcases eq_or_ne x a with rfl | hne
      · simp
      · have := hδ' x (abs_pos.mpr (sub_ne_zero.mpr hne)) (lt_trans hx hn)
        linarith
    · rw [abs_lt]
      constructor <;> linarith
  have hvol : volume (univ : Set ℝ) = 0 := by
    apply measure_mono_null hcov
    exact measure_iUnion_null fun n => measure_iUnion_null fun q => hT0 n q
  simp at hvol

open Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_346865.main := by
  intro f
  obtain ⟨a, K0, hK0⟩ := OMA.aux_key f
  have hK : ∀ δ > 0, ∃ x, 0 < |x - a| ∧ |x - a| < δ ∧ |f x - f a| ≤ max K0 0 * |x - a| := by
    intro δ hδ
    obtain ⟨x, h1, h2, h3⟩ := hK0 δ hδ
    exact ⟨x, h1, h2, h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))⟩
  have hKnn : 0 ≤ max K0 0 := le_max_right _ _
  generalize max K0 0 = K at hK hKnn
  choose! F hF using hK
  let x : ℕ → ℝ := fun n =>
    Nat.rec (F 1) (fun k y => F (min (|y - a| / 2) (1 / ((k : ℝ) + 1)))) n
  have hxs : ∀ n, x (n + 1) = F (min (|x n - a| / 2) (1 / ((n : ℝ) + 1))) := fun n => rfl
  have hpos : ∀ n, 0 < |x n - a| := by
    intro n
    induction n with
    | zero => exact (hF 1 one_pos).1
    | succ n ih =>
      rw [hxs]
      exact (hF _ (lt_min (half_pos ih) (by positivity))).1
  have hdpos : ∀ n, 0 < min (|x n - a| / 2) (1 / ((n : ℝ) + 1)) :=
    fun n => lt_min (half_pos (hpos n)) (by positivity)
  have hlip : ∀ n, |f (x n) - f a| ≤ K * |x n - a| := by
    intro n
    cases n with
    | zero => exact (hF 1 one_pos).2.2
    | succ n =>
      rw [hxs]
      exact (hF _ (hdpos n)).2.2
  have hhalf : ∀ n, |x (n + 1) - a| < |x n - a| / 2 := fun n => by
    rw [hxs]
    exact lt_of_lt_of_le (hF _ (hdpos n)).2.1 (min_le_left _ _)
  have hsm : ∀ n, |x (n + 1) - a| < 1 / ((n : ℝ) + 1) := fun n => by
    rw [hxs]
    exact lt_of_lt_of_le (hF _ (hdpos n)).2.1 (min_le_right _ _)
  have hmono : ∀ m n, m < n → |x n - a| < |x m - a| / 2 := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact hhalf m
    | succ n hmn ih =>
      have h1 := hhalf n
      have h2 := hpos n
      linarith
  have hxx : ∀ m n, m < n → |f (x m) - f (x n)| ≤ 3 * K * |x m - x n| := by
    intro m n hmn
    have h1 := hmono m n hmn
    have h2 := hlip m
    have h3 := hlip n
    have h4 : |f (x m) - f (x n)| ≤ |f (x m) - f a| + |f (x n) - f a| := by
      have := abs_sub_le (f (x m)) (f a) (f (x n))
      rwa [abs_sub_comm (f a) (f (x n))] at this
    have h5 : |x m - a| - |x n - a| ≤ |x m - x n| := by
      have := abs_sub_abs_le_abs_sub (x m - a) (x n - a)
      rwa [sub_sub_sub_cancel_right] at this
    have h6 : K * (|x m - a| + |x n - a|) ≤ K * (3 * |x m - x n|) :=
      mul_le_mul_of_nonneg_left (by linarith) hKnn
    nlinarith
  refine ⟨insert a (range x), ?_, ⟨a, mem_insert _ _, ?_⟩, Real.toNNReal (3 * K), ?_⟩
  · have hinj : Function.Injective x := by
      have key : ∀ m n, m < n → x m ≠ x n := by
        intro m n hmn h
        have h1 := hmono m n hmn
        have h2 := hpos m
        rw [h] at h2 h1
        linarith
      intro m n h
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h' | h'
      · exact key m n h' h
      · exact key n m h' h.symm
    exact (infinite_range_of_injective hinj).mono (subset_insert _ _)
  · rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨x (n + 1), ⟨hεU ?_, mem_insert_of_mem _ ⟨n + 1, rfl⟩⟩, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      exact lt_trans (hsm n) hn
    · intro h
      have := hpos (n + 1)
      rw [h, sub_self, abs_zero] at this
      exact lt_irrefl _ this
  · apply LipschitzOnWith.of_dist_le_mul
    have hxa : ∀ n, |f (x n) - f a| ≤ 3 * K * |x n - a| := by
      intro n
      have h1 := hlip n
      have h2 : 0 ≤ K * |x n - a| := mul_nonneg hKnn (abs_nonneg _)
      nlinarith
    intro p hp r hr
    rw [Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 3 * K)]
    simp only [Real.dist_eq]
    rcases hp with rfl | ⟨m, rfl⟩ <;> rcases hr with rfl | ⟨n, rfl⟩
    · simp
    · rw [abs_sub_comm, abs_sub_comm p]
      exact hxa n
    · exact hxa m
    · rcases lt_trichotomy m n with h | rfl | h
      · exact hxx m n h
      · simp
      · rw [abs_sub_comm, abs_sub_comm (x m)]
        exact hxx n m h
