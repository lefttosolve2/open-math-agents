import OMAStatements.S_mo_365576

-- Uniformly bounded periods suffice when approximating zero width by periodic axes.
-- Credit: @para1lel

namespace OMA.R_mo_365576_R1

open Set OMA.S_mo_365576

private theorem orbit_point {X G : Type} [Group G] [MulAction G X]
    (γ : ℝ → X) (g : G) (τ : ℝ) (hγ : ∀ t, g • γ t = γ (t + τ)) (n : ℕ) :
    (g ^ n) • γ 0 = γ ((n : ℝ) * τ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, ih, hγ, Nat.cast_succ, add_mul, one_mul]

private theorem period_le {X G : Type} [MetricSpace X] [Group G] [MulAction G X]
    (g : G) (hiso : ∀ a : G, Isometry (fun x : X ↦ a • x))
    {γ η : ℝ → X} (hγ : Isometry γ) (hη : Isometry η) {τ υ : ℝ}
    (hτ : 0 < τ) (hυ : 0 < υ)
    (hg : ∀ t, g • γ t = γ (t + τ)) (hh : ∀ t, g • η t = η (t + υ)) : τ ≤ υ := by
  by_contra! hlt
  let D := dist (γ 0) (η 0)
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * D) / (τ - υ))
  have hlarge : 2 * D < (n : ℝ) * (τ - υ) := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hn
  have hdist (a : ℝ → X) (ha : Isometry a) (r : ℝ) (hr : 0 < r) :
      dist (a ((n : ℝ) * r)) (a 0) = (n : ℝ) * r := by
    rw [ha.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hr.le)]
  have htriangle := dist_triangle4 (γ ((n : ℝ) * τ)) (η ((n : ℝ) * υ)) (η 0) (γ 0)
  rw [hdist γ hγ τ hτ, hdist η hη υ hυ, ← orbit_point γ g τ hg n,
    ← orbit_point η g υ hh n, (hiso (g ^ n)).dist_eq, dist_comm (η 0) (γ 0)] at htriangle
  change (n : ℝ) * τ ≤ D + (n : ℝ) * υ + D at htriangle
  linarith only [htriangle, hlarge]

private theorem axes_bounded_distance {X G : Type} [MetricSpace X] [Group G] [MulAction G X]
    (g : G) (hiso : ∀ a : G, Isometry (fun x : X ↦ a • x))
    {γ η : ℝ → X} (hγ : Isometry γ) (hη : Isometry η) {τ υ : ℝ}
    (hτ : 0 < τ) (hυ : 0 < υ)
    (hg : ∀ t, g • γ t = γ (t + τ)) (hh : ∀ t, g • η t = η (t + υ)) :
    ∃ C : ℝ, ∀ t : ℝ, dist (γ t) (η t) ≤ C := by
  have hEq : τ = υ := le_antisymm (period_le g hiso hγ hη hτ hυ hg hh)
    (period_le g hiso hη hγ hυ hτ hh hg)
  subst υ
  have hp : Function.Periodic (fun t ↦ dist (γ t) (η t)) τ := by
    intro t
    simp only [← hg, ← hh, (hiso g).dist_eq]
  obtain ⟨C, hC⟩ := (hp.isBounded_of_continuous hτ.ne' (hγ.continuous.dist hη.continuous)).subset_closedBall 0
  refine ⟨C, fun t ↦ ?_⟩
  have ht := Metric.mem_closedBall.mp (hC (mem_range_self t))
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using ht

private theorem strip_le_of_not_thin {X : Type} [MetricSpace X] {γ : ℝ → X} {r ε : ℝ}
    (h : ¬ boundsFlat γ (Icc 0 ε)) (hr : boundsFlat γ (Icc 0 r)) : r < ε := by
  by_contra! hle
  obtain ⟨f, hf, hdist⟩ := hr
  exact h ⟨f, hf, fun s t a ha b hb ↦ hdist s t a (Icc_subset_Icc_right hle ha) b
    (Icc_subset_Icc_right hle hb)⟩

/-- Bounded-period approximation: for a fixed action one period bound works at every
positive width threshold. The axes are allowed to vary with the threshold. -/
def H1 : Prop :=
  ∀ (X G : Type) [MetricSpace X] [ProperSpace X] [Group G] [MulAction G X],
    catZero X → geodesicallyComplete X →
    (∀ g : G, Isometry (fun x : X ↦ g • x)) →
    (∀ K : Set X, IsCompact K → Set.Finite {g : G | ∃ x ∈ K, g • x ∈ K}) →
    (∃ K : Set X, IsCompact K ∧ ∀ x : X, ∃ g : G, ∃ y ∈ K, g • y = x) →
    (∃ γ : ℝ → X, Isometry γ ∧ ¬ boundsFlat γ (Ici 0)) →
    ∃ L : ℝ, ∀ ε > 0, ∃ (γ : ℝ → X) (g : G) (τ : ℝ),
      Isometry γ ∧ 0 < τ ∧ τ ≤ L ∧ (∀ t : ℝ, g • γ t = γ (t + τ)) ∧
      ¬ boundsFlat γ (Icc 0 ε)

/-- The flat strip theorem, with the second boundary parameterized up to translation. -/
def H2 : Prop :=
  ∀ (X : Type) [MetricSpace X] [ProperSpace X], catZero X →
    ∀ (γ η : ℝ → X), Isometry γ → Isometry η →
      (∃ C : ℝ, ∀ t : ℝ, dist (γ t) (η t) ≤ C) → range γ ≠ range η →
      ∃ r > (0 : ℝ), ∃ f : ℝ → ℝ → X,
        (∀ t : ℝ, f t 0 = γ t) ∧ range (fun t : ℝ ↦ f t r) = range η ∧
        ∀ (s t : ℝ), ∀ a ∈ Icc 0 r, ∀ b ∈ Icc 0 r,
          dist (f s a) (f t b) ^ 2 = (s - t) ^ 2 + (a - b) ^ 2

section ParallelAxes

private theorem nearby_of_no_wide_strip {X : Type} [MetricSpace X] [ProperSpace X]
    (hStrip : H2) (hCAT : catZero X) {γ η : ℝ → X} (hγ : Isometry γ) (hη : Isometry η)
    (hparallel : ∃ C : ℝ, ∀ t : ℝ, dist (γ t) (η t) ≤ C) {ε : ℝ} (hε : 0 < ε)
    (hthin : ¬ boundsFlat γ (Icc 0 ε)) : ∃ p ∈ range η, dist (γ 0) p < ε := by
  by_cases hEq : range γ = range η
  · exact ⟨γ 0, hEq ▸ mem_range_self 0, by simpa⟩
  obtain ⟨r, hr, f, hf, hSide, hdist⟩ := hStrip X hCAT γ η hγ hη hparallel hEq
  have hrε := strip_le_of_not_thin hthin ⟨f, hf, hdist⟩
  refine ⟨f 0 r, hSide ▸ mem_range_self 0, ?_⟩
  have hsq := hdist 0 0 0 (left_mem_Icc.mpr hr.le) r (right_mem_Icc.mpr hr.le)
  rw [hf] at hsq
  exact (sq_lt_sq₀ dist_nonneg hε.le).mp (by nlinarith [mul_pos (sub_pos.mpr hrε) (by linarith : 0 < ε + r)])

private theorem narrow_axes_have_no_strips {X : Type} [MetricSpace X] [ProperSpace X]
    (hStrip : H2) (hCAT : catZero X) {γ : ℝ → X} (hγ : Isometry γ)
    (hthin : ∀ ε > 0, ∃ η : ℝ → X, Isometry η ∧
      (∃ C : ℝ, ∀ t : ℝ, dist (η t) (γ t) ≤ C) ∧ ¬ boundsFlat η (Icc 0 ε)) :
    ∀ w > 0, ¬ boundsFlat γ (Icc 0 w) := by
  intro w hw hflat
  obtain ⟨f, hf, hfdist⟩ := hflat
  have h₀ : (0 : ℝ) ∈ Icc 0 w := left_mem_Icc.mpr hw.le
  have h₁ : w ∈ Icc 0 w := right_mem_Icc.mpr hw.le
  have hFarIso : Isometry (fun t ↦ f t w) := Isometry.of_dist_eq fun s t ↦ by
    have hsq := hfdist s t w h₁ w h₁
    rw [sub_self w, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hsq
    simpa only [Real.dist_eq, abs_of_nonneg dist_nonneg] using
      (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
  obtain ⟨η, hη, ⟨C, hC⟩, hnarrow⟩ := hthin (w / 2) (half_pos hw)
  obtain ⟨p, ⟨s, rfl⟩, hp⟩ := nearby_of_no_wide_strip hStrip hCAT hη hγ ⟨C, hC⟩ (half_pos hw) hnarrow
  have hηFar : ∃ B : ℝ, ∀ t : ℝ, dist (η t) (f t w) ≤ B := by
    refine ⟨C + w, fun t ↦ (dist_triangle (η t) (γ t) (f t w)).trans ?_⟩
    have hsq := hfdist t t 0 h₀ w h₁
    rw [hf] at hsq
    have heq : dist (γ t) (f t w) = w := by
      have hsq' : dist (γ t) (f t w) ^ 2 = w ^ 2 := by linarith
      simpa only [abs_of_nonneg dist_nonneg, abs_of_nonneg hw.le] using
        (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq'
    exact add_le_add (hC t) heq.le
  obtain ⟨q, ⟨t, rfl⟩, hq⟩ := nearby_of_no_wide_strip hStrip hCAT hη hFarIso hηFar (half_pos hw) hnarrow
  have hdist : w ≤ dist (γ s) (f t w) := by
    apply (sq_le_sq₀ hw.le dist_nonneg).mp
    have hsq := hfdist s t 0 h₀ w h₁
    rw [hf] at hsq
    nlinarith [sq_nonneg (s - t)]
  linarith [dist_triangle_left (γ s) (f t w) (η 0)]

end ParallelAxes

theorem main : H1 → H2 → type_of% @OMA.S_mo_365576.main := by
  classical
  intro hApprox hStrip X G _ _ _ _ hCAT hComplete hiso hProper hCocompact hRankOne
  obtain ⟨L, hL⟩ := hApprox X G hCAT hComplete hiso hProper hCocompact hRankOne
  obtain ⟨K, hK, hOrbit⟩ := hCocompact
  obtain ⟨γ₀, _, _⟩ := hRankOne
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (γ₀ 0)
  let B := Metric.closedBall (γ₀ 0) (R + L)
  have hLpos : 0 < L := by
    obtain ⟨_, _, τ, _, hτ, hτL, _, _⟩ := hL 1 zero_lt_one
    exact hτ.trans_le hτL
  let S := {g : G | ∃ x ∈ B, g • x ∈ B}
  have : Finite S := (hProper B (isCompact_closedBall _ _)).to_subtype
  have hWitness (n : ℕ) : ∃ (γ : ℝ → X) (g : S) (τ : ℝ),
      Isometry γ ∧ 0 < τ ∧ (∀ t : ℝ, g.val • γ t = γ (t + τ)) ∧
        ¬ boundsFlat γ (Icc 0 (1 / ((n : ℝ) + 1))) := by
    obtain ⟨γ, g, τ, hγ, hτ, hτL, hg, hthin⟩ :=
      hL (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨a, x, hxK, hax⟩ := hOrbit (γ 0)
    let η (t : ℝ) := a⁻¹ • γ t
    let b := a⁻¹ * g * a
    have hη : Isometry η := (hiso a⁻¹).comp hγ
    have hx : η 0 = x := by simp [η, ← hax]
    have hb (t : ℝ) : b • η t = η (t + τ) := by simp [b, η, mul_smul, hg t]
    have hxR := Metric.mem_closedBall.mp (hR hxK)
    have hητ : dist (η τ) (η 0) = τ := by
      rw [hη.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hτ]
    have hbS : b ∈ S := by
      refine ⟨η 0, Metric.mem_closedBall.mpr ?_, Metric.mem_closedBall.mpr ?_⟩
      · rw [hx]
        linarith
      · rw [hb, zero_add]
        have ht := dist_triangle (η τ) (η 0) (γ₀ 0)
        rw [hητ, hx] at ht
        linarith
    refine ⟨η, ⟨b, hbS⟩, τ, hη, hτ, hb, ?_⟩
    rintro ⟨f, hf, hdist⟩
    apply hthin
    refine ⟨fun t y ↦ a • f t y, fun t ↦ ?_, fun s t u hu v hv ↦ ?_⟩
    · simp [hf, η]
    · simpa only [(hiso a).dist_eq] using hdist s t u hu v hv
  choose γ g τ hγ hτ hg hthin using hWitness
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber g
  have haInf := infinite_coe_iff.mp ha
  obtain ⟨m, hm⟩ := haInf.nonempty
  have hmEq : g m = a := hm
  have hmAct : ∀ t, a.val • γ m t = γ m (t + τ m) := by simpa only [hmEq] using hg m
  refine ⟨γ m, a.val, τ m, hγ m, hτ m, hmAct, ?_⟩
  apply narrow_axes_have_no_strips hStrip hCAT (hγ m)
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  obtain ⟨n, hn, hNn⟩ := haInf.exists_gt N
  have hnEq : g n = a := hn
  have hnAct : ∀ t, a.val • γ n t = γ n (t + τ n) := by simpa only [hnEq] using hg n
  have hsmall : 1 / ((n : ℝ) + 1) ≤ ε := by
    have hcast : (N : ℝ) < n := by exact_mod_cast hNn
    have hbig : 1 / ε < (n : ℝ) + 1 := by linarith
    apply le_of_lt
    rw [div_lt_iff₀ (show (0 : ℝ) < (n : ℝ) + 1 by positivity)]
    have hmul := (div_lt_iff₀ hε).mp hbig
    simpa only [mul_comm ε] using hmul
  refine ⟨γ n, hγ n, axes_bounded_distance a.val hiso (hγ n) (hγ m) (hτ n) (hτ m) hnAct hmAct, ?_⟩
  rintro ⟨f, hf, hd⟩
  exact hthin n ⟨f, hf, fun s t u hu v hv ↦ hd s t u (Icc_subset_Icc_right hsmall hu) v
    (Icc_subset_Icc_right hsmall hv)⟩

end OMA.R_mo_365576_R1
