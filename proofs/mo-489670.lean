import OMAStatements.S_mo_489670
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_489670 MeasureTheory Real

private def Admissible (V : ℝ → ℝ) : Prop :=
  Measurable V ∧ ∀ x, 0 ≤ V x ∧ V x ≤ x ^ 2

private lemma shifted_integrable {V u : ℝ → ℝ} (hV : Admissible V)
    (hu : Continuous u) (hc : HasCompactSupport u) (t : ℝ) :
    Integrable (fun x => (V x - t) * u x ^ 2) := by
  have hb : Integrable (fun x : ℝ => (x ^ 2 + |t|) * (u x * u x)) := by
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    exact HasCompactSupport.mul_left (f := fun x => x ^ 2 + |t|)
      (HasCompactSupport.mul_left (f := u) hc)
  refine hb.mono' (((hV.1.sub measurable_const).mul (hu.measurable.pow_const 2)).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (u x)), sq (u x)]
  apply mul_le_mul_of_nonneg_right _ (mul_self_nonneg _)
  calc
    |V x - t| ≤ |V x| + |t| := abs_sub _ _
    _ ≤ x ^ 2 + |t| := by rw [abs_of_nonneg (hV.2 x).1]; exact add_le_add_left (hV.2 x).2 _

-- A whole trial space works simultaneously for the smaller potential.
-- Outside S all its functions vanish, so comparison there is unnecessary.
private lemma transfer {k : ℕ} {S : Set ℝ} {V W : ℝ → ℝ} {A d : ℝ}
    (hV : Admissible V) (hW : Admissible W)
    (hVW : ∀ x ∈ S, V x ≤ W x + d)
    (ht : Trial k S W (A - d)) : Trial k Set.univ V A := by
  obtain ⟨L, hi, hL⟩ := ht
  refine ⟨L, hi, ?_⟩
  intro c hc
  obtain ⟨hu, hs, hx, hq⟩ := hL c hc
  refine ⟨hu, hs, by simp, lt_of_le_of_lt ?_ hq⟩
  apply add_le_add le_rfl
  apply integral_mono (shifted_integrable hV hu.continuous hs A)
    (shifted_integrable hW hu.continuous hs (A - d))
  intro x
  dsimp
  by_cases h : x ∈ S
  · exact mul_le_mul_of_nonneg_right (by linarith [hVW x h]) (sq_nonneg _)
  · simp [hx x h]

private lemma compare_levels {k : ℕ} {S : Set ℝ} {V W : ℝ → ℝ} {A B d : ℝ}
    (hV : Admissible V) (hW : Admissible W)
    (hA : Level k Set.univ V A) (hB : Level k S W B)
    (hVW : ∀ x ∈ S, V x ≤ W x + d) : A ≤ B + d := by
  by_contra! hn
  exact lt_irrefl A ((hA A).mpr (transfer hV hW hVW ((hB _).mp (by linarith))))

private lemma quantized_bound {k : ℕ} {R p : ℝ} (hR : 0 < R)
    (hp : 0 < p) (hpr : p < R)
    (h : 2 * R * p + 2 * arcsin (p / R) = k * π) :
    (k * π / (2 * R + π / R)) ^ 2 ≤ p ^ 2 := by
  have h₁ : 0 ≤ p / R := by positivity
  have h₂ : p / R ≤ 1 := (div_le_one hR).mpr hpr.le
  have hsin := Real.mul_le_sin (arcsin_nonneg.mpr h₁) (arcsin_le_pi_div_two _)
  rw [sin_arcsin (by linarith) h₂] at hsin
  have hangle : 2 * arcsin (p / R) ≤ π * (p / R) := by
    rw [div_mul_eq_mul_div] at hsin
    exact (div_le_iff₀ pi_pos).mp hsin |>.trans_eq (mul_comm _ _)
  apply (sq_le_sq₀ (by positivity) hp.le).mpr
  rw [div_le_iff₀ (by positivity), ← h]
  calc
    _ ≤ 2 * R * p + π * (p / R) := add_le_add le_rfl hangle
    _ = _ := by ring

-- Pull the trial space back by x ↦ d*x. Both terms of its shifted
-- quadratic form acquire the same strictly positive factor d.
private lemma dilate {k : ℕ} {S Q : Set ℝ} {V W : ℝ → ℝ} {A B d : ℝ}
    (hd : 0 < d) (h : ∀ x : ℝ, W x - B = d ^ 2 * (V (d * x) - A))
    (hS : ∀ x, x ∉ Q → d * x ∉ S)
    (ht : Trial k S V A) : Trial k Q W B := by
  obtain ⟨L, hi, hL⟩ := ht
  let D : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) :=
    { toFun := fun f x => f (d * x)
      map_add' := by intro f g; rfl
      map_smul' := by intro a f; rfl }
  have hD : Function.Injective D := by
    intro f g he
    funext x
    have hx : f (d * (x / d)) = g (d * (x / d)) := congrFun he (x / d)
    rwa [mul_div_cancel₀ x hd.ne'] at hx
  have scale (f : ℝ → ℝ) :
      (∫ x : ℝ, d ^ 2 * f (d * x)) = d * ∫ x : ℝ, f x := by
    rw [integral_const_mul, Measure.integral_comp_mul_left,
      abs_of_pos (inv_pos.mpr hd), smul_eq_mul]
    field_simp
  refine ⟨D.comp L, hD.comp hi, ?_⟩
  intro c hc
  obtain ⟨hu, hs, hx, hq⟩ := hL c hc
  refine ⟨hu.comp (f := fun x : ℝ => d * x) (by fun_prop),
    hs.comp_homeomorph (Homeomorph.mulLeft₀ d hd.ne'), fun x hn => hx _ (hS x hn), ?_⟩
  let u := L c
  change (∫ x : ℝ, (deriv (fun y => u (d * y)) x) ^ 2) +
    (∫ x : ℝ, (W x - B) * (u (d * x)) ^ 2) < 0
  have hk : (∫ x : ℝ, (deriv (fun y => u (d * y)) x) ^ 2) =
      d * ∫ x : ℝ, (deriv u x) ^ 2 := by
    simp only [deriv_comp_mul_left, smul_eq_mul, mul_pow]
    exact scale (fun x => (deriv u x) ^ 2)
  have hp : (∫ x : ℝ, (W x - B) * (u (d * x)) ^ 2) =
      d * ∫ x : ℝ, (V x - A) * (u x) ^ 2 := by
    simp only [h, mul_assoc]
    exact scale (fun x => (V x - A) * (u x) ^ 2)
  rw [hk, hp, ← mul_add]
  exact mul_neg_of_pos_of_neg hd hq

private lemma scaled_level {k : ℕ} {T a : ℝ} (ha : 0 < a)
    (hT : Level k Set.univ (fun x => x ^ 2) T) :
    Level k Set.univ (fun x => a ^ 2 * x ^ 2) (a * T) := by
  have hd := Real.sqrt_pos.mpr ha
  intro t
  rw [mul_comm a T, ← lt_div_iff₀ ha, hT]
  constructor
  · apply dilate hd
    intro x
    rw [mul_pow, Real.sq_sqrt ha.le]
    field_simp
    simp
  · apply dilate (inv_pos.mpr hd)
    intro x
    rw [mul_pow, inv_pow, Real.sq_sqrt ha.le]
    field_simp
    simp

-- Finitely many basis functions suffice to find a common support radius.
private lemma bounded_trial {k : ℕ} {t : ℝ} (ht : Trial k Set.univ (fun _ => 0) t) :
    ∃ A : ℝ, 0 < A ∧ Trial k {x | |x| ≤ A} (fun _ => 0) t := by
  obtain ⟨L, hi, hL⟩ := ht
  have hb (i : Fin k) : ∃ r : ℝ, 0 ≤ r ∧
      ∀ x : ℝ, r < |x| → L (Pi.single i 1) x = 0 := by
    have hne : (Pi.single i (1 : ℝ) : Fin k → ℝ) ≠ 0 := by
      intro he
      have := congrFun he i
      simp at this
    have hs : IsCompact (tsupport (L (Pi.single i 1))) := (hL _ hne).2.1
    obtain ⟨r, hr⟩ := hs.isBounded.subset_closedBall 0
    refine ⟨|r|, abs_nonneg _, ?_⟩
    intro x hx
    by_contra hn
    have hh : |x| ≤ r := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using
        hr (subset_tsupport _ (Function.mem_support.mpr hn))
    exact not_lt.mpr (hh.trans (le_abs_self r)) hx
  choose b hb' hb'' using hb
  have hnn : 0 ≤ ∑ i, b i := Finset.sum_nonneg (fun i _ => hb' i)
  refine ⟨1 + ∑ i, b i, by linarith, L, hi, ?_⟩
  intro c hc
  obtain ⟨hu, hs, _, hq⟩ := hL c hc
  refine ⟨hu, hs, ?_, hq⟩
  intro x hx
  have hxb : 1 + ∑ i, b i < |x| := lt_of_not_ge hx
  have heq : (∑ i, c i • (Pi.single i (1 : ℝ) : Fin k → ℝ)) = c := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← heq, map_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi'
  have hh : b i ≤ ∑ j, b j := Finset.single_le_sum (fun j _ => hb' j) hi'
  rw [map_smul, Pi.smul_apply, hb'' i x (by linarith), smul_zero]

private lemma zero_good : Admissible (fun _ => 0) :=
  ⟨measurable_const, fun x => ⟨le_rfl, sq_nonneg x⟩⟩

-- Take one fixed oscillator trial space, discard its nonnegative
-- potential, and dilate the result into any desired interval.
private lemma uniform_box {k : ℕ} {T : ℝ} (hT : Level k Set.univ (fun x => x ^ 2) T) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 0 < b →
      Trial k {x | |x| ≤ b} (fun _ => 0) (C / b ^ 2) := by
  have ho : Admissible (fun x => x ^ 2) :=
    ⟨by fun_prop, fun x => ⟨sq_nonneg x, le_rfl⟩⟩
  have ht : Trial k Set.univ (fun _ => 0) (|T| + 1) :=
    transfer zero_good ho (d := 0) (by intro x _; simpa using sq_nonneg x)
      ((hT _).mp (by linarith [le_abs_self T]))
  obtain ⟨A, hA, hbox⟩ := bounded_trial ht
  refine ⟨A ^ 2 * (|T| + 1), by positivity, ?_⟩
  intro b hb
  apply dilate (div_pos hA hb) _ _ hbox
  · intro x
    ring
  · intro x hx
    have hh : b < |x| := lt_of_not_ge hx
    have hx' := mul_lt_mul_of_pos_left hh (div_pos hA hb)
    rw [div_mul_cancel₀ _ hb.ne'] at hx'
    show ¬ |A / b * x| ≤ A
    rw [abs_mul, abs_of_pos (div_pos hA hb)]
    exact not_le.mpr hx'

private lemma osc_good {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    Admissible (fun x => a ^ 2 * x ^ 2) := by
  refine ⟨by fun_prop, ?_⟩
  intro x
  exact ⟨by positivity, mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)⟩

-- The scaled oscillator lies below the tail after a constant shift.
private lemma tail_lower {V : ℝ → ℝ} {R a : ℝ}
    (hV : Admissible V) (hR : 0 < R)
    (hfar : ∀ x, R ≤ |x| → V x = x ^ 2)
    (ha : 0 < a) (ha' : a ≤ 1) (x : ℝ) :
    a ^ 2 * x ^ 2 ≤ V x + a ^ 2 * R ^ 2 := by
  by_cases h : R ≤ |x|
  · rw [hfar x h]
    exact ((osc_good ha ha').2 x).2.trans (le_add_of_nonneg_right (by positivity))
  · have hx := (sq_le_sq₀ (abs_nonneg x) hR.le).mpr (le_of_not_ge h)
    rw [sq_abs] at hx
    exact (mul_le_mul_of_nonneg_left hx (sq_nonneg a)).trans
      (le_add_of_nonneg_left (hV.2 x).1)

private lemma well_good {R : ℝ} (hR : 0 < R) : Admissible (well R) := by
  refine ⟨Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
    measurable_const measurable_const, ?_⟩
  intro x
  unfold well
  split_ifs with hx
  · have hh := (sq_le_sq₀ hR.le (abs_nonneg x)).mpr hx
    rw [sq_abs] at hh
    exact ⟨sq_nonneg _, hh⟩
  · exact ⟨le_rfl, sq_nonneg _⟩

theorem OMA.solution : type_of% @OMA.S_mo_489670.main := by
  intro k T _ hT
  obtain ⟨C, hC, htrial⟩ := uniform_box hT
  refine ⟨C, hC, ?_⟩
  intro R ε V E hR _ hs hV hzero hfar hE
  have hv : Admissible V := ⟨hs.continuous.measurable, hV⟩
  have hlower (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) :
      a * T - a ^ 2 * R ^ 2 ≤ E := by
    have hl := compare_levels (d := a ^ 2 * R ^ 2) (osc_good ha ha') hv
      (scaled_level ha hT) hE (fun x _ => tail_lower hv hR hfar ha ha' x)
    linarith
  refine ⟨?_, hlower, ?_, ?_, ?_⟩
  · have ho : Admissible (fun x => x ^ 2) :=
      ⟨by fun_prop, fun x => ⟨sq_nonneg x, le_rfl⟩⟩
    have hu := compare_levels (d := 0) hv ho hE hT (by intro x _; simpa using (hV x).2)
    simpa using hu
  · intro ht htr
    have hb := hlower (T / (2 * R ^ 2)) (by positivity)
      ((div_le_one (by positivity)).mpr htr)
    convert hb using 1
    field_simp
    ring
  · intro he
    apply le_of_lt
    apply (hE _).mpr
    apply transfer (S := {x | |x| ≤ R - ε}) (d := 0) hv zero_good
    · intro x hx
      simp [hzero x hx]
    · rw [sub_zero]
      exact htrial _ (sub_pos.mpr he)
  rintro ⟨hbox, w, hw, hw'⟩
  constructor
  · have hl := compare_levels (d := 0) (well_good hR) hv hw hE (by
      intro x _
      rw [add_zero]
      by_cases h : R ≤ |x|
      · rw [hfar x h]
        exact ((well_good hR).2 x).2
      · simpa [well, h] using (hV x).1)
    rw [add_zero] at hl
    apply le_trans _ hl
    rcases hw' with rfl | ⟨p, hp, hpr, rfl, he⟩
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (quantized_bound hR hp hpr he)
  · intro he
    have hu := compare_levels (d := 0) hv zero_good hE (hbox (R - ε) (sub_pos.mpr he))
      (by intro x hx; simp [hzero x hx])
    simpa using hu
