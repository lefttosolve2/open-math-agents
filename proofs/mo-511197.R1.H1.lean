import OMAReductions.R_mo_511197_R1

-- Step H1 of reduction mo-511197.R1 (reductions/mo-511197.R1.lean)
-- Credit: @julianibarz

open Set Filter Metric
open scoped Topology

namespace OMA.RankOne

abbrev Target := (ℝ × ℝ) × ℝ
abbrev Coordinates := ℝ × ℝ × ℝ

variable {E : Type*} [NormedAddCommGroup E]

def sweepPolynomial (k d l c : ℝ) : ℝ := c * (k + d * c + l * c ^ 2)

lemma cubic_positive_tails {k d l : ℝ} (hl : 0 < l) (v : ℝ) :
    ∃ r : ℝ, 0 < r ∧ sweepPolynomial k d l (-r) < v ∧
      v < sweepPolynomial k d l r := by
  let s := |k| + |d| + |v|
  let r := 1 + s / l
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hr : 1 ≤ r := by dsimp [r]; linarith [div_nonneg hs hl.le]
  have hrp : 0 < r := by linarith
  have hr₂ : r ≤ r ^ 2 := by nlinarith [mul_nonneg hrp.le (sub_nonneg.mpr hr)]
  have hrl : l * r = l + s := by
    dsimp [r]
    rw [mul_add, mul_one, mul_div_cancel₀ _ hl.ne']
  have hmain : (|k| * r + |d| * r ^ 2 + |v|) < l * r ^ 3 := by
    calc
      _ ≤ s * r ^ 2 := by
        dsimp [s]
        rw [add_mul, add_mul]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hr₂ (abs_nonneg k)) le_rfl)
          (by simpa using mul_le_mul_of_nonneg_left (hr.trans hr₂) (abs_nonneg v))
      _ < _ := by
        have h := mul_lt_mul_of_pos_right (show s < l * r by linarith) (sq_pos_of_pos hrp)
        nlinarith only [h]
  have hk₁ := mul_le_mul_of_nonneg_right (le_abs_self k) hrp.le
  have hk₂ := mul_le_mul_of_nonneg_right (neg_le_abs k) hrp.le
  have hd₁ := mul_le_mul_of_nonneg_right (le_abs_self d) (sq_nonneg r)
  have hd₂ := mul_le_mul_of_nonneg_right (neg_le_abs d) (sq_nonneg r)
  refine ⟨r, hrp, ?_, ?_⟩ <;> unfold sweepPolynomial
  · nlinarith only [hmain, hk₂, hd₁, neg_le_abs v]
  · nlinarith only [hmain, hk₂, hd₂, le_abs_self v]

lemma cubic_tails {k d l : ℝ} (hl : l ≠ 0) (v : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ((sweepPolynomial k d l (-r) < v ∧ v < sweepPolynomial k d l r) ∨
      (sweepPolynomial k d l r < v ∧ v < sweepPolynomial k d l (-r))) := by
  rcases lt_or_gt_of_ne hl with h | h
  · obtain ⟨r, hr, hlo, hhi⟩ := cubic_positive_tails (k := -k) (d := -d) (l := -l)
      (neg_pos.mpr h) (-v)
    refine ⟨r, hr, Or.inr ⟨?_, ?_⟩⟩
    · unfold sweepPolynomial at hhi ⊢
      linarith only [show r * (-k + -d * r + -l * r ^ 2) =
        -(r * (k + d * r + l * r ^ 2)) by ring, hhi]
    · unfold sweepPolynomial at hlo ⊢
      linarith only [show -r * (-k + -d * -r + -l * (-r) ^ 2) =
        -(-r * (k + d * -r + l * (-r) ^ 2)) by ring, hlo]
  · obtain ⟨r, hr, hlo, hhi⟩ := cubic_positive_tails (k := k) (d := d) h v
    exact ⟨r, hr, Or.inl ⟨hlo, hhi⟩⟩

lemma sample_ray (c : ℝ) {p : ℝ → Prop} (hp : ∀ᶠ x in 𝓝 0, p x) :
    ∃ t : ℝ, 0 < t ∧ p (t * c) := by
  have hc : ContinuousAt (fun t : ℝ => t * c) 0 := by fun_prop
  have ht : Tendsto (fun t : ℝ => t * c) (𝓝 0) (𝓝 0) := by
    convert hc.tendsto using 1
    simp
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (ht.eventually hp)
  refine ⟨ε / 2, half_pos hε, hsub ?_⟩
  rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
  exact half_lt_self hε

lemma cubic_brackets_away {k d l v : ℝ} (hl : l ≠ 0) (hv : v ≠ 0) :
    ∃ a b : ℝ, 0 < a * b ∧ sweepPolynomial k d l a < v ∧
      v < sweepPolynomial k d l b := by
  let f := sweepPolynomial k d l
  have hcont : Continuous f := by unfold f sweepPolynomial; fun_prop
  have hzero : f 0 = 0 := by simp [f, sweepPolynomial]
  obtain ⟨r, hr, h⟩ := cubic_tails (k := k) (d := d) hl v
  rcases lt_or_gt_of_ne hv with hv | hv
  · obtain ⟨a, ha, hav⟩ : ∃ a : ℝ, a ≠ 0 ∧ f a < v := by
      rcases h with ⟨hlo, _⟩ | ⟨hlo, _⟩
      · exact ⟨-r, neg_ne_zero.mpr hr.ne', hlo⟩
      · exact ⟨r, hr.ne', hlo⟩
    have hh : ∀ᶠ x in 𝓝 (0 : ℝ), v < f x :=
      continuousAt_const.eventually_lt hcont.continuousAt (by simpa [hzero] using hv)
    obtain ⟨t, ht, hb⟩ := sample_ray a hh
    refine ⟨a, t * a, ?_, hav, hb⟩
    rw [show a * (t * a) = t * a ^ 2 by ring]
    exact mul_pos ht (sq_pos_of_ne_zero ha)
  · obtain ⟨b, hb, hbv⟩ : ∃ b : ℝ, b ≠ 0 ∧ v < f b := by
      rcases h with ⟨_, hhi⟩ | ⟨_, hhi⟩
      · exact ⟨r, hr.ne', hhi⟩
      · exact ⟨-r, neg_ne_zero.mpr hr.ne', hhi⟩
    have hh : ∀ᶠ x in 𝓝 (0 : ℝ), f x < v :=
      hcont.continuousAt.eventually_lt continuousAt_const (by simpa [hzero] using hv)
    obtain ⟨t, ht, ha⟩ := sample_ray b hh
    refine ⟨t * b, b, ?_, ha, hbv⟩
    rw [show (t * b) * b = t * b ^ 2 by ring]
    exact mul_pos ht (sq_pos_of_ne_zero hb)

lemma cubic_brackets_zero {k d l : ℝ} (h : k ≠ 0 ∨ l ≠ 0) :
    ∃ a b : ℝ, sweepPolynomial k d l a < 0 ∧ 0 < sweepPolynomial k d l b := by
  by_cases hl : l = 0
  · have hk := h.resolve_right (fun hne => hne hl)
    let g : ℝ → ℝ := fun c => k + d * c + l * c ^ 2
    have hcont : Continuous g := by unfold g; fun_prop
    have hg : g 0 = k := by simp [g]
    rcases lt_or_gt_of_ne hk with hk | hk
    · have hh : ∀ᶠ x in 𝓝 (0 : ℝ), g x < 0 :=
        hcont.continuousAt.eventually_lt continuousAt_const (by simpa [hg] using hk)
      obtain ⟨a, ha, hga⟩ := sample_ray 1 hh
      obtain ⟨b, hb, hgb⟩ := sample_ray (-1) hh
      exact ⟨a * 1, b * (-1), mul_neg_of_pos_of_neg (by positivity) hga,
        mul_pos_of_neg_of_neg (by nlinarith) hgb⟩
    · have hh : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < g x :=
        continuousAt_const.eventually_lt hcont.continuousAt (by simpa [hg] using hk)
      obtain ⟨a, ha, hga⟩ := sample_ray (-1) hh
      obtain ⟨b, hb, hgb⟩ := sample_ray 1 hh
      exact ⟨a * (-1), b * 1, mul_neg_of_neg_of_pos (by nlinarith) hga,
        mul_pos (by positivity) hgb⟩
  · obtain ⟨r, _, h | h⟩ := cubic_tails (k := k) (d := d) hl 0
    · exact ⟨-r, r, h⟩
    · exact ⟨r, -r, h⟩

-- A fixed interval with strict endpoint inequalities gives a compact family of lifts.
lemma bounded_sweep (F : E → Target) (hF : Continuous F)
    (x : (ℝ × ℝ) × ℝ → E) {p₀ : ℝ × ℝ} {v₀ a b : ℝ}
    {V : Set (ℝ × ℝ)} (hV : V ∈ 𝓝 p₀)
    (hx : ∀ p ∈ V, ∀ c ∈ uIcc a b, ContinuousAt x (p, c))
    (hfst : ∀ p ∈ V, ∀ c ∈ uIcc a b, (F (x (p, c))).1 = p)
    (ha : (F (x (p₀, a))).2 < v₀) (hb : v₀ < (F (x (p₀, b))).2) :
    ∃ R : ℝ, F '' closedBall 0 R ∈ 𝓝 (p₀, v₀) := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hV
  let K := closedBall p₀ (r / 2)
  have hK : K ⊆ V := fun p hp => hsub (lt_of_le_of_lt hp (half_lt_self hr))
  have hKn : K ∈ 𝓝 p₀ := closedBall_mem_nhds _ (half_pos hr)
  have hcomp : IsCompact (x '' (K ×ˢ uIcc a b)) := by
    apply ((isCompact_closedBall p₀ (r / 2)).prod isCompact_uIcc).image_of_continuousOn
    rintro ⟨p, c⟩ ⟨hp, hc⟩
    exact (hx p (hK hp) c hc).continuousWithinAt
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hcomp.isBounded
  refine ⟨R, ?_⟩
  have hpaira : Continuous (fun y : Target => (y.1, a)) :=
    continuous_fst.prodMk continuous_const
  have hlifta : ContinuousAt (fun y : Target => x (y.1, a)) (p₀, v₀) :=
    ContinuousAt.comp (f := fun y : Target => (y.1, a)) (g := x)
      (hx p₀ (mem_of_mem_nhds hV) a left_mem_uIcc) hpaira.continuousAt
  have hxa : ContinuousAt (fun y : Target => (F (x (y.1, a))).2) (p₀, v₀) :=
    (continuous_snd.comp hF).continuousAt.comp hlifta
  have hpairb : Continuous (fun y : Target => (y.1, b)) :=
    continuous_fst.prodMk continuous_const
  have hliftb : ContinuousAt (fun y : Target => x (y.1, b)) (p₀, v₀) :=
    ContinuousAt.comp (f := fun y : Target => (y.1, b)) (g := x)
      (hx p₀ (mem_of_mem_nhds hV) b right_mem_uIcc) hpairb.continuousAt
  have hxb : ContinuousAt (fun y : Target => (F (x (y.1, b))).2) (p₀, v₀) :=
    (continuous_snd.comp hF).continuousAt.comp hliftb
  filter_upwards [continuousAt_fst.preimage_mem_nhds hKn,
    hxa.eventually_lt continuousAt_snd ha, continuousAt_snd.eventually_lt hxb hb]
    with y hy hya hyb
  have hc : ContinuousOn (fun c => (F (x (y.1, c))).2) (uIcc a b) := by
    intro c hc
    exact ((continuous_snd.comp hF).continuousAt.comp
      ((hx y.1 (hK hy) c hc).comp (continuous_const.prodMk continuous_id).continuousAt)).continuousWithinAt
  obtain ⟨c, hc, hcy⟩ := intermediate_value_uIcc hc
    (show y.2 ∈ uIcc (F (x (y.1, a))).2 (F (x (y.1, b))).2 from
      Icc_subset_uIcc ⟨hya.le, hyb.le⟩)
  refine ⟨x (y.1, c), mem_closedBall_zero_iff.mpr (hR _ ⟨(y.1, c), ⟨hy, hc⟩, rfl⟩), ?_⟩
  exact Prod.ext (hfst _ (hK hy) _ hc) hcy

lemma binary_root {α β κ u w : ℝ} (hα : α ≠ 0) (hβ : β / α < 0)
    (hw : u ≠ 0 ∨ 0 < (w - κ * u) / α) :
    (let s := (w - κ * u) / α
     let q := (s + Real.sqrt (s ^ 2 - 4 * (β / α) * u ^ 2)) / 2
     let a := Real.sqrt q
     0 < a ∧ α * a ^ 2 + β * (u / a) ^ 2 + κ * (a * (u / a)) = w) := by
  dsimp only
  let s := (w - κ * u) / α
  let D := s ^ 2 - 4 * (β / α) * u ^ 2
  let q := (s + Real.sqrt D) / 2
  let a := Real.sqrt q
  change 0 < a ∧ α * a ^ 2 + β * (u / a) ^ 2 + κ * (a * (u / a)) = w
  have hD : s ^ 2 ≤ D := by
    dsimp [D]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hβ.le (sq_nonneg u)]
  have hDs := Real.sq_sqrt ((sq_nonneg s).trans hD)
  have hq : 0 < q := by
    rcases hw with hu | hs
    · have hlt : s ^ 2 < D := by
        dsimp [D]
        nlinarith [mul_neg_of_neg_of_pos hβ (sq_pos_of_ne_zero hu)]
      have hn : -s < Real.sqrt D := by
        by_contra! hh
        have hs' : 0 ≤ -s := (Real.sqrt_nonneg D).trans hh
        have hsq := mul_self_le_mul_self (Real.sqrt_nonneg D) hh
        nlinarith only [hDs, hsq, hlt]
      dsimp [q]
      linarith
    · change 0 < s at hs
      dsimp [q]
      positivity
  have ha : 0 < a := Real.sqrt_pos.mpr hq
  have ha₂ : a ^ 2 = q := Real.sq_sqrt hq.le
  have hqeq : q ^ 2 - s * q + (β / α) * u ^ 2 = 0 := by
    dsimp [q, D, s] at hDs ⊢
    nlinarith only [hDs]
  have hs : α * s = w - κ * u := by
    dsimp [s]
    rw [mul_div_cancel₀ _ hα]
  have hβeq : α * (β / α) = β := mul_div_cancel₀ _ hα
  refine ⟨ha, ?_⟩
  have hh : α * q ^ 2 - (w - κ * u) * q + β * u ^ 2 = 0 := by
    linear_combination α * hqeq + q * hs - u ^ 2 * hβeq
  rw [mul_div_cancel₀ _ ha.ne']
  apply (mul_right_cancel₀ (pow_ne_zero 2 ha.ne'))
  calc
    _ = α * q ^ 2 + β * u ^ 2 + κ * u * q := by
      rw [add_mul, add_mul, div_pow, mul_assoc β, div_mul_cancel₀ _ (pow_ne_zero _ ha.ne')]
      rw [ha₂]
      ring
    _ = w * a ^ 2 := by rw [ha₂]; linarith only [hh]

end OMA.RankOne

namespace OMA.RankOne

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def swapCoordinates : Coordinates →ₗ[ℝ] Coordinates :=
  ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
    ((LinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))))

lemma swapCoordinates_apply (a b c : ℝ) :
    swapCoordinates (a, b, c) = (b, a, c) := rfl

lemma not_zero_of_uIcc_of_mul_pos {a b : ℝ} (hab : 0 < a * b)
    {c : ℝ} (hc : c ∈ uIcc a b) : c ≠ 0 := by
  intro h
  subst c
  rcases mul_pos_iff.mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact (lt_irrefl 0) ((lt_min ha hb).trans_le hc.1)
  · exact (lt_irrefl 0) (hc.2.trans_lt (max_lt ha hb))

lemma chart_local_off_plane [FiniteDimensional ℝ E]
    (F : E → Target) (hF : Continuous F)
    (L : Coordinates →ₗ[ℝ] E) (z : E) (C : QuadraticMap ℝ Coordinates ℝ)
    {γ A B δ : ℝ} (hγ : γ ≠ 0) (hB : B ≠ 0)
    (hchart : ∀ a b c t, F (L (a, b, c) + t • z) =
      ((a * b + γ * c ^ 2, C (a, b, c) + t * c), c * (A * a + B * b + δ * c)))
    (u w v : ℝ) (hv : v ≠ 0) :
    ∃ R : ℝ, F '' closedBall 0 R ∈ 𝓝 ((u, w), v) := by
  obtain ⟨a, b, hab, ha, hb⟩ := cubic_brackets_away (k := A + B * u) (d := δ)
    (l := -(B * γ)) (neg_ne_zero.mpr (mul_ne_zero hB hγ)) hv
  let par (y : (ℝ × ℝ) × ℝ) : Coordinates := (1, y.1.1 - γ * y.2 ^ 2, y.2)
  let lift (y : (ℝ × ℝ) × ℝ) : E := L (par y) + ((y.1.2 - C (par y)) / y.2) • z
  have hcL : Continuous L := L.toContinuousLinearMap.continuous
  have hcC : Continuous C := OMA.R_mo_511197_R1.continuous_quadratic C
  have hpar : Continuous par := by unfold par; fun_prop
  have hform (p : ℝ × ℝ) (c : ℝ) (hc : c ≠ 0) :
      F (lift (p, c)) = (p, sweepPolynomial (A + B * p.1) δ (-(B * γ)) c) := by
    unfold lift par
    rw [hchart]
    refine Prod.ext (Prod.ext (by simp) ?_) ?_
    · change C (1, p.1 - γ * c ^ 2, c) +
        (p.2 - C (1, p.1 - γ * c ^ 2, c)) / c * c = p.2
      rw [div_mul_cancel₀ _ hc]
      ring
    · dsimp [sweepPolynomial]
      ring
  refine bounded_sweep F hF lift (a := a) (b := b) (V := Set.univ) univ_mem ?_ ?_ ?_ ?_
  · intro p _ c hc
    have hcn : c ≠ 0 := not_zero_of_uIcc_of_mul_pos hab hc
    exact (hcL.comp hpar).continuousAt.add
      (((continuous_snd.comp continuous_fst).continuousAt.sub (hcC.comp hpar).continuousAt).div
        continuousAt_snd hcn |>.smul continuousAt_const)
  · intro p _ c hc
    rw [hform p c (not_zero_of_uIcc_of_mul_pos hab hc)]
  · rw [hform _ a (not_zero_of_uIcc_of_mul_pos hab left_mem_uIcc)]
    exact ha
  · rw [hform _ b (not_zero_of_uIcc_of_mul_pos hab right_mem_uIcc)]
    exact hb

lemma chart_local_on_plane (F : E → Target) (hF : Continuous F)
    (L : Coordinates →ₗ[ℝ] E) (z : E) (C : QuadraticMap ℝ Coordinates ℝ)
    {γ A B δ α β κ : ℝ} (hγ : γ ≠ 0) (hAB : A ≠ 0 ∨ B ≠ 0)
    (hα : α ≠ 0) (hβ : β / α < 0)
    (hchart : ∀ a b c t, F (L (a, b, c) + t • z) =
      ((a * b + γ * c ^ 2, C (a, b, c) + t * c), c * (A * a + B * b + δ * c)))
    (hC : ∀ a b, C (a, b, 0) = α * a ^ 2 + β * b ^ 2 + κ * (a * b))
    (u w : ℝ) (hw : u ≠ 0 ∨ 0 < (w - κ * u) / α) :
    ∃ R : ℝ, F '' closedBall 0 R ∈ 𝓝 ((u, w), 0) := by
  let s (p : ℝ × ℝ) := (p.2 - κ * p.1) / α
  let a (p : ℝ × ℝ) := Real.sqrt ((s p + Real.sqrt ((s p) ^ 2 - 4 * (β / α) * p.1 ^ 2)) / 2)
  let V : Set (ℝ × ℝ) := {p | p.1 ≠ 0 ∨ 0 < s p}
  have hs : Continuous s := by unfold s; fun_prop
  have ha : Continuous a := by unfold a; fun_prop
  have hV : V ∈ 𝓝 (u, w) := by
    rcases hw with h | h
    · exact mem_of_superset (continuousAt_fst.eventually_ne h) fun p hp => Or.inl hp
    · exact mem_of_superset (continuousAt_const.eventually_lt hs.continuousAt h)
        fun p hp => Or.inr hp
  have hA (p : ℝ × ℝ) (hp : p ∈ V) : 0 < a p ∧ C (a p, p.1 / a p, 0) = p.2 := by
    rw [hC]
    exact binary_root hα hβ hp
  have h0 := (hA (u, w) (mem_of_mem_nhds hV)).1
  let k (p : ℝ × ℝ) := A * a p + B * (p.1 / a p)
  let l (p : ℝ × ℝ) := -(B * γ / a p)
  have hkl : k (u, w) ≠ 0 ∨ l (u, w) ≠ 0 := by
    by_cases hB : B = 0
    · left
      simpa [k, hB] using mul_ne_zero (hAB.resolve_right (fun hne => hne hB)) h0.ne'
    · exact Or.inr (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hB hγ) h0.ne'))
  obtain ⟨ca, cb, hca, hcb⟩ := cubic_brackets_zero (d := δ) hkl
  let base (p : ℝ × ℝ) : Coordinates := (a p, p.1 / a p, 0)
  let step (y : (ℝ × ℝ) × ℝ) : Coordinates := (0, -γ * y.2 / a y.1, 1)
  let par (y : (ℝ × ℝ) × ℝ) : Coordinates := base y.1 + y.2 • step y
  -- Polarization cancels the change in the height coordinate even when c is zero.
  let t (y : (ℝ × ℝ) × ℝ) : ℝ := -(y.2 * C (step y) + C.polarBilin (base y.1) (step y))
  let lift (y : (ℝ × ℝ) × ℝ) : E := L (par y) + t y • z
  have hcL : Continuous L := L.toContinuousLinearMap.continuous
  have hcC : Continuous C := OMA.R_mo_511197_R1.continuous_quadratic C
  have hpB : Continuous (fun x : Coordinates × Coordinates => C.polarBilin x.1 x.2) := by
    let bil := C.polarBilin.toContinuousBilinearMap
    exact (bil.continuous.comp continuous_fst).clm_apply continuous_snd
  have heval (p : ℝ × ℝ) (hp : p ∈ V) (c : ℝ) :
      F (lift (p, c)) = (p, sweepPolynomial (k p) δ (l p) c) := by
    obtain ⟨hap, hb⟩ := hA p hp
    have hpar : par (p, c) = (a p, (p.1 - γ * c ^ 2) / a p, c) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [par, base, step, smul_eq_mul]
      · simp [par, base, step, smul_eq_mul]
        ring
      · simp [par, base, step, smul_eq_mul]
    have hpv : C (par (p, c)) + t (p, c) * c = p.2 := by
      unfold par t
      rw [QuadraticMap.map_add C, C.map_smul, smul_eq_mul,
        QuadraticMap.polar_smul_right, smul_eq_mul, ← C.polarBilin_apply_apply]
      change C (base p) + c * c * C (step (p, c)) +
        c * C.polarBilin (base p) (step (p, c)) +
        -(c * C (step (p, c)) + C.polarBilin (base p) (step (p, c))) * c = p.2
      rw [show C (base p) = p.2 from hb]
      ring
    unfold lift
    rw [hpar, hchart]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change a p * ((p.1 - γ * c ^ 2) / a p) + γ * c ^ 2 = p.1
      rw [mul_div_cancel₀ _ hap.ne']
      ring
    · rw [← hpar]
      exact hpv
    · dsimp [sweepPolynomial, k, l]
      ring
  refine bounded_sweep F hF lift (a := ca) (b := cb) hV ?_ ?_ ?_ ?_
  · intro p hp c _
    have hn := (hA p hp).1.ne'
    have hca' : ContinuousAt (fun y : (ℝ × ℝ) × ℝ => a y.1) (p, c) :=
      (ha.comp continuous_fst).continuousAt
    have hcbase : ContinuousAt (fun y : (ℝ × ℝ) × ℝ => base y.1) (p, c) :=
      hca'.prodMk (((continuous_fst.comp continuous_fst).continuousAt.div hca' hn).prodMk
        continuousAt_const)
    have hcstep : ContinuousAt step (p, c) :=
      continuousAt_const.prodMk (((continuousAt_const.mul continuousAt_snd).div hca' hn).prodMk
        continuousAt_const)
    have hcpar : ContinuousAt par (p, c) := hcbase.add (continuousAt_snd.smul hcstep)
    have hct : ContinuousAt t (p, c) :=
      ((continuousAt_snd.mul (hcC.continuousAt.comp hcstep)).add
        (hpB.continuousAt.comp (hcbase.prodMk hcstep))).neg
    exact (hcL.continuousAt.comp hcpar).add (hct.smul continuousAt_const)
  · intro p hp c _
    rw [heval p hp c]
  · rw [heval _ (mem_of_mem_nhds hV) ca]
    exact hca
  · rw [heval _ (mem_of_mem_nhds hV) cb]
    exact hcb

lemma chart_local [FiniteDimensional ℝ E] (F : E → Target) (hF : Continuous F)
    (L : Coordinates →ₗ[ℝ] E) (z : E) (C : QuadraticMap ℝ Coordinates ℝ)
    {γ A B δ α β κ : ℝ} (hγ : γ ≠ 0) (hAB : A ≠ 0 ∨ B ≠ 0)
    (hα : 0 < α) (hβ : β < 0)
    (hchart : ∀ a b c t, F (L (a, b, c) + t • z) =
      ((a * b + γ * c ^ 2, C (a, b, c) + t * c), c * (A * a + B * b + δ * c)))
    (hC : ∀ a b, C (a, b, 0) = α * a ^ 2 + β * b ^ 2 + κ * (a * b))
    (y : Target) (hy : y ≠ 0) :
    ∃ R : ℝ, F '' closedBall 0 R ∈ 𝓝 y := by
  rcases y with ⟨⟨u, w⟩, v⟩
  have hs (a b c t : ℝ) :
      F ((L.comp swapCoordinates) (a, b, c) + t • z) =
        ((a * b + γ * c ^ 2, (C.comp swapCoordinates) (a, b, c) + t * c),
          c * (B * a + A * b + δ * c)) := by
    simp only [LinearMap.comp_apply, QuadraticMap.comp_apply, swapCoordinates_apply, hchart]
    rw [mul_comm b a, add_comm (A * b) (B * a)]
  have hsC (a b : ℝ) : (C.comp swapCoordinates) (a, b, 0) =
      β * a ^ 2 + α * b ^ 2 + κ * (a * b) := by
    simp only [QuadraticMap.comp_apply, swapCoordinates_apply, hC]
    rw [add_comm (α * b ^ 2) (β * a ^ 2), mul_comm b a]
  by_cases hv : v = 0
  · subst v
    by_cases h : u ≠ 0 ∨ 0 < w
    · apply chart_local_on_plane F hF L z C hγ hAB hα.ne'
        (div_neg_of_neg_of_pos hβ hα) hchart hC u w
      rcases h with hu | hw
      · exact Or.inl hu
      · by_cases hu : u = 0
        · exact Or.inr (by simpa [hu] using div_pos hw hα)
        · exact Or.inl hu
    · push Not at h
      have hw : w ≠ 0 := by
        intro hw
        apply hy
        simp [h.1, hw]
      exact chart_local_on_plane F hF (L.comp swapCoordinates) z
        (C.comp swapCoordinates) hγ hAB.symm hβ.ne (div_neg_of_pos_of_neg hα hβ) hs hsC
        u w (Or.inr (by simpa [h.1] using div_pos_of_neg_of_neg (lt_of_le_of_ne h.2 hw) hβ))
  · by_cases hB : B = 0
    · exact chart_local_off_plane F hF (L.comp swapCoordinates) z
        (C.comp swapCoordinates) hγ (hAB.resolve_right (fun hne => hne hB)) hs u w v hv
    · exact chart_local_off_plane F hF L z C hγ hB hchart u w v hv

end OMA.RankOne

open Set Filter Metric
open scoped Topology InnerProductSpace

namespace OMA.RankOne

open OMA.R_mo_511197_R1

variable {E F G U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

lemma polar_swap (Q : QuadraticMap ℝ E F) (x y : E) :
    Q.polarBilin x y = Q.polarBilin y x := by
  simp only [Q.polarBilin_apply_apply]
  exact QuadraticMap.polar_comm Q x y

lemma polar_post (Q : QuadraticMap ℝ E F) (L : F →ₗ[ℝ] G) (x y : E) :
    (L.compQuadraticMap Q).polarBilin x y = L (Q.polarBilin x y) := by
  simp only [QuadraticMap.polarBilin_apply_apply]
  exact QuadraticMap.polar_comp Q L x y

lemma polar_range (Q : QuadraticMap ℝ E F) (x : E) :
    (Q.polarBilin x).range = (QuadraticMap.associated Q x).range := by
  have heq : Q.polarBilin x = (2 : ℝ) • QuadraticMap.associated Q x := by
    rw [← Q.two_nsmul_associated ℝ]
    ext y
    simp [two_smul]
  rw [heq, LinearMap.range_smul _ _ (by norm_num)]

lemma polar_self_zero (Q : QuadraticMap ℝ E F) {x : E} (hx : Q x = 0) :
    Q.polarBilin x x = 0 := by
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hx, smul_zero]

lemma quadratic_two (Q : QuadraticMap ℝ E F) (a b : ℝ) (x y : E) :
    Q (a • x + b • y) =
      a ^ 2 • Q x + b ^ 2 • Q y + (a * b) • Q.polarBilin x y := by
  rw [QuadraticMap.map_add Q, Q.map_smul, Q.map_smul, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_smul_right, ← Q.polarBilin_apply_apply, smul_smul, pow_two, pow_two]

lemma quadratic_three (Q : QuadraticMap ℝ E F) (a b c : ℝ) (x y z : E) :
    Q (a • x + b • y + c • z) =
      a ^ 2 • Q x + b ^ 2 • Q y + c ^ 2 • Q z +
        (a * b) • Q.polarBilin x y + (a * c) • Q.polarBilin x z +
          (b * c) • Q.polarBilin y z := by
  rw [QuadraticMap.map_add Q, quadratic_two, Q.map_smul, pow_two c,
    ← Q.polarBilin_apply_apply]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_add, smul_smul,
    mul_comm c a, mul_comm c b]
  abel

lemma bounded_local_pullback {X : Type*} [NormedAddCommGroup X] [FiniteDimensional ℝ F]
    (f : X → F)
    (e : F ≃ₗ[ℝ] G) (y : F) {R : ℝ}
    (hR : (fun x => e (f x)) '' closedBall 0 R ∈ 𝓝 (e y)) :
    f '' closedBall 0 R ∈ 𝓝 y := by
  have hc : Continuous e := e.toContinuousLinearEquiv.continuous
  filter_upwards [hc.continuousAt.preimage_mem_nhds hR] with y' hy'
  obtain ⟨x, hx, heq⟩ := hy'
  exact ⟨x, hx, e.injective heq⟩

lemma bounded_at_zero_of_nonzero [ProperSpace F] (Q : QuadraticMap ℝ E F)
    (h : ∀ y ≠ 0, ∃ R : ℝ, (Q : E → F) '' closedBall 0 R ∈ 𝓝 y) :
    ∃ R : ℝ, (Q : E → F) '' closedBall 0 R ∈ 𝓝 (0 : F) := by
  classical
  let V (n : ℕ) := interior ((Q : E → F) '' closedBall 0 (n : ℝ))
  have hcov : sphere (0 : F) 1 ⊆ ⋃ n, V n := by
    intro y hy
    have hy' : y ≠ 0 := by
      intro h0
      simp [h0] at hy
    obtain ⟨R, hR⟩ := h y hy'
    obtain ⟨n, hn⟩ := exists_nat_ge R
    exact mem_iUnion.mpr ⟨n, mem_interior_iff_mem_nhds.mpr
      (mem_of_superset hR (image_mono (closedBall_subset_closedBall hn)))⟩
  obtain ⟨S, hS⟩ := (isCompact_sphere (0 : F) 1).elim_finite_subcover V
    (fun _ => isOpen_interior) hcov
  let N := S.sup id
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  refine ⟨N, mem_of_superset (ball_mem_nhds _ zero_lt_one) ?_⟩
  intro y hy
  by_cases h0 : y = 0
  · subst y
    exact ⟨0, mem_closedBall_zero_iff.mpr (by simp [hN]), Q.map_zero⟩
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr h0
  have hs : ‖y‖⁻¹ • y ∈ sphere (0 : F) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  obtain ⟨n, hnS⟩ := mem_iUnion.mp (hS hs)
  obtain ⟨hnS, hnV⟩ := mem_iUnion.mp hnS
  obtain ⟨x, hx, hxy⟩ := interior_subset hnV
  have hxN : ‖x‖ ≤ (N : ℝ) :=
    (mem_closedBall_zero_iff.mp hx).trans (by exact_mod_cast Finset.le_sup (f := id) hnS)
  refine ⟨Real.sqrt ‖y‖ • x, mem_closedBall_zero_iff.mpr ?_, ?_⟩
  · have ht : Real.sqrt ‖y‖ ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (mem_ball_zero_iff.mp hy).le
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans hxN
  · rw [Q.map_smul, ← pow_two, Real.sq_sqrt (norm_nonneg _), hxy, smul_smul,
      mul_inv_cancel₀ hn.ne', one_smul]

lemma ker_dimension [FiniteDimensional ℝ U] (ℓ : U →ₗ[ℝ] ℝ) (hU : Module.finrank ℝ U = 3)
    {n : U} (hn : ℓ n = 1) : Module.finrank ℝ ℓ.ker = 2 := by
  have hsur : Function.Surjective ℓ := fun r => ⟨r • n, by simp [hn]⟩
  have h := ℓ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top, Module.finrank_self, hU] at h
  omega

lemma ker_decomposition (ℓ : U →ₗ[ℝ] ℝ) {n : U} (hn : ℓ n = 1) (x : U) :
    ∃ w : ℓ.ker, (w : U) + ℓ x • n = x := by
  refine ⟨⟨x - ℓ x • n, ?_⟩, sub_add_cancel _ _⟩
  rw [LinearMap.mem_ker, map_sub, map_smul, hn, smul_eq_mul, mul_one, sub_self]

lemma radical_bounded_at_zero [FiniteDimensional ℝ U] [FiniteDimensional ℝ G]
    (f : E → ℝ × G) (L : U →ₗ[ℝ] E) (z : E) (ℓ : U →ₗ[ℝ] ℝ)
    (C : QuadraticMap ℝ U ℝ) (P : QuadraticMap ℝ U G) (hP : Function.Surjective P)
    (hU : Module.finrank ℝ U = 3) (hG : Module.finrank ℝ G = 2)
    (hchart : ∀ (x : U) (t : ℝ), f (L x + t • z) = (C x + t * ℓ x, P x))
    {v : U} (hv : ℓ v ≠ 0) (hvP : P v = 0) (hrad : P.polarBilin v = 0) :
    ∃ R : ℝ, f '' closedBall 0 R ∈ 𝓝 (0 : ℝ × G) := by
  let n := (ℓ v)⁻¹ • v
  have hn : ℓ n = 1 := by simp [n, hv]
  let K := ℓ.ker
  have hK : Module.finrank ℝ K = 2 := ker_dimension ℓ hU hn
  have hshift (x : U) (t : ℝ) : P (x + t • n) = P x := by
    have hp : P n = 0 := by rw [show n = (ℓ v)⁻¹ • v from rfl, P.map_smul, hvP, smul_zero]
    have hb : P.polarBilin n x = 0 := by
      rw [show n = (ℓ v)⁻¹ • v from rfl, map_smul, hrad, smul_zero]
      rfl
    rw [quadratic_add_smul_of_zero P hp, hb, smul_zero, add_zero]
  let P' := P.comp K.subtype
  have hP' : Function.Surjective P' := by
    intro y
    obtain ⟨x, hx⟩ := hP y
    obtain ⟨w, hw⟩ := ker_decomposition ℓ hn x
    exact ⟨w, (hshift w (ℓ x)).symm.trans ((congrArg P hw).trans hx)⟩
  obtain ⟨s, hs, hb⟩ := selection_of_trivial_zero_fiber P'
    (fun _ hx => binary_surjection_zero_fiber P' hK hG hP' hx) hP'
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (hb _ (isBounded_closedBall (x := (0 : G)) (r := 1)))
  let D : ℝ × K → E := fun p =>
    L ((p.2 : U) + n) + (p.1 - C ((p.2 : U) + n)) • z
  have hD : Continuous D := by
    have h₁ : Continuous (fun p : ℝ × K => (p.2 : U) + n) :=
      (continuous_subtype_val.comp continuous_snd).add continuous_const
    exact (L.toContinuousLinearMap.continuous.comp h₁).add
      ((continuous_fst.sub ((continuous_quadratic C).comp h₁)).smul continuous_const)
  have hcomp : IsCompact (D '' (closedBall 0 1 ×ˢ closedBall 0 M)) :=
    ((isCompact_closedBall (0 : ℝ) 1).prod (isCompact_closedBall (0 : K) M)).image hD
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hcomp.isBounded
  refine ⟨R, mem_of_superset (closedBall_mem_nhds _ zero_lt_one) ?_⟩
  intro y hy
  have hy₁ : y.1 ∈ closedBall (0 : ℝ) 1 := by
    rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hy
    exact hy.1
  have hy₂ : y.2 ∈ closedBall (0 : G) 1 := by
    rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hy
    exact hy.2
  have hsR : s y.2 ∈ closedBall (0 : K) M :=
    mem_closedBall_zero_iff.mpr (hM _ (mem_image_of_mem _ hy₂))
  refine ⟨D (y.1, s y.2), mem_closedBall_zero_iff.mpr (hR _ ⟨_, ⟨hy₁, hsR⟩, rfl⟩), ?_⟩
  have he : ℓ ((s y.2 : U) + n) = 1 := by rw [map_add, (s y.2).property, hn, zero_add]
  dsimp only [D]
  have hp : P ((s y.2 : U) + n) = y.2 := by
    simpa only [one_smul] using (hshift (s y.2) (1 : ℝ)).trans (hs y.2)
  rw [hchart, he, mul_one, hp]
  simp

lemma projected_restriction_nonzero [FiniteDimensional ℝ U]
    (ℓ : U →ₗ[ℝ] ℝ) (P : QuadraticMap ℝ U G) (hP : Function.Surjective P)
    {n : U} (hn : ℓ n = 1) (hz : ∀ x, P x = 0 → ℓ x = 0)
    (hflat : ∀ x : ℓ.ker, P x = 0) : False := by
  let D : ℓ.ker →ₗ[ℝ] G := (P.polarBilin n).comp ℓ.ker.subtype
  have hform (w : ℓ.ker) (c : ℝ) :
      P ((w : U) + c • n) = c ^ 2 • P n + c • D w := by
    rw [QuadraticMap.map_add P, hflat, zero_add, P.map_smul, ← pow_two,
      QuadraticMap.polar_smul_right, ← P.polarBilin_apply_apply, polar_swap P (w : U) n]
    rfl
  obtain ⟨x, hx⟩ := hP (-P n)
  obtain ⟨w, hw⟩ := ker_decomposition ℓ hn x
  have hm : (-1 - ℓ x ^ 2) • P n ∈ D.range := by
    have heq := (hform w (ℓ x)).symm.trans (congrArg P hw |>.trans hx)
    refine ⟨ℓ x • w, ?_⟩
    rw [map_smul, sub_smul, neg_one_smul, ← heq, add_sub_cancel_left]
  have hscalar : (-1 - ℓ x ^ 2) ≠ 0 := by nlinarith [sq_nonneg (ℓ x)]
  have hm' := D.range.smul_mem (-(-1 - ℓ x ^ 2)⁻¹) hm
  rw [smul_smul, neg_mul, inv_mul_cancel₀ hscalar, neg_one_smul] at hm'
  obtain ⟨w', hw'⟩ := hm'
  have hz' : P ((w' : U) + (1 : ℝ) • n) = 0 := by rw [hform, hw']; simp
  have he := hz _ hz'
  rw [map_add, map_smul, w'.property, hn] at he
  simp at he

lemma coordinates_of_nonzero [FiniteDimensional ℝ G] (hG : Module.finrank ℝ G = 2)
    {p : G} (hp : p ≠ 0) : ∃ e : G ≃ₗ[ℝ] ℝ × ℝ, e p = (1, 0) := by
  obtain ⟨q, hq⟩ := exists_linearIndependent_pair_of_one_lt_finrank
    (show 1 < Module.finrank ℝ G by omega) hp
  let b := basisOfLinearIndependentOfCardEqFinrank hq (by simpa using hG.symm)
  have hbp : b 0 = p := by simp [b]
  refine ⟨b.equivFun.trans (LinearEquiv.finTwoArrow ℝ ℝ), ?_⟩
  rw [← hbp]
  ext <;> simp [LinearEquiv.finTwoArrow]

end OMA.RankOne

namespace OMA.RankOne

open OMA.R_mo_511197_R1

variable {E G U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ U] [FiniteDimensional ℝ G]

lemma normal_chart_bounded (f : E → ℝ × G) (hf : Continuous f)
    (hfs : Function.Surjective f) (L : U →ₗ[ℝ] E) (z : E) (ℓ : U →ₗ[ℝ] ℝ)
    (C : QuadraticMap ℝ U ℝ) (P : QuadraticMap ℝ U G) (hP : Function.Surjective P)
    (hU : Module.finrank ℝ U = 3) (hG : Module.finrank ℝ G = 2)
    (hdecomp : ∀ x, ∃ (v : U) (t : ℝ), L v + t • z = x)
    (hchart : ∀ (x : U) (t : ℝ), f (L x + t • z) = (C x + t * ℓ x, P x))
    {n₀ : U} (hn₀ : ℓ n₀ = 1) (hz : ∀ x, P x = 0 → ℓ x = 0)
    (y : ℝ × G) (hy : y ≠ 0) :
    ∃ R : ℝ, f '' closedBall 0 R ∈ 𝓝 y := by
  classical
  let K := ℓ.ker
  have hK : Module.finrank ℝ K = 2 := ker_dimension ℓ hU hn₀
  have haxis (w : ℝ) : ∃ x : K, P (x : U) = 0 ∧ C (x : U) = w := by
    obtain ⟨x, hx⟩ := hfs (w, 0)
    obtain ⟨v, t, hv⟩ := hdecomp x
    have he := (hchart v t).symm.trans ((congrArg f hv).trans hx)
    have hPv : P v = 0 := congrArg Prod.snd he
    have hℓv : ℓ v = 0 := hz v hPv
    refine ⟨⟨v, hℓv⟩, hPv, ?_⟩
    have hc : C v + t * ℓ v = w := congrArg Prod.fst he
    simpa [hℓv] using hc
  obtain ⟨e₁, he₁, hC₁⟩ := haxis 1
  obtain ⟨e₂, he₂, hC₂⟩ := haxis (-1)
  have hli : LinearIndependent ℝ ![e₁, e₂] := by
    rw [linearIndependent_fin2]
    change e₂ ≠ 0 ∧ ∀ a : ℝ, a • e₂ ≠ e₁
    constructor
    · intro h
      simp [h, C.map_zero] at hC₂
    · intro a h
      have h' := congrArg (fun w : K => C (w : U)) h
      change C (a • (e₂ : U)) = C (e₁ : U) at h'
      rw [C.map_smul, hC₂, hC₁, smul_eq_mul] at h'
      nlinarith [sq_nonneg a]
  let bas := basisOfLinearIndependentOfCardEqFinrank hli (by simpa using hK.symm)
  have hb₁ : bas 0 = e₁ := by simp [bas]
  have hb₂ : bas 1 = e₂ := by simp [bas]
  have hspan (w : K) : ∃ a b : ℝ, a • (e₁ : U) + b • (e₂ : U) = (w : U) := by
    have h := bas.sum_repr w
    rw [Fin.sum_univ_two, hb₁, hb₂] at h
    exact ⟨_, _, congrArg (fun v : K => (v : U)) h⟩
  let p := P.polarBilin (e₁ : U) (e₂ : U)
  have hp : p ≠ 0 := by
    intro hp
    apply projected_restriction_nonzero ℓ P hP hn₀ hz
    intro w
    obtain ⟨a, b, hw⟩ := hspan w
    rw [← hw, quadratic_two, he₁, he₂, smul_zero, smul_zero, zero_add]
    change 0 + (a * b) • p = 0
    simp [hp]
  obtain ⟨e, he⟩ := coordinates_of_nonzero hG hp
  let m₁ := (LinearMap.fst ℝ ℝ ℝ).comp e.toLinearMap
  let m₂ := (LinearMap.snd ℝ ℝ ℝ).comp e.toLinearMap
  let P₁ := m₁.compQuadraticMap P
  let P₂ := m₂.compQuadraticMap P
  have hP₁eval (x : U) : P₁ x = (e (P x)).1 := rfl
  have hP₂eval (x : U) : P₂ x = (e (P x)).2 := rfl
  have hP₁₁ : P₁ (e₁ : U) = 0 := by rw [hP₁eval, he₁, map_zero]; rfl
  have hP₁₂ : P₁ (e₂ : U) = 0 := by rw [hP₁eval, he₂, map_zero]; rfl
  have hP₂₁ : P₂ (e₁ : U) = 0 := by rw [hP₂eval, he₁, map_zero]; rfl
  have hP₂₂ : P₂ (e₂ : U) = 0 := by rw [hP₂eval, he₂, map_zero]; rfl
  have hB₁ : P₁.polarBilin (e₁ : U) (e₂ : U) = 1 := by
    change (m₁.compQuadraticMap P).polarBilin _ _ = 1
    rw [polar_post]
    exact congrArg Prod.fst he
  have hB₂ : P₂.polarBilin (e₁ : U) (e₂ : U) = 0 := by
    change (m₂.compQuadraticMap P).polarBilin _ _ = 0
    rw [polar_post]
    exact congrArg Prod.snd he
  let r₁ := P₁.polarBilin (e₁ : U) n₀
  let r₂ := P₁.polarBilin (e₂ : U) n₀
  -- Shift the transverse vector to eliminate the two mixed terms in the first form.
  let n := n₀ - r₂ • (e₁ : U) - r₁ • (e₂ : U)
  have hL₁ : ℓ (e₁ : U) = 0 := e₁.property
  have hL₂ : ℓ (e₂ : U) = 0 := e₂.property
  have hn : ℓ n = 1 := by simp [n, hL₁, hL₂, hn₀]
  have hn₁ : P₁.polarBilin (e₁ : U) n = 0 := by
    show P₁.polarBilin (e₁ : U) (n₀ - r₂ • (e₁ : U) - r₁ • (e₂ : U)) = 0
    simp only [map_sub, map_smul, polar_self_zero P₁ hP₁₁, hB₁, mul_zero, sub_zero,
      smul_eq_mul, mul_one, show P₁.polarBilin (e₁ : U) n₀ = r₁ from rfl, sub_self]
  have hn₂ : P₁.polarBilin (e₂ : U) n = 0 := by
    have hcross := (polar_swap P₁ (e₂ : U) (e₁ : U)).trans hB₁
    show P₁.polarBilin (e₂ : U) (n₀ - r₂ • (e₁ : U) - r₁ • (e₂ : U)) = 0
    simp only [map_sub, map_smul, polar_self_zero P₁ hP₁₂, hcross, mul_zero,
      smul_eq_mul, mul_one, show P₁.polarBilin (e₂ : U) n₀ = r₂ from rfl, sub_self]
  let γ := P₁ n
  let δ := P₂ n
  let A := P₂.polarBilin (e₁ : U) n
  let B := P₂.polarBilin (e₂ : U) n
  let X (a b c : ℝ) : U := a • (e₁ : U) + b • (e₂ : U) + c • n
  have hX₁ (a b c : ℝ) : P₁ (X a b c) = a * b + γ * c ^ 2 := by
    dsimp only [X]
    rw [quadratic_three, hP₁₁, hP₁₂, hB₁, hn₁, hn₂]
    simp [γ, smul_eq_mul, mul_comm, add_comm]
  have hX₂ (a b c : ℝ) : P₂ (X a b c) = c * (A * a + B * b + δ * c) := by
    dsimp only [X]
    rw [quadratic_three, hP₂₁, hP₂₂, hB₂]
    simp only [smul_eq_mul, mul_zero, zero_add, add_zero]
    change c ^ 2 * δ + a * c * A + b * c * B = _
    ring
  have hXℓ (a b c : ℝ) : ℓ (X a b c) = c := by simp [X, hL₁, hL₂, hn]
  have hXsur (x : U) : ∃ a b c : ℝ, X a b c = x := by
    obtain ⟨w, hw⟩ := ker_decomposition ℓ hn x
    obtain ⟨a, b, hab⟩ := hspan w
    exact ⟨a, b, ℓ x, by dsimp [X]; rw [hab, hw]⟩
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! h
    have hs (v : ℝ) : ∃ c : ℝ, c ^ 2 * δ = v := by
      obtain ⟨x, hx⟩ := hP (e.symm (0, v))
      obtain ⟨a, b, c, habc⟩ := hXsur x
      have heq : P₂ (X a b c) = v := by rw [habc, hP₂eval, hx, e.apply_symm_apply]
      rw [hX₂, h.1, h.2] at heq
      exact ⟨c, by linear_combination heq⟩
    obtain ⟨c₁, hc₁⟩ := hs 1
    obtain ⟨c₂, hc₂⟩ := hs (-1)
    rcases le_total 0 δ with hδ | hδ
    · have hh := mul_nonneg (sq_nonneg c₂) hδ
      linarith
    · have hh := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c₁) hδ
      linarith
  have hγ : γ ≠ 0 := by
    intro hγ
    have hc (a b : ℝ) (hab : a * b = 0) (hlin : A * a + B * b + δ = 0) : False := by
      have h₁ := hX₁ a b 1
      have h₂ := hX₂ a b 1
      have h₁' : P₁ (X a b 1) = 0 := by simp [h₁, hγ, hab]
      have h₂' : P₂ (X a b 1) = 0 := by simpa [hlin] using h₂
      have hQ : P (X a b 1) = 0 := by
        apply e.injective
        simpa only [hP₁eval, hP₂eval, map_zero] using Prod.ext h₁' h₂'
      have hzero := hz _ hQ
      rw [hXℓ] at hzero
      exact one_ne_zero hzero
    rcases hAB with hA | hB
    · apply hc (-δ / A) 0 (mul_zero _)
      rw [mul_div_cancel₀ _ hA, mul_zero, add_zero, neg_add_cancel]
    · apply hc 0 (-δ / B) (zero_mul _)
      rw [mul_div_cancel₀ _ hB, mul_zero, zero_add, neg_add_cancel]
  let T : (ℝ × G) ≃ₗ[ℝ] Target :=
    (LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) e).trans
      ((LinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm.trans
        (LinearEquiv.prodCongr (LinearEquiv.prodComm ℝ ℝ ℝ) (LinearEquiv.refl ℝ ℝ)))
  have hT (w : ℝ) (g : G) : T (w, g) = (((e g).1, w), (e g).2) := rfl
  let J₁ := LinearMap.fst ℝ ℝ (ℝ × ℝ)
  let J₂ := (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))
  let J₃ := (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))
  let J : Coordinates →ₗ[ℝ] U :=
    J₁.smulRight (e₁ : U) + J₂.smulRight (e₂ : U) + J₃.smulRight n
  have hJ (a b c : ℝ) : J (a, b, c) = X a b c := rfl
  let C' := C.comp J
  let F : E → Target := fun x => T (f x)
  have hF : Continuous F := T.toContinuousLinearEquiv.continuous.comp hf
  let κ := C.polarBilin (e₁ : U) (e₂ : U)
  have hC' (a b : ℝ) : C' (a, b, 0) = 1 * a ^ 2 + (-1) * b ^ 2 + κ * (a * b) := by
    change C (J (a, b, 0)) = _
    rw [hJ]
    simp only [X, zero_smul, add_zero, quadratic_two, hC₁, hC₂, smul_eq_mul]
    dsimp [κ]
    ring
  have hchart' (a b c t : ℝ) :
      F ((L.comp J) (a, b, c) + t • z) =
        ((a * b + γ * c ^ 2, C' (a, b, c) + t * c), c * (A * a + B * b + δ * c)) := by
    change T (f (L (J (a, b, c)) + t • z)) = _
    rw [hchart, hT]
    change ((P₁ (J (a, b, c)), C (J (a, b, c)) + t * ℓ (J (a, b, c))),
      P₂ (J (a, b, c))) = ((_, C (J (a, b, c)) + _), _)
    rw [hJ, hX₁, hX₂, hXℓ]
  have hy' : T y ≠ 0 := fun h => hy (T.injective (by simpa using h))
  obtain ⟨R, hR⟩ := chart_local F hF (L.comp J) z C' hγ hAB
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (-1 : ℝ) < 0) hchart' hC' (T y) hy'
  exact ⟨R, bounded_local_pullback f T y hR⟩

end OMA.RankOne

open OMA.RankOne OMA.R_mo_511197_R1

theorem OMA.solution : OMA.R_mo_511197_R1.H1 := by
  classical
  intro Q hQ ⟨z, hzne, hz⟩ hnonrad hsmall
  let E := EuclideanSpace ℝ (Fin 4)
  let F := EuclideanSpace ℝ (Fin 3)
  let V : Submodule ℝ E := ℝ ∙ z
  let U := Vᗮ
  have hU : Module.finrank ℝ U = 3 := by
    apply Submodule.finrank_add_finrank_orthogonal'
    simp [V, finrank_span_singleton hzne, E]
  let D := Q.polarBilin z
  let W := D.range
  have hWle : Module.finrank ℝ W ≤ 1 := by
    change Module.finrank ℝ (Q.polarBilin z).range ≤ 1
    rw [polar_range]
    exact hsmall z hz
  have hW0 : Module.finrank ℝ W ≠ 0 := by
    intro h
    apply hnonrad z hzne
    apply LinearMap.range_eq_bot.mp
    rw [← polar_range]
    exact Submodule.finrank_eq_zero.mp h
  have hW : Module.finrank ℝ W = 1 := by omega
  let G := Wᗮ
  have hG : Module.finrank ℝ G = 2 := by
    apply Submodule.finrank_add_finrank_orthogonal'
    simp [hW]
  let de : (W × G) ≃ₗ[ℝ] F := W.prodEquivOfIsCompl G W.isCompl_orthogonal
  let eW : W ≃ₗ[ℝ] ℝ := LinearEquiv.ofFinrankEq _ _ (by simp [hW])
  let e : F ≃ₗ[ℝ] (ℝ × G) :=
    de.symm.trans (LinearEquiv.prodCongr eW (LinearEquiv.refl ℝ G))
  have hde (w : W) : de (w, 0) = (w : F) := by
    change (w : F) + ((0 : G) : F) = (w : F)
    simp
  have hout (w : F) (hw : w ∈ W) : (e w).2 = 0 := by
    have he := de.symm_apply_apply ((⟨w, hw⟩ : W), (0 : G))
    rw [hde] at he
    change (de.symm w).2 = 0
    rw [he]
  let I : U →ₗ[ℝ] E := U.subtype
  let π₁ := (LinearMap.fst ℝ ℝ G).comp e.toLinearMap
  let π₂ := (LinearMap.snd ℝ ℝ G).comp e.toLinearMap
  let C := (π₁.compQuadraticMap Q).comp I
  let P := (π₂.compQuadraticMap Q).comp I
  let ℓ := π₁.comp (D.comp I)
  let f := e.toLinearMap.compQuadraticMap Q
  have hf : Continuous f := continuous_quadratic f
  have hfs : Function.Surjective f := e.surjective.comp hQ
  have hdecomp (x : E) : ∃ (u : U) (t : ℝ), I u + t • z = x :=
    exists_orthogonal_add_smul z x
  have hDz : D z = 0 := polar_self_zero Q hz
  have hchart (u : U) (t : ℝ) : f (I u + t • z) = (C u + t * ℓ u, P u) := by
    change e (Q ((u : E) + t • z)) = _
    rw [quadratic_add_smul_of_zero Q hz, map_add, map_smul]
    refine Prod.ext rfl ?_
    change (e (Q (u : E))).2 + t • (e (D u)).2 = (e (Q (u : E))).2
    rw [hout _ ⟨(u : E), rfl⟩, smul_zero, add_zero]
  have hP : Function.Surjective P := by
    intro y
    obtain ⟨x, hx⟩ := hfs (0, y)
    obtain ⟨u, t, hu⟩ := hdecomp x
    exact ⟨u, congrArg Prod.snd ((hchart u t).symm.trans ((congrArg f hu).trans hx))⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u : U, ℓ u ≠ 0 := by
    by_contra! hh
    have hD0 : D = 0 := by
      apply LinearMap.ext
      intro x
      obtain ⟨u, t, hu⟩ := hdecomp x
      change D x = 0
      rw [← hu, map_add, map_smul, hDz, smul_zero, add_zero]
      apply e.injective
      rw [map_zero]
      exact Prod.ext (hh u) (hout _ ⟨I u, rfl⟩)
    apply hW0
    change Module.finrank ℝ D.range = 0
    rw [hD0, LinearMap.range_zero]
    simp
  let n := (ℓ u₀)⁻¹ • u₀
  have hn : ℓ n = 1 := by simp [n, hu₀]
  have hrad (v : U) (hv : ℓ v ≠ 0) (hvP : P v = 0) : P.polarBilin v = 0 := by
    let t := -C v / ℓ v
    let x := I v + t • z
    have hfx : f x = 0 := by
      change f (I v + t • z) = 0
      rw [hchart, hvP]
      have ht : C v + t * ℓ v = 0 := by dsimp [t]; rw [div_mul_cancel₀ _ hv, add_neg_cancel]
      exact Prod.ext ht rfl
    have hx : Q x = 0 := by
      apply e.injective
      change f x = e 0
      rw [hfx, map_zero]
    have hvD : D (I v) ≠ 0 := by
      intro he
      apply hv
      change (e (D (I v))).1 = 0
      rw [he, map_zero]
      rfl
    have hzx : Q.polarBilin x z = D (I v) := by
      rw [polar_swap Q x z]
      change D (I v + t • z) = D (I v)
      rw [map_add, map_smul, hDz, smul_zero, add_zero]
    let S := (Q.polarBilin x).range
    have hS : Module.finrank ℝ S ≤ 1 := by
      change Module.finrank ℝ (Q.polarBilin x).range ≤ 1
      rw [polar_range]
      exact hsmall x hx
    have hWspan : ℝ ∙ (D (I v)) = W :=
      Submodule.eq_of_le_of_finrank_le
        ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨I v, rfl⟩)
        (by rw [hW, finrank_span_singleton hvD])
    have hSspan : ℝ ∙ (D (I v)) = S :=
      Submodule.eq_of_le_of_finrank_le
        ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨z, hzx⟩)
        (by rw [finrank_span_singleton hvD]; exact hS)
    have hSW : S = W := hSspan.symm.trans hWspan
    apply LinearMap.ext
    intro u
    have hkill : π₂ (Q.polarBilin x (I u)) = 0 := by
      apply hout
      rw [← hSW]
      exact ⟨I u, rfl⟩
    have hkill' : π₂ (D (I u)) = 0 := hout _ ⟨I u, rfl⟩
    have heq : π₂ (Q.polarBilin x (I u)) = π₂ (Q.polarBilin (I v) (I u)) := by
      change π₂ (Q.polarBilin (I v + t • z) (I u)) = _
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      change π₂ (Q.polarBilin (I v) (I u)) + t • π₂ (D (I u)) = _
      rw [hkill', smul_zero, add_zero]
    change P.polarBilin v u = 0
    have hPu : P.polarBilin v u = π₂ (Q.polarBilin (I v) (I u)) := by
      change ((π₂.compQuadraticMap Q).comp I).polarBilin v u = _
      rw [QuadraticMap.polarBilin_comp]
      exact polar_post Q π₂ (I v) (I u)
    rw [hPu, ← heq, hkill]
  have hball : ∃ R : ℝ, (f : E → ℝ × G) '' closedBall 0 R ∈ 𝓝 (0 : ℝ × G) := by
    by_cases h : ∃ v : U, ℓ v ≠ 0 ∧ P v = 0
    · obtain ⟨v, hv, hvP⟩ := h
      exact radical_bounded_at_zero f I z ℓ C P hP hU hG hchart hv hvP (hrad v hv hvP)
    · have hzero (v : U) (hvP : P v = 0) : ℓ v = 0 :=
        not_ne_iff.mp (fun hv => h ⟨v, hv, hvP⟩)
      apply bounded_at_zero_of_nonzero f
      exact normal_chart_bounded f hf hfs I z ℓ C P hP hU hG hdecomp hchart hn hzero
  obtain ⟨R, hR⟩ := hball
  have hR' : (Q : E → F) '' closedBall 0 R ∈ 𝓝 (0 : F) := by
    apply bounded_local_pullback Q e 0
    rw [map_zero]
    change (f : E → ℝ × G) '' closedBall 0 R ∈ 𝓝 (0 : ℝ × G)
    exact hR
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hR'
  exact ⟨ε, max R 0, hε, le_max_right _ _,
    hsub.trans (image_mono (closedBall_subset_closedBall (le_max_left _ _)))⟩
