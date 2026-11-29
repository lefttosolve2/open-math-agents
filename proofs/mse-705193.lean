import OMAStatements.S_mse_705193

/-!
# Disproof of mse-705193: No smooth complete vector field on R^2 has all orbits dense

We prove that no smooth complete vector field `V` on `R x R` with flow `Phi` can have every
orbit dense in `R x R`.

Outline of the proof:
1. Using Gronwall's inequality on compact balls (via Lipschitz continuity of `V`), each time-`t`
   flow map `Phi t` is continuous.
2. Any bounded, nonempty, positively invariant set `S` forces a contradiction: `K = closure S` is
   compact and positively invariant, so the nested intersection of `Phi n '' K` contains a point
   whose entire two-sided orbit stays inside `K`, contradicting density.
3. Normalizing by translation, coordinate swap, and reflections/time reversal, we arrange
   `(V (0, 0)).1 > 0` and find a first positive return time `t1 > 0` where the orbit `gamma` of
   `(0, 0)` crosses the vertical transversal segment `{0} x [-delta, delta]` at `(0, y1)` with
   `y1 > 0`.
4. Closing `gamma([0, t1])` by the straight vertical segment from `(0, y1)` back to `(0, 0)` gives
   a piecewise-smooth closed loop `C`. Its complex-analytic winding number `wind z` is
   integer-valued, locally constant on `R^2 \ C`, vanishes for large `||z||`, and jumps by `+1`
   from `k_neg` to `k_pos = k_neg + 1` crossing the open vertical segment from left to right.
5. Convex half-disk arguments at both endpoints show that `wind(gamma(-eps)) = k_neg` and
   `wind(gamma(t1 + eps)) = k_pos` for small `eps > 0`. Hence if `k_pos > 0`, the bounded
   nonempty open set `{z notin C | k_pos <= wind z}` is positively invariant under `Phi`; if
   `k_pos <= 0`, then `k_neg < 0` and `{z notin C | wind z <= k_neg}` is positively invariant
   under the reversed flow `t |-> Phi (-t)`. Either case contradicts density.
-/

open Set Filter Topology

namespace MSE705193

/-! ### Helpers: embedding `ℝ × ℝ` into `ℂ`, derivatives, topology -/

noncomputable def toCLM : (ℝ × ℝ) →L[ℝ] ℂ :=
  ContinuousLinearMap.coprod
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : ℂ))
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I)

def toC (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩

lemma toCLM_apply (p : ℝ × ℝ) : toCLM p = toC p := by
  apply Complex.ext <;> simp [toCLM, toC]

lemma toC_sub (p q : ℝ × ℝ) : toC (p - q) = toC p - toC q := by
  apply Complex.ext <;> simp [toC]

lemma toC_injective : Function.Injective toC := by
  intro p q h
  exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)

lemma norm_le_norm_toC (p : ℝ × ℝ) : ‖p‖ ≤ ‖toC p‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (Complex.abs_re_le_norm (toC p)) (Complex.abs_im_le_norm (toC p))

lemma norm_toC_le (p : ℝ × ℝ) : ‖toC p‖ ≤ 2 * ‖p‖ := by
  have h1 : toC p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [toC]
  rw [h1]
  calc ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖
      ≤ ‖(p.1 : ℂ)‖ + ‖(p.2 : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |p.1| + |p.2| := by simp
    _ ≤ ‖p‖ + ‖p‖ := add_le_add (norm_fst_le p) (norm_snd_le p)
    _ = 2 * ‖p‖ := by ring

lemma hasDerivAt_fst {f : ℝ → ℝ × ℝ} {f' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun τ => (f τ).1) f'.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

lemma hasDerivAt_snd {f : ℝ → ℝ × ℝ} {f' : ℝ × ℝ} {t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun τ => (f τ).2) f'.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

lemma dense_image_homeomorph {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) {s : Set α} (hs : Dense s) : Dense (e '' s) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨y, hy⟩
  obtain ⟨x, hxU, hxs⟩ := hs.inter_open_nonempty (e ⁻¹' U) (hU.preimage e.continuous)
    ⟨e.symm y, by simpa using hy⟩
  exact ⟨e x, hxU, ⟨x, hxs, rfl⟩⟩

lemma nhdsWithin_Ico_neBot {a b : ℝ} (hab : a < b) : (nhdsWithin b (Set.Ico a b)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (closure_Ico (ne_of_lt hab) ▸ ⟨le_of_lt hab, le_rfl⟩)

lemma exists_slope_eq_deriv {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hderiv : ∀ t, HasDerivAt f (f' t) t) :
    ∃ c ∈ Set.Ioo a b, f' c = (f b - f a) / (b - a) := by
  have hcont : ContinuousOn f (Set.Icc a b) :=
    (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
  exact exists_hasDerivAt_eq_slope f f' hab hcont (fun t _ => hderiv t)

lemma eventually_sign_of_hasDerivAt_pos {f : ℝ → ℝ} {t₀ d : ℝ}
    (hd : HasDerivAt f d t₀) (hf0 : f t₀ = 0) (hdpos : 0 < d) :
    ∃ ε > 0, (∀ t ∈ Set.Ico (t₀ - ε) t₀, f t < 0) ∧ (∀ t ∈ Set.Ioc t₀ (t₀ + ε), 0 < f t) := by
  have htend : Tendsto (slope f t₀) (nhdsWithin t₀ {t₀}ᶜ) (nhds d) :=
    hasDerivAt_iff_tendsto_slope.mp hd
  have hev := htend.eventually (Ioi_mem_nhds hdpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hrpos, hr⟩ := hev
  refine ⟨r / 2, half_pos hrpos, ?_, ?_⟩
  · intro t ht
    have hq : 0 < slope f t₀ t := hr (by
      rw [Real.dist_eq, abs_of_neg (by linarith [ht.2])]; linarith [ht.1]) (ne_of_lt ht.2)
    rw [slope_def_field, hf0, sub_zero] at hq
    by_contra hge; push Not at hge
    have hle : f t / (t - t₀) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hge (by linarith [ht.2])
    linarith
  · intro t ht
    have hq : 0 < slope f t₀ t := hr (by
      rw [Real.dist_eq, abs_of_pos (by linarith [ht.1])]; linarith [ht.2]) (ne_of_gt ht.1)
    rw [slope_def_field, hf0, sub_zero] at hq
    exact (div_pos_iff_of_pos_right (by linarith [ht.1])).mp hq

/-! ### Section 1: Flow continuity via Gronwall -/

structure DenseFlow (V : (ℝ × ℝ) → (ℝ × ℝ)) (Φ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) : Prop where
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V
  zero : ∀ x, Φ 0 x = x
  add : ∀ s t x, Φ (s + t) x = Φ s (Φ t x)
  deriv : ∀ x t, HasDerivAt (fun τ => Φ τ x) (V (Φ t x)) t
  dense : ∀ x, Dense (Set.range (fun t => Φ t x))

lemma DenseFlow.continuous_orbit {V Φ} (h : DenseFlow V Φ) (x : ℝ × ℝ) :
    Continuous (fun t => Φ t x) :=
  continuous_iff_continuousAt.mpr fun t => (h.deriv x t).continuousAt

lemma DenseFlow.lip_on_closedBall {V Φ} (h : DenseFlow V Φ) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ Metric.closedBall (0 : ℝ × ℝ) R,
      ∀ q ∈ Metric.closedBall (0 : ℝ × ℝ) R, ‖V p - V q‖ ≤ K * ‖p - q‖ := by
  have h1 : ContDiff ℝ 1 V := h.smooth.of_le (by simp)
  have hcont : Continuous (fderiv ℝ V) := h1.continuous_fderiv (by norm_num)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun p hp q hq => ?_⟩
  exact (convex_closedBall (0 : ℝ × ℝ) R).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => h1.differentiable (by norm_num) x)
    (fun x hx => (hC x hx).trans (le_max_left _ _)) hq hp

lemma DenseFlow.continuousAt_nonneg {V Φ} (h : DenseFlow V Φ) {T : ℝ} (hT : 0 ≤ T)
    (x₀ : ℝ × ℝ) : ContinuousAt (Φ T) x₀ := by
  obtain ⟨R₀, hR₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (h.continuous_orbit x₀).continuousOn
  set R : ℝ := max R₀ 0 + 2
  obtain ⟨K, hK0, hK⟩ := h.lip_on_closedBall R
  rw [Metric.continuousAt_iff]
  intro ε hε
  set E : ℝ := Real.exp (K * T)
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg hK0 hT)
  have hEpos : 0 < E := by linarith
  set δ : ℝ := min (1 / (2 * E)) (ε / (2 * E))
  have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδpos, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hgron_step : ∀ {b : ℝ}, 0 ≤ b → b ≤ T →
      (∀ t ∈ Set.Ico 0 b, ‖Φ t y - Φ t x₀‖ ≤ 1) →
      ‖Φ b y - Φ b x₀‖ ≤ δ * Real.exp (K * b) := by
    intro b hb0 hbT hle1
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := fun t => Φ t y - Φ t x₀) (f' := fun t => V (Φ t y) - V (Φ t x₀))
      (δ := δ) (K := K) (ε := 0) (a := 0) (b := b)
      ((h.continuous_orbit y).sub (h.continuous_orbit x₀)).continuousOn
      (fun t _ => ((h.deriv y t).sub (h.deriv x₀ t)).hasDerivWithinAt)
      (by rw [h.zero, h.zero]; exact le_of_lt hy)
      (fun t ht => by
        have htT : t ∈ Set.Icc 0 T := ⟨ht.1, (le_of_lt ht.2).trans hbT⟩
        have hxB : Φ t x₀ ∈ Metric.closedBall (0 : ℝ × ℝ) R := by
          rw [Metric.mem_closedBall, dist_zero_right]
          linarith [hR₀ t htT, le_max_left R₀ 0]
        have hyB : Φ t y ∈ Metric.closedBall (0 : ℝ × ℝ) R := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have h1 := hR₀ t htT
          have h2 := hle1 t ht
          calc ‖Φ t y‖ = ‖(Φ t y - Φ t x₀) + Φ t x₀‖ := by abel_nf
            _ ≤ ‖Φ t y - Φ t x₀‖ + ‖Φ t x₀‖ := norm_add_le _ _
            _ ≤ 1 + R₀ := by linarith
            _ ≤ R := by linarith [le_max_left R₀ 0]
        simpa using hK _ hyB _ hxB)
      b ⟨hb0, le_rfl⟩
    simpa [sub_zero, gronwallBound_ε0] using hgron
  have hstay : ∀ t ∈ Set.Icc 0 T, ‖Φ t y - Φ t x₀‖ < 1 := by
    by_contra hnot
    push Not at hnot
    set B : Set ℝ := {t ∈ Set.Icc 0 T | 1 ≤ ‖Φ t y - Φ t x₀‖}
    have hBclosed : IsClosed B :=
      isClosed_Icc.inter (isClosed_le continuous_const
        ((h.continuous_orbit y).sub (h.continuous_orbit x₀)).norm)
    have hBcomp : IsCompact B := isCompact_Icc.of_isClosed_subset hBclosed (fun _ ht => ht.1)
    set tstar : ℝ := sInf B
    have htstar_mem : tstar ∈ B := hBcomp.sInf_mem hnot
    have hle1 : ∀ t ∈ Set.Ico 0 tstar, ‖Φ t y - Φ t x₀‖ ≤ 1 := by
      intro t ht
      by_contra hgt
      push Not at hgt
      have := csInf_le hBcomp.bddBelow ⟨⟨ht.1, (le_of_lt ht.2).trans htstar_mem.1.2⟩, le_of_lt hgt⟩
      linarith [ht.2]
    have hb := hgron_step htstar_mem.1.1 htstar_mem.1.2 hle1
    have hExp : Real.exp (K * tstar) ≤ E :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htstar_mem.1.2 hK0)
    have hlt1 : δ * Real.exp (K * tstar) < 1 := by
      calc δ * Real.exp (K * tstar) ≤ (1 / (2 * E)) * E := by
            gcongr; exact min_le_left _ _
        _ = 1 / 2 := by field_simp
        _ < 1 := by norm_num
    linarith [htstar_mem.2]
  have hfinal := hgron_step hT le_rfl (fun t ht => le_of_lt (hstay t ⟨ht.1, le_of_lt ht.2⟩))
  calc ‖Φ T y - Φ T x₀‖ ≤ δ * E := hfinal
    _ ≤ (ε / (2 * E)) * E := by gcongr; exact min_le_right _ _
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

lemma DenseFlow.reverse {V Φ} (h : DenseFlow V Φ) :
    DenseFlow (fun x => -V x) (fun t x => Φ (-t) x) where
  smooth := h.smooth.neg
  zero x := by simp [h.zero]
  add s t x := by rw [neg_add, h.add]
  deriv x t := by
    have h1 := (h.deriv x (-t)).scomp t (hasDerivAt_neg t)
    simpa [Function.comp_def] using h1
  dense x := by
    have heq : Set.range (fun t => Φ (-t) x) = Set.range (fun t => Φ t x) := by
      ext y; constructor
      · rintro ⟨t, rfl⟩; exact ⟨-t, rfl⟩
      · rintro ⟨t, rfl⟩; exact ⟨-t, by simp⟩
    rw [heq]; exact h.dense x

lemma DenseFlow.continuous_flow {V Φ} (h : DenseFlow V Φ) (t : ℝ) : Continuous (Φ t) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rcases le_or_gt 0 t with ht | ht
  · exact h.continuousAt_nonneg ht x₀
  · simpa using h.reverse.continuousAt_nonneg (show 0 ≤ -t by linarith) x₀

/-! ### Section 2: Positively invariant bounded nonempty set contradicts dense orbits -/

lemma DenseFlow.no_pos_invariant_bounded {V Φ} (h : DenseFlow V Φ)
    (S : Set (ℝ × ℝ)) (hSne : S.Nonempty) (hSbdd : Bornology.IsBounded S)
    (hSinv : ∀ z ∈ S, ∀ t : ℝ, 0 ≤ t → Φ t z ∈ S) : False := by
  set K : Set (ℝ × ℝ) := closure S
  have hKne : K.Nonempty := hSne.mono subset_closure
  have hKcomp : IsCompact K := hSbdd.isCompact_closure
  have hKinv : ∀ t : ℝ, 0 ≤ t → Φ t '' K ⊆ K := by
    intro t ht
    calc Φ t '' closure S ⊆ closure (Φ t '' S) :=
          image_closure_subset_closure_image (h.continuous_flow t)
      _ ⊆ closure S := closure_mono (by rintro _ ⟨z, hz, rfl⟩; exact hSinv z hz t ht)
  set A : ℕ → Set (ℝ × ℝ) := fun n => Φ (n : ℝ) '' K
  have hAanti : ∀ n : ℕ, A (n + 1) ⊆ A n := by
    intro n
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨Φ 1 w, hKinv 1 (by norm_num) ⟨w, hw, rfl⟩, ?_⟩
    rw [← h.add]; push_cast; ring_nf
  have hAne : ∀ n, (A n).Nonempty := fun n => hKne.image _
  have hAcomp : ∀ n, IsCompact (A n) := fun n => hKcomp.image (h.continuous_flow _)
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    A hAanti hAne (hAcomp 0) (fun n => (hAcomp n).isClosed)
  have horb : Set.range (fun t => Φ t z) ⊆ K := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (-t)
    obtain ⟨w, hw, rfl⟩ := Set.mem_iInter.mp hz n
    dsimp only
    rw [← h.add]
    exact hKinv (t + n) (by linarith) ⟨w, hw, rfl⟩
  obtain ⟨R, hR⟩ := hKcomp.isBounded.subset_closedBall (0 : ℝ × ℝ)
  set p : ℝ × ℝ := (max R 0 + 2, 0)
  obtain ⟨q, hqball, hqrange⟩ := (h.dense z).inter_open_nonempty (Metric.ball p 1)
    Metric.isOpen_ball ⟨p, Metric.mem_ball_self zero_lt_one⟩
  have hqK : q ∈ Metric.closedBall (0 : ℝ × ℝ) R := hR (horb hqrange)
  rw [Metric.mem_closedBall, dist_zero_right] at hqK
  rw [Metric.mem_ball, dist_eq_norm] at hqball
  have hq1 : |q.1| ≤ R := (norm_fst_le q).trans hqK
  have hpq1 : |q.1 - (max R 0 + 2)| < 1 := by
    simpa [p, Real.norm_eq_abs] using (norm_fst_le (q - p)).trans_lt hqball
  linarith [(abs_lt.mp hpq1).1, (abs_le.mp hq1).2, le_max_left R 0]

/-! ### Section 3: Piecewise-C^1 winding number -/

section Winding

def segC (y₁ s : ℝ) : ℂ := ⟨0, (1 - s) * y₁⟩

def loopSet (γ : ℝ → ℝ × ℝ) (t₁ y₁ : ℝ) : Set (ℝ × ℝ) :=
  (γ '' Set.Icc 0 t₁) ∪ {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Set.Icc 0 y₁}

noncomputable def Iarc (γ γ' : ℝ → ℝ × ℝ) (t₁ : ℝ) (z : ℝ × ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..t₁, toC (γ' t) / (toC (γ t) - toC z)

noncomputable def Iseg (y₁ : ℝ) (z : ℝ × ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..1, toC (0, -y₁) / (segC y₁ s - toC z)

noncomputable def Iloop (γ γ' : ℝ → ℝ × ℝ) (t₁ y₁ : ℝ) (z : ℝ × ℝ) : ℂ :=
  Iarc γ γ' t₁ z + Iseg y₁ z

noncomputable def wind (γ γ' : ℝ → ℝ × ℝ) (t₁ y₁ : ℝ) (z : ℝ × ℝ) : ℝ :=
  (Iloop γ γ' t₁ y₁ z).im / (2 * Real.pi)

lemma exp_integral_logDeriv {α α' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t, HasDerivAt α (α' t) t) (hcont' : Continuous α')
    (hne : ∀ t ∈ Set.Icc a b, α t ≠ 0) :
    Complex.exp (∫ t in a..b, α' t / α t) = α b / α a := by
  have hcontα : Continuous α := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  set g : ℝ → ℂ := fun t => α' t / α t
  have hcont_g : ContinuousOn g (Set.Icc a b) :=
    hcont'.continuousOn.div hcontα.continuousOn hne
  have hint_ab : IntervalIntegrable g MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le hab]
  have hint_g : ∀ t ∈ Set.Icc a b, IntervalIntegrable g MeasureTheory.volume a t := by
    intro t ht
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ht.1]
    exact hcont_g.mono (Set.Icc_subset_Icc_right ht.2)
  set F : ℝ → ℂ := fun t => α t * Complex.exp (- ∫ u in a..t, g u)
  have hcont_int : ContinuousOn (fun t => ∫ u in a..t, g u) (Set.Icc a b) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' hint_ab
      (Set.uIcc_of_le hab ▸ Set.left_mem_Icc.mpr hab)
    rwa [Set.uIcc_of_le hab] at h1
  have hF_cont : ContinuousOn F (Set.Icc a b) :=
    hcontα.continuousOn.mul (Complex.continuous_exp.comp_continuousOn hcont_int.neg)
  have hcontAt_Ioo : ∀ t ∈ Set.Ioo a b, ContinuousAt g t := fun t ht =>
    hcont'.continuousAt.div hcontα.continuousAt (hne t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
  have hF_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt F 0 t := by
    intro t ht
    have hmem : t ∈ Set.Icc a b := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hmeas_g : StronglyMeasurableAtFilter g (nhds t) MeasureTheory.volume :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hcontAt_Ioo t ht
    have hint_deriv : HasDerivAt (fun u => ∫ s in a..u, g s) (g t) t :=
      intervalIntegral.integral_hasDerivAt_right (hint_g t hmem) hmeas_g (hcontAt_Ioo t ht)
    have hexp_deriv : HasDerivAt (fun u => Complex.exp (- ∫ s in a..u, g s))
        (Complex.exp (- ∫ s in a..t, g s) * (-g t)) t :=
      (Complex.hasDerivAt_exp _).comp t hint_deriv.neg
    have hprod := (hderiv t).mul hexp_deriv
    refine hprod.congr_deriv ?_
    have hαt : α t ≠ 0 := hne t hmem
    simp only [g]
    field_simp [hαt]; ring
  have hFeq : F b = F a := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · have hconst_part : ∀ (L : ℂ →L[ℝ] ℝ), L (F b) = L (F a) := by
        intro L
        by_contra hneL
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => L (F t)) (fun _ => (0 : ℝ)) hlt
          (L.continuous.comp_continuousOn hF_cont)
          (fun t ht => (L.hasFDerivAt.comp_hasDerivAt t (hF_deriv t ht)).congr_deriv (by simp))
        have h0 : (L (F b) - L (F a)) / (b - a) = 0 := hslope.symm
        rw [div_eq_zero_iff] at h0
        rcases h0 with hsub | hba
        · exact hneL (sub_eq_zero.mp hsub)
        · linarith
      exact Complex.ext (hconst_part Complex.reCLM) (hconst_part Complex.imCLM)
  simp only [F, intervalIntegral.integral_same, neg_zero, Complex.exp_zero, mul_one] at hFeq
  have hαa : α a ≠ 0 := hne a (Set.left_mem_Icc.mpr hab)
  rw [eq_div_iff hαa]
  calc Complex.exp (∫ t in a..b, g t) * α a
      = Complex.exp (∫ t in a..b, g t) * (α b * Complex.exp (- ∫ t in a..b, g t)) := by rw [← hFeq]
    _ = α b * (Complex.exp (∫ t in a..b, g t) * Complex.exp (- ∫ t in a..b, g t)) := by ring
    _ = α b * Complex.exp ((∫ t in a..b, g t) + (- ∫ t in a..b, g t)) := by rw [← Complex.exp_add]
    _ = α b := by simp

lemma wind_isInt {γ γ' : ℝ → ℝ × ℝ} {t₁ y₁ : ℝ} (ht₁ : 0 ≤ t₁) (hy₁ : 0 ≤ y₁)
    (hγ0 : γ 0 = (0, 0)) (hγ1 : γ t₁ = (0, y₁))
    (hderiv : ∀ t, HasDerivAt γ (γ' t) t) (hcont' : Continuous γ')
    {z : ℝ × ℝ} (hz : z ∉ loopSet γ t₁ y₁) :
    ∃ k : ℤ, Iloop γ γ' t₁ y₁ z = k * (2 * Real.pi * Complex.I) ∧ wind γ γ' t₁ y₁ z = k := by
  have harc_ne : ∀ t ∈ Set.Icc 0 t₁, toC (γ t) - toC z ≠ 0 := by
    intro t ht heq
    exact hz (Or.inl ⟨t, ht, toC_injective (sub_eq_zero.mp heq)⟩)
  have hseg_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, segC y₁ s - toC z ≠ 0 := by
    intro s hs heq
    have h1 : segC y₁ s = toC z := sub_eq_zero.mp heq
    have hz1 : z.1 = 0 := (congrArg Complex.re h1).symm
    have hz2 : z.2 = (1 - s) * y₁ := (congrArg Complex.im h1).symm
    exact hz (Or.inr ⟨hz1, hz2 ▸ ⟨mul_nonneg (by linarith [hs.2]) hy₁, by nlinarith [hs.1, hy₁]⟩⟩)
  have hderivC : ∀ t, HasDerivAt (fun u => toC (γ u) - toC z) (toC (γ' t)) t := by
    intro t
    have h1 : HasDerivAt (fun u => toCLM (γ u) - toC z) (toCLM (γ' t)) t :=
      (toCLM.hasFDerivAt.comp_hasDerivAt t (hderiv t)).sub_const (toC z)
    have hfn : (fun u => toCLM (γ u) - toC z) = fun u => toC (γ u) - toC z := by
      ext u; simp [toCLM_apply]
    rw [hfn, toCLM_apply] at h1
    exact h1
  have hcont'C : Continuous (fun t => toC (γ' t)) := by
    have : (fun t => toC (γ' t)) = fun t => toCLM (γ' t) := by ext t; simp [toCLM_apply]
    rw [this]; exact toCLM.continuous.comp hcont'
  have hexp1 : Complex.exp (Iarc γ γ' t₁ z) = (toC (0, y₁) - toC z) / (toC (0, 0) - toC z) := by
    have := exp_integral_logDeriv ht₁ hderivC hcont'C harc_ne
    simpa [Iarc, hγ0, hγ1] using this
  have hseg_deriv : ∀ s, HasDerivAt (fun u => segC y₁ u - toC z) (toC (0, -y₁)) s := by
    intro s
    have h2 : HasDerivAt (fun u : ℝ => ((0 : ℝ), (1 - u) * y₁)) (0, -y₁) s := by
      refine (hasDerivAt_const s (0 : ℝ)).prodMk ?_
      have := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const y₁
      simpa using this
    have h1 : HasDerivAt (fun u => toCLM (0, (1 - u) * y₁) - toC z) (toCLM (0, -y₁)) s :=
      (toCLM.hasFDerivAt.comp_hasDerivAt s h2).sub_const (toC z)
    have hfn : (fun u => toCLM (0, (1 - u) * y₁) - toC z) = fun u => segC y₁ u - toC z := by
      ext u; simp [toCLM_apply, toC, segC]
    rw [hfn, toCLM_apply] at h1
    exact h1
  have hexp2 : Complex.exp (Iseg y₁ z) = (toC (0, 0) - toC z) / (toC (0, y₁) - toC z) := by
    have := exp_integral_logDeriv (by norm_num : (0 : ℝ) ≤ 1) hseg_deriv continuous_const hseg_ne
    have h0 : segC y₁ 0 = toC (0, y₁) := by apply Complex.ext <;> simp [segC, toC]
    have h1 : segC y₁ 1 = toC (0, 0) := by apply Complex.ext <;> simp [segC, toC]
    simpa [Iseg, h0, h1] using this
  have hprod : Complex.exp (Iloop γ γ' t₁ y₁ z) = 1 := by
    rw [Iloop, Complex.exp_add, hexp1, hexp2]
    have ha : toC (0, 0) - toC z ≠ 0 := by simpa [hγ0] using harc_ne 0 ⟨le_rfl, ht₁⟩
    have hb : toC (0, y₁) - toC z ≠ 0 := by simpa [hγ1] using harc_ne t₁ ⟨ht₁, le_rfl⟩
    field_simp [ha, hb]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hprod
  refine ⟨k, hk, ?_⟩
  rw [wind, hk]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  simp [Complex.mul_im, hpi]

lemma continuousAt_Iarc {γ γ' : ℝ → ℝ × ℝ} {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (hderiv : ∀ t, HasDerivAt γ (γ' t) t) (hcont' : Continuous γ')
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∉ γ '' Set.Icc 0 t₁) :
    ContinuousAt (Iarc γ γ' t₁) z₀ := by
  have hcontγ : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hclosed : IsClosed (γ '' Set.Icc 0 t₁) := (isCompact_Icc.image hcontγ).isClosed
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl z₀ hz₀
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t₁)).exists_bound_of_continuousOn
    (toCLM.continuous.comp hcont').continuousOn
  set M₀ : ℝ := max M 0
  rw [Metric.continuousAt_iff]
  intro ε hε
  set C : ℝ := (2 * M₀ * t₁) / ((r / 2) ^ 2) + 1
  have hCpos : 0 < C := by positivity
  refine ⟨min (r / 2) (ε / C), lt_min (by linarith) (div_pos hε hCpos), fun z hz => ?_⟩
  rw [dist_eq_norm] at hz ⊢
  have hzr : ‖z - z₀‖ < r / 2 := hz.trans_le (min_le_left _ _)
  have hne : ∀ (w : ℝ × ℝ), ‖w - z₀‖ < r / 2 → ∀ t ∈ Set.Icc 0 t₁, r / 2 ≤ ‖toC (γ t) - toC w‖ := by
    intro w hw t ht
    have hdist : r ≤ ‖γ t - z₀‖ := by
      by_contra hlt; push Not at hlt
      exact hrball (by rwa [Metric.mem_ball, dist_eq_norm]) ⟨t, ht, rfl⟩
    have htri : r / 2 ≤ ‖γ t - w‖ := by
      have : ‖γ t - z₀‖ ≤ ‖γ t - w‖ + ‖w - z₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (γ t - w) (w - z₀)
      linarith
    calc r / 2 ≤ ‖γ t - w‖ := htri
      _ ≤ ‖toC (γ t - w)‖ := norm_le_norm_toC _
      _ = ‖toC (γ t) - toC w‖ := by rw [toC_sub]
  have hcont_toC : Continuous (fun t => toC (γ t)) := by
    have : (fun t => toC (γ t)) = fun t => toCLM (γ t) := by ext t; simp [toCLM_apply]
    rw [this]; exact toCLM.continuous.comp hcontγ
  have hcont_toC' : Continuous (fun t => toC (γ' t)) := by
    have : (fun t => toC (γ' t)) = fun t => toCLM (γ' t) := by ext t; simp [toCLM_apply]
    rw [this]; exact toCLM.continuous.comp hcont'
  have hint_w : ∀ w : ℝ × ℝ, ‖w - z₀‖ < r / 2 →
      IntervalIntegrable (fun t => toC (γ' t) / (toC (γ t) - toC w)) MeasureTheory.volume 0 t₁ := by
    intro w hw
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ht₁]
    exact hcont_toC'.continuousOn.div (hcont_toC.continuousOn.sub continuousOn_const)
      (fun t ht => norm_pos_iff.mp (lt_of_lt_of_le (by linarith) (hne w hw t ht)))
  rw [Iarc, Iarc, ← intervalIntegral.integral_sub (hint_w z hzr) (hint_w z₀ (by simp [hrpos]))]
  have hbound : ∀ t ∈ Set.uIoc 0 t₁,
      ‖toC (γ' t) / (toC (γ t) - toC z) - toC (γ' t) / (toC (γ t) - toC z₀)‖ ≤
      (2 * M₀ / (r / 2) ^ 2) * ‖z - z₀‖ := by
    intro t ht
    rw [Set.uIoc_of_le ht₁] at ht
    have htIcc : t ∈ Set.Icc 0 t₁ := ⟨le_of_lt ht.1, ht.2⟩
    have h1 : r / 2 ≤ ‖toC (γ t) - toC z‖ := hne z hzr t htIcc
    have h2 : r / 2 ≤ ‖toC (γ t) - toC z₀‖ := hne z₀ (by simp [hrpos]) t htIcc
    have ha : toC (γ t) - toC z ≠ 0 := norm_pos_iff.mp (by linarith)
    have hb : toC (γ t) - toC z₀ ≠ 0 := norm_pos_iff.mp (by linarith)
    have hdiff : toC (γ' t) / (toC (γ t) - toC z) - toC (γ' t) / (toC (γ t) - toC z₀) =
        toC (γ' t) * (toC z - toC z₀) / ((toC (γ t) - toC z) * (toC (γ t) - toC z₀)) := by
      field_simp [ha, hb]; ring
    rw [hdiff, norm_div, norm_mul, norm_mul]
    have hM' : ‖toC (γ' t)‖ ≤ M₀ := by
      have := hM t htIcc; rw [Function.comp_apply, toCLM_apply] at this; exact this.trans (le_max_left _ _)
    have hzC : ‖toC z - toC z₀‖ ≤ 2 * ‖z - z₀‖ := by rw [← toC_sub]; exact norm_toC_le _
    have hden : (r / 2) ^ 2 ≤ ‖toC (γ t) - toC z‖ * ‖toC (γ t) - toC z₀‖ := by
      rw [sq]; exact mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
    calc ‖toC (γ' t)‖ * ‖toC z - toC z₀‖ / (‖toC (γ t) - toC z‖ * ‖toC (γ t) - toC z₀‖)
        ≤ (M₀ * (2 * ‖z - z₀‖)) / (r / 2) ^ 2 := by gcongr
      _ = (2 * M₀ / (r / 2) ^ 2) * ‖z - z₀‖ := by ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [sub_zero, abs_of_nonneg ht₁] at hint_le
  calc ‖∫ t in (0 : ℝ)..t₁, (toC (γ' t) / (toC (γ t) - toC z) -
          toC (γ' t) / (toC (γ t) - toC z₀))‖
      ≤ (2 * M₀ / (r / 2) ^ 2) * ‖z - z₀‖ * t₁ := hint_le
    _ = ((2 * M₀ * t₁) / (r / 2) ^ 2) * ‖z - z₀‖ := by ring
    _ ≤ C * ‖z - z₀‖ := by gcongr; linarith
    _ < C * (ε / C) := by gcongr; exact hz.trans_le (min_le_right _ _)
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hCpos)

lemma continuousAt_Iseg {y₁ : ℝ} (hy₁ : 0 ≤ y₁) {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∉ {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Set.Icc 0 y₁}) :
    ContinuousAt (Iseg y₁) z₀ := by
  have hseg_eq : (fun s => ((0 : ℝ), (1 - s) * y₁)) '' Set.Icc (0 : ℝ) 1 =
      {p : ℝ × ℝ | p.1 = 0 ∧ p.2 ∈ Set.Icc 0 y₁} := by
    ext ⟨a, b⟩; simp only [Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl, rfl⟩
      exact ⟨rfl, mul_nonneg (by linarith) hy₁, by nlinarith⟩
    · rintro ⟨rfl, hb0, hb1⟩
      by_cases hy0 : y₁ = 0
      · subst hy0; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl, by linarith⟩
      · have hypos : 0 < y₁ := lt_of_le_of_ne hy₁ (Ne.symm hy0)
        refine ⟨1 - b / y₁, ⟨?_, ?_⟩, rfl, ?_⟩
        · rw [sub_nonneg, div_le_one hypos]; exact hb1
        · linarith [div_nonneg hb0 hy₁]
        · field_simp [hy0]; ring
  have hIseg_eq : Iseg y₁ = Iarc (fun s => (0, (1 - s) * y₁)) (fun _ => (0, -y₁)) 1 := by
    ext z; simp [Iseg, Iarc, segC, toC]
  rw [hIseg_eq]
  refine continuousAt_Iarc (by norm_num : (0 : ℝ) ≤ 1) ?_ continuous_const (by rwa [hseg_eq])
  intro s
  refine (hasDerivAt_const s (0 : ℝ)).prodMk ?_
  have := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const y₁
  simpa using this

lemma wind_locally_constant {γ γ' : ℝ → ℝ × ℝ} {t₁ y₁ : ℝ} (ht₁ : 0 ≤ t₁) (hy₁ : 0 ≤ y₁)
    (hγ0 : γ 0 = (0, 0)) (hγ1 : γ t₁ = (0, y₁))
    (hderiv : ∀ t, HasDerivAt γ (γ' t) t) (hcont' : Continuous γ')
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∉ loopSet γ t₁ y₁) :
    ∃ r > 0, ∀ z ∈ Metric.ball z₀ r, z ∉ loopSet γ t₁ y₁ ∧ wind γ γ' t₁ y₁ z = wind γ γ' t₁ y₁ z₀ := by
  have hcontγ : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hclosed_loop : IsClosed (loopSet γ t₁ y₁) :=
    (isCompact_Icc.image hcontγ).isClosed.union
      ((isClosed_eq continuous_fst continuous_const).inter
        (isClosed_Icc.preimage continuous_snd))
  obtain ⟨r₁, hr₁pos, hr₁⟩ := Metric.isOpen_iff.mp hclosed_loop.isOpen_compl z₀ hz₀
  have hcont_wind : ContinuousAt (wind γ γ' t₁ y₁) z₀ := by
    have hc1 := continuousAt_Iarc ht₁ hderiv hcont' (fun h => hz₀ (Or.inl h))
    have hc2 := continuousAt_Iseg hy₁ (fun h => hz₀ (Or.inr h))
    exact (Complex.continuous_im.continuousAt.comp (hc1.add hc2)).div_const (2 * Real.pi)
  obtain ⟨r₂, hr₂pos, hr₂⟩ := Metric.continuousAt_iff.mp hcont_wind (1 / 2) (by norm_num)
  refine ⟨min r₁ r₂, lt_min hr₁pos hr₂pos, fun z hz => ?_⟩
  have hz_not : z ∉ loopSet γ t₁ y₁ := hr₁ (Metric.ball_subset_ball (min_le_left _ _) hz)
  refine ⟨hz_not, ?_⟩
  have hclose : |wind γ γ' t₁ y₁ z - wind γ γ' t₁ y₁ z₀| < 1 / 2 := by
    simpa [Real.dist_eq] using hr₂ (Metric.ball_subset_ball (min_le_right _ _) hz)
  obtain ⟨k, _, hk⟩ := wind_isInt ht₁ hy₁ hγ0 hγ1 hderiv hcont' hz_not
  obtain ⟨k₀, _, hk₀⟩ := wind_isInt ht₁ hy₁ hγ0 hγ1 hderiv hcont' hz₀
  rw [hk, hk₀] at hclose ⊢
  have h1 : (k : ℝ) - (k₀ : ℝ) < 1 := by linarith [(abs_lt.mp hclose).2]
  have h2 : -(1 : ℝ) < (k : ℝ) - (k₀ : ℝ) := by linarith [(abs_lt.mp hclose).1]
  have h1Z : k - k₀ < 1 := by exact_mod_cast h1
  have h2Z : -1 < k - k₀ := by exact_mod_cast h2
  have heq : k = k₀ := by omega
  rw [heq]

lemma wind_eq_zero_of_large {γ γ' : ℝ → ℝ × ℝ} {t₁ y₁ : ℝ} (ht₁ : 0 ≤ t₁) (hy₁ : 0 ≤ y₁)
    (hγ0 : γ 0 = (0, 0)) (hγ1 : γ t₁ = (0, y₁))
    (hderiv : ∀ t, HasDerivAt γ (γ' t) t) (hcont' : Continuous γ') :
    ∃ R > 0, ∀ z : ℝ × ℝ, R < ‖z‖ → z ∉ loopSet γ t₁ y₁ ∧ wind γ γ' t₁ y₁ z = 0 := by
  have hcontγ : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  obtain ⟨R₁, hR₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t₁)).exists_bound_of_continuousOn hcontγ.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t₁)).exists_bound_of_continuousOn
    (toCLM.continuous.comp hcont').continuousOn
  set R₀ : ℝ := max (max R₁ 0) y₁
  set M₀ : ℝ := max M 0
  set R : ℝ := R₀ + M₀ * t₁ + y₁ + 1
  have hRpos : 0 < R := by positivity
  refine ⟨R, hRpos, fun z hz => ?_⟩
  have hz_not : z ∉ loopSet γ t₁ y₁ := by
    rintro (⟨t, ht, rfl⟩ | ⟨hz1, hz2⟩)
    · have := hR₁ t ht
      have : R₁ ≤ R₀ := (le_max_left R₁ 0).trans (le_max_left _ _)
      linarith [mul_nonneg (show 0 ≤ M₀ by positivity) ht₁]
    · have : ‖z‖ ≤ y₁ := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, hz1, abs_zero, abs_of_nonneg hz2.1]
        exact max_le hy₁ hz2.2
      have : y₁ ≤ R₀ := le_max_right _ _
      linarith [mul_nonneg (show 0 ≤ M₀ by positivity) ht₁]
  refine ⟨hz_not, ?_⟩
  set D : ℝ := M₀ * t₁ + y₁ + 1
  have hDpos : 0 < D := by positivity
  have hden : ∀ p : ℝ × ℝ, ‖p‖ ≤ R₀ → D < ‖toC p - toC z‖ := by
    intro p hp
    have h1 : ‖z‖ - ‖p‖ ≤ ‖p - z‖ := by
      have := norm_sub_norm_le z p; rw [norm_sub_rev] at this; exact this
    calc D < ‖z‖ - R₀ := by linarith
      _ ≤ ‖z‖ - ‖p‖ := by linarith
      _ ≤ ‖p - z‖ := h1
      _ ≤ ‖toC (p - z)‖ := norm_le_norm_toC _
      _ = ‖toC p - toC z‖ := by rw [toC_sub]
  have hnorm1 : ‖Iarc γ γ' t₁ z‖ ≤ M₀ * t₁ / D := by
    have hb : ∀ t ∈ Set.uIoc 0 t₁, ‖toC (γ' t) / (toC (γ t) - toC z)‖ ≤ M₀ / D := by
      intro t ht
      rw [Set.uIoc_of_le ht₁] at ht
      have htIcc : t ∈ Set.Icc 0 t₁ := ⟨le_of_lt ht.1, ht.2⟩
      rw [norm_div]
      have hM' : ‖toC (γ' t)‖ ≤ M₀ := by
        have := hM t htIcc; rw [Function.comp_apply, toCLM_apply] at this; exact this.trans (le_max_left _ _)
      have hp : ‖γ t‖ ≤ R₀ := (hR₁ t htIcc).trans ((le_max_left R₁ 0).trans (le_max_left _ _))
      have hd := le_of_lt (hden (γ t) hp)
      gcongr
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [sub_zero, abs_of_nonneg ht₁] at this
    calc ‖Iarc γ γ' t₁ z‖ ≤ M₀ / D * t₁ := this
      _ = M₀ * t₁ / D := by ring
  have hnorm2 : ‖Iseg y₁ z‖ ≤ y₁ / D := by
    have hb : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖toC (0, -y₁) / (segC y₁ s - toC z)‖ ≤ y₁ / D := by
      intro s hs
      rw [Set.uIoc_of_le zero_le_one] at hs
      rw [norm_div]
      have hnum : ‖toC (0, -y₁)‖ = y₁ := by
        have : toC (0, -y₁) = (-y₁ : ℂ) * Complex.I := by apply Complex.ext <;> simp [toC]
        rw [this, norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hy₁]
      have hp : ‖((0 : ℝ), (1 - s) * y₁)‖ ≤ R₀ := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero]
        have h1 : 0 ≤ (1 - s) * y₁ := mul_nonneg (by linarith [hs.2]) hy₁
        have h2 : (1 - s) * y₁ ≤ y₁ := by nlinarith [hs.1, hy₁]
        rw [abs_of_nonneg h1]
        exact (max_le hy₁ h2).trans (le_max_right _ _)
      have hd : D ≤ ‖segC y₁ s - toC z‖ := by
        have := le_of_lt (hden (0, (1 - s) * y₁) hp)
        simpa [segC, toC] using this
      rw [hnum]; gcongr
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    simpa [Iseg] using this
  have htot : ‖Iloop γ γ' t₁ y₁ z‖ < 1 := by
    calc ‖Iloop γ γ' t₁ y₁ z‖ ≤ ‖Iarc γ γ' t₁ z‖ + ‖Iseg y₁ z‖ := norm_add_le _ _
      _ ≤ M₀ * t₁ / D + y₁ / D := add_le_add hnorm1 hnorm2
      _ = (M₀ * t₁ + y₁) / D := by ring
      _ < 1 := by rw [div_lt_one hDpos]; linarith
  obtain ⟨k, _, hk⟩ := wind_isInt ht₁ hy₁ hγ0 hγ1 hderiv hcont' hz_not
  have him_le : |(Iloop γ γ' t₁ y₁ z).im| < 1 := (Complex.abs_im_le_norm _).trans_lt htot
  have hpi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hw : |wind γ γ' t₁ y₁ z| < 1 := by
    rw [wind, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      div_lt_one (by positivity)]
    linarith
  rw [hk] at hw ⊢
  have h1 : (k : ℝ) < 1 := (abs_lt.mp hw).2
  have h2 : -(1 : ℝ) < (k : ℝ) := (abs_lt.mp hw).1
  have h1Z : k < 1 := by exact_mod_cast h1
  have h2Z : -1 < k := by exact_mod_cast h2
  have : k = 0 := by omega
  simp [this]

lemma Iseg_im_exact {y₁ x y : ℝ} (hx : x ≠ 0) :
    (Iseg y₁ (x, y)).im = Real.arctan ((y₁ - y) / x) + Real.arctan (y / x) := by
  have hint : IntervalIntegrable (fun s : ℝ => toC (0, -y₁) / (segC y₁ s - toC (x, y)))
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · have h1 : (fun s => segC y₁ s - toC (x, y)) = fun s => toCLM (0, (1 - s) * y₁) - toC (x, y) := by
        ext s; simp [toCLM_apply, segC, toC]
      rw [h1]
      exact (toCLM.continuous.comp (continuous_const.prodMk
        ((continuous_const.sub continuous_id).mul continuous_const))).continuousOn.sub
        continuousOn_const
    · intro s _ heq
      have hre := congrArg Complex.re heq
      simp [segC, toC] at hre
      exact hx hre
  have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm Complex.imCLM hint
  have hL : (Iseg y₁ (x, y)).im =
      ∫ s in (0 : ℝ)..1, (toC (0, -y₁) / (segC y₁ s - toC (x, y))).im := by
    simpa [Iseg] using hcomm.symm
  rw [hL]
  have hfun : (fun s : ℝ => (toC (0, -y₁) / (segC y₁ s - toC (x, y))).im) =
      fun s : ℝ => (x * y₁) / (x ^ 2 + ((1 - s) * y₁ - y) ^ 2) := by
    ext s
    have hden : Complex.normSq (segC y₁ s - toC (x, y)) = x ^ 2 + ((1 - s) * y₁ - y) ^ 2 := by
      simp [Complex.normSq_apply, segC, toC]; ring
    rw [Complex.div_im, hden]
    simp [segC, toC]; ring
  rw [hfun]
  set F : ℝ → ℝ := fun s => -Real.arctan (((1 - s) * y₁ - y) / x)
  have hFderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((x * y₁) / (x ^ 2 + ((1 - s) * y₁ - y) ^ 2)) s := by
    intro s _
    have hinner : HasDerivAt (fun u => ((1 - u) * y₁ - y) / x) (-y₁ / x) s := by
      have h1 : HasDerivAt (fun u : ℝ => (1 - u) * y₁ - y) (-y₁) s := by
        have := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const y₁).sub_const y
        simpa using this
      exact h1.div_const x
    have hneg := ((Real.hasDerivAt_arctan (((1 - s) * y₁ - y) / x)).comp s hinner).neg
    refine hneg.congr_deriv ?_
    have hpos : x ^ 2 + ((1 - s) * y₁ - y) ^ 2 ≠ 0 := by
      have : 0 < x ^ 2 := sq_pos_of_ne_zero hx; positivity
    have h1 : 1 + (((1 - s) * y₁ - y) / x) ^ 2 ≠ 0 := by positivity
    field_simp [hx, hpos, h1]
  have hintR : IntervalIntegrable (fun s => (x * y₁) / (x ^ 2 + ((1 - s) * y₁ - y) ^ 2))
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div continuousOn_const (by fun_prop) (fun s _ => ?_)
    have : 0 < x ^ 2 := sq_pos_of_ne_zero hx; positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv hintR]
  simp only [F, sub_self, zero_mul, zero_sub, sub_zero, one_mul, neg_div, Real.arctan_neg]
  ring

lemma wind_on_convex_disj {γ γ' : ℝ → ℝ × ℝ} {t₁ y₁ : ℝ} (ht₁ : 0 ≤ t₁) (hy₁ : 0 ≤ y₁)
    (hγ0 : γ 0 = (0, 0)) (hγ1 : γ t₁ = (0, y₁))
    (hderiv : ∀ t, HasDerivAt γ (γ' t) t) (hcont' : Continuous γ')
    {D : Set (ℝ × ℝ)} (hDopen : IsOpen D) (hDconv : Convex ℝ D)
    (hDdisj : ∀ z ∈ D, z ∉ loopSet γ t₁ y₁)
    {z₀ z₁ : ℝ × ℝ} (hz₀ : z₀ ∈ D) (hz₁ : z₁ ∈ D) :
    wind γ γ' t₁ y₁ z₁ = wind γ γ' t₁ y₁ z₀ := by
  set k := wind γ γ' t₁ y₁ z₀
  have hopen_eq : IsOpen {z ∈ D | wind γ γ' t₁ y₁ z = k} := by
    rw [Metric.isOpen_iff]
    intro z ⟨hzD, hzk⟩
    obtain ⟨r₁, hr₁p, hr₁⟩ := Metric.isOpen_iff.mp hDopen z hzD
    obtain ⟨r₂, hr₂p, hr₂⟩ := wind_locally_constant ht₁ hy₁ hγ0 hγ1 hderiv hcont' (hDdisj z hzD)
    refine ⟨min r₁ r₂, lt_min hr₁p hr₂p, fun w hw => ?_⟩
    exact ⟨hr₁ (Metric.ball_subset_ball (min_le_left _ _) hw),
      (hr₂ w (Metric.ball_subset_ball (min_le_right _ _) hw)).2.trans hzk⟩
  have hopen_ne : IsOpen {z ∈ D | wind γ γ' t₁ y₁ z ≠ k} := by
    rw [Metric.isOpen_iff]
    intro z ⟨hzD, hzk⟩
    obtain ⟨r₁, hr₁p, hr₁⟩ := Metric.isOpen_iff.mp hDopen z hzD
    obtain ⟨r₂, hr₂p, hr₂⟩ := wind_locally_constant ht₁ hy₁ hγ0 hγ1 hderiv hcont' (hDdisj z hzD)
    refine ⟨min r₁ r₂, lt_min hr₁p hr₂p, fun w hw => ?_⟩
    refine ⟨hr₁ (Metric.ball_subset_ball (min_le_left _ _) hw), ?_⟩
    rw [(hr₂ w (Metric.ball_subset_ball (min_le_right _ _) hw)).2]; exact hzk
  by_contra hne
  have hsub := hDconv.isPreconnected _ _ hopen_eq hopen_ne
    (fun z hz => by by_cases h : wind γ γ' t₁ y₁ z = k <;> [exact Or.inl ⟨hz, h⟩; exact Or.inr ⟨hz, h⟩])
    ⟨z₀, hz₀, hz₀, rfl⟩ ⟨z₁, hz₁, hz₁, hne⟩
  obtain ⟨w, _, ⟨_, h1⟩, ⟨_, h2⟩⟩ := hsub
  exact h2 h1

lemma convex_half_pos : Convex ℝ {z : ℝ × ℝ | 0 < z.1} := by
  intro a ha b hb u v hu hv huv
  change 0 < a.1 at ha
  change 0 < b.1 at hb
  change 0 < u * a.1 + v * b.1
  rcases eq_or_lt_of_le hu with rfl | hupos
  · simp at huv; subst huv; simpa using hb
  · nlinarith

lemma convex_half_neg : Convex ℝ {z : ℝ × ℝ | z.1 < 0} := by
  intro a ha b hb u v hu hv huv
  change a.1 < 0 at ha
  change b.1 < 0 at hb
  change u * a.1 + v * b.1 < 0
  rcases eq_or_lt_of_le hu with rfl | hupos
  · simp at huv; subst huv; simpa using hb
  · nlinarith

lemma mem_ball_horiz {x y r : ℝ} (hx : |x| < r) (hr : 0 < r) : (x, y) ∈ Metric.ball (0, y) r := by
  rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  change max |x - 0| |y - y| < r
  rw [sub_zero, sub_self, abs_zero]
  exact max_lt hx hr

lemma wind_jump_at_point {γ γ' : ℝ → ℝ × ℝ} {t₁ y₁ : ℝ} (ht₁ : 0 ≤ t₁) (hy₁ : 0 < y₁)
    (hγ0 : γ 0 = (0, 0)) (hγ1 : γ t₁ = (0, y₁))
    (hderiv : ∀ t, HasDerivAt γ (γ' t) t) (hcont' : Continuous γ')
    {y : ℝ} (hy : y ∈ Set.Ioo 0 y₁) (hdisj : (0, y) ∉ γ '' Set.Icc 0 t₁) :
    ∃ (k_pos k_neg : ℤ) (r : ℝ), 0 < r ∧ k_pos = k_neg + 1 ∧
      ∀ z ∈ Metric.ball (0, y) r,
        (0 < z.1 → z ∉ loopSet γ t₁ y₁ ∧ wind γ γ' t₁ y₁ z = k_pos) ∧
        (z.1 < 0 → z ∉ loopSet γ t₁ y₁ ∧ wind γ γ' t₁ y₁ z = k_neg) := by
  have hcontγ : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hclosed : IsClosed (γ '' Set.Icc 0 t₁) := (isCompact_Icc.image hcontγ).isClosed
  obtain ⟨r₁, hr₁pos, hr₁⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl (0, y) hdisj
  set r : ℝ := min r₁ (min y (y₁ - y))
  have hrpos : 0 < r := lt_min hr₁pos (lt_min hy.1 (sub_pos.mpr hy.2))
  have hball_disj : ∀ z ∈ Metric.ball (0, y) r, z.1 ≠ 0 → z ∉ loopSet γ t₁ y₁ := by
    intro z hz hz1 hmem
    rcases hmem with harc | ⟨h0, _⟩
    · exact hr₁ (Metric.ball_subset_ball (min_le_left _ _) hz) harc
    · exact hz1 h0
  set Hp : Set (ℝ × ℝ) := Metric.ball (0, y) r ∩ {z : ℝ × ℝ | 0 < z.1}
  set Hm : Set (ℝ × ℝ) := Metric.ball (0, y) r ∩ {z : ℝ × ℝ | z.1 < 0}
  have hp_mem0 : (r / 2, y) ∈ Hp :=
    ⟨mem_ball_horiz (by rw [abs_of_pos (half_pos hrpos)]; linarith) hrpos, half_pos hrpos⟩
  have hm_mem0 : (-r / 2, y) ∈ Hm :=
    ⟨mem_ball_horiz (by rw [neg_div, abs_neg, abs_of_pos (half_pos hrpos)]; linarith) hrpos,
     by change -r / 2 < 0; linarith⟩
  obtain ⟨k_pos, _, hk_pos0⟩ := wind_isInt ht₁ (le_of_lt hy₁) hγ0 hγ1 hderiv hcont'
    (hball_disj _ hp_mem0.1 (by positivity))
  obtain ⟨k_neg, _, hk_neg0⟩ := wind_isInt ht₁ (le_of_lt hy₁) hγ0 hγ1 hderiv hcont'
    (hball_disj _ hm_mem0.1 (by linarith))
  have hk_pos : ∀ z ∈ Hp, wind γ γ' t₁ y₁ z = k_pos := fun z hz =>
    (wind_on_convex_disj ht₁ (le_of_lt hy₁) hγ0 hγ1 hderiv hcont'
      (Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_fst))
      ((convex_ball (0, y) r).inter convex_half_pos)
      (fun w hw => hball_disj w hw.1 (ne_of_gt hw.2)) hp_mem0 hz).trans hk_pos0
  have hk_neg : ∀ z ∈ Hm, wind γ γ' t₁ y₁ z = k_neg := fun z hz =>
    (wind_on_convex_disj ht₁ (le_of_lt hy₁) hγ0 hγ1 hderiv hcont'
      (Metric.isOpen_ball.inter (isOpen_lt continuous_fst continuous_const))
      ((convex_ball (0, y) r).inter convex_half_neg)
      (fun w hw => hball_disj w hw.1 (ne_of_lt hw.2)) hm_mem0 hz).trans hk_neg0
  have hcont_arc : ContinuousAt (Iarc γ γ' t₁) (0, y) :=
    continuousAt_Iarc ht₁ hderiv hcont' hdisj
  obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_arc (Real.pi / 4) (by positivity)
  have htend_at : Tendsto (fun ε : ℝ => Real.arctan ((y₁ - y) / ε) + Real.arctan (y / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2 + Real.pi / 2)) := by
    have h1 : Tendsto (fun ε : ℝ => (y₁ - y) / ε) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      simpa [div_eq_mul_inv] using
        Tendsto.const_mul_atTop (sub_pos.mpr hy.2) tendsto_inv_nhdsGT_zero
    have h2 : Tendsto (fun ε : ℝ => y / ε) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      simpa [div_eq_mul_inv] using
        Tendsto.const_mul_atTop hy.1 tendsto_inv_nhdsGT_zero
    exact ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1).add
      ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h2)
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      Real.pi - Real.pi / 4 < Real.arctan ((y₁ - y) / ε) + Real.arctan (y / ε) :=
    htend_at.eventually (Ioi_mem_nhds (by linarith [Real.pi_pos]))
  have hev2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε ∧ ε < min r δ₁ :=
    (eventually_nhdsWithin_of_forall fun _ h => h).and
      (nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hrpos hδ₁pos)))
  obtain ⟨ε, hε_atan, hε_pos, hε_lt⟩ := (hev.and hev2).exists
  have hε_r : ε < r := hε_lt.trans_le (min_le_left _ _)
  have hε_δ : ε < δ₁ := hε_lt.trans_le (min_le_right _ _)
  have hdist_p : dist (ε, y) (0, y) = ε := by
    rw [dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    change max |ε - 0| |y - y| = ε
    rw [sub_zero, sub_self, abs_zero, abs_of_pos hε_pos, max_eq_left (le_of_lt hε_pos)]
  have hdist_m : dist (-ε, y) (0, y) = ε := by
    rw [dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    change max |-ε - 0| |y - y| = ε
    rw [sub_zero, sub_self, abs_zero, abs_neg, abs_of_pos hε_pos, max_eq_left (le_of_lt hε_pos)]
  have hw_p : wind γ γ' t₁ y₁ (ε, y) = k_pos :=
    hk_pos (ε, y) ⟨by rw [Metric.mem_ball, hdist_p]; exact hε_r, hε_pos⟩
  have hw_m : wind γ γ' t₁ y₁ (-ε, y) = k_neg :=
    hk_neg (-ε, y) ⟨by rw [Metric.mem_ball, hdist_m]; exact hε_r, by change -ε < 0; linarith⟩
  have harc_p : ‖Iarc γ γ' t₁ (ε, y) - Iarc γ γ' t₁ (0, y)‖ < Real.pi / 4 := by
    simpa [dist_eq_norm] using hδ₁ (by rw [hdist_p]; exact hε_δ)
  have harc_m : ‖Iarc γ γ' t₁ (-ε, y) - Iarc γ γ' t₁ (0, y)‖ < Real.pi / 4 := by
    simpa [dist_eq_norm] using hδ₁ (by rw [hdist_m]; exact hε_δ)
  have harc_diff : |(Iarc γ γ' t₁ (ε, y)).im - (Iarc γ γ' t₁ (-ε, y)).im| < Real.pi / 2 := by
    have hsub : (Iarc γ γ' t₁ (ε, y)).im - (Iarc γ γ' t₁ (-ε, y)).im =
        (Iarc γ γ' t₁ (ε, y) - Iarc γ γ' t₁ (0, y)).im -
        (Iarc γ γ' t₁ (-ε, y) - Iarc γ γ' t₁ (0, y)).im := by simp
    rw [hsub]
    calc |(Iarc γ γ' t₁ (ε, y) - Iarc γ γ' t₁ (0, y)).im -
          (Iarc γ γ' t₁ (-ε, y) - Iarc γ γ' t₁ (0, y)).im|
        ≤ |(Iarc γ γ' t₁ (ε, y) - Iarc γ γ' t₁ (0, y)).im| +
          |(Iarc γ γ' t₁ (-ε, y) - Iarc γ γ' t₁ (0, y)).im| := abs_sub _ _
      _ ≤ ‖Iarc γ γ' t₁ (ε, y) - Iarc γ γ' t₁ (0, y)‖ +
          ‖Iarc γ γ' t₁ (-ε, y) - Iarc γ γ' t₁ (0, y)‖ :=
          add_le_add (Complex.abs_im_le_norm _) (Complex.abs_im_le_norm _)
      _ < Real.pi / 4 + Real.pi / 4 := add_lt_add harc_p harc_m
      _ = Real.pi / 2 := by ring
  have hseg_p : (Iseg y₁ (ε, y)).im = Real.arctan ((y₁ - y) / ε) + Real.arctan (y / ε) :=
    Iseg_im_exact (ne_of_gt hε_pos)
  have hseg_m : (Iseg y₁ (-ε, y)).im = -(Real.arctan ((y₁ - y) / ε) + Real.arctan (y / ε)) := by
    rw [Iseg_im_exact (by linarith), div_neg, div_neg, Real.arctan_neg, Real.arctan_neg]; ring
  have hseg_ub : Real.arctan ((y₁ - y) / ε) + Real.arctan (y / ε) < Real.pi := by
    linarith [Real.arctan_lt_pi_div_two ((y₁ - y) / ε), Real.arctan_lt_pi_div_two (y / ε)]
  have hdiff_wind : ((k_pos - k_neg : ℤ) : ℝ) =
      ((Iarc γ γ' t₁ (ε, y)).im - (Iarc γ γ' t₁ (-ε, y)).im +
       2 * (Real.arctan ((y₁ - y) / ε) + Real.arctan (y / ε))) / (2 * Real.pi) := by
    have : ((k_pos : ℝ) - (k_neg : ℝ)) = wind γ γ' t₁ y₁ (ε, y) - wind γ γ' t₁ y₁ (-ε, y) := by
      rw [hw_p, hw_m]
    push_cast
    rw [this, wind, wind, Iloop, Iloop, Complex.add_im, Complex.add_im, hseg_p, hseg_m]; ring
  have hlo : (0 : ℝ) < (k_pos - k_neg : ℤ) := by
    rw [hdiff_wind, div_pos_iff_of_pos_right (by positivity)]
    linarith [(abs_lt.mp harc_diff).1, Real.pi_pos]
  have hhi : ((k_pos - k_neg : ℤ) : ℝ) < 2 := by
    rw [hdiff_wind, div_lt_iff₀ (by positivity)]
    linarith [(abs_lt.mp harc_diff).2, Real.pi_pos]
  have hloZ : (0 : ℤ) < k_pos - k_neg := by exact_mod_cast hlo
  have hhiZ : k_pos - k_neg < 2 := by exact_mod_cast hhi
  have hkeq : k_pos = k_neg + 1 := by omega
  refine ⟨k_pos, k_neg, r, hrpos, hkeq, fun z hz => ?_⟩
  exact ⟨fun hp => ⟨hball_disj z hz (ne_of_gt hp), hk_pos z ⟨hz, hp⟩⟩,
    fun hn => ⟨hball_disj z hz (ne_of_lt hn), hk_neg z ⟨hz, hn⟩⟩⟩

lemma wind_jump_global {γ γ' : ℝ → ℝ × ℝ} {t₁ y₁ : ℝ} (ht₁ : 0 ≤ t₁) (hy₁ : 0 < y₁)
    (hγ0 : γ 0 = (0, 0)) (hγ1 : γ t₁ = (0, y₁))
    (hderiv : ∀ t, HasDerivAt γ (γ' t) t) (hcont' : Continuous γ')
    (hdisj : ∀ y ∈ Set.Ioo 0 y₁, (0, y) ∉ γ '' Set.Icc 0 t₁) :
    ∃ (k_pos k_neg : ℤ), k_pos = k_neg + 1 ∧
      ∀ y ∈ Set.Ioo 0 y₁, ∃ r > 0, ∀ z ∈ Metric.ball (0, y) r,
        (0 < z.1 → z ∉ loopSet γ t₁ y₁ ∧ wind γ γ' t₁ y₁ z = k_pos) ∧
        (z.1 < 0 → z ∉ loopSet γ t₁ y₁ ∧ wind γ γ' t₁ y₁ z = k_neg) := by
  have hmid : y₁ / 2 ∈ Set.Ioo 0 y₁ := ⟨by linarith, by linarith⟩
  obtain ⟨k_pos, k_neg, r_mid, hr_mid_pos, hkeq, hr_mid⟩ :=
    wind_jump_at_point ht₁ hy₁ hγ0 hγ1 hderiv hcont' hmid (hdisj _ hmid)
  refine ⟨k_pos, k_neg, hkeq, ?_⟩
  set U : Set ℝ := {y ∈ Set.Ioo 0 y₁ | ∃ r > 0, ∀ z ∈ Metric.ball ((0 : ℝ), y) r,
      (0 < z.1 → z ∉ loopSet γ t₁ y₁ ∧ wind γ γ' t₁ y₁ z = k_pos) ∧
      (z.1 < 0 → z ∉ loopSet γ t₁ y₁ ∧ wind γ γ' t₁ y₁ z = k_neg)}
  set W : Set ℝ := {y ∈ Set.Ioo 0 y₁ | ∃ r > 0, ∀ z ∈ Metric.ball ((0 : ℝ), y) r,
      (0 < z.1 → z ∉ loopSet γ t₁ y₁ ∧ wind γ γ' t₁ y₁ z ≠ k_pos)}
  have hshift : ∀ {y y' r : ℝ}, |y' - y| < r → ∀ z ∈ Metric.ball ((0 : ℝ), y') (r - |y' - y|),
      z ∈ Metric.ball ((0 : ℝ), y) r := by
    intro y y' r hdist z hz
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hz ⊢
    have h1 := max_lt_iff.mp hz
    have hx : |z.1| < r - |y' - y| := by simpa using h1.1
    have hy' : |z.2 - y'| < r - |y' - y| := by simpa using h1.2
    refine max_lt (by simpa using (by linarith [abs_nonneg (y' - y)] : |z.1| < r)) ?_
    change |z.2 - y| < r
    calc |z.2 - y| = |(z.2 - y') + (y' - y)| := by ring_nf
      _ ≤ |z.2 - y'| + |y' - y| := abs_add_le _ _
      _ < r := by linarith
  have hUopen : IsOpen U := by
    rw [Metric.isOpen_iff]
    intro y ⟨hy, r, hrpos, hr⟩
    refine ⟨min r (min y (y₁ - y)), lt_min hrpos (lt_min hy.1 (sub_pos.mpr hy.2)), fun y' hy' => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy'
    have h1 := (abs_lt.mp (hy'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).1
    have h2 := (abs_lt.mp (hy'.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).2
    have hdist : |y' - y| < r := hy'.trans_le (min_le_left _ _)
    exact ⟨⟨by linarith, by linarith⟩, r - |y' - y|, by linarith, fun z hz => hr z (hshift hdist z hz)⟩
  have hWopen : IsOpen W := by
    rw [Metric.isOpen_iff]
    intro y ⟨hy, r, hrpos, hr⟩
    refine ⟨min r (min y (y₁ - y)), lt_min hrpos (lt_min hy.1 (sub_pos.mpr hy.2)), fun y' hy' => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy'
    have h1 := (abs_lt.mp (hy'.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).1
    have h2 := (abs_lt.mp (hy'.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).2
    have hdist : |y' - y| < r := hy'.trans_le (min_le_left _ _)
    exact ⟨⟨by linarith, by linarith⟩, r - |y' - y|, by linarith, fun z hz => hr z (hshift hdist z hz)⟩
  have hcov : Set.Ioo 0 y₁ ⊆ U ∪ W := by
    intro y hy
    obtain ⟨kp, kn, r, hrpos, hkp, hr⟩ :=
      wind_jump_at_point ht₁ hy₁ hγ0 hγ1 hderiv hcont' hy (hdisj y hy)
    by_cases h : kp = k_pos
    · have hkn : kn = k_neg := by omega
      subst h hkn; exact Or.inl ⟨hy, r, hrpos, hr⟩
    · refine Or.inr ⟨hy, r, hrpos, fun z hz hp => ⟨(hr z hz).1 hp |>.1, ?_⟩⟩
      rw [(hr z hz).1 hp |>.2]; exact_mod_cast h
  intro y hy
  by_cases hyU : y ∈ U
  · exact hyU.2
  · exfalso
    have hyW : y ∈ W := (hcov hy).resolve_left hyU
    obtain ⟨u, _, ⟨_, r₁, hr₁p, hr₁⟩, ⟨_, r₂, hr₂p, hr₂⟩⟩ :=
      isPreconnected_Ioo U W hUopen hWopen hcov
        ⟨y₁ / 2, hmid, hmid, r_mid, hr_mid_pos, hr_mid⟩ ⟨y, hy, hyW⟩
    set ε : ℝ := min r₁ r₂ / 2
    have hεp : 0 < ε := by positivity
    have hm1 : (ε, u) ∈ Metric.ball ((0 : ℝ), u) r₁ :=
      mem_ball_horiz (by rw [abs_of_pos hεp]; dsimp only [ε]; linarith [min_le_left r₁ r₂]) hr₁p
    have hm2 : (ε, u) ∈ Metric.ball ((0 : ℝ), u) r₂ :=
      mem_ball_horiz (by rw [abs_of_pos hεp]; dsimp only [ε]; linarith [min_le_right r₁ r₂]) hr₂p
    exact (hr₂ (ε, u) hm2 hεp).2 (((hr₁ (ε, u) hm1).1 hεp).2)

end Winding

/-! ### Section 4: Symmetry normalizations and first return time -/

lemma DenseFlow.translate {V Φ} (h : DenseFlow V Φ) (x₀ : ℝ × ℝ) :
    DenseFlow (fun x => V (x + x₀)) (fun t x => Φ t (x + x₀) - x₀) where
  smooth := h.smooth.comp (contDiff_id.add contDiff_const)
  zero x := by simp [h.zero]
  add s t x := by simp [h.add]
  deriv x t := by
    have h1 := (h.deriv (x + x₀) t).sub_const x₀
    simpa [sub_add_cancel] using h1
  dense x := by
    let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := Homeomorph.subRight x₀
    have heq : Set.range (fun t => Φ t (x + x₀) - x₀) = e '' Set.range (fun t => Φ t (x + x₀)) := by
      ext y; simp [e]
    rw [heq]; exact dense_image_homeomorph e (h.dense (x + x₀))

lemma DenseFlow.swap {V Φ} (h : DenseFlow V Φ) :
    DenseFlow (fun x => (V x.swap).swap) (fun t x => (Φ t x.swap).swap) where
  smooth := by
    have hswap : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
      contDiff_snd.prodMk contDiff_fst
    exact hswap.comp (h.smooth.comp hswap)
  zero x := by simp [h.zero]
  add s t x := by simp [h.add]
  deriv x t := by
    have h1 := h.deriv x.swap t
    exact (hasDerivAt_snd h1).prodMk (hasDerivAt_fst h1)
  dense x := by
    let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := Homeomorph.prodComm ℝ ℝ
    have heq : Set.range (fun t => (Φ t x.swap).swap) = e '' Set.range (fun t => Φ t x.swap) := by
      ext y; simp [e]
    rw [heq]; exact dense_image_homeomorph e (h.dense x.swap)

lemma DenseFlow.flipX_reverse {V Φ} (h : DenseFlow V Φ) :
    DenseFlow (fun x => ((V (-x.1, x.2)).1, -(V (-x.1, x.2)).2))
      (fun t x => (-(Φ (-t) (-x.1, x.2)).1, (Φ (-t) (-x.1, x.2)).2)) where
  smooth := by
    have hfx : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ × ℝ => (-x.1, x.2)) :=
      contDiff_fst.neg.prodMk contDiff_snd
    have h1 := h.smooth.comp hfx
    exact (contDiff_fst.comp h1).prodMk (contDiff_snd.comp h1).neg
  zero x := by simp [h.zero]
  add s t x := by
    have h1 : -(-(Φ (-t) (-x.1, x.2)).1) = (Φ (-t) (-x.1, x.2)).1 := neg_neg _
    rw [h1, neg_add, h.add]
  deriv x t := by
    have h1 := (h.deriv (-x.1, x.2) (-t)).scomp t (hasDerivAt_neg t)
    have h1' : HasDerivAt (fun τ => Φ (-τ) (-x.1, x.2)) (-V (Φ (-t) (-x.1, x.2))) t := by
      simpa [Function.comp_def] using h1
    have hfst : HasDerivAt (fun τ => -(Φ (-τ) (-x.1, x.2)).1)
        ((V (Φ (-t) (-x.1, x.2))).1) t :=
      (hasDerivAt_fst h1').neg.congr_deriv (by simp)
    have hsnd : HasDerivAt (fun τ => (Φ (-τ) (-x.1, x.2)).2)
        (-(V (Φ (-t) (-x.1, x.2))).2) t := by
      simpa using hasDerivAt_snd h1'
    simpa [neg_neg] using hfst.prodMk hsnd
  dense x := by
    let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ)
    have heq : Set.range (fun t => (-(Φ (-t) (-x.1, x.2)).1, (Φ (-t) (-x.1, x.2)).2)) =
        e '' Set.range (fun t => Φ t (-x.1, x.2)) := by
      ext y; constructor
      · rintro ⟨t, rfl⟩; exact ⟨Φ (-t) (-x.1, x.2), ⟨-t, rfl⟩, rfl⟩
      · rintro ⟨p, ⟨t, rfl⟩, rfl⟩; exact ⟨-t, by ext <;> simp [e]⟩
    rw [heq]; exact dense_image_homeomorph e (h.dense (-x.1, x.2))

lemma DenseFlow.flipY {V Φ} (h : DenseFlow V Φ) :
    DenseFlow (fun x => ((V (x.1, -x.2)).1, -(V (x.1, -x.2)).2))
      (fun t x => ((Φ t (x.1, -x.2)).1, -(Φ t (x.1, -x.2)).2)) where
  smooth := by
    have hfy : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ × ℝ => (x.1, -x.2)) :=
      contDiff_fst.prodMk contDiff_snd.neg
    have h1 := h.smooth.comp hfy
    exact (contDiff_fst.comp h1).prodMk (contDiff_snd.comp h1).neg
  zero x := by simp [h.zero]
  add s t x := by simp [h.add]
  deriv x t := by
    have h1 := h.deriv (x.1, -x.2) t
    have h2 : HasDerivAt (fun τ => ((Φ τ (x.1, -x.2)).1, -(Φ τ (x.1, -x.2)).2))
        ((V (Φ t (x.1, -x.2))).1, -(V (Φ t (x.1, -x.2))).2) t :=
      (hasDerivAt_fst h1).prodMk (hasDerivAt_snd h1).neg
    simpa [neg_neg] using h2
  dense x := by
    let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := (Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)
    have heq : Set.range (fun t => ((Φ t (x.1, -x.2)).1, -(Φ t (x.1, -x.2)).2)) =
        e '' Set.range (fun t => Φ t (x.1, -x.2)) := by
      ext y; constructor
      · rintro ⟨t, rfl⟩; exact ⟨Φ t (x.1, -x.2), ⟨t, rfl⟩, rfl⟩
      · rintro ⟨p, ⟨t, rfl⟩, rfl⟩; exact ⟨t, rfl⟩
    rw [heq]; exact dense_image_homeomorph e (h.dense (x.1, -x.2))

lemma DenseFlow.orbit_injective {V Φ} (h : DenseFlow V Φ) (x : ℝ × ℝ) :
    Function.Injective (fun t => Φ t x) := by
  intro s t hst
  dsimp only at hst
  by_contra hne
  wlog hlt : s < t generalizing s t
  · exact this hst.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  set T : ℝ := t - s
  have hTpos : 0 < T := sub_pos.mpr hlt
  have hper : ∀ u : ℝ, Φ (u + T) x = Φ u x := by
    intro u
    have h0 : Φ T (Φ s x) = Φ s x := by
      rw [← h.add]; have : T + s = t := by ring
      rw [this, hst]
    have he1 : u + T = (u - s) + (T + s) := by ring
    have he2 : (u - s) + s = u := by ring
    calc Φ (u + T) x = Φ ((u - s) + (T + s)) x := by rw [he1]
      _ = Φ (u - s) (Φ (T + s) x) := h.add _ _ _
      _ = Φ (u - s) (Φ T (Φ s x)) := by rw [h.add]
      _ = Φ (u - s) (Φ s x) := by rw [h0]
      _ = Φ ((u - s) + s) x := (h.add _ _ _).symm
      _ = Φ u x := by rw [he2]
  have hper_int : ∀ (k : ℤ) (u : ℝ), Φ (u + k * T) x = Φ u x := by
    intro k
    induction k using Int.induction_on with
    | zero => intro u; simp
    | succ n ih =>
        intro u
        have he : u + (((n : ℤ) + 1 : ℤ) : ℝ) * T = (u + (n : ℝ) * T) + T := by push_cast; ring
        rw [he, hper]; simpa using ih u
    | pred n ih =>
        intro u
        have hstep := hper (u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T)
        have he : u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T + T = u + ((-(n : ℤ) : ℤ) : ℝ) * T := by
          push_cast; ring
        rw [he] at hstep
        rw [← hstep]; simpa using ih u
  have hrange_sub : Set.range (fun u => Φ u x) ⊆ (fun u => Φ u x) '' Set.Icc 0 T := by
    rintro _ ⟨u, rfl⟩
    set k : ℤ := ⌊u / T⌋
    set r : ℝ := u - k * T
    have hr0 : 0 ≤ r := by
      have := (le_div_iff₀ hTpos).mp (Int.floor_le (u / T)); linarith
    have hrT : r ≤ T := by
      have := (div_lt_iff₀ hTpos).mp (Int.lt_floor_add_one (u / T)); linarith
    refine ⟨r, ⟨hr0, hrT⟩, ?_⟩
    dsimp only
    have hu : u = r + k * T := by ring
    rw [hu, hper_int]
  have hKcomp : IsCompact ((fun u => Φ u x) '' Set.Icc 0 T) :=
    isCompact_Icc.image (h.continuous_orbit x)
  obtain ⟨R, hR⟩ := hKcomp.isBounded.subset_closedBall (0 : ℝ × ℝ)
  set p : ℝ × ℝ := (max R 0 + 2, 0)
  obtain ⟨q, hqball, hqrange⟩ := (h.dense x).inter_open_nonempty (Metric.ball p 1)
    Metric.isOpen_ball ⟨p, Metric.mem_ball_self zero_lt_one⟩
  have hqK : q ∈ Metric.closedBall (0 : ℝ × ℝ) R := hR (hrange_sub hqrange)
  rw [Metric.mem_closedBall, dist_zero_right] at hqK
  rw [Metric.mem_ball, dist_eq_norm] at hqball
  have hq1 : |q.1| ≤ R := (norm_fst_le q).trans hqK
  have hpq1 : |q.1 - (max R 0 + 2)| < 1 := by
    simpa [p, Real.norm_eq_abs] using (norm_fst_le (q - p)).trans_lt hqball
  linarith [(abs_lt.mp hpq1).1, (abs_le.mp hq1).2, le_max_left R 0]

lemma DenseFlow.exists_normalized_pos {V Φ} (h : DenseFlow V Φ) :
    ∃ V' Φ', DenseFlow V' Φ' ∧ 0 < (V' (0, 0)).1 := by
  have hne : ∃ x₀ : ℝ × ℝ, V x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hconst : ∀ t : ℝ, Φ t (0, 0) = (0, 0) := by
      intro t
      have hd : ∀ u, HasDerivAt (fun τ => Φ τ (0, 0)) 0 u := fun u => by
        simpa [hall] using h.deriv (0, 0) u
      have := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
        (fun u => (hd u).deriv) t 0
      simpa [h.zero] using this
    have h1 := h.orbit_injective (0, 0) (show Φ 0 (0, 0) = Φ 1 (0, 0) by rw [hconst 0, hconst 1])
    norm_num at h1
  obtain ⟨x₀, hx₀⟩ := hne
  have htr := h.translate x₀
  set V₁ := fun x => V (x + x₀)
  set Φ₁ := fun t x => Φ t (x + x₀) - x₀
  have hV₁ : V₁ (0, 0) ≠ 0 := by
    have : (0, 0) + x₀ = x₀ := zero_add x₀
    simpa [V₁, this] using hx₀
  by_cases h1 : (V₁ (0, 0)).1 ≠ 0
  · rcases lt_or_gt_of_ne h1 with hneg | hpos
    · exact ⟨fun x => -V₁ x, fun t x => Φ₁ (-t) x, htr.reverse, by simp; linarith⟩
    · exact ⟨V₁, Φ₁, htr, hpos⟩
  · push Not at h1
    have h2 : (V₁ (0, 0)).2 ≠ 0 := fun h2 => hV₁ (Prod.ext h1 h2)
    have hsw := htr.swap
    rcases lt_or_gt_of_ne h2 with hneg | hpos
    · exact ⟨_, _, hsw.reverse, by simp; linarith⟩
    · exact ⟨_, _, hsw, by simpa using hpos⟩

lemma stay_fwd_of_bound {V Φ} (h : DenseFlow V Φ) {δ M τ ts : ℝ}
    (hδpos : 0 < δ) (hMpos : 0 < M) (hMτ : M * τ ≤ δ / 8)
    (hVM : ∀ p : ℝ × ℝ, |p.1| ≤ δ → |p.2| ≤ δ → ‖V p‖ ≤ M)
    (hts1 : |(Φ ts (0, 0)).1| < δ / 8) (hts2 : |(Φ ts (0, 0)).2| < 3 * δ / 8) :
    ∀ t ∈ Set.Icc ts (ts + τ), ‖Φ t (0, 0) - Φ ts (0, 0)‖ ≤ δ / 4 := by
  by_contra hnot; push Not at hnot
  obtain ⟨tb, htb1, htb2⟩ := hnot
  set B := {t ∈ Set.Icc ts (ts + τ) | δ / 4 ≤ ‖Φ t (0, 0) - Φ ts (0, 0)‖}
  have hBclosed : IsClosed B := isClosed_Icc.inter (isClosed_le continuous_const
    ((h.continuous_orbit (0, 0)).sub continuous_const).norm)
  have hBcomp : IsCompact B := isCompact_Icc.of_isClosed_subset hBclosed (fun _ ht => ht.1)
  set t0 := sInf B
  have ht0_mem : t0 ∈ B := hBcomp.sInf_mem ⟨tb, htb1, le_of_lt htb2⟩
  have ht0_gt : ts < t0 := by
    rcases lt_or_eq_of_le ht0_mem.1.1 with hlt | heq
    · exact hlt
    · exfalso
      have hge : δ / 4 ≤ ‖Φ ts (0, 0) - Φ ts (0, 0)‖ := heq ▸ ht0_mem.2
      rw [sub_self, norm_zero] at hge; linarith
  have hinbox : ∀ u ∈ Set.Ico ts t0, ‖V (Φ u (0, 0))‖ ≤ M := by
    intro u hu
    have hlt : ‖Φ u (0, 0) - Φ ts (0, 0)‖ < δ / 4 := by
      by_contra hge; push Not at hge
      have := csInf_le hBcomp.bddBelow ⟨⟨hu.1, (le_of_lt hu.2).trans ht0_mem.1.2⟩, hge⟩
      linarith [hu.2]
    have hu1 : |(Φ u (0, 0)).1| ≤ δ := by
      have h1 : |(Φ u (0, 0)).1 - (Φ ts (0, 0)).1| < δ / 4 := by
        simpa [Real.norm_eq_abs] using (norm_fst_le (Φ u (0, 0) - Φ ts (0, 0))).trans_lt hlt
      linarith [abs_sub_abs_le_abs_sub (Φ u (0, 0)).1 (Φ ts (0, 0)).1]
    have hu2 : |(Φ u (0, 0)).2| ≤ δ := by
      have h1 : |(Φ u (0, 0)).2 - (Φ ts (0, 0)).2| < δ / 4 := by
        simpa [Real.norm_eq_abs] using (norm_snd_le (Φ u (0, 0) - Φ ts (0, 0))).trans_lt hlt
      linarith [abs_sub_abs_le_abs_sub (Φ u (0, 0)).2 (Φ ts (0, 0)).2]
    exact hVM _ hu1 hu2
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => Φ u (0, 0)) (f' := fun u => V (Φ u (0, 0))) (C := M)
    (fun u _ => (h.deriv (0, 0) u).hasDerivWithinAt)
    (fun u hu => by
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · have hcont := (h.smooth.continuous.comp (h.continuous_orbit (0, 0))).norm
        have hlim : Tendsto (fun u => ‖V (Φ u (0, 0))‖) (nhdsWithin t0 (Set.Ico ts t0))
            (nhds ‖V (Φ t0 (0, 0))‖) :=
          hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have := nhdsWithin_Ico_neBot ht0_gt
        exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall hinbox)
      · exact hinbox u ⟨hu.1, hlt⟩)
    (convex_Icc ts t0) (Set.left_mem_Icc.mpr (le_of_lt ht0_gt))
    (Set.right_mem_Icc.mpr (le_of_lt ht0_gt))
  rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht0_gt)] at hmvt
  have hle : M * (t0 - ts) ≤ M * τ :=
    mul_le_mul_of_nonneg_left (by linarith [ht0_mem.1.2]) (le_of_lt hMpos)
  linarith [ht0_mem.2]

lemma exists_first_return_of_pos_ts {V₁ Φ₁} (h₁ : DenseFlow V₁ Φ₁)
    {δ c M η r ts : ℝ} (hδpos : 0 < δ) (hcpos : 0 < c) (hMpos : 0 < M)
    (hηpos : 0 < η) (hrpos : 0 < r)
    (hr_δ8 : r ≤ δ / 8) (hr_M : r ≤ c * δ / (16 * M)) (hr_η : r ≤ c * η / 8)
    (hVc₁ : ∀ p : ℝ × ℝ, |p.1| ≤ δ → |p.2| ≤ δ → c ≤ (V₁ p).1)
    (hVM₁ : ∀ p : ℝ × ℝ, |p.1| ≤ δ → |p.2| ≤ δ → ‖V₁ p‖ ≤ M)
    (hpos₁ : ∀ t ∈ Set.Ioc 0 η, 0 < (Φ₁ t (0, 0)).1)
    (hneg₁ : ∀ t ∈ Set.Ico (-η) 0, (Φ₁ t (0, 0)).1 < 0)
    (hts_gt : η < ts) (hts_ball : Φ₁ ts (0, 0) ∈ Metric.ball (0, δ / 4) r) :
    ∃ (V' : (ℝ × ℝ) → (ℝ × ℝ)) (Φ' : ℝ → (ℝ × ℝ) → (ℝ × ℝ)) (t₁ y₁ : ℝ),
      DenseFlow V' Φ' ∧ η < t₁ ∧ 0 < y₁ ∧ y₁ ≤ δ ∧
      (∀ p : ℝ × ℝ, |p.1| ≤ δ → |p.2| ≤ δ → c ≤ (V' p).1) ∧
      (∀ t ∈ Set.Ioc 0 η, 0 < (Φ' t (0, 0)).1) ∧
      (∀ t ∈ Set.Ico (-η) 0, (Φ' t (0, 0)).1 < 0) ∧
      Φ' t₁ (0, 0) = (0, y₁) ∧
      (∀ t ∈ Set.Ioo 0 t₁, Φ' t (0, 0) ∉ {p : ℝ × ℝ | p.1 = 0 ∧ |p.2| ≤ δ}) := by
  set τ : ℝ := 2 * r / c
  have hτpos : 0 < τ := by positivity
  have hτ_lt_η : τ < η / 2 := by rw [div_lt_iff₀ hcpos]; linarith
  have hMτ : M * τ ≤ δ / 8 := by
    have : M * (2 * r / c) = (2 * M * r) / c := by ring
    rw [this, div_le_iff₀ hcpos]
    have h1 : 16 * M * r ≤ c * δ := by
      have := (le_div_iff₀ (show (0 : ℝ) < 16 * M by positivity)).mp hr_M; linarith
    linarith
  have hts_norm : |(Φ₁ ts (0, 0)).1| < r ∧ |(Φ₁ ts (0, 0)).2 - δ / 4| < r := by
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hts_ball
    have h1 := max_lt_iff.mp hts_ball
    exact ⟨by simpa using h1.1, by simpa using h1.2⟩
  have hts1 : |(Φ₁ ts (0, 0)).1| < δ / 8 := hts_norm.1.trans_le hr_δ8
  have hts2 : |(Φ₁ ts (0, 0)).2| < 3 * δ / 8 := by
    have h2 : |(Φ₁ ts (0, 0)).2 - δ / 4| < δ / 8 := hts_norm.2.trans_le hr_δ8
    rw [abs_lt] at h2 ⊢; constructor <;> linarith
  have hstay_fwd := stay_fwd_of_bound h₁ hδpos hMpos hMτ hVM₁ hts1 hts2
  have hstay_bwd : ∀ t ∈ Set.Icc (ts - τ) ts, ‖Φ₁ t (0, 0) - Φ₁ ts (0, 0)‖ ≤ δ / 4 := by
    have hrev := stay_fwd_of_bound h₁.reverse hδpos hMpos hMτ
      (fun p hp1 hp2 => by simpa using hVM₁ p hp1 hp2)
      (ts := -ts) (by simpa using hts1) (by simpa using hts2)
    intro t ht
    have hmem : -t ∈ Set.Icc (-ts) (-ts + τ) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa using hrev (-t) hmem
  have hstay_box : ∀ t ∈ Set.Icc (ts - τ) (ts + τ), |(Φ₁ t (0, 0)).1| ≤ δ ∧ |(Φ₁ t (0, 0)).2| ≤ δ := by
    intro t ht
    have hle : ‖Φ₁ t (0, 0) - Φ₁ ts (0, 0)‖ ≤ δ / 4 := by
      rcases le_or_gt ts t with hge | hlt
      · exact hstay_fwd t ⟨hge, ht.2⟩
      · exact hstay_bwd t ⟨ht.1, le_of_lt hlt⟩
    have h1 : |(Φ₁ t (0, 0)).1 - (Φ₁ ts (0, 0)).1| ≤ δ / 4 := by
      simpa [Real.norm_eq_abs] using (norm_fst_le (Φ₁ t (0, 0) - Φ₁ ts (0, 0))).trans hle
    have h2 : |(Φ₁ t (0, 0)).2 - (Φ₁ ts (0, 0)).2| ≤ δ / 4 := by
      simpa [Real.norm_eq_abs] using (norm_snd_le (Φ₁ t (0, 0) - Φ₁ ts (0, 0))).trans hle
    exact ⟨by linarith [abs_sub_abs_le_abs_sub (Φ₁ t (0, 0)).1 (Φ₁ ts (0, 0)).1],
      by linarith [abs_sub_abs_le_abs_sub (Φ₁ t (0, 0)).2 (Φ₁ ts (0, 0)).2]⟩
  have hleft_neg : (Φ₁ (ts - τ) (0, 0)).1 < 0 := by
    obtain ⟨ξ, hξ, hslope⟩ := exists_slope_eq_deriv (show ts - τ < ts by linarith)
      (fun u => hasDerivAt_fst (h₁.deriv (0, 0) u))
    have hbox := hstay_box ξ ⟨le_of_lt hξ.1, (le_of_lt hξ.2).trans (by linarith)⟩
    have hVξ : c ≤ (V₁ (Φ₁ ξ (0, 0))).1 := hVc₁ _ hbox.1 hbox.2
    have hden : ts - (ts - τ) = τ := by ring
    rw [hden] at hslope
    have h1 : c * τ ≤ (Φ₁ ts (0, 0)).1 - (Φ₁ (ts - τ) (0, 0)).1 :=
      (le_div_iff₀ hτpos).mp (by linarith)
    have h2 : c * τ = 2 * r := by simp [τ]; field_simp [ne_of_gt hcpos]
    linarith [(abs_lt.mp hts_norm.1).2]
  have hright_pos : 0 < (Φ₁ (ts + τ) (0, 0)).1 := by
    obtain ⟨ξ, hξ, hslope⟩ := exists_slope_eq_deriv (show ts < ts + τ by linarith)
      (fun u => hasDerivAt_fst (h₁.deriv (0, 0) u))
    have hbox := hstay_box ξ ⟨(by linarith : ts - τ ≤ ts).trans (le_of_lt hξ.1), le_of_lt hξ.2⟩
    have hVξ : c ≤ (V₁ (Φ₁ ξ (0, 0))).1 := hVc₁ _ hbox.1 hbox.2
    have hden : ts + τ - ts = τ := by ring
    rw [hden] at hslope
    have h1 : c * τ ≤ (Φ₁ (ts + τ) (0, 0)).1 - (Φ₁ ts (0, 0)).1 :=
      (le_div_iff₀ hτpos).mp (by linarith)
    have h2 : c * τ = 2 * r := by simp [τ]; field_simp [ne_of_gt hcpos]
    linarith [(abs_lt.mp hts_norm.1).1]
  obtain ⟨t₂, ht₂_mem, ht₂_zero⟩ := intermediate_value_Icc (show ts - τ ≤ ts + τ by linarith)
    (continuous_fst.comp (h₁.continuous_orbit (0, 0))).continuousOn
    ⟨le_of_lt hleft_neg, le_of_lt hright_pos⟩
  have ht₂_gt_η : η < t₂ := by
    have ht₂_pos : 0 < t₂ := by linarith [ht₂_mem.1]
    by_contra hle; push Not at hle
    have h0 : (Φ₁ t₂ (0, 0)).1 = 0 := ht₂_zero
    linarith [hpos₁ t₂ ⟨ht₂_pos, hle⟩]
  set segBox : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = 0 ∧ |p.2| ≤ δ}
  set E : Set ℝ := {t ∈ Set.Icc η t₂ | Φ₁ t (0, 0) ∈ segBox}
  have hEne : E.Nonempty := ⟨t₂, ⟨le_of_lt ht₂_gt_η, le_rfl⟩, ht₂_zero, (hstay_box t₂ ht₂_mem).2⟩
  have hsegClosed : IsClosed segBox :=
    (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const)
  have hEcomp : IsCompact E := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.inter (hsegClosed.preimage (h₁.continuous_orbit (0, 0)))) (fun _ ht => ht.1)
  set t₁ : ℝ := sInf E
  have ht₁_mem : t₁ ∈ E := hEcomp.sInf_mem hEne
  have ht₁_gt_η : η < t₁ := by
    rcases lt_or_eq_of_le ht₁_mem.1.1 with hlt | heq
    · exact hlt
    · exfalso; have h1 := hpos₁ η ⟨hηpos, le_rfl⟩; rw [heq] at h1; linarith [ht₁_mem.2.1]
  have hdisj_open : ∀ t ∈ Set.Ioo 0 t₁, Φ₁ t (0, 0) ∉ segBox := by
    intro t ht hmem
    rcases le_or_gt t η with hle | hgt
    · linarith [hpos₁ t ⟨ht.1, hle⟩, hmem.1]
    · have := csInf_le hEcomp.bddBelow ⟨⟨le_of_lt hgt, (le_of_lt ht.2).trans ht₁_mem.1.2⟩, hmem⟩
      linarith [ht.2]
  have hy₁_ne : (Φ₁ t₁ (0, 0)).2 ≠ 0 := by
    intro hy0
    have heq : Φ₁ t₁ (0, 0) = Φ₁ 0 (0, 0) := by rw [h₁.zero]; exact Prod.ext ht₁_mem.2.1 hy0
    linarith [h₁.orbit_injective (0, 0) heq]
  rcases lt_or_gt_of_ne hy₁_ne with hyneg | hypos
  · refine ⟨_, _, t₁, -(Φ₁ t₁ (0, 0)).2, h₁.flipY, ht₁_gt_η, by linarith,
      by linarith [(abs_le.mp ht₁_mem.2.2).1],
      fun p hp1 hp2 => hVc₁ (p.1, -p.2) hp1 (by simpa using hp2),
      fun t ht => by simpa using hpos₁ t ht,
      fun t ht => by simpa using hneg₁ t ht,
      by ext <;> simp [ht₁_mem.2.1],
      fun t ht hmem => hdisj_open t ht ⟨by simpa using hmem.1, by simpa using hmem.2⟩⟩
  · refine ⟨V₁, Φ₁, t₁, (Φ₁ t₁ (0, 0)).2, h₁, ht₁_gt_η, hypos,
      (abs_le.mp ht₁_mem.2.2).2, hVc₁, hpos₁, hneg₁,
      Prod.ext ht₁_mem.2.1 rfl, hdisj_open⟩

lemma DenseFlow.exists_first_return {V Φ} (h : DenseFlow V Φ) (hpos : 0 < (V (0, 0)).1) :
    ∃ (V' : (ℝ × ℝ) → (ℝ × ℝ)) (Φ' : ℝ → (ℝ × ℝ) → (ℝ × ℝ))
      (δ c η t₁ y₁ : ℝ),
      DenseFlow V' Φ' ∧ 0 < δ ∧ 0 < c ∧ 0 < η ∧ η < t₁ ∧ 0 < y₁ ∧ y₁ ≤ δ ∧
      (∀ p : ℝ × ℝ, |p.1| ≤ δ → |p.2| ≤ δ → c ≤ (V' p).1) ∧
      (∀ t ∈ Set.Ioc 0 η, 0 < (Φ' t (0, 0)).1) ∧
      (∀ t ∈ Set.Ico (-η) 0, (Φ' t (0, 0)).1 < 0) ∧
      Φ' t₁ (0, 0) = (0, y₁) ∧
      (∀ t ∈ Set.Ioo 0 t₁, Φ' t (0, 0) ∉ {p : ℝ × ℝ | p.1 = 0 ∧ |p.2| ≤ δ}) := by
  have hcontV : Continuous V := h.smooth.continuous
  set c : ℝ := (V (0, 0)).1 / 2
  have hcpos : 0 < c := by positivity
  obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := Metric.isOpen_iff.mp
    (isOpen_lt continuous_const (continuous_fst.comp hcontV)) (0, 0)
    (by change c < (V (0, 0)).1; dsimp only [c]; linarith)
  set δ : ℝ := δ₀ / 2
  have hδpos : 0 < δ := by positivity
  have hVc : ∀ p : ℝ × ℝ, |p.1| ≤ δ → |p.2| ≤ δ → c ≤ (V p).1 := by
    intro p hp1 hp2
    exact le_of_lt (hδ₀ (by
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      change max |p.1 - 0| |p.2 - 0| < δ₀
      rw [sub_zero, sub_zero]; dsimp only [δ] at hp1 hp2; exact max_lt (by linarith) (by linarith)))
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℝ × ℝ) δ).exists_bound_of_continuousOn hcontV.continuousOn
  set M : ℝ := max M₀ 1
  have hMpos : 0 < M := by positivity
  have hVM : ∀ p : ℝ × ℝ, |p.1| ≤ δ → |p.2| ≤ δ → ‖V p‖ ≤ M := by
    intro p hp1 hp2
    exact (hM₀ p (by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le hp1 hp2)).trans (le_max_left _ _)
  have hcontγ : Continuous (fun t => Φ t (0, 0)) := h.continuous_orbit (0, 0)
  obtain ⟨η₀, hη₀pos, hη₀⟩ := Metric.continuousAt_iff.mp (hcontγ.continuousAt (x := 0)) δ hδpos
  set η : ℝ := η₀ / 2
  have hηpos : 0 < η := by positivity
  have hγ_box : ∀ t ∈ Set.Icc (-η) η, |(Φ t (0, 0)).1| ≤ δ ∧ |(Φ t (0, 0)).2| ≤ δ := by
    intro t ht
    have hlt := hη₀ (show dist t 0 < η₀ by
      rw [Real.dist_eq, sub_zero, abs_lt]
      have h1 := ht.1; have h2 := ht.2; dsimp only [η] at h1 h2
      exact ⟨by linarith, by linarith⟩)
    rw [h.zero, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hlt
    change max |(Φ t (0, 0)).1 - 0| |(Φ t (0, 0)).2 - 0| < δ at hlt
    rw [sub_zero, sub_zero] at hlt
    exact ⟨le_of_lt ((le_max_left _ _).trans_lt hlt), le_of_lt ((le_max_right _ _).trans_lt hlt)⟩
  have hγ_pos_right : ∀ t ∈ Set.Ioc 0 η, 0 < (Φ t (0, 0)).1 := by
    intro t ht
    obtain ⟨ξ, hξ, hslope⟩ := exists_slope_eq_deriv ht.1 (fun u => hasDerivAt_fst (h.deriv (0, 0) u))
    have hξbox := hγ_box ξ ⟨by linarith [hξ.1], le_trans (le_of_lt hξ.2) ht.2⟩
    have hVξ : c ≤ (V (Φ ξ (0, 0))).1 := hVc _ hξbox.1 hξbox.2
    rw [h.zero, sub_zero, sub_zero] at hslope
    have : c * t ≤ (Φ t (0, 0)).1 := (le_div_iff₀ ht.1).mp (by linarith)
    nlinarith [ht.1]
  have hγ_neg_left : ∀ t ∈ Set.Ico (-η) 0, (Φ t (0, 0)).1 < 0 := by
    intro t ht
    obtain ⟨ξ, hξ, hslope⟩ := exists_slope_eq_deriv ht.2 (fun u => hasDerivAt_fst (h.deriv (0, 0) u))
    have hξbox := hγ_box ξ ⟨le_trans ht.1 (le_of_lt hξ.1), by linarith [hξ.2]⟩
    have hVξ : c ≤ (V (Φ ξ (0, 0))).1 := hVc _ hξbox.1 hξbox.2
    rw [h.zero, zero_sub, zero_sub] at hslope
    have : c * (-t) ≤ -(Φ t (0, 0)).1 := (le_div_iff₀ (by linarith [ht.2])).mp (by linarith)
    nlinarith [ht.2]
  set q : ℝ × ℝ := (0, δ / 4)
  have hq_not : q ∉ (fun t => Φ t (0, 0)) '' Set.Icc (-η) η := by
    rintro ⟨t, ht, hqt⟩
    dsimp only at hqt
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have := hγ_neg_left t ⟨ht.1, hlt⟩; rw [hqt] at this; simp [q] at this
    · rw [h.zero] at hqt; have := congrArg Prod.snd hqt; simp [q] at this; linarith
    · have := hγ_pos_right t ⟨hgt, ht.2⟩; rw [hqt] at this; simp [q] at this
  obtain ⟨r₀, hr₀pos, hr₀⟩ := Metric.isOpen_iff.mp
    (isCompact_Icc.image hcontγ).isClosed.isOpen_compl q hq_not
  set r : ℝ := min r₀ (min (δ / 8) (min (c * δ / (16 * M)) (c * η / 8)))
  have hrpos : 0 < r := lt_min hr₀pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hr_δ8 : r ≤ δ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_M : r ≤ c * δ / (16 * M) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_η : r ≤ c * η / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨pstar, hpball, ⟨tstar, htstar_eq⟩⟩ := (h.dense (0, 0)).inter_open_nonempty
    (Metric.ball q r) Metric.isOpen_ball ⟨q, Metric.mem_ball_self hrpos⟩
  dsimp only at htstar_eq
  have htstar_gt : η < |tstar| := by
    by_contra hle; push Not at hle
    exact hr₀ (Metric.ball_subset_ball (min_le_left _ _) hpball) ⟨tstar, abs_le.mp hle, htstar_eq⟩
  rcases le_or_gt 0 tstar with hts0 | hts0
  · have hts : η < tstar := by rwa [abs_of_nonneg hts0] at htstar_gt
    obtain ⟨V', Φ', t₁, y₁, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      exists_first_return_of_pos_ts h hδpos hcpos hMpos hηpos hrpos hr_δ8 hr_M hr_η
        hVc hVM hγ_pos_right hγ_neg_left hts (by rwa [htstar_eq])
    exact ⟨V', Φ', δ, c, η, t₁, y₁, h1, hδpos, hcpos, hηpos, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · have hts : η < -tstar := by rwa [abs_of_neg hts0] at htstar_gt
    have hVc' : ∀ p : ℝ × ℝ, |p.1| ≤ δ → |p.2| ≤ δ → c ≤ (V (-p.1, p.2)).1 :=
      fun p hp1 hp2 => hVc (-p.1, p.2) (by simpa using hp1) hp2
    have hVM' : ∀ p : ℝ × ℝ, |p.1| ≤ δ → |p.2| ≤ δ →
        ‖((V (-p.1, p.2)).1, -(V (-p.1, p.2)).2)‖ ≤ M := by
      intro p hp1 hp2
      have := hVM (-p.1, p.2) (by simpa using hp1) hp2
      simpa [Prod.norm_def] using this
    have hpos' : ∀ t ∈ Set.Ioc 0 η, 0 < -(Φ (-t) (0, 0)).1 := fun t ht => by
      linarith [hγ_neg_left (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    have hneg' : ∀ t ∈ Set.Ico (-η) 0, -(Φ (-t) (0, 0)).1 < 0 := fun t ht => by
      linarith [hγ_pos_right (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    have hball' : (-(Φ tstar (0, 0)).1, (Φ tstar (0, 0)).2) ∈ Metric.ball q r := by
      rw [htstar_eq]
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hpball ⊢
      simpa [q] using hpball
    obtain ⟨V', Φ', t₁, y₁, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      exists_first_return_of_pos_ts h.flipX_reverse hδpos hcpos hMpos hηpos hrpos hr_δ8 hr_M hr_η
        hVc' hVM' (by simpa using hpos') (by simpa using hneg') hts (by simpa using hball')
    exact ⟨V', Φ', δ, c, η, t₁, y₁, h1, hδpos, hcpos, hηpos, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ### Section 5: Endpoint half-disks, invariance, and final disproof -/

lemma wind_near_p0 {V Φ} (hflow : DenseFlow V Φ)
    {η t₁ y₁ : ℝ} {k_pos k_neg : ℤ}
    (hηpos : 0 < η) (hηt₁ : η < t₁) (hy₁pos : 0 < y₁)
    (hpos_r : ∀ t ∈ Set.Ioc 0 η, 0 < (Φ t (0, 0)).1)
    (hneg_l : ∀ t ∈ Set.Ico (-η) 0, (Φ t (0, 0)).1 < 0)
    (hγt₁ : Φ t₁ (0, 0) = (0, y₁))
    (hjump : ∀ y ∈ Set.Ioo 0 y₁, ∃ r > 0, ∀ z ∈ Metric.ball (0, y) r,
      (0 < z.1 → z ∉ loopSet (fun t => Φ t (0, 0)) t₁ y₁ ∧
        wind (fun t => Φ t (0, 0)) (fun t => V (Φ t (0, 0))) t₁ y₁ z = k_pos) ∧
      (z.1 < 0 → z ∉ loopSet (fun t => Φ t (0, 0)) t₁ y₁ ∧
        wind (fun t => Φ t (0, 0)) (fun t => V (Φ t (0, 0))) t₁ y₁ z = k_neg)) :
    ∃ ε₀ > 0, ∀ t ∈ Set.Ioo (-ε₀) 0,
      Φ t (0, 0) ∉ loopSet (fun t => Φ t (0, 0)) t₁ y₁ ∧
      wind (fun t => Φ t (0, 0)) (fun t => V (Φ t (0, 0))) t₁ y₁ (Φ t (0, 0)) = k_neg := by
  set γ : ℝ → ℝ × ℝ := fun t => Φ t (0, 0)
  set γ' : ℝ → ℝ × ℝ := fun t => V (Φ t (0, 0))
  have ht₁pos : 0 < t₁ := lt_trans hηpos hηt₁
  have hγ0 : γ 0 = (0, 0) := hflow.zero (0, 0)
  have hcontγ : Continuous γ := hflow.continuous_orbit (0, 0)
  have hcontγ' : Continuous γ' := hflow.smooth.continuous.comp hcontγ
  have hp0_not : (0, 0) ∉ γ '' Set.Icc η t₁ := by
    rintro ⟨t, ht, hteq⟩
    linarith [hflow.orbit_injective (0, 0) (hteq.trans hγ0.symm), ht.1]
  obtain ⟨ρ₀, hρ₀pos, hρ₀⟩ := Metric.isOpen_iff.mp
    (isCompact_Icc.image hcontγ).isClosed.isOpen_compl (0, 0) hp0_not
  set ρ : ℝ := min ρ₀ (y₁ / 2)
  have hρpos : 0 < ρ := lt_min hρ₀pos (by positivity)
  set D0 : Set (ℝ × ℝ) := Metric.ball (0, 0) ρ ∩ {z : ℝ × ℝ | z.1 < 0}
  have hD0disj : ∀ z ∈ D0, z ∉ loopSet γ t₁ y₁ := by
    intro z ⟨hzb, hz1⟩ hmem
    change z.1 < 0 at hz1
    rcases hmem with ⟨t, ht, rfl⟩ | ⟨h0, _⟩
    · rcases le_or_gt t η with hle | hgt
      · rcases eq_or_lt_of_le ht.1 with rfl | hgt0
        · rw [hγ0] at hz1; linarith
        · linarith [hpos_r t ⟨hgt0, hle⟩]
      · exact hρ₀ (Metric.ball_subset_ball (min_le_left _ _) hzb) ⟨t, ⟨le_of_lt hgt, ht.2⟩, rfl⟩
    · linarith
  have hy0_mem : ρ / 2 ∈ Set.Ioo 0 y₁ := ⟨by linarith, by linarith [min_le_right ρ₀ (y₁ / 2)]⟩
  obtain ⟨r_j, hr_jpos, hr_j⟩ := hjump (ρ / 2) hy0_mem
  set x_ref : ℝ := -(min (ρ / 2) (r_j / 2))
  have hx_ref_neg : x_ref < 0 := by simp only [x_ref, neg_lt_zero]; positivity
  have hx_abs : |x_ref| = min (ρ / 2) (r_j / 2) := by
    simp only [x_ref, abs_neg, abs_of_pos (show 0 < min (ρ / 2) (r_j / 2) by positivity)]
  have href_D0 : (x_ref, ρ / 2) ∈ D0 := by
    refine ⟨?_, hx_ref_neg⟩
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    change max |x_ref - 0| |ρ / 2 - 0| < ρ
    rw [sub_zero, sub_zero, hx_abs, abs_of_pos (half_pos hρpos)]
    exact max_lt (by linarith [min_le_left (ρ / 2) (r_j / 2)]) (by linarith)
  have href_ball : (x_ref, ρ / 2) ∈ Metric.ball (0, ρ / 2) r_j :=
    mem_ball_horiz (by rw [hx_abs]; linarith [min_le_right (ρ / 2) (r_j / 2)]) hr_jpos
  have href_w : wind γ γ' t₁ y₁ (x_ref, ρ / 2) = k_neg := (hr_j _ href_ball).2 hx_ref_neg |>.2
  obtain ⟨ε₁, hε₁pos, hε₁⟩ := Metric.continuousAt_iff.mp (hcontγ.continuousAt (x := 0)) ρ hρpos
  refine ⟨min ε₁ η, lt_min hε₁pos hηpos, fun t ht => ?_⟩
  have ht_D0 : γ t ∈ D0 := ⟨by
    rw [Metric.mem_ball, ← hγ0]
    exact hε₁ (by rw [Real.dist_eq, sub_zero, abs_of_neg ht.2]; linarith [ht.1, min_le_left ε₁ η]),
    hneg_l t ⟨by linarith [ht.1, min_le_right ε₁ η], ht.2⟩⟩
  exact ⟨hD0disj _ ht_D0,
    (wind_on_convex_disj (le_of_lt ht₁pos) (le_of_lt hy₁pos) hγ0 hγt₁ (hflow.deriv (0, 0)) hcontγ'
      (Metric.isOpen_ball.inter (isOpen_lt continuous_fst continuous_const))
      ((convex_ball (0, 0) ρ).inter convex_half_neg) hD0disj href_D0 ht_D0).trans href_w⟩

lemma wind_near_p1 {V Φ} (hflow : DenseFlow V Φ)
    {δ c t₁ y₁ : ℝ} {k_pos k_neg : ℤ}
    (hδpos : 0 < δ) (hcpos : 0 < c) (ht₁pos : 0 < t₁) (hy₁pos : 0 < y₁) (hy₁δ : y₁ ≤ δ)
    (hVc : ∀ p : ℝ × ℝ, |p.1| ≤ δ → |p.2| ≤ δ → c ≤ (V p).1)
    (hγt₁ : Φ t₁ (0, 0) = (0, y₁))
    (hjump : ∀ y ∈ Set.Ioo 0 y₁, ∃ r > 0, ∀ z ∈ Metric.ball (0, y) r,
      (0 < z.1 → z ∉ loopSet (fun t => Φ t (0, 0)) t₁ y₁ ∧
        wind (fun t => Φ t (0, 0)) (fun t => V (Φ t (0, 0))) t₁ y₁ z = k_pos) ∧
      (z.1 < 0 → z ∉ loopSet (fun t => Φ t (0, 0)) t₁ y₁ ∧
        wind (fun t => Φ t (0, 0)) (fun t => V (Φ t (0, 0))) t₁ y₁ z = k_neg)) :
    ∃ ε₁ > 0, ∀ t ∈ Set.Ioo t₁ (t₁ + ε₁),
      Φ t (0, 0) ∉ loopSet (fun t => Φ t (0, 0)) t₁ y₁ ∧
      wind (fun t => Φ t (0, 0)) (fun t => V (Φ t (0, 0))) t₁ y₁ (Φ t (0, 0)) = k_pos := by
  set γ : ℝ → ℝ × ℝ := fun t => Φ t (0, 0)
  set γ' : ℝ → ℝ × ℝ := fun t => V (Φ t (0, 0))
  have hγ0 : γ 0 = (0, 0) := hflow.zero (0, 0)
  have hcontγ : Continuous γ := hflow.continuous_orbit (0, 0)
  have hcontγ' : Continuous γ' := hflow.smooth.continuous.comp hcontγ
  have hpos_d : 0 < (V (0, y₁)).1 := lt_of_lt_of_le hcpos
    (hVc (0, y₁) (by simp [le_of_lt hδpos]) (by rw [abs_of_pos hy₁pos]; exact hy₁δ))
  have hderiv_t1 : HasDerivAt (fun t => (γ t).1) (V (0, y₁)).1 t₁ := by
    have := hasDerivAt_fst (hflow.deriv (0, 0) t₁)
    rwa [hγt₁] at this
  have hγt1_x : (γ t₁).1 = 0 := by rw [show γ t₁ = (0, y₁) from hγt₁]
  obtain ⟨η₁₀, hη₁₀pos, hγ_left0, hγ_right0⟩ :=
    eventually_sign_of_hasDerivAt_pos hderiv_t1 hγt1_x hpos_d
  set η₁ : ℝ := min η₁₀ (t₁ / 2)
  have hη₁pos : 0 < η₁ := lt_min hη₁₀pos (half_pos ht₁pos)
  have hγ_left1 : ∀ t ∈ Set.Ico (t₁ - η₁) t₁, (γ t).1 < 0 := fun t ht =>
    hγ_left0 t ⟨by linarith [ht.1, min_le_left η₁₀ (t₁ / 2)], ht.2⟩
  have hγ_right1 : ∀ t ∈ Set.Ioc t₁ (t₁ + η₁), 0 < (γ t).1 := fun t ht =>
    hγ_right0 t ⟨ht.1, by linarith [ht.2, min_le_left η₁₀ (t₁ / 2)]⟩
  have hp1_not : (0, y₁) ∉ γ '' Set.Icc 0 (t₁ - η₁) := by
    rintro ⟨t, ht, hteq⟩
    linarith [hflow.orbit_injective (0, 0) (hteq.trans hγt₁.symm), ht.2]
  obtain ⟨ρ₁₀, hρ₁₀pos, hρ₁₀⟩ := Metric.isOpen_iff.mp
    (isCompact_Icc.image hcontγ).isClosed.isOpen_compl (0, y₁) hp1_not
  set ρ₁ : ℝ := min ρ₁₀ (y₁ / 2)
  have hρ₁pos : 0 < ρ₁ := lt_min hρ₁₀pos (by positivity)
  set D1 : Set (ℝ × ℝ) := Metric.ball (0, y₁) ρ₁ ∩ {z : ℝ × ℝ | 0 < z.1}
  have hD1disj : ∀ z ∈ D1, z ∉ loopSet γ t₁ y₁ := by
    intro z ⟨hzb, hz1⟩ hmem
    change 0 < z.1 at hz1
    rcases hmem with ⟨t, ht, rfl⟩ | ⟨h0, _⟩
    · rcases le_or_gt t (t₁ - η₁) with hle | hgt
      · exact hρ₁₀ (Metric.ball_subset_ball (min_le_left _ _) hzb) ⟨t, ⟨ht.1, hle⟩, rfl⟩
      · rcases eq_or_lt_of_le ht.2 with ht_eq | hltt1
        · rw [ht_eq, hγt1_x] at hz1; linarith
        · linarith [hγ_left1 t ⟨le_of_lt hgt, hltt1⟩]
    · linarith
  have hy1_mem : y₁ - ρ₁ / 2 ∈ Set.Ioo 0 y₁ := ⟨by linarith [min_le_right ρ₁₀ (y₁ / 2)], by linarith⟩
  obtain ⟨r_j, hr_jpos, hr_j⟩ := hjump (y₁ - ρ₁ / 2) hy1_mem
  set x_ref : ℝ := min (ρ₁ / 2) (r_j / 2)
  have hx_ref_pos : 0 < x_ref := by positivity
  have href_D1 : (x_ref, y₁ - ρ₁ / 2) ∈ D1 := by
    refine ⟨?_, hx_ref_pos⟩
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    change max |x_ref - 0| |y₁ - ρ₁ / 2 - y₁| < ρ₁
    rw [sub_zero, sub_sub_cancel_left, abs_neg, abs_of_pos hx_ref_pos, abs_of_pos (half_pos hρ₁pos)]
    exact max_lt (by linarith [min_le_left (ρ₁ / 2) (r_j / 2)]) (by linarith)
  have href_ball : (x_ref, y₁ - ρ₁ / 2) ∈ Metric.ball (0, y₁ - ρ₁ / 2) r_j :=
    mem_ball_horiz (by rw [abs_of_pos hx_ref_pos]; linarith [min_le_right (ρ₁ / 2) (r_j / 2)]) hr_jpos
  have href_w : wind γ γ' t₁ y₁ (x_ref, y₁ - ρ₁ / 2) = k_pos := (hr_j _ href_ball).1 hx_ref_pos |>.2
  obtain ⟨ε₂, hε₂pos, hε₂⟩ := Metric.continuousAt_iff.mp (hcontγ.continuousAt (x := t₁)) ρ₁ hρ₁pos
  refine ⟨min ε₂ η₁, lt_min hε₂pos hη₁pos, fun t ht => ?_⟩
  have ht_D1 : γ t ∈ D1 := ⟨by
    rw [Metric.mem_ball, ← show γ t₁ = (0, y₁) from hγt₁]
    exact hε₂ (by rw [Real.dist_eq, abs_of_pos (by linarith [ht.1])]; linarith [ht.2, min_le_left ε₂ η₁]),
    hγ_right1 t ⟨ht.1, by linarith [ht.2, min_le_right ε₂ η₁]⟩⟩
  exact ⟨hD1disj _ ht_D1,
    (wind_on_convex_disj (le_of_lt ht₁pos) (le_of_lt hy₁pos) hγ0 hγt₁ (hflow.deriv (0, 0)) hcontγ'
      (Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_fst))
      ((convex_ball (0, y₁) ρ₁).inter convex_half_pos) hD1disj href_D1 ht_D1).trans href_w⟩

lemma case_kpos_false {V Φ} (hflow : DenseFlow V Φ)
    {δ c t₁ y₁ : ℝ} {k_pos k_neg : ℤ}
    (hδpos : 0 < δ) (hcpos : 0 < c) (ht₁pos : 0 < t₁) (hy₁pos : 0 < y₁) (hy₁δ : y₁ ≤ δ)
    (hkeq : k_pos = k_neg + 1) (hk : 0 < k_pos)
    (hVc : ∀ p : ℝ × ℝ, |p.1| ≤ δ → |p.2| ≤ δ → c ≤ (V p).1)
    (hγt₁ : Φ t₁ (0, 0) = (0, y₁))
    (hjump : ∀ y ∈ Set.Ioo 0 y₁, ∃ r > 0, ∀ z ∈ Metric.ball (0, y) r,
      (0 < z.1 → z ∉ loopSet (fun t => Φ t (0, 0)) t₁ y₁ ∧
        wind (fun t => Φ t (0, 0)) (fun t => V (Φ t (0, 0))) t₁ y₁ z = k_pos) ∧
      (z.1 < 0 → z ∉ loopSet (fun t => Φ t (0, 0)) t₁ y₁ ∧
        wind (fun t => Φ t (0, 0)) (fun t => V (Φ t (0, 0))) t₁ y₁ z = k_neg))
    (hnear_p0 : ∃ ε₀ > 0, ∀ t ∈ Set.Ioo (-ε₀) 0,
      Φ t (0, 0) ∉ loopSet (fun t => Φ t (0, 0)) t₁ y₁ ∧
      wind (fun t => Φ t (0, 0)) (fun t => V (Φ t (0, 0))) t₁ y₁ (Φ t (0, 0)) = k_neg) :
    False := by
  set γ : ℝ → ℝ × ℝ := fun t => Φ t (0, 0)
  set γ' : ℝ → ℝ × ℝ := fun t => V (Φ t (0, 0))
  have hγ0 : γ 0 = (0, 0) := hflow.zero (0, 0)
  have hcontγ' : Continuous γ' := hflow.smooth.continuous.comp (hflow.continuous_orbit (0, 0))
  obtain ⟨R₀, _, hR₀⟩ :=
    wind_eq_zero_of_large (le_of_lt ht₁pos) (le_of_lt hy₁pos) hγ0 hγt₁ (hflow.deriv (0, 0)) hcontγ'
  set S : Set (ℝ × ℝ) := {z | z ∉ loopSet γ t₁ y₁ ∧ (k_pos : ℝ) ≤ wind γ γ' t₁ y₁ z}
  have hSopen : IsOpen S := by
    rw [Metric.isOpen_iff]; intro z ⟨hznot, hzw⟩
    obtain ⟨r, hrp, hr⟩ := wind_locally_constant (le_of_lt ht₁pos) (le_of_lt hy₁pos)
      hγ0 hγt₁ (hflow.deriv (0, 0)) hcontγ' hznot
    exact ⟨r, hrp, fun w hw => ⟨(hr w hw).1, by rw [(hr w hw).2]; exact hzw⟩⟩
  have hSne : S.Nonempty := by
    obtain ⟨r, hrp, hr⟩ := hjump (y₁ / 2) ⟨by linarith, by linarith⟩
    refine ⟨(r / 2, y₁ / 2), ?_⟩
    have hm : (r / 2, y₁ / 2) ∈ Metric.ball (0, y₁ / 2) r :=
      mem_ball_horiz (by rw [abs_of_pos (half_pos hrp)]; linarith) hrp
    exact ⟨(hr _ hm).1 (half_pos hrp) |>.1, le_of_eq ((hr _ hm).1 (half_pos hrp) |>.2).symm⟩
  have hSbdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
    refine ⟨R₀, fun z ⟨_, hzw⟩ => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    rw [(hR₀ z hgt).2] at hzw
    have : (k_pos : ℤ) ≤ 0 := by exact_mod_cast hzw
    omega
  have hSinv : ∀ z ∈ S, ∀ t : ℝ, 0 ≤ t → Φ t z ∈ S := by
    intro z hzS
    by_contra hnot; push Not at hnot
    obtain ⟨tb, htb0, htbnot⟩ := hnot
    set B : Set ℝ := {t | 0 ≤ t ∧ Φ t z ∉ S}
    have hBclosed : IsClosed B :=
      isClosed_Ici.inter (hSopen.isClosed_compl.preimage (hflow.continuous_orbit z))
    have hBbdd : BddBelow B := ⟨0, fun _ ht => ht.1⟩
    set tstar : ℝ := sInf B
    have htstar_mem : tstar ∈ B := hBclosed.csInf_mem ⟨tb, htb0, htbnot⟩ hBbdd
    have htstar_pos : 0 < tstar := by
      rcases lt_or_eq_of_le htstar_mem.1 with hlt | heq
      · exact hlt
      · exfalso
        have hnotS : Φ 0 z ∉ S := heq ▸ htstar_mem.2
        rw [hflow.zero] at hnotS; exact hnotS hzS
    have hbefore : ∀ τ ∈ Set.Ico 0 tstar, Φ τ z ∈ S := fun τ hτ => by
      by_contra hnotS; linarith [csInf_le hBbdd ⟨hτ.1, hnotS⟩, hτ.2]
    set pstar : ℝ × ℝ := Φ tstar z
    have hpstar_loop : pstar ∈ loopSet γ t₁ y₁ := by
      by_contra hnotL
      obtain ⟨r, hrp, hr⟩ := wind_locally_constant (le_of_lt ht₁pos) (le_of_lt hy₁pos)
        hγ0 hγt₁ (hflow.deriv (0, 0)) hcontγ' hnotL
      obtain ⟨ε, hεp, hε⟩ := Metric.continuousAt_iff.mp ((hflow.continuous_orbit z).continuousAt (x := tstar)) r hrp
      set τ : ℝ := tstar - min (ε / 2) (tstar / 2)
      have hτin : τ ∈ Set.Ico 0 tstar :=
        ⟨by linarith [min_le_right (ε / 2) (tstar / 2)],
         by linarith [lt_min (half_pos hεp) (half_pos htstar_pos)]⟩
      have hτball : Φ τ z ∈ Metric.ball pstar r := hε (by
        rw [Real.dist_eq, abs_of_neg (by linarith [hτin.2])]; linarith [min_le_left (ε / 2) (tstar / 2)])
      exact htstar_mem.2 ⟨hnotL, (hr _ hτball).2 ▸ (hbefore τ hτin).2⟩
    have hnot_p0 : pstar ≠ (0, 0) := by
      intro hp0
      obtain ⟨ε₀, hε₀p, hε₀⟩ := hnear_p0
      set ε : ℝ := min (ε₀ / 2) (tstar / 2)
      have hεp : 0 < ε := lt_min (half_pos hε₀p) (half_pos htstar_pos)
      have hτS := hbefore (tstar - ε) ⟨by linarith [min_le_right (ε₀ / 2) (tstar / 2)], by linarith⟩
      have hΦeq : Φ (tstar - ε) z = γ (-ε) := by
        have : tstar - ε = (-ε) + tstar := by ring
        rw [this, hflow.add]; change Φ (-ε) pstar = γ (-ε); rw [hp0]
      rw [hΦeq] at hτS
      have hw := (hε₀ (-ε) ⟨by linarith [min_le_left (ε₀ / 2) (tstar / 2)], by linarith⟩).2
      have hle : (k_pos : ℝ) ≤ (k_neg : ℝ) := hw ▸ hτS.2
      have : (k_pos : ℤ) ≤ k_neg := by exact_mod_cast hle
      omega
    have hnot_arc : ∀ s ∈ Set.Ioc 0 t₁, pstar ≠ γ s := by
      intro s hs hps
      set ε : ℝ := min (s / 2) (tstar / 2)
      have hεp : 0 < ε := lt_min (half_pos hs.1) (half_pos htstar_pos)
      have hτS := hbefore (tstar - ε) ⟨by linarith [min_le_right (s / 2) (tstar / 2)], by linarith⟩
      have hΦeq : Φ (tstar - ε) z = γ (s - ε) := by
        have : tstar - ε = (-ε) + tstar := by ring
        rw [this, hflow.add]; change Φ (-ε) pstar = γ (s - ε)
        rw [hps]; simp only [γ, ← hflow.add]; ring_nf
      rw [hΦeq] at hτS
      exact hτS.1 (Or.inl ⟨s - ε, ⟨by linarith [min_le_left (s / 2) (tstar / 2)], by linarith [hs.2]⟩, rfl⟩)
    rcases hpstar_loop with ⟨s, hs, hseq⟩ | ⟨hp1, hp2⟩
    · rcases eq_or_lt_of_le hs.1 with rfl | hspos
      · exact hnot_p0 (hseq.symm.trans hγ0)
      · exact hnot_arc s ⟨hspos, hs.2⟩ hseq.symm
    · rcases eq_or_lt_of_le hp2.1 with hy0 | hypos
      · exact hnot_p0 (Prod.ext hp1 hy0.symm)
      · rcases eq_or_lt_of_le hp2.2 with hytop | hylt
        · exact hnot_arc t₁ ⟨ht₁pos, le_rfl⟩ (by rw [show γ t₁ = (0, y₁) from hγt₁]; exact Prod.ext hp1 hytop)
        · obtain ⟨r, hrp, hr⟩ := hjump pstar.2 ⟨hypos, hylt⟩
          have hpstar_eq : pstar = (0, pstar.2) := Prod.ext hp1 rfl
          have hVp : 0 < (V pstar).1 := lt_of_lt_of_le hcpos
            (hVc pstar (by rw [hp1, abs_zero]; exact le_of_lt hδpos)
              (by rw [abs_of_pos hypos]; linarith))
          obtain ⟨ε₁, hε₁p, hleft_neg, _⟩ :=
            eventually_sign_of_hasDerivAt_pos (hasDerivAt_fst (hflow.deriv z tstar)) hp1 hVp
          obtain ⟨ε₂, hε₂p, hε₂⟩ := Metric.continuousAt_iff.mp
            ((hflow.continuous_orbit z).continuousAt (x := tstar)) r hrp
          set ε : ℝ := min (ε₁ / 2) (min (ε₂ / 2) (tstar / 2))
          have hεp : 0 < ε := lt_min (half_pos hε₁p) (lt_min (half_pos hε₂p) (half_pos htstar_pos))
          have hε_le1 : ε ≤ ε₁ / 2 := min_le_left _ _
          have hε_le2 : ε ≤ ε₂ / 2 := (min_le_right (ε₁ / 2) _).trans (min_le_left _ _)
          have hε_le3 : ε ≤ tstar / 2 := (min_le_right (ε₁ / 2) _).trans (min_le_right _ _)
          set τ : ℝ := tstar - ε
          have hτin : τ ∈ Set.Ico 0 tstar := ⟨by dsimp only [τ]; linarith, by dsimp only [τ]; linarith⟩
          have hτS := hbefore τ hτin
          have hτball : Φ τ z ∈ Metric.ball (0, pstar.2) r := by
            rw [← hpstar_eq]
            exact hε₂ (by rw [Real.dist_eq, abs_of_neg (by linarith [hτin.2])]; dsimp only [τ]; linarith)
          have hτneg : (Φ τ z).1 < 0 :=
            hleft_neg τ ⟨by dsimp only [τ]; linarith, hτin.2⟩
          have hw := (hr _ hτball).2 hτneg |>.2
          have hle : (k_pos : ℝ) ≤ (k_neg : ℝ) := hw ▸ hτS.2
          have : (k_pos : ℤ) ≤ k_neg := by exact_mod_cast hle
          omega
  exact hflow.no_pos_invariant_bounded S hSne hSbdd hSinv

lemma case_kneg_false {V Φ} (hflow : DenseFlow V Φ)
    {δ c t₁ y₁ : ℝ} {k_pos k_neg : ℤ}
    (hδpos : 0 < δ) (hcpos : 0 < c) (ht₁pos : 0 < t₁) (hy₁pos : 0 < y₁) (hy₁δ : y₁ ≤ δ)
    (hkeq : k_pos = k_neg + 1) (hk : k_neg < 0)
    (hVc : ∀ p : ℝ × ℝ, |p.1| ≤ δ → |p.2| ≤ δ → c ≤ (V p).1)
    (hγt₁ : Φ t₁ (0, 0) = (0, y₁))
    (hjump : ∀ y ∈ Set.Ioo 0 y₁, ∃ r > 0, ∀ z ∈ Metric.ball (0, y) r,
      (0 < z.1 → z ∉ loopSet (fun t => Φ t (0, 0)) t₁ y₁ ∧
        wind (fun t => Φ t (0, 0)) (fun t => V (Φ t (0, 0))) t₁ y₁ z = k_pos) ∧
      (z.1 < 0 → z ∉ loopSet (fun t => Φ t (0, 0)) t₁ y₁ ∧
        wind (fun t => Φ t (0, 0)) (fun t => V (Φ t (0, 0))) t₁ y₁ z = k_neg))
    (hnear_p1 : ∃ ε₁ > 0, ∀ t ∈ Set.Ioo t₁ (t₁ + ε₁),
      Φ t (0, 0) ∉ loopSet (fun t => Φ t (0, 0)) t₁ y₁ ∧
      wind (fun t => Φ t (0, 0)) (fun t => V (Φ t (0, 0))) t₁ y₁ (Φ t (0, 0)) = k_pos) :
    False := by
  set γ : ℝ → ℝ × ℝ := fun t => Φ t (0, 0)
  set γ' : ℝ → ℝ × ℝ := fun t => V (Φ t (0, 0))
  have hγ0 : γ 0 = (0, 0) := hflow.zero (0, 0)
  have hcontγ' : Continuous γ' := hflow.smooth.continuous.comp (hflow.continuous_orbit (0, 0))
  obtain ⟨R₀, _, hR₀⟩ :=
    wind_eq_zero_of_large (le_of_lt ht₁pos) (le_of_lt hy₁pos) hγ0 hγt₁ (hflow.deriv (0, 0)) hcontγ'
  set S : Set (ℝ × ℝ) := {z | z ∉ loopSet γ t₁ y₁ ∧ wind γ γ' t₁ y₁ z ≤ (k_neg : ℝ)}
  have hSopen : IsOpen S := by
    rw [Metric.isOpen_iff]; intro z ⟨hznot, hzw⟩
    obtain ⟨r, hrp, hr⟩ := wind_locally_constant (le_of_lt ht₁pos) (le_of_lt hy₁pos)
      hγ0 hγt₁ (hflow.deriv (0, 0)) hcontγ' hznot
    exact ⟨r, hrp, fun w hw => ⟨(hr w hw).1, by rw [(hr w hw).2]; exact hzw⟩⟩
  have hSne : S.Nonempty := by
    obtain ⟨r, hrp, hr⟩ := hjump (y₁ / 2) ⟨by linarith, by linarith⟩
    refine ⟨(-r / 2, y₁ / 2), ?_⟩
    have hm : (-r / 2, y₁ / 2) ∈ Metric.ball (0, y₁ / 2) r :=
      mem_ball_horiz (by rw [neg_div, abs_neg, abs_of_pos (half_pos hrp)]; linarith) hrp
    exact ⟨(hr _ hm).2 (by linarith) |>.1, le_of_eq ((hr _ hm).2 (by linarith) |>.2)⟩
  have hSbdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)]
    refine ⟨R₀, fun z ⟨_, hzw⟩ => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    rw [(hR₀ z hgt).2] at hzw
    have : (0 : ℤ) ≤ k_neg := by exact_mod_cast hzw
    omega
  have hSinv : ∀ z ∈ S, ∀ t : ℝ, 0 ≤ t → Φ (-t) z ∈ S := by
    intro z hzS
    by_contra hnot; push Not at hnot
    obtain ⟨tb, htb0, htbnot⟩ := hnot
    set B : Set ℝ := {t | 0 ≤ t ∧ Φ (-t) z ∉ S}
    have hcont_rev : Continuous (fun t => Φ (-t) z) := (hflow.continuous_orbit z).comp continuous_neg
    have hBclosed : IsClosed B := isClosed_Ici.inter (hSopen.isClosed_compl.preimage hcont_rev)
    have hBbdd : BddBelow B := ⟨0, fun _ ht => ht.1⟩
    set tstar : ℝ := sInf B
    have htstar_mem : tstar ∈ B := hBclosed.csInf_mem ⟨tb, htb0, htbnot⟩ hBbdd
    have htstar_pos : 0 < tstar := by
      rcases lt_or_eq_of_le htstar_mem.1 with hlt | heq
      · exact hlt
      · exfalso
        have hnotS : Φ (-0) z ∉ S := heq ▸ htstar_mem.2
        rw [neg_zero, hflow.zero] at hnotS; exact hnotS hzS
    have hbefore : ∀ τ ∈ Set.Ico 0 tstar, Φ (-τ) z ∈ S := fun τ hτ => by
      by_contra hnotS; linarith [csInf_le hBbdd ⟨hτ.1, hnotS⟩, hτ.2]
    set pstar : ℝ × ℝ := Φ (-tstar) z
    have hpstar_loop : pstar ∈ loopSet γ t₁ y₁ := by
      by_contra hnotL
      obtain ⟨r, hrp, hr⟩ := wind_locally_constant (le_of_lt ht₁pos) (le_of_lt hy₁pos)
        hγ0 hγt₁ (hflow.deriv (0, 0)) hcontγ' hnotL
      obtain ⟨ε, hεp, hε⟩ := Metric.continuousAt_iff.mp (hcont_rev.continuousAt (x := tstar)) r hrp
      set τ : ℝ := tstar - min (ε / 2) (tstar / 2)
      have hτin : τ ∈ Set.Ico 0 tstar :=
        ⟨by linarith [min_le_right (ε / 2) (tstar / 2)],
         by linarith [lt_min (half_pos hεp) (half_pos htstar_pos)]⟩
      have hτball : Φ (-τ) z ∈ Metric.ball pstar r := hε (by
        rw [Real.dist_eq, abs_of_neg (by linarith [hτin.2])]; linarith [min_le_left (ε / 2) (tstar / 2)])
      exact htstar_mem.2 ⟨hnotL, (hr _ hτball).2 ▸ (hbefore τ hτin).2⟩
    have hnot_p1 : pstar ≠ (0, y₁) := by
      intro hp1
      obtain ⟨ε₁, hε₁p, hε₁⟩ := hnear_p1
      set ε : ℝ := min (ε₁ / 2) (tstar / 2)
      have hεp : 0 < ε := lt_min (half_pos hε₁p) (half_pos htstar_pos)
      have hτS := hbefore (tstar - ε) ⟨by linarith [min_le_right (ε₁ / 2) (tstar / 2)], by linarith⟩
      have hΦeq : Φ (-(tstar - ε)) z = γ (t₁ + ε) := by
        have : -(tstar - ε) = ε + (-tstar) := by ring
        rw [this, hflow.add]; change Φ ε pstar = γ (t₁ + ε)
        rw [hp1, ← hγt₁]; simp only [γ, ← hflow.add]; ring_nf
      rw [hΦeq] at hτS
      have hw := (hε₁ (t₁ + ε) ⟨by linarith, by linarith [min_le_left (ε₁ / 2) (tstar / 2)]⟩).2
      have hle : (k_pos : ℝ) ≤ (k_neg : ℝ) := hw ▸ hτS.2
      have : (k_pos : ℤ) ≤ k_neg := by exact_mod_cast hle
      omega
    have hnot_arc : ∀ s ∈ Set.Ico 0 t₁, pstar ≠ γ s := by
      intro s hs hps
      set ε : ℝ := min ((t₁ - s) / 2) (tstar / 2)
      have hεp : 0 < ε := lt_min (half_pos (sub_pos.mpr hs.2)) (half_pos htstar_pos)
      have hτS := hbefore (tstar - ε) ⟨by linarith [min_le_right ((t₁ - s) / 2) (tstar / 2)], by linarith⟩
      have hΦeq : Φ (-(tstar - ε)) z = γ (s + ε) := by
        have : -(tstar - ε) = ε + (-tstar) := by ring
        rw [this, hflow.add]; change Φ ε pstar = γ (s + ε)
        rw [hps]; simp only [γ, ← hflow.add]; ring_nf
      rw [hΦeq] at hτS
      exact hτS.1 (Or.inl ⟨s + ε, ⟨by linarith [hs.1], by linarith [min_le_left ((t₁ - s) / 2) (tstar / 2)]⟩, rfl⟩)
    rcases hpstar_loop with ⟨s, hs, hseq⟩ | ⟨hp1, hp2⟩
    · rcases eq_or_lt_of_le hs.2 with rfl | hslt
      · exact hnot_p1 (hseq.symm.trans hγt₁)
      · exact hnot_arc s ⟨hs.1, hslt⟩ hseq.symm
    · rcases eq_or_lt_of_le hp2.1 with hy0 | hypos
      · exact hnot_arc 0 ⟨le_rfl, ht₁pos⟩ (by rw [hγ0]; exact Prod.ext hp1 hy0.symm)
      · rcases eq_or_lt_of_le hp2.2 with hytop | hylt
        · exact hnot_p1 (Prod.ext hp1 hytop)
        · obtain ⟨r, hrp, hr⟩ := hjump pstar.2 ⟨hypos, hylt⟩
          have hpstar_eq : pstar = (0, pstar.2) := Prod.ext hp1 rfl
          have hVp : 0 < (V pstar).1 := lt_of_lt_of_le hcpos
            (hVc pstar (by rw [hp1, abs_zero]; exact le_of_lt hδpos)
              (by rw [abs_of_pos hypos]; linarith))
          have hderiv_neg : HasDerivAt (fun τ => -(Φ (-τ) z).1) (V pstar).1 tstar :=
            (hasDerivAt_fst (hflow.reverse.deriv z tstar)).neg.congr_deriv (by simp [pstar])
          obtain ⟨ε₁, hε₁p, hleft_neg, _⟩ :=
            eventually_sign_of_hasDerivAt_pos hderiv_neg (by simp [pstar, hp1]) hVp
          obtain ⟨ε₂, hε₂p, hε₂⟩ := Metric.continuousAt_iff.mp (hcont_rev.continuousAt (x := tstar)) r hrp
          set ε : ℝ := min (ε₁ / 2) (min (ε₂ / 2) (tstar / 2))
          have hεp : 0 < ε := lt_min (half_pos hε₁p) (lt_min (half_pos hε₂p) (half_pos htstar_pos))
          have hε_le1 : ε ≤ ε₁ / 2 := min_le_left _ _
          have hε_le2 : ε ≤ ε₂ / 2 := (min_le_right (ε₁ / 2) _).trans (min_le_left _ _)
          have hε_le3 : ε ≤ tstar / 2 := (min_le_right (ε₁ / 2) _).trans (min_le_right _ _)
          set τ : ℝ := tstar - ε
          have hτin : τ ∈ Set.Ico 0 tstar := ⟨by dsimp only [τ]; linarith, by dsimp only [τ]; linarith⟩
          have hτS := hbefore τ hτin
          have hτball : Φ (-τ) z ∈ Metric.ball (0, pstar.2) r := by
            rw [← hpstar_eq]
            exact hε₂ (by rw [Real.dist_eq, abs_of_neg (by linarith [hτin.2])]; dsimp only [τ]; linarith)
          have hτpos : 0 < (Φ (-τ) z).1 := by
            have := hleft_neg τ ⟨by dsimp only [τ]; linarith, hτin.2⟩
            linarith
          have hw := (hr _ hτball).1 hτpos |>.2
          have hle : (k_pos : ℝ) ≤ (k_neg : ℝ) := hw ▸ hτS.2
          have : (k_pos : ℤ) ≤ k_neg := by exact_mod_cast hle
          omega
  exact hflow.reverse.no_pos_invariant_bounded S hSne hSbdd hSinv

theorem mse_705193_disproof :
    ¬ ∃ (V : (ℝ × ℝ) → (ℝ × ℝ)) (Φ : ℝ → (ℝ × ℝ) → (ℝ × ℝ)),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V ∧
      (∀ x : ℝ × ℝ, Φ 0 x = x) ∧
      (∀ s t : ℝ, ∀ x : ℝ × ℝ, Φ (s + t) x = Φ s (Φ t x)) ∧
      (∀ (x : ℝ × ℝ) (t : ℝ), HasDerivAt (fun τ => Φ τ x) (V (Φ t x)) t) ∧
      (∀ x : ℝ × ℝ, Dense (Set.range (fun t : ℝ => Φ t x))) := by
  rintro ⟨V₀, Φ₀, hs, hz, ha, hd, hden⟩
  obtain ⟨V₁, Φ₁, hflow₁, hpos₁⟩ := (⟨hs, hz, ha, hd, hden⟩ : DenseFlow V₀ Φ₀).exists_normalized_pos
  obtain ⟨V, Φ, δ, c, η, t₁, y₁, hflow, hδpos, hcpos, hηpos, hηt₁, hy₁pos, hy₁δ,
    hVc, hpos_r, hneg_l, hγt₁, hdisj_open⟩ := hflow₁.exists_first_return hpos₁
  have ht₁pos : 0 < t₁ := lt_trans hηpos hηt₁
  have hcontγ' : Continuous (fun t => V (Φ t (0, 0))) :=
    hflow.smooth.continuous.comp (hflow.continuous_orbit (0, 0))
  have hdisj_Ioo : ∀ y ∈ Set.Ioo 0 y₁, (0, y) ∉ (fun t => Φ t (0, 0)) '' Set.Icc 0 t₁ := by
    intro y hy ⟨t, ht, hteq⟩
    dsimp only at hteq
    rcases eq_or_lt_of_le ht.1 with rfl | hgt0
    · rw [hflow.zero] at hteq; linarith [congrArg Prod.snd hteq, hy.1]
    · rcases eq_or_lt_of_le ht.2 with rfl | hltt1
      · rw [hγt₁] at hteq; linarith [congrArg Prod.snd hteq, hy.2]
      · exact hdisj_open t ⟨hgt0, hltt1⟩ (by rw [hteq]; exact ⟨rfl, by rw [abs_of_pos hy.1]; linarith [hy.2]⟩)
  obtain ⟨k_pos, k_neg, hkeq, hjump⟩ :=
    wind_jump_global (le_of_lt ht₁pos) hy₁pos (hflow.zero (0, 0)) hγt₁ (hflow.deriv (0, 0)) hcontγ' hdisj_Ioo
  by_cases hk : (0 : ℤ) < k_pos
  · exact case_kpos_false hflow hδpos hcpos ht₁pos hy₁pos hy₁δ hkeq hk hVc hγt₁ hjump
      (wind_near_p0 hflow hηpos hηt₁ hy₁pos hpos_r hneg_l hγt₁ hjump)
  · exact case_kneg_false hflow hδpos hcpos ht₁pos hy₁pos hy₁δ hkeq (by omega) hVc hγt₁ hjump
      (wind_near_p1 hflow hδpos hcpos ht₁pos hy₁pos hy₁δ hVc hγt₁ hjump)

end MSE705193

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_705193.main) :=
  MSE705193.mse_705193_disproof
