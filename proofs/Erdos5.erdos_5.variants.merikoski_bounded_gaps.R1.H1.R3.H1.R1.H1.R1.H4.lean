import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R3_H1_R1_H1_R1
import Mathlib

-- Proof of step Erdos5.erdos_5.variants.merikoski_bounded_gaps.R1.H1.R3.H1.R1.H1.R1.H4

-- Adapted from open-math-agents proofs/Erdos32.erdos_32.variants.log_squared.lean (Apache-2.0): rectangle residue machinery, avoidance lemma.

-- ===== piece A =====

-- Rectangle residue machinery adapted from open-math-agents proofs/Erdos32.erdos_32.variants.log_squared.lean (Apache-2.0).

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

/-! ### Factoring out finitely many zeros -/

theorem div_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) (n : ℕ)
    (hn : analyticOrderAt f a = n) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g a ≠ 0 ∧ ∀ s, f s = (s - a) ^ n * g s := by
  obtain ⟨h, hh, hha, hev⟩ := ((hf.analyticAt a).analyticOrderAt_eq_natCast).1 hn
  refine ⟨fun s => if s = a then h a else f s / (s - a) ^ n, ?_, by simpa using hha, ?_⟩
  · intro s
    by_cases hs : s = a
    · rw [hs]
      have : (fun s => if s = a then h a else f s / (s - a) ^ n) =ᶠ[𝓝 a] h := by
        filter_upwards [hev] with w hw
        by_cases hwa : w = a
        · simp [hwa]
        · simp only [hwa, if_false]
          rw [hw, smul_eq_mul]
          have : (w - a) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hwa)
          field_simp
      exact (hh.differentiableAt).congr_of_eventuallyEq this
    · have : (fun s => if s = a then h a else f s / (s - a) ^ n) =ᶠ[𝓝 s]
          (fun s => f s / (s - a) ^ n) := by
        filter_upwards [isOpen_ne.mem_nhds hs] with w hw
        simp [hw]
      apply DifferentiableAt.congr_of_eventuallyEq _ this
      exact (hf s).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.2 hs))
  · intro s
    by_cases hs : s = a
    · rw [hs]
      have := hev.self_of_nhds
      simpa using this
    · simp only [hs, if_false]
      have : (s - a) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hs)
      field_simp

theorem order_mul_unit {g : ℂ → ℂ} (hg : Differentiable ℂ g) {a u : ℂ} (hua : u ≠ a) (n : ℕ) :
    analyticOrderAt (fun s => (s - a) ^ n * g s) u = analyticOrderAt g u := by
  have h1 : AnalyticAt ℂ (fun s : ℂ => (s - a) ^ n) u := by fun_prop
  have h2 := analyticOrderAt_mul h1 (hg.analyticAt u)
  have h3 : analyticOrderAt (fun s : ℂ => (s - a) ^ n) u = 0 :=
    analyticOrderAt_eq_zero.2 (Or.inr (pow_ne_zero _ (sub_ne_zero.2 hua)))
  rw [h3, zero_add] at h2
  exact h2

/-- Factor `f = (∏_{u ∈ F} (s - u)^{ord_u f}) g` with `g` entire and nonzero on `F`. -/
theorem factor (F : Finset ℂ) : ∀ f : ℂ → ℂ, Differentiable ℂ f →
    (∀ u ∈ F, analyticOrderAt f u ≠ ⊤) →
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ u ∈ F, g u ≠ 0) ∧
      ∀ s, f s = (∏ u ∈ F, (s - u) ^ analyticOrderNatAt f u) * g s := by
  induction F using Finset.induction_on with
  | empty => intro f hf _; exact ⟨f, hf, by simp, by simp⟩
  | insert a F haF ih =>
    intro f hf hfin
    have ha := hfin a (Finset.mem_insert_self a F)
    obtain ⟨g1, hg1, hg1a, hfg1⟩ := div_zero hf a (analyticOrderNatAt f a)
      (Nat.cast_analyticOrderNatAt ha).symm
    have hord : ∀ u ∈ F, analyticOrderAt g1 u = analyticOrderAt f u := by
      intro u hu
      have hua : u ≠ a := fun h => haF (h ▸ hu)
      have : f = fun s => (s - a) ^ analyticOrderNatAt f a * g1 s := funext hfg1
      rw [this, order_mul_unit hg1 hua]
    obtain ⟨g, hg, hgF, hg1g⟩ := ih g1 hg1 (fun u hu => by
      rw [hord u hu]; exact hfin u (Finset.mem_insert_of_mem hu))
    refine ⟨g, hg, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · intro h0
        apply hg1a
        rw [hg1g, h0, mul_zero]
      · exact hgF u hu
    · intro s
      rw [hfg1, hg1g, Finset.prod_insert haF]
      have : ∀ u ∈ F, analyticOrderNatAt g1 u = analyticOrderNatAt f u := by
        intro u hu; unfold analyticOrderNatAt; rw [hord u hu]
      rw [Finset.prod_congr rfl (fun u hu => by rw [this u hu])]
      ring


/-- The log-derivative of a factorization. -/
theorem logDeriv_factor {g : ℂ → ℂ} (hg : Differentiable ℂ g) (F : Finset ℂ) (m : ℂ → ℕ)
    {s : ℂ} (hsF : ∀ u ∈ F, s ≠ u) (hgs : g s ≠ 0) :
    logDeriv (fun z => (∏ u ∈ F, (z - u) ^ m u) * g z) s =
      ∑ u ∈ F, (m u : ℂ) / (s - u) + deriv g s / g s := by
  have hP : (∏ u ∈ F, (s - u) ^ m u) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ (sub_ne_zero.2 (hsF u hu))
  rw [logDeriv_mul s hP hgs (by fun_prop) (hg s)]
  rw [logDeriv_prod (f := fun u z => (z - u) ^ m u) (x := s)
    (fun u hu => pow_ne_zero _ (sub_ne_zero.2 (hsF u hu))) (fun u _ => by fun_prop)]
  rw [logDeriv_apply g s]
  congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [logDeriv_fun_pow (by fun_prop), logDeriv_apply]
  have : deriv (fun z : ℂ => z - u) s = 1 := by simp
  rw [this]
  field_simp



/-! ## Rectangle integrals -/
/-- Boundary integral of `f` over the rectangle `[x0,x1] × [y0,y1]` (counterclockwise). -/
noncomputable def RI (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : ℂ :=
  (∫ x : ℝ in x0..x1, f (x + y0 * I)) - (∫ x : ℝ in x0..x1, f (x + y1 * I)) +
    I * (∫ y : ℝ in y0..y1, f (x1 + y * I)) - I * (∫ y : ℝ in y0..y1, f (x0 + y * I))

theorem RI_eq_zero {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f ([[x0, x1]] ×ℂ [[y0, y1]])) : RI f x0 x1 y0 y1 = 0 := by
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (x0 + y0 * I)
    (x1 + y1 * I) (by simpa using H)
  simpa [RI, smul_eq_mul] using this

theorem integral_b_div_sq_add_sq {a b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in (-a)..a, b / (x ^ 2 + b ^ 2) = 2 * Real.arctan (a / b) := by
  have hd : ∀ x ∈ [[-a, a]], HasDerivAt (fun x => Real.arctan (x / b)) (b / (x ^ 2 + b ^ 2)) x := by
    intro x _
    have h1 := (Real.hasDerivAt_arctan (x / b)).comp x ((hasDerivAt_id x).div_const b)
    have hb' : b ≠ 0 := hb.ne'
    have h2 : (1 / (1 + (x / b) ^ 2) * (1 / b)) = b / (x ^ 2 + b ^ 2) := by
      field_simp; ring
    rw [h2] at h1; exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [neg_div, Real.arctan_neg]; ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x _; positivity

theorem inv_sub_inv_horiz (x b : ℝ) (hb : 0 < b) :
    ((x : ℂ) + (-b : ℝ) * I)⁻¹ - ((x : ℂ) + b * I)⁻¹ = 2 * I * ((b / (x ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  have h1 : ((x : ℂ) + (-b : ℝ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h2 : ((x : ℂ) + b * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h3 : ((x : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < x ^ 2 + b ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((x : ℂ) + (-b : ℝ) * I) * ((x : ℂ) + b * I) = (x : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [inv_sub_inv h1 h2, hp, div_eq_iff h3]
  push_cast
  field_simp
  ring

theorem inv_sub_inv_vert (y a : ℝ) (ha : 0 < a) :
    I * ((a : ℂ) + y * I)⁻¹ - I * (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      2 * I * ((a / (y ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  have h1 : ((a : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (((-a : ℝ) : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : ((y : ℂ) ^ 2 + (a : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((a : ℂ) + y * I) * (((-a : ℝ) : ℂ) + y * I) = -((y : ℂ) ^ 2 + (a : ℂ) ^ 2) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [← mul_sub, inv_sub_inv h1 h2, hp]
  push_cast
  field_simp
  ring

theorem ii_inv_horiz {c : ℝ} (hc : c ≠ 0) (x0 x1 : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + c * I)⁻¹) volume x0 x1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.im h; simp at this; exact hc this)

theorem ii_inv_vert {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((c : ℂ) + y * I)⁻¹) volume y0 y1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.re h; simp at this; exact hc this)

theorem RI_inv_sym {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RI (fun z => z⁻¹) (-a) a (-b) b = 2 * Real.pi * I := by
  unfold RI
  have e1 : (∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (a / b)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (ii_inv_horiz (by linarith) _ _)
      (ii_inv_horiz hb.ne' _ _)]
    simp_rw [inv_sub_inv_horiz _ _ hb]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq hb]
  have e2 : I * (∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹) -
      I * (∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (b / a)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ii_inv_vert ha.ne' _ _).const_mul _)
        ((ii_inv_vert (by linarith) _ _).const_mul _)]
    simp_rw [inv_sub_inv_vert _ _ ha]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq ha]
  have hsplit : ∀ p q r t : ℂ, p - q + r - t = (p - q) + (r - t) := fun _ _ _ _ => by ring
  rw [hsplit, e1, e2]
  have hab : b / a = (a / b)⁻¹ := by rw [inv_div]
  rw [hab, Real.arctan_inv_of_pos (div_pos ha hb)]
  push_cast
  ring

/-- Integrability of `f` on the four sides of a rectangle. -/
def RIable (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume y0 y1 ∧
  IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume y0 y1

theorem RI_add {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z + g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 + RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1, intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  ring

theorem RI_sub {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z - g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 - RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_sub hf.1 hg.1, intervalIntegral.integral_sub hf.2.1 hg.2.1,
    intervalIntegral.integral_sub hf.2.2.1 hg.2.2.1, intervalIntegral.integral_sub hf.2.2.2 hg.2.2.2]
  ring

theorem RI_const_mul (k : ℂ) (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) :
    RI (fun z => k * f z) x0 x1 y0 y1 = k * RI f x0 x1 y0 y1 := by
  unfold RI
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem RI_split {f : ℂ → ℂ} {x0 m x1 y0 y1 : ℝ}
    (h1 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 m)
    (h2 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume m x1)
    (h3 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 m)
    (h4 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume m x1) :
    RI f x0 x1 y0 y1 = RI f x0 m y0 y1 + RI f m x1 y0 y1 := by
  unfold RI
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring

/-! ### General rectangles -/

/-- `z` lies on the boundary of `[x0,x1] × [y0,y1]`. -/
def OnBdry (z : ℂ) (x0 x1 y0 y1 : ℝ) : Prop :=
  (z.re ∈ [[x0, x1]] ∧ (z.im = y0 ∨ z.im = y1)) ∨ (z.im ∈ [[y0, y1]] ∧ (z.re = x0 ∨ z.re = x1))

theorem RIable_of_bdry {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (hf : ∀ z, OnBdry z x0 x1 y0 y1 → ContinuousAt f z) : RIable f x0 x1 y0 y1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ContinuousOn.intervalIntegrable <;> intro t ht <;>
    apply ContinuousAt.continuousWithinAt <;> apply ContinuousAt.comp _ (by fun_prop) <;>
    apply hf <;> simp [OnBdry, ht]

theorem RI_congr_bdry {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (h : ∀ z, OnBdry z x0 x1 y0 y1 → f z = g z) : RI f x0 x1 y0 y1 = RI g x0 x1 y0 y1 := by
  unfold RI
  have e1 : ∫ x : ℝ in x0..x1, f (x + y0 * I) = ∫ x : ℝ in x0..x1, g (x + y0 * I) :=
    intervalIntegral.integral_congr fun t ht => h _ (by simp [OnBdry, ht])
  have e2 : ∫ x : ℝ in x0..x1, f (x + y1 * I) = ∫ x : ℝ in x0..x1, g (x + y1 * I) :=
    intervalIntegral.integral_congr fun t ht => h _ (by simp [OnBdry, ht])
  have e3 : ∫ y : ℝ in y0..y1, f (x1 + y * I) = ∫ y : ℝ in y0..y1, g (x1 + y * I) :=
    intervalIntegral.integral_congr fun t ht => h _ (by simp [OnBdry, ht])
  have e4 : ∫ y : ℝ in y0..y1, f (x0 + y * I) = ∫ y : ℝ in y0..y1, g (x0 + y * I) :=
    intervalIntegral.integral_congr fun t ht => h _ (by simp [OnBdry, ht])
  rw [e1, e2, e3, e4]

theorem RI_splitY {f : ℂ → ℂ} {x0 x1 y0 m y1 : ℝ}
    (h1 : IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume y0 m)
    (h2 : IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume m y1)
    (h3 : IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume y0 m)
    (h4 : IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume m y1) :
    RI f x0 x1 y0 y1 = RI f x0 x1 y0 m + RI f x0 x1 m y1 := by
  unfold RI
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring

theorem RI_translate (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) (u : ℂ) :
    RI f x0 x1 y0 y1 =
      RI (fun z => f (z + u)) (x0 - u.re) (x1 - u.re) (y0 - u.im) (y1 - u.im) := by
  unfold RI
  have hx : ∀ c : ℝ, (∫ x : ℝ in (x0 - u.re)..(x1 - u.re), f (x + (c - u.im) * I + u)) =
      ∫ x : ℝ in x0..x1, f (x + c * I) := by
    intro c
    rw [← intervalIntegral.integral_comp_sub_right (fun x : ℝ => f (x + (c - u.im) * I + u)) u.re]
    congr 1; funext x
    congr 1
    apply Complex.ext <;> simp
  have hy : ∀ c : ℝ, (∫ y : ℝ in (y0 - u.im)..(y1 - u.im), f ((c - u.re : ℝ) + y * I + u)) =
      ∫ y : ℝ in y0..y1, f (c + y * I) := by
    intro c
    rw [← intervalIntegral.integral_comp_sub_right (fun y : ℝ => f ((c - u.re : ℝ) + y * I + u)) u.im]
    congr 1; funext y
    congr 1
    apply Complex.ext <;> simp
  have hx' := hx y0
  have hx'' := hx y1
  have hy' := hy x0
  have hy'' := hy x1
  push_cast at hx' hx'' hy' hy'' ⊢
  rw [hx', hx'', hy', hy'']

theorem RI_inv_gen {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    RI (fun z => z⁻¹) (-a) c (-b) d = 2 * Real.pi * I := by
  set e := min (min a c) (min b d) with he
  have he0 : 0 < e := lt_min (lt_min ha hc) (lt_min hb hd)
  have hea : e ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hec : e ≤ c := (min_le_left _ _).trans (min_le_right _ _)
  have heb : e ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hed : e ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  have hdiff : ∀ {p q r s : ℝ}, (0 ∉ [[p, q]] ×ℂ [[r, s]]) →
      RI (fun z => z⁻¹) p q r s = 0 := by
    intro p q r s h0
    apply RI_eq_zero
    intro z hz
    exact (differentiableAt_inv (fun h => h0 (h ▸ hz))).differentiableWithinAt
  have hH : ∀ y : ℝ, y ≠ 0 → ∀ p q : ℝ,
      IntervalIntegrable (fun x : ℝ => ((x : ℂ) + y * I)⁻¹) volume p q :=
    fun y hy p q => ii_inv_horiz hy p q
  have hV : ∀ x : ℝ, x ≠ 0 → ∀ p q : ℝ,
      IntervalIntegrable (fun y : ℝ => ((x : ℂ) + y * I)⁻¹) volume p q :=
    fun x hx p q => ii_inv_vert hx p q
  have hb0 : (-b) ≠ 0 := by linarith
  have hd0 : d ≠ 0 := by linarith
  have he0' : e ≠ 0 := he0.ne'
  have hme0 : (-e) ≠ 0 := by linarith
  rw [RI_split (m := -e) (hH _ hb0 _ _) (hH _ hb0 _ _) (hH _ hd0 _ _) (hH _ hd0 _ _),
    RI_split (x0 := -e) (m := e) (hH _ hb0 _ _) (hH _ hb0 _ _) (hH _ hd0 _ _) (hH _ hd0 _ _),
    RI_splitY (m := -e) (hV _ he0' _ _) (hV _ he0' _ _) (hV _ hme0 _ _) (hV _ hme0 _ _),
    RI_splitY (y0 := -e) (m := e) (hV _ he0' _ _) (hV _ he0' _ _) (hV _ hme0 _ _)
      (hV _ hme0 _ _),
    RI_inv_sym he0 he0]
  have z1 : RI (fun z => z⁻¹) (-a) (-e) (-b) d = 0 := hdiff (by
    intro h; rw [mem_reProdIm] at h; simp [uIcc_of_le (by linarith : -a ≤ -e)] at h; linarith)
  have z2 : RI (fun z => z⁻¹) e c (-b) d = 0 := hdiff (by
    intro h; rw [mem_reProdIm] at h; simp [uIcc_of_le hec] at h; linarith)
  have z3 : RI (fun z => z⁻¹) (-e) e (-b) (-e) = 0 := hdiff (by
    intro h; rw [mem_reProdIm] at h; simp [uIcc_of_le (by linarith : -b ≤ -e)] at h; linarith)
  have z4 : RI (fun z => z⁻¹) (-e) e e d = 0 := hdiff (by
    intro h; rw [mem_reProdIm] at h; simp [uIcc_of_le hed] at h; linarith)
  rw [z1, z2, z3, z4]
  ring

theorem RI_pole_gen {H : ℂ → ℂ} {V : Set ℂ} {x0 x1 y0 y1 : ℝ} {u : ℂ}
    (hx0 : x0 < u.re) (hx1 : u.re < x1) (hy0 : y0 < u.im) (hy1 : u.im < y1)
    (hV : IsOpen V) (hR : [[x0, x1]] ×ℂ [[y0, y1]] ⊆ V) (hH : DifferentiableOn ℂ H V) :
    RI (fun z => H z / (z - u)) x0 x1 y0 y1 = 2 * Real.pi * I * H u := by
  have huV : u ∈ V := hR (by
    rw [mem_reProdIm]
    exact ⟨mem_uIcc.2 (Or.inl ⟨hx0.le, hx1.le⟩), mem_uIcc.2 (Or.inl ⟨hy0.le, hy1.le⟩)⟩)
  have hg : DifferentiableOn ℂ (dslope H u) V :=
    (differentiableOn_dslope (hV.mem_nhds huV)).2 hH
  have hne : ∀ z, OnBdry z x0 x1 y0 y1 → z ≠ u := by
    intro z hz hzu
    subst hzu
    rcases hz with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> linarith
  have hcongr : RI (fun z => H z / (z - u)) x0 x1 y0 y1 =
      RI (fun z => dslope H u z + H u * (z - u)⁻¹) x0 x1 y0 y1 := by
    apply RI_congr_bdry
    intro z hz
    have h1 : z - u ≠ 0 := sub_ne_zero.2 (hne z hz)
    rw [dslope_of_ne _ (hne z hz), slope_def_field]
    field_simp
    ring
  have hR1 : RIable (dslope H u) x0 x1 y0 y1 := RIable_of_bdry fun z hz => by
    have : z ∈ V := hR (by
      rw [mem_reProdIm]
      rcases hz with ⟨h1, h | h⟩ | ⟨h1, h | h⟩ <;> simp_all [left_mem_uIcc, right_mem_uIcc])
    exact (hg.differentiableAt (hV.mem_nhds this)).continuousAt
  have hR2 : RIable (fun z => H u * (z - u)⁻¹) x0 x1 y0 y1 := RIable_of_bdry fun z hz =>
    (continuousAt_const.mul ((continuous_id.sub continuous_const).continuousAt.inv₀
      (sub_ne_zero.2 (hne z hz))))
  rw [hcongr, RI_add hR1 hR2, RI_eq_zero (hg.mono hR), RI_const_mul, zero_add]
  rw [RI_translate (fun z => (z - u)⁻¹) x0 x1 y0 y1 u]
  simp only [add_sub_cancel_right]
  have := RI_inv_gen (a := u.re - x0) (b := u.im - y0) (c := x1 - u.re) (d := y1 - u.im)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [neg_sub, neg_sub] at this
  rw [this]
  ring


theorem bdry_mem {z : ℂ} {x0 x1 y0 y1 : ℝ} (hz : OnBdry z x0 x1 y0 y1) :
    z ∈ [[x0, x1]] ×ℂ [[y0, y1]] := by
  rw [mem_reProdIm]
  rcases hz with ⟨h1, h | h⟩ | ⟨h1, h | h⟩ <;> simp_all [left_mem_uIcc, right_mem_uIcc]

theorem RI_sum {ι : Type*} (F : Finset ι) (f : ι → ℂ → ℂ) {x0 x1 y0 y1 : ℝ}
    (h : ∀ i ∈ F, RIable (f i) x0 x1 y0 y1) :
    RI (fun z => ∑ i ∈ F, f i z) x0 x1 y0 y1 = ∑ i ∈ F, RI (f i) x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_finsetSum (fun i hi => (h i hi).1),
    intervalIntegral.integral_finsetSum (fun i hi => (h i hi).2.1),
    intervalIntegral.integral_finsetSum (fun i hi => (h i hi).2.2.1),
    intervalIntegral.integral_finsetSum (fun i hi => (h i hi).2.2.2),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]

theorem RIable_add' {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) : RIable (fun z => f z + g z) x0 x1 y0 y1 :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, hf.2.2.1.add hg.2.2.1, hf.2.2.2.add hg.2.2.2⟩

theorem contAt_sum {ι : Type*} (F : Finset ι) (f : ι → ℂ → ℂ) {z : ℂ}
    (h : ∀ i ∈ F, ContinuousAt (f i) z) : ContinuousAt (fun w => ∑ i ∈ F, f i w) z :=
  tendsto_finsetSum F h


theorem RIable_const_mul' {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (k : ℂ) (hf : RIable f x0 x1 y0 y1) :
    RIable (fun z => k * f z) x0 x1 y0 y1 :=
  ⟨hf.1.const_mul k, hf.2.1.const_mul k, hf.2.2.1.const_mul k, hf.2.2.2.const_mul k⟩

/-- Zeros of `Z` inside the rectangle lie strictly inside it (if none on the boundary). -/
theorem zero_inside {Z : ℂ → ℂ} {σ1 c T' : ℝ}
    (hbd : ∀ z, OnBdry z σ1 c (-T') T' → Z z ≠ 0) {u : ℂ} (hZ : Z u = 0)
    (hre : σ1 ≤ u.re) (hre' : u.re ≤ c) (him : |u.im| ≤ T') :
    σ1 < u.re ∧ u.re < c ∧ -T' < u.im ∧ u.im < T' := by
  have hT : -T' ≤ u.im ∧ u.im ≤ T' := abs_le.1 him
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hre.lt_or_eq with h | h
    · exact h
    · exact absurd hZ (hbd u (Or.inr ⟨mem_uIcc.2 (Or.inl hT), Or.inl h.symm⟩))
  · rcases hre'.lt_or_eq with h | h
    · exact h
    · exact absurd hZ (hbd u (Or.inr ⟨mem_uIcc.2 (Or.inl hT), Or.inr h⟩))
  · rcases hT.1.lt_or_eq with h | h
    · exact h
    · exact absurd hZ (hbd u (Or.inl ⟨mem_uIcc.2 (Or.inl ⟨hre, hre'⟩), Or.inl h.symm⟩))
  · rcases hT.2.lt_or_eq with h | h
    · exact h
    · exact absurd hZ (hbd u (Or.inl ⟨mem_uIcc.2 (Or.inl ⟨hre, hre'⟩), Or.inr h⟩))

/-- Generalized rectangle residue theorem: `Z` entire, not identically zero (finite orders),
`F` the finite set of its zeros in the rectangle, none on the boundary,
`Lf = -Z'/Z + ε/(s-1)` with `1` inside the rectangle. -/
theorem rect_residue (Z : ℂ → ℂ) (hZd : Differentiable ℂ Z) (hZo : ∀ u, analyticOrderAt Z u ≠ ⊤)
    (ε : ℂ) (F : Finset ℂ) (σ1 c T' : ℝ)
    (hF : ∀ u, u ∈ F ↔ (Z u = 0 ∧ σ1 ≤ u.re ∧ u.re ≤ c ∧ |u.im| ≤ T'))
    (H : ℂ → ℂ) (V : Set ℂ) (hV : IsOpen V) (hσ1 : σ1 < 1) (hc : 1 < c) (hT : 0 < T')
    (hRV : [[σ1, c]] ×ℂ [[-T', T']] ⊆ V) (hH : DifferentiableOn ℂ H V)
    (hbd : ∀ z, OnBdry z σ1 c (-T') T' → Z z ≠ 0) :
    RI (fun s => H s * (-deriv Z s / Z s + ε / (s - 1))) σ1 c (-T') T' =
      2 * Real.pi * I * (ε * H 1 - ∑ ρ ∈ F, (analyticOrderNatAt Z ρ : ℂ) * H ρ) := by
  obtain ⟨g, hg, hgF, hfac⟩ := factor F Z hZd (fun u _ => hZo u)
  have hZ : (fun z => (∏ u ∈ F, (z - u) ^ analyticOrderNatAt Z u) * g z) = Z :=
    funext fun s => (hfac s).symm
  have hgR : ∀ s ∈ [[σ1, c]] ×ℂ [[-T', T']], g s ≠ 0 := by
    intro s hs hgs
    rw [mem_reProdIm, uIcc_of_le (by linarith : σ1 ≤ c), uIcc_of_le (by linarith : -T' ≤ T')]
      at hs
    have hZs : Z s = 0 := by rw [hfac s, hgs, mul_zero]
    have hsF : s ∈ F := (hF s).2 ⟨hZs, hs.1.1, hs.1.2, abs_le.2 hs.2⟩
    exact hgF s hsF hgs
  have hdg : Differentiable ℂ (deriv g) := fun z => ((hg.analyticAt z).deriv).differentiableAt
  have hHat : ∀ z ∈ [[σ1, c]] ×ℂ [[-T', T']], DifferentiableAt ℂ H z :=
    fun z hz => hH.differentiableAt (hV.mem_nhds (hRV hz))
  have hneu : ∀ z, OnBdry z σ1 c (-T') T' → ∀ u ∈ F, z ≠ u := by
    intro z hz u hu hzu
    exact hbd z hz (hzu ▸ ((hF u).1 hu).1)
  have hne1 : ∀ z, OnBdry z σ1 c (-T') T' → z ≠ 1 := by
    intro z hz hz1
    subst hz1
    rcases hz with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> simp at h <;> linarith
  set G : ℂ → ℂ := fun z => ε * (H z / (z - 1)) -
    ((∑ u ∈ F, (analyticOrderNatAt Z u : ℂ) * (H z / (z - u))) + H z * (deriv g z / g z)) with hG
  have hpt : ∀ z, OnBdry z σ1 c (-T') T' →
      H z * (-deriv Z z / Z z + ε / (z - 1)) = G z := by
    intro z hz
    have hl := logDeriv_factor hg F (analyticOrderNatAt Z) (hneu z hz) (hgR z (bdry_mem hz))
    rw [hZ, logDeriv_apply] at hl
    have hs : ∑ u ∈ F, (analyticOrderNatAt Z u : ℂ) * (H z / (z - u)) =
        H z * ∑ u ∈ F, (analyticOrderNatAt Z u : ℂ) / (z - u) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    simp only [hG]
    rw [hs, neg_div, hl]
    ring
  have hHc : ∀ z, OnBdry z σ1 c (-T') T' → ContinuousAt H z :=
    fun z hz => (hHat z (bdry_mem hz)).continuousAt
  have hpole : ∀ u : ℂ, (∀ z, OnBdry z σ1 c (-T') T' → z ≠ u) →
      RIable (fun z => H z / (z - u)) σ1 c (-T') T' := fun u hu =>
    RIable_of_bdry fun z hz =>
      (hHc z hz).div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 (hu z hz))
  have hRu : ∀ u ∈ F, RIable (fun z => (analyticOrderNatAt Z u : ℂ) * (H z / (z - u)))
      σ1 c (-T') T' :=
    fun u hu => RIable_of_bdry fun z hz =>
      continuousAt_const.mul ((hHc z hz).div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.2 (hneu z hz u hu)))
  have hRsum : RIable (fun z => ∑ u ∈ F, (analyticOrderNatAt Z u : ℂ) * (H z / (z - u)))
      σ1 c (-T') T' :=
    RIable_of_bdry fun z hz => contAt_sum F _ fun u hu =>
      continuousAt_const.mul ((hHc z hz).div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.2 (hneu z hz u hu)))
  have hRg : RIable (fun z => H z * (deriv g z / g z)) σ1 c (-T') T' :=
    RIable_of_bdry fun z hz => (hHc z hz).mul ((hdg z).continuousAt.div
      (hg z).continuousAt (hgR z (bdry_mem hz)))
  have hzero : RI (fun z => H z * (deriv g z / g z)) σ1 c (-T') T' = 0 := by
    apply RI_eq_zero
    intro z hz
    exact ((hHat z hz).mul ((hdg z).div (hg z) (hgR z hz))).differentiableWithinAt
  have h1 : RI (fun z => H z / (z - 1)) σ1 c (-T') T' = 2 * Real.pi * I * H 1 :=
    RI_pole_gen (by simpa using hσ1) (by simpa using hc) (by simpa using hT)
      (by simpa using hT) hV hRV hH
  have hu : ∀ u ∈ F, RI (fun z => (analyticOrderNatAt Z u : ℂ) * (H z / (z - u)))
      σ1 c (-T') T' = (analyticOrderNatAt Z u : ℂ) * (2 * Real.pi * I * H u) := by
    intro u huF
    obtain ⟨hz, h2, h3, h4⟩ := (hF u).1 huF
    obtain ⟨a1, a2, a3, a4⟩ := zero_inside hbd hz h2 h3 h4
    rw [RI_const_mul, RI_pole_gen a1 a2 a3 a4 hV hRV hH]
  have hpole1 := hpole 1 hne1
  rw [RI_congr_bdry hpt, hG, RI_sub (RIable_const_mul' ε hpole1) (RIable_add' hRsum hRg),
    RI_add hRsum hRg, RI_sum F _ hRu, Finset.sum_congr rfl hu, RI_const_mul, h1, hzero,
    add_zero, mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun u _ => by ring

end W5c

-- ===== piece B =====

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

section Zchi

variable {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)

/-- Entire function carrying the zeros of `L(s,χ)` (multiplied by `s-1` for the trivial character). -/
def Zc : ℂ → ℂ := if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ d else χ.LFunction

/-- Pole coefficient. -/
def epsc : ℂ := if χ = 1 then 1 else 0

theorem Zc_diff : Differentiable ℂ (Zc χ) := by
  unfold Zc
  split_ifs with h
  · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ d
  · exact DirichletCharacter.differentiable_LFunction h

theorem Zc_eq {s : ℂ} (hs : s ≠ 1) : Zc χ s = (if χ = 1 then s - 1 else 1) * χ.LFunction s := by
  unfold Zc
  split_ifs with h
  · subst h
    simp only [Function.update_of_ne hs]
  · simp

theorem L_ne_zero_two : χ.LFunction 2 ≠ 0 :=
  DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr (by
    intro h; have := congrArg Complex.re h; norm_num at this)) (by norm_num)

theorem Zc_two_ne : Zc χ 2 ≠ 0 := by
  have h2 : (2 : ℂ) ≠ 1 := by intro h; have := congrArg Complex.re h; norm_num at this
  rw [Zc_eq χ h2]
  refine mul_ne_zero ?_ (L_ne_zero_two χ)
  split_ifs
  · norm_num
  · norm_num

theorem Zc_order_ne_top (u : ℂ) : analyticOrderAt (Zc χ) u ≠ ⊤ := by
  have h1 : analyticOrderAt (Zc χ) 2 ≠ ⊤ := by
    rw [(analyticOrderAt_eq_zero).2 (Or.inr (Zc_two_ne χ))]
    exact ENat.zero_ne_top
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
    (fun z _ => (Zc_diff χ).analyticAt z) isPreconnected_univ (mem_univ 2) (mem_univ u) h1

theorem Zc_zeros_finite {K : Set ℂ} (hK : IsCompact K) :
    {s : ℂ | Zc χ s = 0 ∧ s ∈ K}.Finite := by
  by_contra hinf
  have hinf' : Set.Infinite {s : ℂ | Zc χ s = 0 ∧ s ∈ K} := hinf
  obtain ⟨p, hpK, hp⟩ := hinf'.exists_accPt_of_subset_isCompact hK (fun s hs => hs.2)
  rw [accPt_iff_frequently] at hp
  have hfr : ∃ᶠ z in 𝓝[≠] p, Zc χ z = 0 := by
    rw [frequently_nhdsWithin_iff]
    exact Filter.Frequently.mono hp (fun z hz => ⟨hz.2.1, hz.1⟩)
  have hev := ((Zc_diff χ).analyticAt p).frequently_zero_iff_eventually_zero.1 hfr
  exact Zc_order_ne_top χ p (analyticOrderAt_eq_top.2 hev)

theorem Zc_zero_iff {ρ : ℂ} (hρ : ρ ≠ 1) : Zc χ ρ = 0 ↔ χ.LFunction ρ = 0 := by
  rw [Zc_eq χ hρ]
  have : (if χ = 1 then ρ - 1 else (1 : ℂ)) ≠ 0 := by
    split_ifs
    · exact sub_ne_zero.2 hρ
    · exact one_ne_zero
  exact mul_eq_zero_iff_left this

theorem Zc_zero_re_lt {ρ : ℂ} (h : Zc χ ρ = 0) : ρ ≠ 1 ∧ χ.LFunction ρ = 0 ∧ ρ.re < 1 := by
  have hρ : ρ ≠ 1 := by
    rintro rfl
    unfold Zc at h
    split_ifs at h with hχ
    · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero d h
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp) h
  refine ⟨hρ, (Zc_zero_iff χ hρ).1 h, ?_⟩
  by_contra hlt
  rw [not_lt] at hlt
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hρ) hlt
    ((Zc_zero_iff χ hρ).1 h)

theorem L_analyticAt {ρ : ℂ} (hρ : ρ ≠ 1) : AnalyticAt ℂ χ.LFunction ρ := by
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hd : DifferentiableOn ℂ χ.LFunction ({1}ᶜ : Set ℂ) := fun s hs =>
    (DirichletCharacter.differentiableAt_LFunction χ s (Or.inl hs)).differentiableWithinAt
  exact hd.analyticAt (hopen.mem_nhds hρ)

theorem Zc_order_eq {ρ : ℂ} (hρ : ρ ≠ 1) :
    analyticOrderNatAt (Zc χ) ρ = (analyticOrderAt χ.LFunction ρ).toNat := by
  unfold analyticOrderNatAt
  congr 1
  have hmem : ({1}ᶜ : Set ℂ) ∈ 𝓝 ρ := isOpen_compl_singleton.mem_nhds hρ
  have hev : Zc χ =ᶠ[𝓝 ρ] fun s => (if χ = 1 then s - 1 else 1) * χ.LFunction s := by
    filter_upwards [hmem] with s hs
    exact Zc_eq χ hs
  rw [analyticOrderAt_congr hev]
  have hl : AnalyticAt ℂ (fun s : ℂ => if χ = 1 then s - 1 else 1) ρ := by
    split_ifs
    · fun_prop
    · fun_prop
  rw [show (fun s => (if χ = 1 then s - 1 else (1 : ℂ)) * χ.LFunction s) =
      (fun s : ℂ => if χ = 1 then s - 1 else 1) * χ.LFunction from rfl,
    analyticOrderAt_mul hl (L_analyticAt χ hρ)]
  have h0 : analyticOrderAt (fun s : ℂ => if χ = 1 then s - 1 else 1) ρ = 0 := by
    apply hl.analyticOrderAt_eq_zero.mpr
    split_ifs
    · exact sub_ne_zero.2 hρ
    · exact one_ne_zero
  rw [h0, zero_add]

theorem logderiv_eq {s : ℂ} (hs : s ≠ 1) (hL : χ.LFunction s ≠ 0) :
    -deriv (Zc χ) s / Zc χ s + epsc χ / (s - 1) = -deriv χ.LFunction s / χ.LFunction s := by
  have h1 : s - 1 ≠ 0 := sub_ne_zero.2 hs
  unfold Zc epsc
  split_ifs with h
  · subst h
    rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one d hs]
    simp only [Function.update_of_ne hs]
    change -((s - 1) * deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d)) s +
        (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d)) s) /
        ((s - 1) * (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d)) s) + 1 / (s - 1) =
      -deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d)) s /
        (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ d)) s
    field_simp
    ring
  · simp

end Zchi

end W5c

-- ===== piece B2 =====

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

section Dirichlet

variable {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)

/-- `-L'/L`. -/
def Fc (s : ℂ) : ℂ := -deriv χ.LFunction s / χ.LFunction s

theorem Fc_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    Fc χ s = LSeries ((fun n : ℕ => (χ (n : ZMod d) : ℂ)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s := by
  rw [DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs, Fc,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs]

theorem term_norm_le (s : ℂ) (n : ℕ) :
    ‖LSeries.term ((fun n : ℕ => (χ (n : ZMod d) : ℂ)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s n‖ ≤
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (s.re : ℂ) n‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  simp only [Complex.ofReal_re]
  split_ifs with h
  · exact le_rfl
  · apply div_le_div_of_nonneg_right _ (by positivity)
    simp only [Pi.mul_apply]
    rw [norm_mul]
    have := DirichletCharacter.norm_le_one χ (n : ZMod d)
    calc ‖(χ (n : ZMod d) : ℂ)‖ * ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
        1 * ‖(ArithmeticFunction.vonMangoldt n : ℂ)‖ :=
          mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = _ := one_mul _

theorem norm_Fc_le {s : ℂ} (hs : 1 < s.re) :
    ‖Fc χ s‖ ≤ ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ))
      (s.re : ℂ) n‖ := by
  have hsumm : Summable (fun n =>
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (s.re : ℂ) n‖) :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hs))
  have hs2 : Summable (fun n => ‖LSeries.term ((fun n : ℕ => (χ (n : ZMod d) : ℂ)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) s n‖) :=
    hsumm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => term_norm_le χ s n)
  rw [Fc_eq_LSeries χ hs]
  unfold LSeries
  exact (norm_tsum_le_tsum_norm hs2).trans (hs2.tsum_le_tsum (fun n => term_norm_le χ s n) hsumm)

end Dirichlet

theorem Lam_sum_eq {σ : ℝ} (hσ : 1 < σ) :
    ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n‖ =
      ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ)‖ := by
  have hre : (σ : ℂ).re = σ := rfl
  have hreal : ∀ n, LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n =
      ((‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n‖ : ℝ) : ℂ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have e : LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n =
        (((ArithmeticFunction.vonMangoldt n : ℝ) / (n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div,
        Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
    rw [e, Complex.norm_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
  unfold LSeries
  rw [tsum_congr hreal, ← Complex.ofReal_tsum]
  rw [Complex.norm_of_nonneg (tsum_nonneg (fun _ => norm_nonneg _))]

/-- The pole of `-ζ'/ζ` at `1`: `Σ Λ(n) n^{-σ} ≤ M + 1/(σ-1)` for `1 < σ ≤ 3`. -/
theorem Lam_sum_le : ∃ M : ℝ, 0 ≤ M ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 3 →
    ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n‖ ≤
      M + 1 / (σ - 1) := by
  let χ₁ : DirichletCharacter ℂ 1 := 1
  have hZ : ∀ σ : ℝ, 1 ≤ σ → Zc χ₁ (σ : ℂ) ≠ 0 := by
    intro σ hσ h
    have := (Zc_zero_re_lt χ₁ h).2.2
    simp at this
    linarith
  have hd : Continuous (deriv (Zc χ₁)) := ((Zc_diff χ₁).contDiff (n := 1)).continuous_deriv le_rfl
  have hcont : ContinuousOn (fun σ : ℝ => deriv (Zc χ₁) (σ : ℂ) / Zc χ₁ (σ : ℂ)) (Set.Icc 1 3) :=
    ((hd.comp Complex.continuous_ofReal).continuousOn).div
      (((Zc_diff χ₁).continuous.comp Complex.continuous_ofReal).continuousOn)
      (fun σ hσ => hZ σ hσ.1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun σ h1 h3 => ?_⟩
  rw [Lam_sum_eq h1]
  have hs1 : (σ : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hre : 1 < (σ : ℂ).re := by simpa using h1
  have hL : χ₁.LFunction (σ : ℂ) ≠ 0 := by
    rw [DirichletCharacter.LFunction_modOne_eq]
    exact riemannZeta_ne_zero_of_one_lt_re hre
  have hlog := logderiv_eq χ₁ hs1 hL
  have hF : LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) =
      -deriv (Zc χ₁) (σ : ℂ) / Zc χ₁ (σ : ℂ) + epsc χ₁ / ((σ : ℂ) - 1) := by
    rw [hlog, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre,
      DirichletCharacter.LFunction_modOne_eq]
  rw [hF]
  have hε : epsc χ₁ = 1 := by simp [epsc, χ₁]
  rw [hε]
  have h1' : (σ : ℝ) - 1 > 0 := by linarith
  calc ‖-deriv (Zc χ₁) (σ : ℂ) / Zc χ₁ (σ : ℂ) + 1 / ((σ : ℂ) - 1)‖
      ≤ ‖-deriv (Zc χ₁) (σ : ℂ) / Zc χ₁ (σ : ℂ)‖ + ‖1 / ((σ : ℂ) - 1)‖ := norm_add_le _ _
    _ ≤ max M 0 + 1 / (σ - 1) := by
      apply add_le_add
      · rw [neg_div, norm_neg]
        exact (hM σ ⟨h1.le, h3⟩).trans (le_max_left _ _)
      · rw [show ((σ : ℂ) - 1) = ((σ - 1 : ℝ) : ℂ) by push_cast; ring, norm_div, norm_one,
          Complex.norm_real, Real.norm_of_nonneg h1'.le]

end W5c

-- ===== piece B3 =====

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable def gW (a b h : ℝ) (n : ℕ) : ℝ :=
  ∫ u in Real.log a..Real.log b,
    Real.exp (-(Real.log n - u) ^ 2 / (2 * h ^ 2)) / (h * Real.sqrt (2 * Real.pi))

noncomputable def wW (a b h : ℝ) (s : ℂ) : ℂ :=
  (((b : ℂ) ^ s - (a : ℂ) ^ s) / s) * Complex.exp (s ^ 2 * (h : ℂ) ^ 2 / 2)

noncomputable section

namespace W5c

theorem wW_differentiableAt {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) {s : ℂ} (hs : s ≠ 0) :
    DifferentiableAt ℂ (wW a b h) s := by
  unfold wW
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (b : ℂ) ^ s) s :=
    (differentiableAt_id.const_cpow (Or.inl hb'))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => (a : ℂ) ^ s) s :=
    (differentiableAt_id.const_cpow (Or.inl ha'))
  exact ((h1.sub h2).div differentiableAt_id hs).mul (by fun_prop)

theorem wW_continuous_line {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) {c : ℝ} (hc : 0 < c) :
    Continuous (fun t : ℝ => wW a b h ((c : ℂ) + t * I)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hne : ((c : ℂ) + t * I) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have := (wW_differentiableAt (h := h) ha hb hne).continuousAt
  exact this.comp (f := fun t : ℝ => (c : ℂ) + t * I) (by fun_prop)

end W5c

-- ===== piece B4 =====

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

theorem norm_line_ge {c : ℝ} (hc : 0 < c) (t : ℝ) : c ≤ ‖(c : ℂ) + t * I‖ := by
  have h1 : ((c : ℂ) + t * I).re = c := by simp
  calc c = |((c : ℂ) + t * I).re| := by rw [h1, abs_of_pos hc]
    _ ≤ _ := Complex.abs_re_le_norm _

/-- Gaussian majorant for the transform on a vertical line. -/
theorem wnorm_gauss {b h c : ℝ} (hb : 0 < b) (hh : 0 < h) (hc : 0 < c)
    {w : ℝ → ℂ}
    (hA2 : ∀ t : ℝ, ‖w t‖ ≤ 2 * b ^ c / ‖(c : ℂ) + t * I‖ * Real.exp ((c ^ 2 - t ^ 2) * h ^ 2 / 2))
    (t : ℝ) :
    ‖w t‖ ≤ (2 * b ^ c / c * Real.exp (c ^ 2 * h ^ 2 / 2)) * Real.exp (-(h ^ 2 / 2) * t ^ 2) := by
  refine (hA2 t).trans ?_
  have h1 : 2 * b ^ c / ‖(c : ℂ) + t * I‖ ≤ 2 * b ^ c / c :=
    div_le_div_of_nonneg_left (by positivity) hc (norm_line_ge hc t)
  have h2 : Real.exp ((c ^ 2 - t ^ 2) * h ^ 2 / 2) =
      Real.exp (c ^ 2 * h ^ 2 / 2) * Real.exp (-(h ^ 2 / 2) * t ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
    (Real.exp_pos _).le

theorem wW_integrable {a b h c : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hc : 0 < c)
    (hA2 : ∀ t : ℝ, ‖wW a b h ((c : ℂ) + t * I)‖ ≤
      2 * b ^ c / ‖(c : ℂ) + t * I‖ * Real.exp ((c ^ 2 - t ^ 2) * h ^ 2 / 2)) :
    Integrable (fun t : ℝ => wW a b h ((c : ℂ) + t * I)) := by
  have hg : Integrable (fun t : ℝ => Real.exp (-(h ^ 2 / 2) * t ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  refine Integrable.mono' (hg.const_mul (2 * b ^ c / c * Real.exp (c ^ 2 * h ^ 2 / 2)))
    (wW_continuous_line ha hb hc).aestronglyMeasurable
    (Filter.Eventually.of_forall (wnorm_gauss hb hh hc hA2))

theorem wW_norm_integrable {a b h c : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hc : 0 < c)
    (hA2 : ∀ t : ℝ, ‖wW a b h ((c : ℂ) + t * I)‖ ≤
      2 * b ^ c / ‖(c : ℂ) + t * I‖ * Real.exp ((c ^ 2 - t ^ 2) * h ^ 2 / 2)) :
    Integrable (fun t : ℝ => ‖wW a b h ((c : ℂ) + t * I)‖) :=
  (wW_integrable ha hb hh hc hA2).norm

/-- Fubini step: the Dirichlet series side. -/
theorem stepA {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) {a b h c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hc : 1 < c)
    (hA1 : ∀ n : ℕ, 1 ≤ n → ((gW a b h n : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, wW a b h (c + t * Complex.I) * (n : ℂ) ^ (-(c + t * Complex.I)))
    (hA2 : ∀ t : ℝ, ‖wW a b h ((c : ℂ) + t * I)‖ ≤
      2 * b ^ c / ‖(c : ℂ) + t * I‖ * Real.exp ((c ^ 2 - t ^ 2) * h ^ 2 / 2)) :
    ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) * (gW a b h n : ℂ) =
      (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, wW a b h ((c : ℂ) + t * I) * Fc χ ((c : ℂ) + t * I) := by
  have hc0 : 0 < c := by linarith
  set Fn : ℕ → ℝ → ℂ := fun n t =>
    wW a b h ((c : ℂ) + t * I) * LSeries.term ((fun n : ℕ => (χ (n : ZMod d) : ℂ)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)))
      ((c : ℂ) + t * I) n with hFn
  have hint := wW_integrable ha hb hh hc0 hA2
  have hnint := wW_norm_integrable ha hb hh hc0 hA2
  set I0 : ℝ := ∫ t : ℝ, ‖wW a b h ((c : ℂ) + t * I)‖ with hI0
  have hterm_norm : ∀ (n : ℕ) (t : ℝ),
      ‖LSeries.term ((fun n : ℕ => (χ (n : ZMod d) : ℂ)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) ((c : ℂ) + t * I) n‖ ≤
        ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n‖ := by
    intro n t
    have := term_norm_le χ ((c : ℂ) + t * I) n
    simpa using this
  have hcont : ∀ n, Continuous (fun t : ℝ => LSeries.term ((fun n : ℕ => (χ (n : ZMod d) : ℂ)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)))
      ((c : ℂ) + t * I) n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term_zero]; fun_prop
    · simp_rw [LSeries.term_of_ne_zero hn]
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      exact continuous_const.div (Continuous.const_cpow (by fun_prop) (Or.inl hn'))
        (fun t => by simp [Complex.cpow_eq_zero_iff, hn'])
  have hFint : ∀ n, Integrable (Fn n) := by
    intro n
    have hB : ∀ t : ℝ, ‖LSeries.term ((fun n : ℕ => (χ (n : ZMod d) : ℂ)) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) ((c : ℂ) + t * I) n‖ ≤
        ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n‖ := hterm_norm n
    have := hint.bdd_mul (hcont n).aestronglyMeasurable
      (Filter.Eventually.of_forall hB)
    simpa [hFn, mul_comm] using this
  have hFnorm : ∀ n, ∫ t : ℝ, ‖Fn n t‖ ≤
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n‖ * I0 := by
    intro n
    have h1 : ∀ t : ℝ, ‖Fn n t‖ ≤
        ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n‖ *
          ‖wW a b h ((c : ℂ) + t * I)‖ := by
      intro t
      simp only [hFn, norm_mul]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hterm_norm n t) (norm_nonneg _)
    calc ∫ t : ℝ, ‖Fn n t‖ ≤ ∫ t : ℝ,
          ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n‖ *
            ‖wW a b h ((c : ℂ) + t * I)‖ :=
          integral_mono (hFint n).norm (hnint.const_mul _) h1
      _ = _ := by rw [integral_const_mul]
  have hsumm : Summable (fun n : ℕ => ∫ t : ℝ, ‖Fn n t‖) := by
    have hs0 : Summable (fun n : ℕ =>
        ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (c : ℂ) n‖) :=
      summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc))
    exact (hs0.mul_right I0).of_nonneg_of_le (fun n => integral_nonneg (fun t => norm_nonneg _))
      hFnorm
  have hfub := integral_tsum_of_summable_integral_norm hFint hsumm
  have hpt : ∀ t : ℝ, ∑' n, Fn n t =
      wW a b h ((c : ℂ) + t * I) * Fc χ ((c : ℂ) + t * I) := by
    intro t
    have hre : 1 < ((c : ℂ) + t * I).re := by simpa using hc
    rw [Fc_eq_LSeries χ hre]
    simp only [hFn]
    rw [tsum_mul_left]
    rfl
  have hterm : ∀ n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) *
      (gW a b h n : ℂ) = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, Fn n t := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hFn, LSeries.term_zero]
    · rw [hA1 n hn]
      have hn0 : n ≠ 0 := hn.ne'
      have hcalc : ∫ t : ℝ, Fn n t = (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) *
          ∫ t : ℝ, wW a b h (c + t * Complex.I) * (n : ℂ) ^ (-(c + t * Complex.I)) := by
        rw [← integral_const_mul]
        congr 1
        funext t
        simp only [hFn, LSeries.term_of_ne_zero hn0, Pi.mul_apply, Complex.cpow_neg, div_eq_mul_inv]
        ring
      rw [hcalc]
      ring
  rw [tsum_congr hterm, tsum_mul_left, hfub]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall hpt)

end W5c

-- ===== piece C1 =====

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

/-- Gaussian tail of an integrable function. -/
theorem gauss_tail {f : ℝ → ℂ} {K b T : ℝ} (hb : 0 < b) (hT : 0 ≤ T) (hf : Integrable f)
    (hK : ∀ t, ‖f t‖ ≤ K * Real.exp (-b * t ^ 2)) :
    ‖(∫ t, f t) - ∫ t in (-T)..T, f t‖ ≤ K * Real.exp (-b * T ^ 2) * Real.sqrt (Real.pi / b) := by
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg (f 0)).trans (hK 0)
    simpa using this
  have hs : MeasurableSet (Set.Icc (-T) T) := measurableSet_Icc
  have h1 : (∫ t, f t) - ∫ t in (-T)..T, f t = ∫ t in (Set.Icc (-T) T)ᶜ, f t := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ← integral_add_compl hs hf]
    ring
  rw [h1]
  have hg : Integrable (fun t : ℝ => Real.exp (-b * t ^ 2)) := integrable_exp_neg_mul_sq hb
  set φ₁ : ℝ → ℝ := (Set.Ioi 0).indicator (fun u => Real.exp (-b * u ^ 2)) with hφ₁
  set φ₂ : ℝ → ℝ := (Set.Iic 0).indicator (fun u => Real.exp (-b * u ^ 2)) with hφ₂
  have hφ₁i : Integrable φ₁ := hg.indicator measurableSet_Ioi
  have hφ₂i : Integrable φ₂ := hg.indicator measurableSet_Iic
  have hφ₁v : ∫ u, φ₁ u = Real.sqrt (Real.pi / b) / 2 := by
    rw [hφ₁, integral_indicator measurableSet_Ioi]; exact integral_gaussian_Ioi b
  have hφ₂v : ∫ u, φ₂ u = Real.sqrt (Real.pi / b) / 2 := by
    rw [hφ₂, integral_indicator measurableSet_Iic]
    have := integral_comp_neg_Iic (0 : ℝ) (fun u => Real.exp (-b * u ^ 2))
    simp only [neg_sq, neg_zero] at this
    rw [this]; exact integral_gaussian_Ioi b
  set E := Real.exp (-b * T ^ 2)
  have hpt : ∀ t, ((Set.Icc (-T) T)ᶜ).indicator (fun t => ‖f t‖) t ≤
      K * E * (φ₁ (t - T) + φ₂ (t + T)) := by
    intro t
    by_cases ht : t ∈ (Set.Icc (-T) T)ᶜ
    · rw [Set.indicator_of_mem ht]
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at ht
      have hE : 0 ≤ E := (Real.exp_pos _).le
      rcases ht with ht | ht
      · -- t < -T
        have h2 : φ₂ (t + T) = Real.exp (-b * (t + T) ^ 2) := by
          rw [hφ₂, Set.indicator_of_mem (by simp; linarith)]
        have h1 : φ₁ (t - T) = 0 := by
          rw [hφ₁, Set.indicator_of_notMem (by simp; linarith)]
        rw [h1, h2, zero_add]
        refine (hK t).trans ?_
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hK0
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        nlinarith [sq_nonneg (t + T), sq_nonneg T, mul_nonneg hT (by linarith : 0 ≤ -T - t)]
      · have h2 : φ₁ (t - T) = Real.exp (-b * (t - T) ^ 2) := by
          rw [hφ₁, Set.indicator_of_mem (by simp; linarith)]
        have h1 : φ₂ (t + T) = 0 := by
          rw [hφ₂, Set.indicator_of_notMem (by simp; linarith)]
        rw [h1, h2, add_zero]
        refine (hK t).trans ?_
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hK0
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        nlinarith [sq_nonneg (t - T), sq_nonneg T, mul_nonneg hT (by linarith : 0 ≤ t - T)]
    · rw [Set.indicator_of_notMem ht]
      have hE : 0 ≤ E := (Real.exp_pos _).le
      have : 0 ≤ φ₁ (t - T) := Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
      have : 0 ≤ φ₂ (t + T) := Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
      positivity
  have hint2 : Integrable (fun t => K * E * (φ₁ (t - T) + φ₂ (t + T))) :=
    ((hφ₁i.comp_sub_right T).add (hφ₂i.comp_add_right T)).const_mul _
  calc ‖∫ t in (Set.Icc (-T) T)ᶜ, f t‖ ≤ ∫ t in (Set.Icc (-T) T)ᶜ, ‖f t‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t, ((Set.Icc (-T) T)ᶜ).indicator (fun t => ‖f t‖) t := by
        rw [integral_indicator hs.compl]
    _ ≤ ∫ t, K * E * (φ₁ (t - T) + φ₂ (t + T)) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t =>
          Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)) hint2
          (Filter.Eventually.of_forall hpt)
    _ = K * E * Real.sqrt (Real.pi / b) := by
        rw [integral_const_mul, integral_add (hφ₁i.comp_sub_right T) (hφ₂i.comp_add_right T),
          integral_sub_right_eq_self φ₁ T, integral_add_right_eq_self φ₂ T, hφ₁v, hφ₂v]
        ring

end W5c

-- ===== piece C2 =====

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

theorem assembly_alg {f : ℂ → ℂ} {σ₁ c T₁ : ℝ} {V : ℂ}
    (hRI : RI f σ₁ c (-T₁) T₁ = 2 * Real.pi * I * V) :
    (∫ y : ℝ in (-T₁)..T₁, f (c + y * I)) = 2 * Real.pi * V +
      I * (∫ x : ℝ in σ₁..c, f (x + (-T₁ : ℝ) * I)) - I * (∫ x : ℝ in σ₁..c, f (x + T₁ * I)) +
      ∫ y : ℝ in (-T₁)..T₁, f (σ₁ + y * I) := by
  unfold RI at hRI
  have h : I * (∫ y : ℝ in (-T₁)..T₁, f (c + y * I)) = 2 * Real.pi * I * V -
      (∫ x : ℝ in σ₁..c, f (x + (-T₁ : ℝ) * I)) + (∫ x : ℝ in σ₁..c, f (x + T₁ * I)) +
      I * (∫ y : ℝ in (-T₁)..T₁, f (σ₁ + y * I)) := by
    rw [← hRI]; ring
  have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  apply mul_left_cancel₀ hI
  rw [h]
  have : I * I = -1 := Complex.I_mul_I
  linear_combination ((∫ x : ℝ in σ₁..c, f (x + T₁ * I)) - (∫ x : ℝ in σ₁..c, f (x + (-T₁ : ℝ) * I))) * this

theorem assembly {f : ℂ → ℂ} {σ₁ c T₁ : ℝ} {V : ℂ} {K b : ℝ} (hb : 0 < b) (hT : 0 ≤ T₁)
    (hRI : RI f σ₁ c (-T₁) T₁ = 2 * Real.pi * I * V)
    (hfi : Integrable (fun t : ℝ => f (c + t * I)))
    (hK : ∀ t : ℝ, ‖f (c + t * I)‖ ≤ K * Real.exp (-b * t ^ 2)) :
    ‖(1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, f (c + t * I)) - V‖ ≤
      (1 / (2 * Real.pi)) * (‖∫ x : ℝ in σ₁..c, f (x + (-T₁ : ℝ) * I)‖ +
        ‖∫ x : ℝ in σ₁..c, f (x + T₁ * I)‖ + ‖∫ y : ℝ in (-T₁)..T₁, f (σ₁ + y * I)‖ +
        K * Real.exp (-b * T₁ ^ 2) * Real.sqrt (Real.pi / b)) := by
  have hal := assembly_alg (f := f) (σ₁ := σ₁) (c := c) (T₁ := T₁) hRI
  have htail := gauss_tail (f := fun t : ℝ => f (c + t * I)) hb hT hfi hK
  set R := ∫ y : ℝ in (-T₁)..T₁, f (c + y * I)
  set Bot := ∫ x : ℝ in σ₁..c, f (x + (-T₁ : ℝ) * I)
  set Top := ∫ x : ℝ in σ₁..c, f (x + T₁ * I)
  set L := ∫ y : ℝ in (-T₁)..T₁, f (σ₁ + y * I)
  set Tl := (∫ t : ℝ, f (c + t * I)) - R
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hid : (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, f (c + t * I)) - V =
      (1 / (2 * Real.pi) : ℂ) * (Tl + I * Bot - I * Top + L) := by
    have : (∫ t : ℝ, f (c + t * I)) = Tl + R := by simp [Tl]
    rw [this, hal]
    field_simp
    ring
  rw [hid, norm_mul]
  have hn : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one]; congr 1
    rw [norm_mul]; simp [abs_of_pos hpi]
  rw [hn]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ‖Tl + I * Bot - I * Top + L‖ ≤ ‖Tl‖ + ‖I * Bot‖ + ‖I * Top‖ + ‖L‖ := by
        refine (norm_add_le _ _).trans ?_
        refine add_le_add ((norm_sub_le _ _).trans ?_) le_rfl
        exact add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
        linarith [htail]

end W5c

-- ===== piece D1 =====

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

theorem int_inv_add {δ A : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A) :
    ∫ u in (0 : ℝ)..A, 1 / (δ + u) = Real.log ((δ + A) / δ) := by
  have := intervalIntegral.integral_comp_add_left (fun x : ℝ => 1 / x) (a := 0) (b := A) δ
  simp only [add_zero] at this
  rw [this, integral_one_div_of_pos hδ (by linarith)]

theorem win_int {δ γ k : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hγ : |γ - k| ≤ 2) :
    ∫ t in k..(k + 1), 2 / (δ + |t - γ|) ≤ 4 * Real.log (4 / δ) := by
  have hcont : Continuous (fun u : ℝ => 2 / (δ + |u|)) := by
    apply Continuous.div continuous_const (by fun_prop)
    intro u; positivity
  have h1 : ∫ t in k..(k + 1), 2 / (δ + |t - γ|) = ∫ u in (k - γ)..(k - γ + 1), 2 / (δ + |u|) := by
    have := intervalIntegral.integral_comp_sub_right (fun u : ℝ => 2 / (δ + |u|)) (a := k)
      (b := k + 1) γ
    simpa [add_sub_right_comm] using this
  rw [h1]
  have hγ' := abs_le.1 hγ
  have h2 : ∫ u in (k - γ)..(k - γ + 1), 2 / (δ + |u|) ≤ ∫ u in (-2 : ℝ)..3, 2 / (δ + |u|) := by
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    · exact Filter.Eventually.of_forall (fun u => by positivity)
    · exact hcont.intervalIntegrable _ _
  refine h2.trans ?_
  have hsplit : ∫ u in (-2 : ℝ)..3, 2 / (δ + |u|) =
      (∫ u in (-2 : ℝ)..0, 2 / (δ + |u|)) + ∫ u in (0 : ℝ)..3, 2 / (δ + |u|) :=
    (intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)).symm
  have hpos : ∫ u in (0 : ℝ)..3, 2 / (δ + |u|) = 2 * Real.log ((δ + 3) / δ) := by
    have : ∫ u in (0 : ℝ)..3, 2 / (δ + |u|) = ∫ u in (0 : ℝ)..3, 2 * (1 / (δ + u)) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by norm_num)] at hu
      simp only [abs_of_nonneg hu.1]
      ring
    rw [this, intervalIntegral.integral_const_mul, int_inv_add hδ (by norm_num)]
  have hneg : ∫ u in (-2 : ℝ)..0, 2 / (δ + |u|) = 2 * Real.log ((δ + 2) / δ) := by
    have : ∫ u in (-2 : ℝ)..0, 2 / (δ + |u|) = ∫ u in (-2 : ℝ)..0, 2 * (1 / (δ + -u)) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le (by norm_num)] at hu
      simp only [abs_of_nonpos hu.2]
      ring
    rw [this, intervalIntegral.integral_const_mul]
    have h3 := intervalIntegral.integral_comp_neg (a := -2) (b := 0) (fun u : ℝ => 1 / (δ + u))
    simp only [neg_zero, neg_neg] at h3
    rw [h3, int_inv_add hδ (by norm_num)]
  rw [hsplit, hpos, hneg]
  have hl2 : Real.log ((δ + 2) / δ) ≤ Real.log (4 / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have hl3 : Real.log ((δ + 3) / δ) ≤ Real.log (4 / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ.le)
  linarith

end W5c

-- ===== piece D2 =====

-- `avoid` adapted from open-math-agents proofs/Erdos32.erdos_32.variants.log_squared.lean (Apache-2.0).

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

theorem avoid (S : Finset ℝ) {a b : ℝ} (hab : a < b) :
    ∃ y, a ≤ y ∧ y ≤ b ∧ ∀ s ∈ S, (b - a) / (2 * ((S.card : ℝ) + 1)) ≤ |y - s| := by
  set n := S.card with hn
  set d := (b - a) / (2 * ((n : ℝ) + 1)) with hd
  have hn0 : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have hd0 : 0 < d := div_pos (by linarith) hn0
  have hdn : 2 * ((n : ℝ) + 1) * d = b - a := by rw [hd]; field_simp
  let y : ℕ → ℝ := fun j => a + (2 * (j : ℝ) + 1) * d
  set B := (Finset.range (n + 1)).filter (fun j => ∃ s ∈ S, |y j - s| < d) with hB
  have hBsub : B ⊆ S.biUnion (fun s => (Finset.range (n + 1)).filter (fun j => |y j - s| < d)) := by
    intro j hj
    rw [hB, Finset.mem_filter] at hj
    obtain ⟨hj, s, hs, hjs⟩ := hj
    exact Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_filter.2 ⟨hj, hjs⟩⟩
  have hcard1 : ∀ s ∈ S,
      ((Finset.range (n + 1)).filter (fun j => |y j - s| < d)).card ≤ 1 := by
    intro s _
    apply Finset.card_le_one.2
    intro i hi j hj
    rw [Finset.mem_filter] at hi hj
    have h1 := hi.2
    have h2 := hj.2
    have h3 : |y i - y j| < 2 * d := by
      calc |y i - y j| = |(y i - s) - (y j - s)| := by ring_nf
        _ ≤ |y i - s| + |y j - s| := abs_sub _ _
        _ < 2 * d := by linarith
    have hyij : y i - y j = 2 * d * ((i : ℝ) - j) := by simp only [y]; ring
    rw [hyij, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * d)] at h3
    by_contra hne
    have hz : ((i : ℤ) - j) ≠ 0 := by omega
    have h4 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      have := Int.one_le_abs hz
      exact_mod_cast this
    nlinarith
  have hBcard : B.card ≤ n := by
    calc B.card ≤ (S.biUnion (fun s => (Finset.range (n + 1)).filter
          (fun j => |y j - s| < d))).card := Finset.card_le_card hBsub
      _ ≤ ∑ s ∈ S, ((Finset.range (n + 1)).filter (fun j => |y j - s| < d)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ s ∈ S, 1 := Finset.sum_le_sum hcard1
      _ = n := by simp [hn]
  have hlt : B.card < (Finset.range (n + 1)).card := by rw [Finset.card_range]; omega
  obtain ⟨j, hj, hjB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hjn : (j : ℝ) ≤ n := by
    have := Finset.mem_range.1 hj
    exact_mod_cast Nat.lt_succ_iff.1 this
  refine ⟨y j, ?_, ?_, ?_⟩
  · simp only [y]; have : (0 : ℝ) ≤ (2 * (j : ℝ) + 1) * d := by positivity
    linarith
  · simp only [y]
    have : (2 * (j : ℝ) + 1) * d ≤ 2 * ((n : ℝ) + 1) * d := by
      apply mul_le_mul_of_nonneg_right _ hd0.le; linarith
    linarith
  · intro s hs
    by_contra hlt'
    push Not at hlt'
    exact hjB (Finset.mem_filter.2 ⟨hj, s, hs, hlt'⟩)


/-- Avoid a finite set by a margin, and in addition avoid another (arbitrary) finite set. -/
theorem avoid2 (A B : Finset ℝ) {a b : ℝ} (hab : a < b) :
    ∃ y, a - (b - a) / 4 < y ∧ y < b + (b - a) / 4 ∧ y ∉ B ∧
      ∀ s ∈ A, (b - a) / (4 * ((A.card : ℝ) + 1)) ≤ |y - s| := by
  obtain ⟨y0, h0a, h0b, h0⟩ := avoid A hab
  set d0 := (b - a) / (2 * ((A.card : ℝ) + 1)) with hd0
  have hn : (0 : ℝ) < 2 * ((A.card : ℝ) + 1) := by positivity
  have hd0pos : 0 < d0 := div_pos (by linarith) hn
  have hd0le : d0 ≤ (b - a) / 2 := by
    rw [hd0]
    apply div_le_div_of_nonneg_left (by linarith) (by norm_num)
    have : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    linarith
  have hinf : (Set.Ioo (y0 - d0 / 2) (y0 + d0 / 2)).Infinite := Set.Ioo_infinite (by linarith)
  obtain ⟨y, hy, hyB⟩ := hinf.exists_notMem_finset B
  refine ⟨y, ?_, ?_, hyB, ?_⟩
  · linarith [hy.1]
  · linarith [hy.2]
  · intro s hs
    have := h0 s hs
    have e : (b - a) / (4 * ((A.card : ℝ) + 1)) = d0 / 2 := by rw [hd0]; field_simp; ring
    rw [e]
    have h1 : |y0 - s| ≤ |y - s| + |y0 - y| := by
      calc |y0 - s| = |(y - s) + (y0 - y)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have h2 : |y0 - y| < d0 / 2 := by rw [abs_lt]; constructor <;> linarith [hy.1, hy.2]
    linarith

end W5c

-- ===== piece D3 =====

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

/-- Local formula data at height `t₀` (the content of the local hypothesis). -/
def LocData {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (C : ℝ) (t₀ : ℝ) (F : Finset ℂ) : Prop :=
  (∀ ρ ∈ F, χ.LFunction ρ = 0 ∧ 1 / 4 ≤ ρ.re ∧ |ρ.im - t₀| ≤ 2) ∧
    ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤ C * Real.log (d * (|t₀| + 3)) ∧
    ∀ s : ℂ, 2 / 5 ≤ s.re → s.re ≤ 2 → |s.im - t₀| ≤ 1 → s ≠ 1 → χ.LFunction s ≠ 0 →
      ‖deriv χ.LFunction s / χ.LFunction s + (if χ = 1 then 1 / (s - 1) else 0) -
          ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat : ℂ) / (s - ρ)‖ ≤
        C * Real.log (d * (|t₀| + 3))

/-- Pointwise bound for `-L'/L` from the local formula. -/
theorem Fc_pointwise {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d} {C t₀ : ℝ} {F : Finset ℂ}
    (hF : LocData χ C t₀ F) {s : ℂ} (h1 : 2 / 5 ≤ s.re) (h2 : s.re ≤ 2) (h3 : |s.im - t₀| ≤ 1)
    (hs : s ≠ 1) (hL : χ.LFunction s ≠ 0) :
    ‖Fc χ s‖ ≤ (if χ = 1 then 1 / ‖s - 1‖ else 0) +
      ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) / ‖s - ρ‖ +
        C * Real.log (d * (|t₀| + 3)) := by
  have h := hF.2.2 s h1 h2 h3 hs hL
  set X := deriv χ.LFunction s / χ.LFunction s
  set Y : ℂ := if χ = 1 then 1 / (s - 1) else 0
  set S : ℂ := ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat : ℂ) / (s - ρ)
  have hFc : Fc χ s = -X := by simp [Fc, X, neg_div]
  have hX : X = (X + Y - S) - Y + S := by ring
  have hY : ‖Y‖ = if χ = 1 then 1 / ‖s - 1‖ else 0 := by
    simp only [Y]; split_ifs <;> simp
  have hS : ‖S‖ ≤ ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) / ‖s - ρ‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun ρ _ => ?_))
    rw [norm_div]; simp
  rw [hFc, norm_neg, hX]
  calc ‖(X + Y - S) - Y + S‖ ≤ ‖X + Y - S‖ + ‖Y‖ + ‖S‖ := by
        refine (norm_add_le _ _).trans ?_
        exact add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ _ := by rw [← hY]; linarith

end W5c

-- ===== piece D4 =====

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

theorem Fc_continuousAt {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) {s : ℂ} (hs : s ≠ 1)
    (hL : χ.LFunction s ≠ 0) : ContinuousAt (Fc χ) s := by
  have h1 : AnalyticAt ℂ χ.LFunction s := L_analyticAt χ hs
  have h2 : ContinuousAt (deriv χ.LFunction) s := h1.deriv.continuousAt
  unfold Fc
  exact h2.neg.div h1.continuousAt hL

theorem inv_max_le {k : ℤ} {t : ℝ} (h1 : (k : ℝ) ≤ t) (h2 : t ≤ k + 1) {n : ℝ}
    (hn : max (1 / 2) |t| ≤ n) : 1 / n ≤ 4 / (|(k : ℝ)| + 1) := by
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans hn)
  rw [div_le_div_iff₀ hnpos (by positivity)]
  have hk : |(k : ℝ)| + 1 ≤ 4 * max (1 / 2) |t| := by
    by_cases ht : 1 ≤ |t|
    · have : |(k : ℝ)| ≤ |t| + 1 := by
        rw [abs_le]
        rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩ <;> constructor <;> linarith
      have := le_max_right (1 / 2 : ℝ) |t|
      linarith
    · push Not at ht
      have hl : (-2 : ℝ) < k := by
        have := (abs_lt.1 ht).1; linarith
      have hu : (k : ℝ) < 1 := by
        have := (abs_lt.1 ht).2; linarith
      have hl' : (-2 : ℤ) < k := by exact_mod_cast hl
      have hu' : k < (1 : ℤ) := by exact_mod_cast hu
      have : k = -1 ∨ k = 0 := by omega
      have h12 := le_max_left (1 / 2 : ℝ) |t|
      rcases this with rfl | rfl <;> simp <;> linarith
  nlinarith

end W5c

-- ===== piece D5 =====

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

theorem exp_le_three {x : ℝ} (hx : x ≤ 1) : Real.exp x ≤ 3 :=
  (Real.exp_le_exp.2 hx).trans (by have := Real.exp_one_lt_d9; linarith)

/-- Weight bound on the left line. -/
theorem w_left_bound {a b h σ t : ℝ} {kk : ℤ} (hb : 2 ≤ b) (hh1 : h ≤ 1) (hh : 0 < h)
    (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 3 / 5) (h1 : (kk : ℝ) ≤ t) (h2 : t ≤ kk + 1)
    (hw : ‖wW a b h ((σ : ℂ) + t * I)‖ ≤
      2 * b ^ σ / ‖(σ : ℂ) + t * I‖ * Real.exp ((σ ^ 2 - t ^ 2) * h ^ 2 / 2)) :
    ‖wW a b h ((σ : ℂ) + t * I)‖ ≤ 24 * b ^ (3 / 5 : ℝ) / (|(kk : ℝ)| + 1) := by
  refine hw.trans ?_
  have hre : |((σ : ℂ) + t * I).re| ≤ ‖(σ : ℂ) + t * I‖ := Complex.abs_re_le_norm _
  have him : |((σ : ℂ) + t * I).im| ≤ ‖(σ : ℂ) + t * I‖ := Complex.abs_im_le_norm _
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add] at hre him
  have hn : max (1 / 2) |t| ≤ ‖(σ : ℂ) + t * I‖ := by
    apply max_le
    · rw [abs_of_pos (by linarith)] at hre; linarith
    · exact him
  have hinv := inv_max_le h1 h2 hn
  have hnpos : 0 < ‖(σ : ℂ) + t * I‖ := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans hn)
  have hbσ : b ^ σ ≤ b ^ (3 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ2
  have hexp : Real.exp ((σ ^ 2 - t ^ 2) * h ^ 2 / 2) ≤ 3 := by
    apply exp_le_three
    have hs2 : σ ^ 2 ≤ 1 := by nlinarith
    have hh2 : h ^ 2 ≤ 1 := by nlinarith
    have hh20 : 0 ≤ h ^ 2 := sq_nonneg h
    have h3 : (σ ^ 2 - t ^ 2) * h ^ 2 ≤ σ ^ 2 * h ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg t) hh20]
    have h4 : σ ^ 2 * h ^ 2 ≤ 1 := by nlinarith
    linarith
  have hb0 : 0 ≤ b ^ σ := by positivity
  calc 2 * b ^ σ / ‖(σ : ℂ) + t * I‖ * Real.exp ((σ ^ 2 - t ^ 2) * h ^ 2 / 2)
      ≤ 2 * b ^ (3 / 5 : ℝ) * (4 / (|(kk : ℝ)| + 1)) * 3 := by
        have : 2 * b ^ σ / ‖(σ : ℂ) + t * I‖ = 2 * b ^ σ * (1 / ‖(σ : ℂ) + t * I‖) := by ring
        rw [this]
        apply mul_le_mul _ hexp (Real.exp_pos _).le (by positivity)
        apply mul_le_mul (by linarith) hinv (by positivity) (by positivity)
    _ = 24 * b ^ (3 / 5 : ℝ) / (|(kk : ℝ)| + 1) := by ring

end W5c

-- ===== piece D6 =====

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

/-- Pointwise bound for the Euler-factor-free local sum on the left line. -/
theorem win_left_pt {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d} {C : ℝ} {σ t δ : ℝ} {kk : ℤ}
    {F : Finset ℂ} (hF : LocData χ C (kk : ℝ) F) (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 3 / 5)
    (h1 : (kk : ℝ) ≤ t) (h2 : t ≤ kk + 1) (hδ : 0 < δ)
    (hdist : ∀ ρ ∈ F, 1 ≤ (analyticOrderAt χ.LFunction ρ).toNat → δ ≤ |σ - ρ.re|)
    (hL : χ.LFunction ((σ : ℂ) + t * I) ≠ 0) :
    ‖Fc χ ((σ : ℂ) + t * I)‖ ≤ 5 / 2 +
      ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (2 / (δ + |t - ρ.im|)) +
        C * Real.log (d * (|(kk : ℝ)| + 3)) := by
  have hs1 : ((σ : ℂ) + t * I) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hre : ((σ : ℂ) + t * I).re = σ := by simp
  have him : ((σ : ℂ) + t * I).im = t := by simp
  have hp := Fc_pointwise hF (s := (σ : ℂ) + t * I) (by rw [hre]; linarith) (by rw [hre]; linarith)
    (by rw [him]; rw [abs_le]; constructor <;> linarith) hs1 hL
  refine hp.trans ?_
  have hε : (if χ = 1 then 1 / ‖(σ : ℂ) + t * I - 1‖ else 0) ≤ 5 / 2 := by
    split_ifs
    · have : 2 / 5 ≤ ‖(σ : ℂ) + t * I - 1‖ := by
        have := Complex.abs_re_le_norm ((σ : ℂ) + t * I - 1)
        simp at this
        rw [abs_of_neg (by linarith)] at this
        linarith
      rw [div_le_iff₀ (by linarith)]; linarith
    · norm_num
  have hsum : ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) / ‖(σ : ℂ) + t * I - ρ‖ ≤
      ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (2 / (δ + |t - ρ.im|)) := by
    apply Finset.sum_le_sum
    intro ρ hρ
    rcases Nat.eq_zero_or_pos (analyticOrderAt χ.LFunction ρ).toNat with h0 | h0
    · simp [h0]
    · have hd := hdist ρ hρ h0
      have hn1 : |σ - ρ.re| ≤ ‖(σ : ℂ) + t * I - ρ‖ := by
        have := Complex.abs_re_le_norm ((σ : ℂ) + t * I - ρ)
        simpa using this
      have hn2 : |t - ρ.im| ≤ ‖(σ : ℂ) + t * I - ρ‖ := by
        have := Complex.abs_im_le_norm ((σ : ℂ) + t * I - ρ)
        simpa using this
      have hpos : 0 < ‖(σ : ℂ) + t * I - ρ‖ := lt_of_lt_of_le hδ (hd.trans hn1)
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [div_le_div_iff₀ hpos (by positivity)]
      linarith
  linarith

end W5c

-- ===== piece D7 =====

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

theorem win_left {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d} {C : ℝ} (hC : 0 ≤ C)
    {a b h σ δ : ℝ} {kk : ℤ} (ha : 0 < a) (hb : 2 ≤ b) (hh : 0 < h) (hh1 : h ≤ 1)
    (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 3 / 5)
    (hw : ∀ t : ℝ, ‖wW a b h ((σ : ℂ) + t * I)‖ ≤
      2 * b ^ σ / ‖(σ : ℂ) + t * I‖ * Real.exp ((σ ^ 2 - t ^ 2) * h ^ 2 / 2))
    {F : Finset ℂ} (hF : LocData χ C (kk : ℝ) F) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hdist : ∀ ρ ∈ F, 1 ≤ (analyticOrderAt χ.LFunction ρ).toNat → δ ≤ |σ - ρ.re|)
    (hnz : ∀ t : ℝ, (kk : ℝ) ≤ t → t ≤ kk + 1 → χ.LFunction ((σ : ℂ) + t * I) ≠ 0) :
    ∫ t in (kk : ℝ)..(kk + 1), ‖wW a b h ((σ : ℂ) + t * I)‖ * ‖Fc χ ((σ : ℂ) + t * I)‖ ≤
      24 * b ^ (3 / 5 : ℝ) / (|(kk : ℝ)| + 1) *
        (5 / 2 + 4 * Real.log (4 / δ) * (C * Real.log (d * (|(kk : ℝ)| + 3))) +
          C * Real.log (d * (|(kk : ℝ)| + 3))) := by
  set Lk := Real.log (d * (|(kk : ℝ)| + 3)) with hLk
  set Bw := 24 * b ^ (3 / 5 : ℝ) / (|(kk : ℝ)| + 1) with hBw
  have hBw0 : 0 ≤ Bw := by positivity
  set m : ℂ → ℝ := fun ρ => ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) with hm
  have hm0 : ∀ ρ, 0 ≤ m ρ := fun ρ => Nat.cast_nonneg _
  set G : ℝ → ℝ := fun t => Bw * (5 / 2 + ∑ ρ ∈ F, m ρ * (2 / (δ + |t - ρ.im|)) + C * Lk) with hG
  have hGc : Continuous G := by
    apply Continuous.mul continuous_const
    apply Continuous.add (Continuous.add continuous_const _) continuous_const
    apply continuous_finsetSum
    intro ρ _
    apply Continuous.mul continuous_const
    apply Continuous.div continuous_const (by fun_prop)
    intro u; positivity
  have hpt : ∀ t ∈ Set.uIcc (kk : ℝ) (kk + 1),
      ‖wW a b h ((σ : ℂ) + t * I)‖ * ‖Fc χ ((σ : ℂ) + t * I)‖ ≤ G t := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    have h1 := w_left_bound (a := a) hb hh1 hh hσ1 hσ2 ht.1 ht.2 (hw t)
    have h2 := win_left_pt hF hσ1 hσ2 ht.1 ht.2 hδ hdist (hnz t ht.1 ht.2)
    exact mul_le_mul h1 h2 (norm_nonneg _) hBw0
  have hcontI : ContinuousOn (fun t : ℝ => ‖wW a b h ((σ : ℂ) + t * I)‖ *
      ‖Fc χ ((σ : ℂ) + t * I)‖) (Set.uIcc (kk : ℝ) (kk + 1)) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    apply ContinuousAt.continuousWithinAt
    have hs1 : ((σ : ℂ) + t * I) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hw1 : ContinuousAt (fun t : ℝ => wW a b h ((σ : ℂ) + t * I)) t :=
      (wW_continuous_line (h := h) ha (by linarith) (by linarith : 0 < σ)).continuousAt
    have hF1 : ContinuousAt (fun t : ℝ => Fc χ ((σ : ℂ) + t * I)) t :=
      (Fc_continuousAt χ hs1 (hnz t ht.1 ht.2)).comp (f := fun t : ℝ => (σ : ℂ) + t * I)
        (by fun_prop)
    exact hw1.norm.mul hF1.norm
  calc ∫ t in (kk : ℝ)..(kk + 1), ‖wW a b h ((σ : ℂ) + t * I)‖ * ‖Fc χ ((σ : ℂ) + t * I)‖
      ≤ ∫ t in (kk : ℝ)..(kk + 1), G t :=
        intervalIntegral.integral_mono_on (by linarith) (hcontI.intervalIntegrable)
          (hGc.intervalIntegrable _ _) (fun t ht => hpt t (by rwa [Set.uIcc_of_le (by linarith)]))
    _ = Bw * (5 / 2 + (∑ ρ ∈ F, m ρ * ∫ t in (kk : ℝ)..(kk + 1), (2 / (δ + |t - ρ.im|))) + C * Lk) := by
        have hint : ∀ ρ ∈ F, IntervalIntegrable (fun t : ℝ => m ρ * (2 / (δ + |t - ρ.im|))) volume
            (kk : ℝ) (kk + 1) := by
          intro ρ _
          apply Continuous.intervalIntegrable
          apply Continuous.mul continuous_const
          apply Continuous.div continuous_const (by fun_prop)
          intro u; positivity
        have hsumint : IntervalIntegrable (fun t : ℝ => ∑ ρ ∈ F, m ρ * (2 / (δ + |t - ρ.im|))) volume
            (kk : ℝ) (kk + 1) := by
          apply Continuous.intervalIntegrable
          apply continuous_finsetSum
          intro ρ _
          apply Continuous.mul continuous_const
          apply Continuous.div continuous_const (by fun_prop)
          intro u; positivity
        simp only [hG]
        rw [intervalIntegral.integral_const_mul]
        congr 1
        rw [intervalIntegral.integral_add (intervalIntegrable_const.add hsumint)
          intervalIntegrable_const,
          intervalIntegral.integral_add intervalIntegrable_const hsumint,
          intervalIntegral.integral_finsetSum hint]
        simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
        simp
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hBw0
        have hsum : ∑ ρ ∈ F, m ρ * ∫ t in (kk : ℝ)..(kk + 1), (2 / (δ + |t - ρ.im|)) ≤
            ∑ ρ ∈ F, m ρ * (4 * Real.log (4 / δ)) := by
          apply Finset.sum_le_sum
          intro ρ hρ
          apply mul_le_mul_of_nonneg_left _ (hm0 ρ)
          have := win_int (δ := δ) (γ := ρ.im) (k := (kk : ℝ)) hδ hδ1 (hF.1 ρ hρ).2.2
          exact this
        have hMk : ∑ ρ ∈ F, m ρ ≤ C * Lk := hF.2.1
        have hlog : 0 ≤ 4 * Real.log (4 / δ) := by
          have : 1 ≤ 4 / δ := by rw [le_div_iff₀ hδ]; linarith
          have := Real.log_nonneg this
          linarith
        have h2 : ∑ ρ ∈ F, m ρ * (4 * Real.log (4 / δ)) ≤ 4 * Real.log (4 / δ) * (C * Lk) := by
          rw [← Finset.sum_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left hMk hlog
        linarith

end W5c

-- ===== piece D8 =====

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

theorem harm_real (K : ℕ) : ∑ i ∈ Finset.range K, 1 / ((i : ℝ) + 1) ≤ 1 + Real.log K := by
  have := harmonic_le_one_add_log K
  have h2 : ((harmonic K : ℚ) : ℝ) = ∑ i ∈ Finset.range K, 1 / ((i : ℝ) + 1) := by
    simp [harmonic]
  rw [← h2]; exact_mod_cast this

theorem win_sum_coeff (K : ℕ) :
    ∑ j ∈ Finset.range (2 * K), 1 / (|((-(K : ℝ) + j))| + 1) ≤ 2 * (1 + Real.log K) := by
  rw [two_mul, Finset.sum_range_add]
  have h1 : ∑ i ∈ Finset.range K, 1 / (|(-(K : ℝ) + i)| + 1) ≤
      ∑ i ∈ Finset.range K, 1 / ((i : ℝ) + 1) := by
    rw [← Finset.sum_range_reflect (fun i : ℕ => 1 / ((i : ℝ) + 1)) K]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have hle : (i : ℝ) + 1 ≤ K := by exact_mod_cast hi'
    rw [abs_of_nonpos (by linarith)]
    have : ((K - 1 - i : ℕ) : ℝ) = K - 1 - i := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [this]
    apply one_div_le_one_div_of_le (by linarith)
    linarith
  have h2 : ∑ i ∈ Finset.range K, 1 / (|(-(K : ℝ) + ((K + i : ℕ) : ℝ))| + 1) =
      ∑ i ∈ Finset.range K, 1 / ((i : ℝ) + 1) := by
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    rw [show -(K : ℝ) + (K + i) = i by ring, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [h2]
  have := harm_real K
  linarith

/-- Sum of window integrals. -/
theorem left_sum {g : ℝ → ℝ} {K : ℕ} {B Q : ℝ} (hB : 0 ≤ B)
    (hint : ∀ kk : ℤ, -(K : ℤ) ≤ kk → kk < K → IntervalIntegrable g volume (kk : ℝ) (kk + 1))
    (hwin : ∀ kk : ℤ, -(K : ℤ) ≤ kk → kk < K →
      ∫ t in (kk : ℝ)..(kk + 1), g t ≤ B / (|(kk : ℝ)| + 1) * Q) (hQ : 0 ≤ Q) :
    ∫ t in (-(K : ℝ))..K, g t ≤ B * Q * (2 * (1 + Real.log K)) := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := g) (μ := volume) (a := fun j : ℕ => -(K : ℝ) + j) (n := 2 * K)
    (fun k hk => by
      have h1 := hint ((k : ℤ) - K) (by omega) (by omega)
      have e1 : (((k : ℤ) - K : ℤ) : ℝ) = -(K : ℝ) + k := by push_cast; ring
      have e2 : (-(K : ℝ) + ((k + 1 : ℕ) : ℝ)) = -(K : ℝ) + k + 1 := by push_cast; ring
      rw [e1] at h1
      rw [e2]
      exact h1)
  simp only [Nat.cast_zero, add_zero] at hsum
  have hend : (-(K : ℝ) + ((2 * K : ℕ) : ℝ)) = K := by push_cast; ring
  rw [hend] at hsum
  rw [← hsum]
  calc ∑ j ∈ Finset.range (2 * K), ∫ x in (-(K : ℝ) + j)..(-(K : ℝ) + ((j + 1 : ℕ) : ℝ)), g x
      ≤ ∑ j ∈ Finset.range (2 * K), B * Q * (1 / (|(-(K : ℝ) + j)| + 1)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.1 hj
        have := hwin ((j : ℤ) - K) (by omega) (by omega)
        have e1 : (((j : ℤ) - K : ℤ) : ℝ) = -(K : ℝ) + j := by push_cast; ring
        rw [e1] at this
        have e2 : (-(K : ℝ) + ((j + 1 : ℕ) : ℝ)) = -(K : ℝ) + j + 1 := by push_cast; ring
        rw [e2]
        refine this.trans (le_of_eq ?_)
        ring
    _ = B * Q * ∑ j ∈ Finset.range (2 * K), 1 / (|(-(K : ℝ) + j)| + 1) := by rw [Finset.mul_sum]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (win_sum_coeff K) (by positivity)

end W5c

-- ===== piece D9 =====

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

/-- `-L'/L` on a horizontal side `|t| ≥ 2`. -/
theorem Fc_horiz {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d} {C : ℝ} (hC : 0 ≤ C)
    {σ t δ : ℝ} {kk : ℤ} {F : Finset ℂ} (hF : LocData χ C (kk : ℝ) F)
    (hσ1 : 2 / 5 ≤ σ) (hσ2 : σ ≤ 2) (ht : |t - kk| ≤ 1) (ht2 : 2 ≤ |t|) (hδ : 0 < δ)
    (hdist : ∀ ρ ∈ F, 1 ≤ (analyticOrderAt χ.LFunction ρ).toNat → δ ≤ |t - ρ.im|)
    (hL : χ.LFunction ((σ : ℂ) + t * I) ≠ 0) :
    ‖Fc χ ((σ : ℂ) + t * I)‖ ≤ 1 / 2 + C * Real.log (d * (|(kk : ℝ)| + 3)) / δ +
      C * Real.log (d * (|(kk : ℝ)| + 3)) := by
  have hre : ((σ : ℂ) + t * I).re = σ := by simp
  have him : ((σ : ℂ) + t * I).im = t := by simp
  have hs1 : ((σ : ℂ) + t * I) ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; rw [this] at ht2; norm_num at ht2
  have hp := Fc_pointwise hF (s := (σ : ℂ) + t * I) (by rw [hre]; exact hσ1) (by rw [hre]; exact hσ2)
    (by rw [him]; exact abs_le.2 ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩) hs1 hL
  refine hp.trans ?_
  have hε : (if χ = 1 then 1 / ‖(σ : ℂ) + t * I - 1‖ else 0) ≤ 1 / 2 := by
    split_ifs
    · have : 2 ≤ ‖(σ : ℂ) + t * I - 1‖ := by
        have := Complex.abs_im_le_norm ((σ : ℂ) + t * I - 1)
        simp at this
        linarith
      rw [div_le_iff₀ (by linarith)]; linarith
    · norm_num
  have hsum : ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) / ‖(σ : ℂ) + t * I - ρ‖ ≤
      ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (1 / δ) := by
    apply Finset.sum_le_sum
    intro ρ hρ
    rcases Nat.eq_zero_or_pos (analyticOrderAt χ.LFunction ρ).toNat with h0 | h0
    · simp [h0]
    · have hd := hdist ρ hρ h0
      have hn2 : |t - ρ.im| ≤ ‖(σ : ℂ) + t * I - ρ‖ := by
        have := Complex.abs_im_le_norm ((σ : ℂ) + t * I - ρ)
        simpa using this
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply one_div_le_one_div_of_le hδ (hd.trans hn2)
  have hM : ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * (1 / δ) ≤
      C * Real.log (d * (|(kk : ℝ)| + 3)) / δ := by
    rw [← Finset.sum_mul]
    calc _ ≤ (C * Real.log (d * (|(kk : ℝ)| + 3))) * (1 / δ) :=
          mul_le_mul_of_nonneg_right hF.2.1 (by positivity)
      _ = _ := by ring
  linarith

end W5c

-- ===== piece E1 =====

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

/-- `b · X ≤ b² + b^{3/5} X²` for `X ≥ 1`, `b ≥ 1`. -/
theorem arith_key {b X : ℝ} (hb : 1 ≤ b) (hX : 1 ≤ X) :
    b * X ≤ b ^ 2 + b ^ (3 / 5 : ℝ) * X ^ 2 := by
  by_cases h : X ≤ b
  · have : b * X ≤ b * b := mul_le_mul_of_nonneg_left h (by linarith)
    nlinarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ b) (3 / 5 : ℝ), sq_nonneg X,
      mul_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ b) (3 / 5 : ℝ)) (sq_nonneg X)]
  · push Not at h
    have h1 : b = b ^ (3 / 5 : ℝ) * b ^ (2 / 5 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have h2 : b ^ (2 / 5 : ℝ) ≤ X ^ (2 / 5 : ℝ) :=
      Real.rpow_le_rpow (by linarith) h.le (by norm_num)
    have h3 : X ^ (2 / 5 : ℝ) ≤ X := by
      calc X ^ (2 / 5 : ℝ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
        _ = X := Real.rpow_one X
    have hb35 : 0 ≤ b ^ (3 / 5 : ℝ) := Real.rpow_nonneg (by linarith) _
    have : b * X ≤ b ^ (3 / 5 : ℝ) * X * X := by
      calc b * X = b ^ (3 / 5 : ℝ) * b ^ (2 / 5 : ℝ) * X := by rw [← h1]
        _ ≤ b ^ (3 / 5 : ℝ) * X * X := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact mul_le_mul_of_nonneg_left (h2.trans h3) hb35
    nlinarith [sq_nonneg b]

end W5c

-- ===== piece E2 =====

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

theorem card_filter_le_sum {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (F : Finset ℂ) :
    (((F.filter (fun ρ => 1 ≤ (analyticOrderAt χ.LFunction ρ).toNat)).card : ℕ) : ℝ) ≤
      ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) := by
  calc (((F.filter (fun ρ => 1 ≤ (analyticOrderAt χ.LFunction ρ).toNat)).card : ℕ) : ℝ)
      = ∑ ρ ∈ F.filter (fun ρ => 1 ≤ (analyticOrderAt χ.LFunction ρ).toNat), (1 : ℝ) := by simp
    _ ≤ ∑ ρ ∈ F.filter (fun ρ => 1 ≤ (analyticOrderAt χ.LFunction ρ).toNat),
          ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) := by
        apply Finset.sum_le_sum
        intro ρ hρ
        exact_mod_cast (Finset.mem_filter.1 hρ).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Nat.cast_nonneg _)

/-- Choice of the left line. -/
theorem select_sigma {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) {C : ℝ} (hC : 0 ≤ C)
    (F : ℤ → Finset ℂ) (hF : ∀ k : ℤ, LocData χ C (k : ℝ) (F k)) (K : ℕ) {L₁ : ℝ}
    (hL₁ : ∀ k : ℤ, |k| ≤ K → Real.log (d * (|(k : ℝ)| + 3)) ≤ L₁) :
    ∃ σ₁ δ : ℝ, 1 / 2 ≤ σ₁ ∧ σ₁ ≤ 3 / 5 ∧ 0 < δ ∧ δ ≤ 1 ∧
      1 / δ ≤ 67 * (1 + (2 * K + 1) * C * L₁) ∧
      (∀ k : ℤ, -(K : ℤ) ≤ k → k ≤ K → ∀ ρ ∈ F k, 1 ≤ (analyticOrderAt χ.LFunction ρ).toNat →
        δ ≤ |σ₁ - ρ.re|) ∧
      (∀ ρ : ℂ, Zc χ ρ = 0 → |ρ.im| ≤ K → 1 / 2 ≤ ρ.re → ρ.re ≤ 2 → ρ.re ≠ σ₁) := by
  classical
  set Aset : Finset ℂ := (Finset.Icc (-(K : ℤ)) K).biUnion
    (fun k => (F k).filter (fun ρ => 1 ≤ (analyticOrderAt χ.LFunction ρ).toNat)) with hAset
  set A : Finset ℝ := Aset.image Complex.re with hA
  have hKc : IsCompact ((Set.Icc (1 / 2 : ℝ) 2) ×ℂ (Set.Icc (-(K : ℝ)) K)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hfin := Zc_zeros_finite χ hKc
  set B : Finset ℝ := hfin.toFinset.image Complex.re with hB
  have hcardA : (A.card : ℝ) ≤ (2 * K + 1) * C * L₁ := by
    have h1 : A.card ≤ Aset.card := Finset.card_image_le
    have h2 : Aset.card ≤ ∑ k ∈ Finset.Icc (-(K : ℤ)) K,
        ((F k).filter (fun ρ => 1 ≤ (analyticOrderAt χ.LFunction ρ).toNat)).card :=
      Finset.card_biUnion_le
    have h3 : ((∑ k ∈ Finset.Icc (-(K : ℤ)) K,
        ((F k).filter (fun ρ => 1 ≤ (analyticOrderAt χ.LFunction ρ).toNat)).card : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.Icc (-(K : ℤ)) K, C * L₁ := by
      push_cast
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Finset.mem_Icc.1 hk
      have habs : |k| ≤ K := abs_le.2 ⟨hk'.1, hk'.2⟩
      refine (card_filter_le_sum χ (F k)).trans ((hF k).2.1.trans ?_)
      exact mul_le_mul_of_nonneg_left (hL₁ k habs) hC
    have h4 : ∑ k ∈ Finset.Icc (-(K : ℤ)) K, C * L₁ = (2 * K + 1) * (C * L₁) := by
      rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
      have : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
      rw [this]; push_cast; ring
    have h5 : (A.card : ℝ) ≤ Aset.card := by exact_mod_cast h1
    have h6 : (Aset.card : ℝ) ≤ ((∑ k ∈ Finset.Icc (-(K : ℤ)) K,
        ((F k).filter (fun ρ => 1 ≤ (analyticOrderAt χ.LFunction ρ).toNat)).card : ℕ) : ℝ) := by
      exact_mod_cast h2
    nlinarith
  obtain ⟨σ₁, h1, h2, hBn, hdist⟩ := avoid2 A B (a := 0.52) (b := 0.58) (by norm_num)
  have hpos : (0 : ℝ) < (0.58 - 0.52) / (4 * ((A.card : ℝ) + 1)) := by positivity
  refine ⟨σ₁, (0.58 - 0.52) / (4 * ((A.card : ℝ) + 1)), by linarith, by linarith, hpos, ?_, ?_, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    linarith
  · rw [one_div_div]
    have : (4 * ((A.card : ℝ) + 1)) / (0.58 - 0.52) = (200 / 3) * ((A.card : ℝ) + 1) := by
      norm_num; ring
    rw [this]
    have : (0 : ℝ) ≤ C * L₁ := by
      have h0 := hL₁ 0 (by simp)
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
      have : 0 ≤ Real.log (d * (|((0 : ℤ) : ℝ)| + 3)) :=
        Real.log_nonneg (by simp; linarith)
      exact mul_nonneg hC (this.trans h0)
    nlinarith
  · intro k hk1 hk2 ρ hρ hm
    have hmem : ρ.re ∈ A := by
      rw [hA, Finset.mem_image]
      refine ⟨ρ, ?_, rfl⟩
      rw [hAset, Finset.mem_biUnion]
      exact ⟨k, Finset.mem_Icc.2 ⟨hk1, hk2⟩, Finset.mem_filter.2 ⟨hρ, hm⟩⟩
    have := hdist ρ.re hmem
    exact this
  · intro ρ hρ him hre1 hre2 heq
    apply hBn
    rw [hB, Finset.mem_image]
    refine ⟨ρ, ?_, heq⟩
    rw [Set.Finite.mem_toFinset]
    refine ⟨hρ, ?_⟩
    rw [Complex.mem_reProdIm]
    exact ⟨⟨hre1, hre2⟩, abs_le.1 him⟩

end W5c

-- ===== piece E3 =====

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

/-- Choice of the horizontal sides. -/
theorem select_T {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) {C : ℝ} (hC : 0 ≤ C)
    (F : ℤ → Finset ℂ) (hF : ∀ k : ℤ, LocData χ C (k : ℝ) (F k)) (Ks : Finset ℤ) (T : ℝ) (K : ℕ)
    {L₁ : ℝ} (hL₁ : ∀ k ∈ Ks, Real.log (d * (|(k : ℝ)| + 3)) ≤ L₁) (hL0 : 0 ≤ L₁) :
    ∃ T₁ δ : ℝ, T + 1 / 8 ≤ T₁ ∧ T₁ ≤ T + 7 / 8 ∧ 0 < δ ∧ δ ≤ 1 ∧
      1 / δ ≤ 8 * (1 + 2 * Ks.card * C * L₁) ∧
      (∀ k ∈ Ks, ∀ ρ ∈ F k, 1 ≤ (analyticOrderAt χ.LFunction ρ).toNat →
        δ ≤ |T₁ - ρ.im| ∧ δ ≤ |-T₁ - ρ.im|) ∧
      (∀ ρ : ℂ, Zc χ ρ = 0 → |ρ.im| ≤ K → 1 / 2 ≤ ρ.re → ρ.re ≤ 2 →
        ρ.im ≠ T₁ ∧ ρ.im ≠ -T₁) := by
  classical
  set Aset : Finset ℂ := Ks.biUnion
    (fun k => (F k).filter (fun ρ => 1 ≤ (analyticOrderAt χ.LFunction ρ).toNat)) with hAset
  set A : Finset ℝ := Aset.image Complex.im ∪ Aset.image (fun ρ => -ρ.im) with hA
  have hKc : IsCompact ((Set.Icc (1 / 2 : ℝ) 2) ×ℂ (Set.Icc (-(K : ℝ)) K)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hfin := Zc_zeros_finite χ hKc
  set B : Finset ℝ := hfin.toFinset.image Complex.im ∪ hfin.toFinset.image (fun ρ => -ρ.im) with hB
  have hcardA : (A.card : ℝ) ≤ 2 * Ks.card * C * L₁ := by
    have h1 : A.card ≤ 2 * Aset.card :=
      (Finset.card_union_le _ _).trans (by
        have := (Finset.card_image_le (s := Aset) (f := Complex.im))
        have := (Finset.card_image_le (s := Aset) (f := fun ρ : ℂ => -ρ.im))
        omega)
    have h2 : Aset.card ≤ ∑ k ∈ Ks,
        ((F k).filter (fun ρ => 1 ≤ (analyticOrderAt χ.LFunction ρ).toNat)).card :=
      Finset.card_biUnion_le
    have h3 : ((∑ k ∈ Ks,
        ((F k).filter (fun ρ => 1 ≤ (analyticOrderAt χ.LFunction ρ).toNat)).card : ℕ) : ℝ) ≤
        ∑ k ∈ Ks, C * L₁ := by
      push_cast
      apply Finset.sum_le_sum
      intro k hk
      refine (card_filter_le_sum χ (F k)).trans ((hF k).2.1.trans ?_)
      exact mul_le_mul_of_nonneg_left (hL₁ k hk) hC
    have h4 : ∑ k ∈ Ks, C * L₁ = Ks.card * (C * L₁) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h5 : (A.card : ℝ) ≤ 2 * Aset.card := by exact_mod_cast h1
    have h6 : (Aset.card : ℝ) ≤ ((∑ k ∈ Ks,
        ((F k).filter (fun ρ => 1 ≤ (analyticOrderAt χ.LFunction ρ).toNat)).card : ℕ) : ℝ) := by
      exact_mod_cast h2
    nlinarith
  obtain ⟨T₁, h1, h2, hBn, hdist⟩ := avoid2 A B (a := T + 1 / 4) (b := T + 3 / 4) (by linarith)
  have hpos : (0 : ℝ) < ((T + 3 / 4) - (T + 1 / 4)) / (4 * ((A.card : ℝ) + 1)) := by
    have : (0 : ℝ) < (T + 3 / 4) - (T + 1 / 4) := by linarith
    positivity
  have hval : ((T + 3 / 4) - (T + 1 / 4)) / (4 * ((A.card : ℝ) + 1)) =
      1 / (8 * ((A.card : ℝ) + 1)) := by
    field_simp; ring
  rw [hval] at hpos hdist
  refine ⟨T₁, 1 / (8 * ((A.card : ℝ) + 1)), by linarith, by linarith, hpos, ?_, ?_, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    linarith
  · rw [one_div_div, show (8 * ((A.card : ℝ) + 1)) / 1 = 8 * ((A.card : ℝ) + 1) by ring]
    nlinarith
  · intro k hk ρ hρ hm
    have hmem : ρ ∈ Aset := by
      rw [hAset, Finset.mem_biUnion]
      exact ⟨k, hk, Finset.mem_filter.2 ⟨hρ, hm⟩⟩
    have e1 : ρ.im ∈ A := by
      rw [hA, Finset.mem_union]; left; exact Finset.mem_image.2 ⟨ρ, hmem, rfl⟩
    have e2 : -ρ.im ∈ A := by
      rw [hA, Finset.mem_union]; right; exact Finset.mem_image.2 ⟨ρ, hmem, rfl⟩
    refine ⟨?_, ?_⟩
    · exact hdist _ e1
    · have := hdist _ e2
      rw [show -T₁ - ρ.im = -(T₁ - -ρ.im) by ring, abs_neg]
      exact this
  · intro ρ hρ him hre1 hre2
    have hmem : ρ ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      refine ⟨hρ, ?_⟩
      rw [Complex.mem_reProdIm]
      exact ⟨⟨hre1, hre2⟩, abs_le.1 him⟩
    constructor
    · intro h; apply hBn; rw [hB, Finset.mem_union]; left
      exact Finset.mem_image.2 ⟨ρ, hmem, h⟩
    · intro h; apply hBn; rw [hB, Finset.mem_union]; right
      exact Finset.mem_image.2 ⟨ρ, hmem, by rw [h]; ring⟩

end W5c

-- ===== piece F1 =====

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

theorem wW_diffOn {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) :
    DifferentiableOn ℂ (wW a b h) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hne : s ≠ 0 := by
    intro h0; rw [h0] at hs; simp at hs
  exact (wW_differentiableAt ha hb hne).differentiableWithinAt

theorem rect_apply {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) {a b h σ₁ c T₁ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hσ0 : 0 < σ₁) (hσ : σ₁ < 1) (hc : 1 < c) (hT : 0 < T₁)
    (hbd : ∀ z, OnBdry z σ₁ c (-T₁) T₁ → Zc χ z ≠ 0) :
    ∃ Fz : Finset ℂ, (∀ u, u ∈ Fz ↔ (Zc χ u = 0 ∧ σ₁ ≤ u.re ∧ u.re ≤ c ∧ |u.im| ≤ T₁)) ∧
      RI (fun s => wW a b h s * Fc χ s) σ₁ c (-T₁) T₁ =
        2 * Real.pi * I * (epsc χ * wW a b h 1 -
          ∑ ρ ∈ Fz, (analyticOrderNatAt (Zc χ) ρ : ℂ) * wW a b h ρ) := by
  have hKc : IsCompact ((Set.Icc σ₁ c) ×ℂ (Set.Icc (-T₁) T₁)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hfin := Zc_zeros_finite χ hKc
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · intro u
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, Complex.mem_reProdIm]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2.1, h2.2, abs_le.2 h3⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, ⟨h2, h3⟩, abs_le.1 h4⟩
  · have hres := rect_residue (Zc χ) (Zc_diff χ) (Zc_order_ne_top χ) (epsc χ) hfin.toFinset σ₁ c T₁
      (by
        intro u
        rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, Complex.mem_reProdIm]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h1, h2.1, h2.2, abs_le.2 h3⟩
        · rintro ⟨h1, h2, h3, h4⟩
          exact ⟨h1, ⟨h2, h3⟩, abs_le.1 h4⟩)
      (wW a b h) {s : ℂ | 0 < s.re} (isOpen_lt continuous_const Complex.continuous_re) hσ hc hT
      (by
        intro z hz
        rw [Complex.mem_reProdIm] at hz
        have := hz.1
        rw [Set.uIcc_of_le (by linarith)] at this
        simp only [Set.mem_setOf_eq]
        linarith [this.1])
      (wW_diffOn ha hb) hbd
    rw [← hres]
    apply RI_congr_bdry
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h1
      subst h1
      rcases hz with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> simp at h <;> linarith
    have hZ := hbd z hz
    have hL : χ.LFunction z ≠ 0 := fun h0 => hZ ((Zc_zero_iff χ hz1).2 h0)
    rw [logderiv_eq χ hz1 hL]
    rfl

end W5c

-- ===== piece G1 =====

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

theorem left_bound {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d} {C : ℝ} (hC : 0 ≤ C)
    (F : ℤ → Finset ℂ) (hF : ∀ k : ℤ, LocData χ C (k : ℝ) (F k)) (K : ℕ) {L₁ : ℝ}
    (hL₁ : ∀ k : ℤ, |k| ≤ K → Real.log (d * (|(k : ℝ)| + 3)) ≤ L₁)
    {a b h σ δ T₁ : ℝ} (ha : 0 < a) (hb : 2 ≤ b) (hh : 0 < h) (hh1 : h ≤ 1)
    (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 3 / 5) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hw : ∀ t : ℝ, ‖wW a b h ((σ : ℂ) + t * I)‖ ≤
      2 * b ^ σ / ‖(σ : ℂ) + t * I‖ * Real.exp ((σ ^ 2 - t ^ 2) * h ^ 2 / 2))
    (hdist : ∀ k : ℤ, -(K : ℤ) ≤ k → k ≤ K → ∀ ρ ∈ F k,
      1 ≤ (analyticOrderAt χ.LFunction ρ).toNat → δ ≤ |σ - ρ.re|)
    (hz : ∀ ρ : ℂ, Zc χ ρ = 0 → |ρ.im| ≤ K → 1 / 2 ≤ ρ.re → ρ.re ≤ 2 → ρ.re ≠ σ)
    (hT0 : 0 ≤ T₁) (hTK : T₁ ≤ K) :
    ‖∫ y : ℝ in (-T₁)..T₁, wW a b h ((σ : ℂ) + y * I) * Fc χ ((σ : ℂ) + y * I)‖ ≤
      24 * b ^ (3 / 5 : ℝ) * (5 / 2 + 4 * Real.log (4 / δ) * (C * L₁) + C * L₁) *
        (2 * (1 + Real.log K)) := by
  have hnz : ∀ t : ℝ, |t| ≤ K → χ.LFunction ((σ : ℂ) + t * I) ≠ 0 := by
    intro t ht h0
    have hs1 : ((σ : ℂ) + t * I) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hZ := (Zc_zero_iff χ hs1).2 h0
    exact hz _ hZ (by simpa using ht) (by simp; linarith) (by simp; linarith) (by simp)
  set g : ℝ → ℝ := fun t => ‖wW a b h ((σ : ℂ) + t * I)‖ * ‖Fc χ ((σ : ℂ) + t * I)‖ with hg
  have hcont : ContinuousOn g (Set.Icc (-(K : ℝ)) K) := by
    intro t ht
    have htabs : |t| ≤ K := abs_le.2 ⟨ht.1, ht.2⟩
    apply ContinuousAt.continuousWithinAt
    have hs1 : ((σ : ℂ) + t * I) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hw1 : ContinuousAt (fun t : ℝ => wW a b h ((σ : ℂ) + t * I)) t :=
      (wW_continuous_line (h := h) ha (by linarith) (by linarith : 0 < σ)).continuousAt
    have hF1 : ContinuousAt (fun t : ℝ => Fc χ ((σ : ℂ) + t * I)) t :=
      (Fc_continuousAt χ hs1 (hnz t htabs)).comp (f := fun t : ℝ => (σ : ℂ) + t * I)
        (by fun_prop)
    exact hw1.norm.mul hF1.norm
  have hKnn : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hint : IntervalIntegrable g volume (-(K : ℝ)) K :=
    (hcont.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
  have hQ : 0 ≤ 5 / 2 + 4 * Real.log (4 / δ) * (C * L₁) + C * L₁ := by
    have hL0 : 0 ≤ C * L₁ := by
      have h0 := hL₁ 0 (by simp)
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
      have : 0 ≤ Real.log (d * (|((0 : ℤ) : ℝ)| + 3)) := Real.log_nonneg (by simp; linarith)
      exact mul_nonneg hC (this.trans h0)
    have : 0 ≤ Real.log (4 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
    positivity
  have hsum := left_sum (g := g) (K := K) (B := 24 * b ^ (3 / 5 : ℝ))
    (Q := 5 / 2 + 4 * Real.log (4 / δ) * (C * L₁) + C * L₁) (by positivity)
    (fun kk h1 h2 => hint.mono_set (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      apply Set.Icc_subset_Icc
      · have : (-(K : ℤ) : ℝ) ≤ kk := by exact_mod_cast h1
        simpa using this
      · have : ((kk : ℤ) : ℝ) + 1 ≤ K := by exact_mod_cast (by omega : kk + 1 ≤ (K : ℤ))
        exact this))
    (fun kk h1 h2 => by
      have hkabs : |kk| ≤ K := abs_le.2 ⟨h1, by omega⟩
      have hwl := win_left hC (kk := kk) (σ := σ) (δ := δ) ha hb hh hh1 hσ1 hσ2 hw (hF kk) hδ hδ1
        (hdist kk h1 (by omega))
        (fun t ht1 ht2 => hnz t (by
          rw [abs_le]; constructor
          · have : (-(K : ℤ) : ℝ) ≤ kk := by exact_mod_cast h1
            simp at this; linarith
          · have : ((kk : ℤ) : ℝ) + 1 ≤ K := by exact_mod_cast (by omega : kk + 1 ≤ (K : ℤ))
            linarith))
      refine hwl.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hlog : 0 ≤ Real.log (4 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
      have := hL₁ kk hkabs
      have : C * Real.log (d * (|(kk : ℝ)| + 3)) ≤ C * L₁ := mul_le_mul_of_nonneg_left this hC
      nlinarith)
    hQ
  calc ‖∫ y : ℝ in (-T₁)..T₁, wW a b h ((σ : ℂ) + y * I) * Fc χ ((σ : ℂ) + y * I)‖
      ≤ ∫ y : ℝ in (-T₁)..T₁, g y := by
        refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
        apply le_of_eq
        apply intervalIntegral.integral_congr
        intro t _
        simp [hg, norm_mul]
    _ ≤ ∫ y : ℝ in (-(K : ℝ))..K, g y := by
        apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
        · exact Filter.Eventually.of_forall (fun u => by positivity)
        · exact hint
    _ ≤ _ := hsum

end W5c

-- ===== piece G2 =====

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

theorem horiz_bound {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d} {C : ℝ} (hC : 0 ≤ C)
    {a b h σ₁ c t δ W : ℝ} {kk : ℤ} {F : Finset ℂ} (hF : LocData χ C (kk : ℝ) F)
    (hσ : σ₁ ≤ c) (hσ1 : 2 / 5 ≤ σ₁) (hc2 : c ≤ 2) (ht : |t - kk| ≤ 1) (ht2 : 2 ≤ |t|)
    (hδ : 0 < δ)
    (hdist : ∀ ρ ∈ F, 1 ≤ (analyticOrderAt χ.LFunction ρ).toNat → δ ≤ |t - ρ.im|)
    (hnz : ∀ x : ℝ, σ₁ ≤ x → x ≤ c → χ.LFunction ((x : ℂ) + t * I) ≠ 0)
    (hW : ∀ x : ℝ, σ₁ ≤ x → x ≤ c → ‖wW a b h ((x : ℂ) + t * I)‖ ≤ W) :
    ‖∫ x : ℝ in σ₁..c, wW a b h ((x : ℂ) + t * I) * Fc χ ((x : ℂ) + t * I)‖ ≤
      W * (1 / 2 + C * Real.log (d * (|(kk : ℝ)| + 3)) / δ +
        C * Real.log (d * (|(kk : ℝ)| + 3))) * (c - σ₁) := by
  have hQ := fun x (hx1 : σ₁ ≤ x) (hx2 : x ≤ c) =>
    Fc_horiz hC hF (σ := x) (by linarith) (by linarith) ht ht2 hδ hdist (hnz x hx1 hx2)
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := σ₁) (b := c)
    (C := W * (1 / 2 + C * Real.log (d * (|(kk : ℝ)| + 3)) / δ +
        C * Real.log (d * (|(kk : ℝ)| + 3))))
    (f := fun x : ℝ => wW a b h ((x : ℂ) + t * I) * Fc χ ((x : ℂ) + t * I)) (by
      intro x hx
      rw [Set.uIoc_of_le hσ] at hx
      rw [norm_mul]
      exact mul_le_mul (hW x hx.1.le hx.2) (hQ x hx.1.le hx.2) (norm_nonneg _)
        ((norm_nonneg _).trans (hW x hx.1.le hx.2)))
  rwa [abs_of_nonneg (by linarith : 0 ≤ c - σ₁)] at this

end W5c

-- ===== piece G3 =====

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

theorem right_K {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) {a b h c M : ℝ} (hb : 0 < b)
    (hh : 0 < h) (hc : 1 < c) (hc3 : c ≤ 3)
    (hM : ∀ σ : ℝ, 1 < σ → σ ≤ 3 →
      ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n‖ ≤
        M + 1 / (σ - 1))
    (hA2 : ∀ t : ℝ, ‖wW a b h ((c : ℂ) + t * I)‖ ≤
      2 * b ^ c / ‖(c : ℂ) + t * I‖ * Real.exp ((c ^ 2 - t ^ 2) * h ^ 2 / 2)) (t : ℝ) :
    ‖wW a b h ((c : ℂ) + t * I) * Fc χ ((c : ℂ) + t * I)‖ ≤
      ((2 * b ^ c / c * Real.exp (c ^ 2 * h ^ 2 / 2)) * (M + 1 / (c - 1))) *
        Real.exp (-(h ^ 2 / 2) * t ^ 2) := by
  have hc0 : 0 < c := by linarith
  have h1 := wnorm_gauss hb hh hc0 hA2 t
  have hre : 1 < ((c : ℂ) + t * I).re := by simpa using hc
  have h2 := norm_Fc_le χ hre
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero] at h2
  have h3 := (h2.trans (hM c hc hc3))
  rw [norm_mul]
  calc ‖wW a b h ((c : ℂ) + t * I)‖ * ‖Fc χ ((c : ℂ) + t * I)‖
      ≤ ((2 * b ^ c / c * Real.exp (c ^ 2 * h ^ 2 / 2)) * Real.exp (-(h ^ 2 / 2) * t ^ 2)) *
        (M + 1 / (c - 1)) :=
        mul_le_mul h1 h3 (norm_nonneg _) (by positivity)
    _ = _ := by ring

end W5c

-- ===== piece H0 =====

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

theorem log_four_ge_one : (1 : ℝ) ≤ Real.log 4 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem Lfacts {d b T : ℝ} (hd : 1 ≤ d) (hb : 2 ≤ b) (hT : 2 ≤ T) :
    1 ≤ Real.log (d * b * T) ∧ Real.log b ≤ Real.log (d * b * T) ∧
    Real.log T ≤ Real.log (d * b * T) ∧ 4 ≤ d * b * T := by
  have h4 : 4 ≤ d * b * T := by
    have : 2 * 2 ≤ b * T := mul_le_mul hb hT (by norm_num) (by linarith)
    nlinarith
  have hL1 : 1 ≤ Real.log (d * b * T) :=
    log_four_ge_one.trans (Real.log_le_log (by norm_num) h4)
  refine ⟨hL1, Real.log_le_log (by linarith) ?_, Real.log_le_log (by linarith) ?_, h4⟩
  · have h1 : 1 * b ≤ d * b := by nlinarith
    have h2 : 1 * b * 1 ≤ d * b * T := by nlinarith
    linarith
  · have h1 : 1 * b ≤ d * b := by nlinarith
    have h2 : 1 * 1 * T ≤ d * b * T := by nlinarith
    linarith

/-- Right line parameter. -/
theorem rpow_le_three_mul {b L : ℝ} (hb : 1 ≤ b) (hL : Real.log b ≤ L) (hL1 : 1 ≤ L) :
    b ^ (1 + 1 / L) ≤ 3 * b := by
  have hL0 : 0 < L := by linarith
  rw [Real.rpow_add (by linarith), Real.rpow_one, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  have : b ^ (1 / L) = Real.exp (Real.log b * (1 / L)) := by
    rw [Real.rpow_def_of_pos (by linarith)]
  rw [this]
  apply exp_le_three
  rw [mul_one_div, div_le_one hL0]
  exact hL

end W5c

-- ===== piece H0b =====

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

theorem exp_le_nine {x : ℝ} (hx : x ≤ 2) : Real.exp x ≤ 9 := by
  have h1 := Real.exp_le_exp.2 hx
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have := Real.exp_one_lt_d9
  have h3 : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith

theorem w_horiz_bound {a b h x t T c : ℝ} (hb : 2 ≤ b) (hh : 0 < h) (hh1 : h ≤ 1)
    (hx0 : 0 ≤ x) (hxc : x ≤ c) (hc2 : c ≤ 2) (hbc : b ^ c ≤ 3 * b) (hT : 0 ≤ T) (hTt : T ≤ |t|)
    (ht2 : 2 ≤ |t|)
    (hw : ‖wW a b h ((x : ℂ) + t * I)‖ ≤
      2 * b ^ x / ‖(x : ℂ) + t * I‖ * Real.exp ((x ^ 2 - t ^ 2) * h ^ 2 / 2)) :
    ‖wW a b h ((x : ℂ) + t * I)‖ ≤ 27 * b * Real.exp (-(T * h) ^ 2 / 2) := by
  refine hw.trans ?_
  have him : |((x : ℂ) + t * I).im| ≤ ‖(x : ℂ) + t * I‖ := Complex.abs_im_le_norm _
  simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, zero_add] at him
  rw [add_zero] at him
  have hn2 : 2 ≤ ‖(x : ℂ) + t * I‖ := ht2.trans him
  have hbx : b ^ x ≤ 3 * b :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hxc).trans hbc
  have h1 : 2 * b ^ x / ‖(x : ℂ) + t * I‖ ≤ 3 * b := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ b) x]
  have hh2 : h ^ 2 ≤ 1 := by nlinarith
  have hexp : Real.exp ((x ^ 2 - t ^ 2) * h ^ 2 / 2) ≤ 9 * Real.exp (-(T * h) ^ 2 / 2) := by
    have e1 : (x ^ 2 - t ^ 2) * h ^ 2 / 2 = x ^ 2 * h ^ 2 / 2 + (-(t * h) ^ 2 / 2) := by ring
    rw [e1, Real.exp_add]
    have h2 : Real.exp (x ^ 2 * h ^ 2 / 2) ≤ 9 := by
      apply exp_le_nine
      have : x ^ 2 ≤ 4 := by nlinarith
      nlinarith [sq_nonneg h]
    have h3 : Real.exp (-(t * h) ^ 2 / 2) ≤ Real.exp (-(T * h) ^ 2 / 2) := by
      apply Real.exp_le_exp.2
      have : (T * h) ^ 2 ≤ (t * h) ^ 2 := by
        have : T ≤ |t| := hTt
        have h4 : (T * h) ^ 2 ≤ (|t| * h) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity)
          exact mul_le_mul_of_nonneg_right this hh.le
        simpa [mul_pow, sq_abs] using h4
      linarith
    exact mul_le_mul h2 h3 (Real.exp_pos _).le (by norm_num)
  calc 2 * b ^ x / ‖(x : ℂ) + t * I‖ * Real.exp ((x ^ 2 - t ^ 2) * h ^ 2 / 2)
      ≤ 3 * b * (9 * Real.exp (-(T * h) ^ 2 / 2)) :=
        mul_le_mul h1 hexp (Real.exp_pos _).le (by linarith)
    _ = _ := by ring

theorem sqrt_le_three_div {h : ℝ} (hh : 0 < h) : Real.sqrt (Real.pi / (h ^ 2 / 2)) ≤ 3 / h := by
  rw [Real.sqrt_le_left (by positivity)]
  have : Real.pi / (h ^ 2 / 2) = 2 * Real.pi / h ^ 2 := by field_simp
  rw [this, div_pow, div_le_div_iff_of_pos_right (by positivity)]
  nlinarith [Real.pi_lt_four]

end W5c

-- ===== piece H0c =====

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

theorem horiz_side {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d} {C0 : ℝ} (hC0 : 0 < C0)
    {a b h σ₁ c T t δ L L₁ : ℝ} {kk : ℤ} {F : Finset ℂ} (hF : LocData χ C0 (kk : ℝ) F)
    (hb : 2 ≤ b) (hh : 0 < h) (hh1 : h ≤ 1) (hσ1 : 1 / 2 ≤ σ₁) (hσc : σ₁ ≤ c) (hc2 : c ≤ 2)
    (hbc : b ^ c ≤ 3 * b)
    (hw : ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 3 → ‖wW a b h ((x : ℂ) + t * I)‖ ≤
      2 * b ^ x / ‖(x : ℂ) + t * I‖ * Real.exp ((x ^ 2 - t ^ 2) * h ^ 2 / 2))
    (hT : 2 ≤ T) (hTt : T ≤ |t|) (hkk : |t - kk| ≤ 1) (hδ : 0 < δ)
    (hδinv : 1 / δ ≤ 8 * (1 + 8 * C0 * L₁)) (hL₁le : L₁ ≤ 2 * L) (hL1 : 1 ≤ L)
    (hLk : Real.log (d * (|(kk : ℝ)| + 3)) ≤ L₁)
    (hdist : ∀ ρ ∈ F, 1 ≤ (analyticOrderAt χ.LFunction ρ).toNat → δ ≤ |t - ρ.im|)
    (hnz : ∀ x : ℝ, σ₁ ≤ x → x ≤ c → χ.LFunction ((x : ℂ) + t * I) ≠ 0) :
    ‖∫ x : ℝ in σ₁..c, wW a b h ((x : ℂ) + t * I) * Fc χ ((x : ℂ) + t * I)‖ ≤
      (27 * b * Real.exp (-(T * h) ^ 2 / 2)) *
        (1 / 2 + C0 * (2 * L) * (1 + 8 * (1 + 8 * C0 * (2 * L))) + C0 * (2 * L)) * 2 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hLk0 : 0 ≤ Real.log (d * (|(kk : ℝ)| + 3)) := Real.log_nonneg (by nlinarith [abs_nonneg (kk : ℝ)])
  have hL₁0 : 0 ≤ L₁ := hLk0.trans hLk
  have hbound := horiz_bound hC0.le hF hσc (by linarith) hc2 hkk (hTt.trans' hT |>.trans' le_rfl) hδ hdist hnz
    (W := 27 * b * Real.exp (-(T * h) ^ 2 / 2))
    (fun x hx1 hx2 => w_horiz_bound (a := a) (T := T) hb hh hh1 (by linarith) hx2 hc2 hbc
      (by linarith) hTt (hT.trans hTt) (hw x (by linarith) (by linarith)))
  refine hbound.trans ?_
  have hE : 0 ≤ 27 * b * Real.exp (-(T * h) ^ 2 / 2) := by positivity
  have hcσ : c - σ₁ ≤ 2 := by linarith
  have hQ : 1 / 2 + C0 * Real.log (d * (|(kk : ℝ)| + 3)) / δ + C0 * Real.log (d * (|(kk : ℝ)| + 3)) ≤
      1 / 2 + C0 * (2 * L) * (1 + 8 * (1 + 8 * C0 * (2 * L))) + C0 * (2 * L) := by
    set Lk := Real.log (d * (|(kk : ℝ)| + 3))
    have h1 : C0 * Lk / δ = C0 * Lk * (1 / δ) := by ring
    have h2 : 1 / δ ≤ 8 * (1 + 8 * C0 * (2 * L)) := by
      refine hδinv.trans ?_
      have : C0 * L₁ ≤ C0 * (2 * L) := mul_le_mul_of_nonneg_left hL₁le hC0.le
      nlinarith
    have h3 : C0 * Lk ≤ C0 * (2 * L) := mul_le_mul_of_nonneg_left (hLk.trans hL₁le) hC0.le
    have h4 : 0 ≤ C0 * Lk := mul_nonneg hC0.le hLk0
    have h5 : C0 * Lk * (1 / δ) ≤ C0 * (2 * L) * (8 * (1 + 8 * C0 * (2 * L))) :=
      mul_le_mul h3 h2 (by positivity) (by nlinarith [mul_pos hC0 (by linarith : (0:ℝ) < L)])
    rw [h1]
    nlinarith
  have hQ0 : 0 ≤ 1 / 2 + C0 * Real.log (d * (|(kk : ℝ)| + 3)) / δ +
      C0 * Real.log (d * (|(kk : ℝ)| + 3)) := by positivity
  calc _ ≤ (27 * b * Real.exp (-(T * h) ^ 2 / 2)) * (1 / 2 + C0 * (2 * L) * (1 + 8 * (1 + 8 * C0 * (2 * L))) + C0 * (2 * L)) * (c - σ₁) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hE) (by linarith)
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left hcσ
        have : 0 ≤ 1 / 2 + C0 * (2 * L) * (1 + 8 * (1 + 8 * C0 * (2 * L))) + C0 * (2 * L) := by
          have := mul_pos hC0 (by linarith : (0:ℝ) < L)
          positivity
        positivity

end W5c

-- ===== piece H1 =====

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

set_option maxHeartbeats 4000000 in
/-- Everything before the final arithmetic. -/
theorem core_setup {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) {C0 M : ℝ} (hC0 : 0 < C0)
    (hM0 : 0 ≤ M)
    (hM : ∀ σ : ℝ, 1 < σ → σ ≤ 3 →
      ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n‖ ≤
        M + 1 / (σ - 1))
    (hBd : ∀ t : ℝ, ∃ F : Finset ℂ, LocData χ C0 t F)
    (hA : ∀ a b h : ℝ, 2 ≤ a → a < b → 0 < h → h ≤ 1 → ∀ c : ℝ, 1 / 2 ≤ c → c ≤ 3 →
      ((∀ n : ℕ, 1 ≤ n → ((gW a b h n : ℝ) : ℂ) =
        (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, wW a b h (c + t * Complex.I) * (n : ℂ) ^ (-(c + t * Complex.I))) ∧
      (∀ t : ℝ, ‖wW a b h ((c : ℂ) + t * Complex.I)‖ ≤
        2 * b ^ c / ‖(c : ℂ) + t * Complex.I‖ * Real.exp ((c ^ 2 - t ^ 2) * h ^ 2 / 2))))
    (a b h T : ℝ) (ha : 2 ≤ a) (hab : a < b) (hh : 0 < h) (hh1 : h ≤ 1) (hT : 2 ≤ T) :
    ∃ S : Finset ℂ, (∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T + 1) ∧
      ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) * (gW a b h n : ℂ)) -
          (if χ = 1 then wW a b h 1 else 0)‖ ≤
        ∑ ρ ∈ S, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * ‖wW a b h ρ‖ +
          (1 / (2 * Real.pi)) *
            (2 * ((27 * b * Real.exp (-(T * h) ^ 2 / 2)) *
                (1 / 2 + C0 * (2 * Real.log (d * b * T)) * (1 + 8 * (1 + 8 * C0 * (2 * Real.log (d * b * T)))) +
                  C0 * (2 * Real.log (d * b * T))) * 2) +
              24 * b ^ (3 / 5 : ℝ) * (5 / 2 + 4 * (Real.log 4 + Real.log (67 * (1 + (5 * T) * C0 * (2 * Real.log (d * b * T))))) * (C0 * (2 * Real.log (d * b * T))) + C0 * (2 * Real.log (d * b * T))) *
                (2 * (1 + Real.log (d * b * T))) +
              (54 * b * (M + Real.log (d * b * T))) * Real.exp (-(T * h) ^ 2 / 2) * (3 / h)) := by
  classical
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have ha0 : 0 < a := by linarith
  have hb2 : 2 ≤ b := by linarith
  obtain ⟨hL1, hLb, hLT, h4⟩ := Lfacts hd1 hb2 hT
  set L := Real.log (d * b * T) with hLdef
  have hL0 : 0 < L := by linarith
  set c : ℝ := 1 + 1 / L with hcdef
  have hc1 : 1 < c := by
    have : 0 < 1 / L := by positivity
    linarith
  have hc2 : c ≤ 2 := by
    have : 1 / L ≤ 1 := by rw [div_le_one hL0]; exact hL1
    linarith
  have hbc : b ^ c ≤ 3 * b := rpow_le_three_mul (by linarith) hLb hL1
  set K : ℕ := ⌊T⌋₊ + 2 with hK
  have hfl := Nat.lt_floor_add_one T
  have hfl2 := Nat.floor_le (by linarith : 0 ≤ T)
  have hKT : T + 1 ≤ (K : ℝ) := by rw [hK]; push_cast; linarith
  have hKle : (K : ℝ) ≤ T + 2 := by rw [hK]; push_cast; linarith
  set L₁ := Real.log (d * ((K : ℝ) + 3)) with hL₁def
  have hL₁le : L₁ ≤ 2 * L := by
    have h1 : (d : ℝ) * ((K : ℝ) + 3) ≤ (d * b * T) ^ 2 := by
      have hdT : (d : ℝ) * T ≤ d * b * T := by nlinarith
      have : (d : ℝ) * ((K : ℝ) + 3) ≤ 4 * (d * T) := by nlinarith
      nlinarith
    calc L₁ ≤ Real.log ((d * b * T) ^ 2) :=
          Real.log_le_log (by positivity) h1
      _ = 2 * L := by rw [Real.log_pow, hLdef]; push_cast; ring
  have hL₁k : ∀ k : ℤ, |k| ≤ K → Real.log (d * (|(k : ℝ)| + 3)) ≤ L₁ := by
    intro k hk
    have : |(k : ℝ)| ≤ K := by exact_mod_cast hk
    apply Real.log_le_log (by positivity)
    nlinarith
  have hL₁0 : 0 ≤ L₁ := Real.log_nonneg (by nlinarith)
  choose F hF using fun k : ℤ => hBd (k : ℝ)
  obtain ⟨σ₁, δ, hσ1, hσ2, hδ0, hδ1, hδinv, hdist, hzσ⟩ :=
    select_sigma χ hC0.le F hF K hL₁k
  set k0 : ℤ := (⌊T⌋₊ : ℤ) with hk0
  have hk0r : (k0 : ℝ) = (⌊T⌋₊ : ℝ) := by rw [hk0]; push_cast; rfl
  have hk0le : (k0 : ℝ) ≤ T := by rw [hk0r]; exact hfl2
  have hk0lt : T < k0 + 1 := by rw [hk0r]; exact hfl
  have hk0nn : (0 : ℝ) ≤ k0 := by rw [hk0r]; exact Nat.cast_nonneg _
  have hk0K : (k0 : ℝ) + 2 = K := by rw [hk0r, hK]; push_cast; ring
  set Ks : Finset ℤ := {k0, k0 + 1, -k0 - 1, -k0 - 2} with hKs
  have hkKs : ∀ k ∈ Ks, |k| ≤ K := by
    intro k hk
    simp only [hKs, Finset.mem_insert, Finset.mem_singleton] at hk
    have hKz : (K : ℤ) = k0 + 2 := by
      have : ((K : ℤ) : ℝ) = ((k0 + 2 : ℤ) : ℝ) := by push_cast; rw [hk0K]
      exact_mod_cast this
    rw [abs_le]
    omega
  have hLKs : ∀ k ∈ Ks, Real.log (d * (|(k : ℝ)| + 3)) ≤ L₁ := fun k hk => by
    have := hL₁k k (hkKs k hk)
    exact this
  obtain ⟨T₁, δ', hT₁1, hT₁2, hδ'0, hδ'1, hδ'inv, hdist', hzT⟩ :=
    select_T χ hC0.le F hF Ks T K hLKs hL₁0
  have hKscard : (Ks.card : ℝ) ≤ 4 := by
    have : Ks.card ≤ 4 := by
      rw [hKs]
      refine (Finset.card_insert_le _ _).trans ?_
      refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
      refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
      simp
    exact_mod_cast this
  have hb0 : 0 < b := by linarith
  have hT₁K : T₁ ≤ K := by linarith
  have hT₁2 : 2 ≤ T₁ := by linarith
  have hT₁pos : 0 < T₁ := by linarith
  have hσ0 : 0 < σ₁ := by linarith
  have hσlt : σ₁ < 1 := by linarith
  have hbd : ∀ z, OnBdry z σ₁ c (-T₁) T₁ → Zc χ z ≠ 0 := by
    intro z hz hZ
    obtain ⟨_, _, hzre⟩ := Zc_zero_re_lt χ hZ
    rcases hz with ⟨hre, him | him⟩ | ⟨him, hre | hre⟩
    · rw [Set.uIcc_of_le (by linarith)] at hre
      exact (hzT z hZ (by rw [him, abs_neg, abs_of_pos hT₁pos]; exact hT₁K)
        (by linarith [hre.1]) (by linarith [hre.2])).2 him
    · rw [Set.uIcc_of_le (by linarith)] at hre
      exact (hzT z hZ (by rw [him, abs_of_pos hT₁pos]; exact hT₁K)
        (by linarith [hre.1]) (by linarith [hre.2])).1 him
    · rw [Set.uIcc_of_le (by linarith)] at him
      exact hzσ z hZ (by rw [abs_le]; constructor <;> linarith [him.1, him.2])
        (by rw [hre]; linarith) (by rw [hre]; linarith) hre
    · linarith
  obtain ⟨Fz, hFz, hRI⟩ := rect_apply χ (h := h) ha0 hb0 hσ0 hσlt hc1 hT₁pos hbd
  have hAc := hA a b h ha hab hh hh1 c (by linarith) (by linarith)
  have hstep := stepA χ ha0 hb0 hh hc1 hAc.1 hAc.2
  have hKR := fun t => right_K (a := a) (h := h) χ hb0 hh hc1 (by linarith) hM hAc.2 t
  set KR : ℝ := (2 * b ^ c / c * Real.exp (c ^ 2 * h ^ 2 / 2)) * (M + 1 / (c - 1)) with hKRdef
  have hfint : Integrable (fun t : ℝ => wW a b h ((c : ℂ) + t * I) * Fc χ ((c : ℂ) + t * I)) := by
    have hg : Integrable (fun t : ℝ => Real.exp (-(h ^ 2 / 2) * t ^ 2)) :=
      integrable_exp_neg_mul_sq (by positivity)
    refine Integrable.mono' (hg.const_mul KR) ?_ (Filter.Eventually.of_forall hKR)
    apply Continuous.aestronglyMeasurable
    have hcont : ∀ t : ℝ, ContinuousAt (fun t : ℝ => Fc χ ((c : ℂ) + t * I)) t := by
      intro t
      have hs1 : ((c : ℂ) + t * I) ≠ 1 := by
        intro h1; have := congrArg Complex.re h1; simp at this; linarith
      have hL : χ.LFunction ((c : ℂ) + t * I) ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hs1) (by simp; linarith)
      exact (Fc_continuousAt χ hs1 hL).comp (f := fun t : ℝ => (c : ℂ) + t * I) (by fun_prop)
    exact (wW_continuous_line (h := h) ha0 hb0 (by linarith : 0 < c)).mul
      (continuous_iff_continuousAt.2 hcont)
  have hass := assembly (f := fun s => wW a b h s * Fc χ s) (σ₁ := σ₁) (c := c) (T₁ := T₁)
    (V := epsc χ * wW a b h 1 - ∑ ρ ∈ Fz, (analyticOrderNatAt (Zc χ) ρ : ℂ) * wW a b h ρ)
    (K := KR) (b := h ^ 2 / 2) (by positivity) hT₁pos.le hRI hfint
    (fun t => by simpa using hKR t)
  -- left line
  have hleft := left_bound hC0.le F hF K hL₁k (a := a) (b := b) (h := h) (σ := σ₁) (δ := δ)
    (T₁ := T₁) ha0 hb2 hh hh1 hσ1 hσ2 hδ0 hδ1
    (hA a b h ha hab hh hh1 σ₁ hσ1 (by linarith)).2 hdist hzσ hT₁pos.le hT₁K
  have hKpos : (1 : ℝ) ≤ K := by linarith
  have hlogK : Real.log K ≤ L := by
    apply Real.log_le_log (by linarith)
    have hdb : 2 ≤ (d : ℝ) * b := by nlinarith
    nlinarith
  have hlog4δ : Real.log (4 / δ) ≤ Real.log 4 +
      Real.log (67 * (1 + (5 * T) * C0 * (2 * L))) := by
    have h1 : 4 / δ = 4 * (1 / δ) := by ring
    rw [h1, Real.log_mul (by norm_num) (by positivity)]
    apply add_le_add le_rfl
    apply Real.log_le_log (by positivity)
    refine hδinv.trans ?_
    have h2 : (2 * (K : ℝ) + 1) * C0 * L₁ ≤ (5 * T) * C0 * (2 * L) := by
      have : (2 * (K : ℝ) + 1) ≤ 5 * T := by nlinarith
      have h3 : 0 ≤ C0 * L₁ := by positivity
      calc (2 * (K : ℝ) + 1) * C0 * L₁ = (2 * (K : ℝ) + 1) * (C0 * L₁) := by ring
        _ ≤ (5 * T) * (C0 * (2 * L)) := by
          apply mul_le_mul this (mul_le_mul_of_nonneg_left hL₁le hC0.le) h3 (by linarith)
        _ = _ := by ring
    linarith
  have hleft' : ‖∫ y : ℝ in (-T₁)..T₁, wW a b h ((σ₁ : ℂ) + y * I) * Fc χ ((σ₁ : ℂ) + y * I)‖ ≤
      24 * b ^ (3 / 5 : ℝ) * (5 / 2 + 4 * (Real.log 4 + Real.log (67 * (1 + (5 * T) * C0 * (2 * L)))) *
        (C0 * (2 * L)) + C0 * (2 * L)) * (2 * (1 + L)) := by
    refine hleft.trans ?_
    have hb35 : 0 ≤ b ^ (3 / 5 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hlog0 : 0 ≤ Real.log (4 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
    have hC2 : C0 * L₁ ≤ C0 * (2 * L) := mul_le_mul_of_nonneg_left hL₁le hC0.le
    have hQ : 5 / 2 + 4 * Real.log (4 / δ) * (C0 * L₁) + C0 * L₁ ≤
        5 / 2 + 4 * (Real.log 4 + Real.log (67 * (1 + (5 * T) * C0 * (2 * L)))) *
          (C0 * (2 * L)) + C0 * (2 * L) := by
      have h3 : 0 ≤ C0 * L₁ := by positivity
      have := mul_le_mul hlog4δ hC2 h3 (by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4),
        hlog0, hlog4δ])
      nlinarith
    have hlogK0 : 0 ≤ Real.log K := Real.log_nonneg hKpos
    have hlogA : 0 ≤ Real.log (67 * (1 + (5 * T) * C0 * (2 * L))) :=
      Real.log_nonneg (by nlinarith [mul_pos hC0 hL0, mul_pos (mul_pos hC0 hL0) (by linarith : (0:ℝ) < T)])
    have hlog40 : 0 ≤ Real.log 4 := by linarith [log_four_ge_one]
    have hQs0 : 0 ≤ 5 / 2 + 4 * (Real.log 4 + Real.log (67 * (1 + (5 * T) * C0 * (2 * L)))) *
          (C0 * (2 * L)) + C0 * (2 * L) := by positivity
    apply mul_le_mul _ (by linarith) (by linarith) (by positivity)
    exact mul_le_mul_of_nonneg_left hQ (by positivity)
  -- horizontal sides
  have hT₁c : ∀ t : ℝ, |t| = T₁ → ∀ ρ : ℂ, Zc χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re ≤ 2 → ρ.im = t → False := by
    intro t ht ρ hρ h1 h2 h3
    have := hzT ρ hρ (by rw [h3, ht]; exact hT₁K) h1 h2
    rcases abs_cases t with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e] at ht; exact this.1 (h3.trans ht)
    · rw [e] at ht; exact this.2 (by rw [h3]; linarith)
  have hδ'inv' : 1 / δ' ≤ 8 * (1 + 8 * C0 * L₁) := by
    refine hδ'inv.trans ?_
    have : 2 * (Ks.card : ℝ) * C0 * L₁ ≤ 8 * C0 * L₁ := by
      have : 0 ≤ C0 * L₁ := by positivity
      nlinarith
    linarith
  have hHor : ∀ (t : ℝ) (kk : ℤ), |t| = T₁ → kk ∈ Ks → |t - kk| ≤ 1 →
      (∀ ρ ∈ F kk, 1 ≤ (analyticOrderAt χ.LFunction ρ).toNat → δ' ≤ |t - ρ.im|) →
      ‖∫ x : ℝ in σ₁..c, wW a b h ((x : ℂ) + t * I) * Fc χ ((x : ℂ) + t * I)‖ ≤
        (27 * b * Real.exp (-(T * h) ^ 2 / 2)) *
          (1 / 2 + C0 * (2 * L) * (1 + 8 * (1 + 8 * C0 * (2 * L))) + C0 * (2 * L)) * 2 := by
    intro t kk ht hkk hkk1 hdt
    refine horiz_side hC0 (hF kk) hb2 hh hh1 hσ1 (by linarith) hc2 hbc
      (fun x hx1 hx3 => (hA a b h ha hab hh hh1 x hx1 hx3).2 t) hT (by rw [ht]; linarith)
      hkk1 hδ'0 hδ'inv' hL₁le hL1 (hLKs kk hkk) hdt ?_
    intro x hx1 hx2 h0
    have hs1 : ((x : ℂ) + t * I) ≠ 1 := by
      intro h1; have := congrArg Complex.im h1; simp at this
      rw [this] at ht; simp at ht; linarith
    exact hT₁c t ht _ ((Zc_zero_iff χ hs1).2 h0) (by simp; linarith) (by simp; linarith) (by simp)
  have hbot := hHor (-T₁) ⌊-T₁⌋ (by rw [abs_neg, abs_of_pos hT₁pos]) (by
      have h1 := Int.floor_le (-T₁)
      have h2 := Int.lt_floor_add_one (-T₁)
      have h3 : (-(k0 : ℤ) - 2 : ℤ) < ⌊-T₁⌋ + 1 := by
        have : ((-(k0 : ℤ) - 2 : ℤ) : ℝ) < ((⌊-T₁⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have h4 : ⌊-T₁⌋ < -(k0 : ℤ) := by
        have : ((⌊-T₁⌋ : ℤ) : ℝ) < ((-(k0 : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      simp only [hKs, Finset.mem_insert, Finset.mem_singleton]
      omega) (by
      have h1 := Int.floor_le (-T₁)
      have h2 := Int.lt_floor_add_one (-T₁)
      rw [abs_le]; constructor <;> linarith)
    (fun ρ hρ hm => (hdist' _ (by
      have h1 := Int.floor_le (-T₁)
      have h2 := Int.lt_floor_add_one (-T₁)
      have h3 : (-(k0 : ℤ) - 2 : ℤ) < ⌊-T₁⌋ + 1 := by
        have : ((-(k0 : ℤ) - 2 : ℤ) : ℝ) < ((⌊-T₁⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have h4 : ⌊-T₁⌋ < -(k0 : ℤ) := by
        have : ((⌊-T₁⌋ : ℤ) : ℝ) < ((-(k0 : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      simp only [hKs, Finset.mem_insert, Finset.mem_singleton]
      omega) ρ hρ hm).2)
  have htop := hHor T₁ ⌊T₁⌋ (abs_of_pos hT₁pos) (by
      have h1 := Int.floor_le T₁
      have h2 := Int.lt_floor_add_one T₁
      have h3 : (k0 : ℤ) - 1 < ⌊T₁⌋ := by
        have : (((k0 : ℤ) - 1 : ℤ) : ℝ) < ((⌊T₁⌋ : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have h4 : ⌊T₁⌋ < (k0 : ℤ) + 2 := by
        have : ((⌊T₁⌋ : ℤ) : ℝ) < (((k0 : ℤ) + 2 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      simp only [hKs, Finset.mem_insert, Finset.mem_singleton]
      omega) (by
      have h1 := Int.floor_le T₁
      have h2 := Int.lt_floor_add_one T₁
      rw [abs_le]; constructor <;> linarith)
    (fun ρ hρ hm => (hdist' _ (by
      have h1 := Int.floor_le T₁
      have h2 := Int.lt_floor_add_one T₁
      have h3 : (k0 : ℤ) - 1 < ⌊T₁⌋ := by
        have : (((k0 : ℤ) - 1 : ℤ) : ℝ) < ((⌊T₁⌋ : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have h4 : ⌊T₁⌋ < (k0 : ℤ) + 2 := by
        have : ((⌊T₁⌋ : ℤ) : ℝ) < (((k0 : ℤ) + 2 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      simp only [hKs, Finset.mem_insert, Finset.mem_singleton]
      omega) ρ hρ hm).1)
  -- right tail
  have hE0 : 0 < Real.exp (-(T * h) ^ 2 / 2) := Real.exp_pos _
  have hKR54 : KR ≤ 54 * b * (M + L) := by
    have hcm1 : 1 / (c - 1) = L := by
      rw [hcdef]; field_simp; ring
    have h1 : 2 * b ^ c / c ≤ 6 * b := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ b) c]
    have h2 : Real.exp (c ^ 2 * h ^ 2 / 2) ≤ 9 := by
      apply exp_le_nine
      have : c ^ 2 ≤ 4 := by nlinarith
      have : h ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg h, sq_nonneg c]
    rw [hKRdef, hcm1]
    have h3 : 0 ≤ M + L := by linarith
    calc (2 * b ^ c / c * Real.exp (c ^ 2 * h ^ 2 / 2)) * (M + L)
        ≤ (6 * b * 9) * (M + L) := by
          apply mul_le_mul_of_nonneg_right _ h3
          exact mul_le_mul h1 h2 (Real.exp_pos _).le (by linarith)
      _ = _ := by ring
  have htail : KR * Real.exp (-(h ^ 2 / 2) * T₁ ^ 2) * Real.sqrt (Real.pi / (h ^ 2 / 2)) ≤
      (54 * b * (M + L)) * Real.exp (-(T * h) ^ 2 / 2) * (3 / h) := by
    have h1 : Real.exp (-(h ^ 2 / 2) * T₁ ^ 2) ≤ Real.exp (-(T * h) ^ 2 / 2) := by
      apply Real.exp_le_exp.2
      have : T ^ 2 ≤ T₁ ^ 2 := by nlinarith
      nlinarith [sq_nonneg h]
    have h2 := sqrt_le_three_div hh
    have hKR0 : 0 ≤ KR := by
      rw [hKRdef]
      have : 0 ≤ 1 / (c - 1) := by
        have : 0 < c - 1 := by linarith
        positivity
      positivity
    exact mul_le_mul (mul_le_mul hKR54 h1 (Real.exp_pos _).le (by positivity)) h2
      (Real.sqrt_nonneg _) (by positivity)
  -- combine
  refine ⟨Fz, ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨hz, h1, h2, h3⟩ := (hFz ρ).1 hρ
    obtain ⟨_, hL0', hre⟩ := Zc_zero_re_lt χ hz
    exact ⟨hL0', by linarith, hre, by linarith⟩
  · have hε : (if χ = 1 then wW a b h 1 else 0) = epsc χ * wW a b h 1 := by
      unfold epsc; split_ifs <;> simp
    rw [hε, hstep]
    set Sg : ℂ := ∑ ρ ∈ Fz, (analyticOrderNatAt (Zc χ) ρ : ℂ) * wW a b h ρ with hSg
    have hSgn : ‖Sg‖ ≤ ∑ ρ ∈ Fz, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * ‖wW a b h ρ‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun ρ hρ => ?_))
      obtain ⟨hz, _, _, _⟩ := (hFz ρ).1 hρ
      obtain ⟨hne, _, _⟩ := Zc_zero_re_lt χ hz
      rw [norm_mul, Zc_order_eq χ hne]
      simp
    have hid : (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, wW a b h ((c : ℂ) + t * I) * Fc χ ((c : ℂ) + t * I)) -
        epsc χ * wW a b h 1 =
        ((1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, wW a b h ((c : ℂ) + t * I) * Fc χ ((c : ℂ) + t * I)) -
          (epsc χ * wW a b h 1 - Sg)) - Sg := by ring
    rw [hid]
    refine (norm_sub_le _ _).trans ?_
    have hmain := hass
    have hbig : ‖(1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, wW a b h ((c : ℂ) + t * I) * Fc χ ((c : ℂ) + t * I)) -
          (epsc χ * wW a b h 1 - Sg)‖ ≤ (1 / (2 * Real.pi)) *
        (2 * ((27 * b * Real.exp (-(T * h) ^ 2 / 2)) *
                (1 / 2 + C0 * (2 * L) * (1 + 8 * (1 + 8 * C0 * (2 * L))) + C0 * (2 * L)) * 2) +
              24 * b ^ (3 / 5 : ℝ) * (5 / 2 + 4 * (Real.log 4 + Real.log (67 * (1 + (5 * T) * C0 * (2 * L)))) *
                (C0 * (2 * L)) + C0 * (2 * L)) * (2 * (1 + L)) +
              (54 * b * (M + L)) * Real.exp (-(T * h) ^ 2 / 2) * (3 / h)) := by
      refine hmain.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have := hbot
      have := htop
      simp only [Complex.ofReal_neg] at *
      linarith
    have : (1 : ℝ) ≤ 1 := le_rfl
    linarith [hSgn]

end W5c

-- ===== piece H2a =====

open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace W5c

set_option maxHeartbeats 4000000 in
/-- Final arithmetic. -/
theorem final_arith {C0 M b L T h E : ℝ} (hC0 : 0 < C0) (hM : 0 ≤ M) (hb : 2 ≤ b) (hL : 1 ≤ L)
    (hT : 2 ≤ T) (hh : 0 < h) (hh1 : h ≤ 1) (hE0 : 0 < E) (hE1 : E ≤ 1)
    (hlogT : Real.log T ≤ L) (hlog4 : Real.log 4 ≤ L) :
    (1 / (2 * Real.pi)) *
      (2 * ((27 * b * E) * (1 / 2 + C0 * (2 * L) * (1 + 8 * (1 + 8 * C0 * (2 * L))) + C0 * (2 * L)) * 2) +
        24 * b ^ (3 / 5 : ℝ) * (5 / 2 + 4 * (Real.log 4 + Real.log (67 * (1 + (5 * T) * C0 * (2 * L)))) *
          (C0 * (2 * L)) + C0 * (2 * L)) * (2 * (1 + L)) +
        (54 * b * (M + L)) * E * (3 / h)) ≤
    (96 * (5 / 2 + 8 * (3 + Real.log (67 * (1 + 10 * C0))) * C0 + 2 * C0) +
        108 * (1 / 2 + 20 * C0 + 256 * C0 ^ 2) + 162 * (M + 1) + 1) *
      (b ^ (3 / 5 : ℝ) * L ^ 4 / h + b ^ 2 * E / h) := by
  set c₀ := Real.log (67 * (1 + 10 * C0)) with hc₀
  have hc₀0 : 0 ≤ c₀ := Real.log_nonneg (by nlinarith)
  set q₁ := 1 / 2 + 20 * C0 + 256 * C0 ^ 2 with hq₁
  set q₂ := 5 / 2 + 8 * (3 + c₀) * C0 + 2 * C0 with hq₂
  have hb35 : 0 ≤ b ^ (3 / 5 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hL0 : 0 < L := by linarith
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hL3 : L ^ 2 ≤ L ^ 4 := by nlinarith [sq_nonneg L, sq_nonneg (L ^ 2 - L)]
  have hL4 : 1 ≤ L ^ 2 := by nlinarith
  have hq1 : 1 / 2 + C0 * (2 * L) * (1 + 8 * (1 + 8 * C0 * (2 * L))) + C0 * (2 * L) ≤ q₁ * L ^ 2 := by
    have e : 1 / 2 + C0 * (2 * L) * (1 + 8 * (1 + 8 * C0 * (2 * L))) + C0 * (2 * L) =
        1 / 2 + 20 * C0 * L + 256 * C0 ^ 2 * L ^ 2 := by ring
    rw [e, hq₁]
    have h1 : C0 * L ≤ C0 * L ^ 2 := mul_le_mul_of_nonneg_left hL2 hC0.le
    have h2 : (1 : ℝ) * 1 ≤ L ^ 2 := by linarith
    nlinarith
  have hlogA : Real.log (67 * (1 + (5 * T) * C0 * (2 * L))) ≤ c₀ + 2 * L := by
    have h1 : 67 * (1 + (5 * T) * C0 * (2 * L)) ≤ 67 * (1 + 10 * C0) * (T * L) := by
      have : 1 ≤ T * L := by nlinarith
      nlinarith [mul_pos hC0 (mul_pos (by linarith : (0:ℝ) < T) hL0)]
    calc Real.log (67 * (1 + (5 * T) * C0 * (2 * L)))
        ≤ Real.log (67 * (1 + 10 * C0) * (T * L)) :=
          Real.log_le_log (by positivity) h1
      _ = c₀ + (Real.log T + Real.log L) := by
          rw [Real.log_mul (x := 67 * (1 + 10 * C0)) (y := T * L) (by positivity) (by positivity),
            Real.log_mul (x := T) (y := L) (by linarith) (by linarith)]
      _ ≤ c₀ + 2 * L := by
          have : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL0).trans (by linarith)
          linarith
  have hq2 : 5 / 2 + 4 * (Real.log 4 + Real.log (67 * (1 + (5 * T) * C0 * (2 * L)))) *
        (C0 * (2 * L)) + C0 * (2 * L) ≤ q₂ * L ^ 2 := by
    have h1 : Real.log 4 + Real.log (67 * (1 + (5 * T) * C0 * (2 * L))) ≤ (3 + c₀) * L := by
      have : c₀ ≤ c₀ * L := by nlinarith
      nlinarith
    have h2 : 0 ≤ C0 * (2 * L) := by positivity
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    have h4 : C0 * L ≤ C0 * L ^ 2 := mul_le_mul_of_nonneg_left hL2 hC0.le
    have e : 5 / 2 + 4 * (Real.log 4 + Real.log (67 * (1 + (5 * T) * C0 * (2 * L)))) *
        (C0 * (2 * L)) + C0 * (2 * L) ≤ 5 / 2 + 4 * ((3 + c₀) * L * (C0 * (2 * L))) + C0 * (2 * L) := by
      linarith
    refine e.trans ?_
    rw [hq₂]
    have e2 : 5 / 2 + 4 * ((3 + c₀) * L * (C0 * (2 * L))) + C0 * (2 * L) =
        5 / 2 + 8 * (3 + c₀) * C0 * L ^ 2 + 2 * C0 * L := by ring
    rw [e2]
    have h5 : 0 ≤ 8 * (3 + c₀) * C0 := by positivity
    have h6 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
    have h7 : 2 * C0 * L ≤ 2 * C0 * L ^ 2 := by nlinarith
    nlinarith
  have hq1p : 0 ≤ q₁ := by rw [hq₁]; positivity
  have hq2p : 0 ≤ q₂ := by rw [hq₂]; positivity
  have hkey1 := arith_key (b := b) (X := L ^ 2) (by linarith) hL4
  have hkey2 := arith_key (b := b) (X := L) (by linarith) hL
  have hpi : 1 / (2 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
  have hpi0 : 0 ≤ 1 / (2 * Real.pi) := by positivity
  have hh' : 1 ≤ 1 / h := by rw [le_div_iff₀ hh]; linarith
  set P := b ^ (3 / 5 : ℝ) with hP
  -- the three terms
  have t1 : 2 * ((27 * b * E) * (1 / 2 + C0 * (2 * L) * (1 + 8 * (1 + 8 * C0 * (2 * L))) + C0 * (2 * L)) * 2) ≤
      108 * q₁ * (b ^ 2 * E + P * L ^ 4 * E) := by
    have : 2 * ((27 * b * E) * (1 / 2 + C0 * (2 * L) * (1 + 8 * (1 + 8 * C0 * (2 * L))) + C0 * (2 * L)) * 2)
        ≤ 108 * (b * E) * (q₁ * L ^ 2) := by
      have := mul_le_mul_of_nonneg_left hq1 (by positivity : (0:ℝ) ≤ 108 * (b * E))
      nlinarith
    refine this.trans ?_
    have h2 : b * L ^ 2 ≤ b ^ 2 + P * (L ^ 2) ^ 2 := hkey1
    have : 108 * (b * E) * (q₁ * L ^ 2) = 108 * q₁ * E * (b * L ^ 2) := by ring
    rw [this]
    have h3 : 108 * q₁ * E * (b * L ^ 2) ≤ 108 * q₁ * E * (b ^ 2 + P * (L ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    refine h3.trans (le_of_eq ?_)
    ring
  have t2 : 24 * P * (5 / 2 + 4 * (Real.log 4 + Real.log (67 * (1 + (5 * T) * C0 * (2 * L)))) *
          (C0 * (2 * L)) + C0 * (2 * L)) * (2 * (1 + L)) ≤ 96 * q₂ * (P * L ^ 4) := by
    have h1 : 24 * P * (5 / 2 + 4 * (Real.log 4 + Real.log (67 * (1 + (5 * T) * C0 * (2 * L)))) *
          (C0 * (2 * L)) + C0 * (2 * L)) ≤ 24 * P * (q₂ * L ^ 2) :=
      mul_le_mul_of_nonneg_left hq2 (by positivity)
    have h2 : 2 * (1 + L) ≤ 4 * L := by linarith
    calc _ ≤ 24 * P * (q₂ * L ^ 2) * (4 * L) :=
          mul_le_mul h1 h2 (by linarith) (by positivity)
      _ = 96 * q₂ * (P * (L ^ 3)) := by ring
      _ ≤ 96 * q₂ * (P * L ^ 4) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ hb35
          nlinarith [sq_nonneg L, mul_pos hL0 hL0]
  have t3 : (54 * b * (M + L)) * E * (3 / h) ≤ 162 * (M + 1) * (b ^ 2 + P * L ^ 4) * (E / h) := by
    have h1 : b * (M + L) ≤ (M + 1) * (b * L) := by
      nlinarith [mul_nonneg (mul_nonneg hM (by linarith : (0:ℝ) ≤ b)) (by linarith : (0:ℝ) ≤ L - 1)]
    have h2 : b * L ≤ b ^ 2 + P * L ^ 4 := by
      refine hkey2.trans ?_
      have : P * L ^ 2 ≤ P * L ^ 4 := mul_le_mul_of_nonneg_left hL3 hb35
      linarith
    have : (54 * b * (M + L)) * E * (3 / h) = 162 * (b * (M + L)) * (E / h) := by ring
    rw [this]
    have h3 : b * (M + L) ≤ (M + 1) * (b ^ 2 + P * L ^ 4) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
    have := mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ E / h)
    nlinarith
  -- combine
  have hPL : 0 ≤ P * L ^ 4 := by positivity
  have hb2E : 0 ≤ b ^ 2 * E := by positivity
  have fa : b ^ 2 * E + P * L ^ 4 * E ≤ b ^ 2 * E / h + P * L ^ 4 / h := by
    have h1 : b ^ 2 * E ≤ b ^ 2 * E / h := by
      rw [le_div_iff₀ hh]; nlinarith
    have h2 : P * L ^ 4 * E ≤ P * L ^ 4 / h := by
      have : P * L ^ 4 * E ≤ P * L ^ 4 := by nlinarith
      refine this.trans ?_
      rw [le_div_iff₀ hh]; nlinarith
    linarith
  have fb : P * L ^ 4 ≤ P * L ^ 4 / h := by
    rw [le_div_iff₀ hh]; nlinarith
  have fc : (b ^ 2 + P * L ^ 4) * (E / h) ≤ b ^ 2 * E / h + P * L ^ 4 / h := by
    have e : (b ^ 2 + P * L ^ 4) * (E / h) = b ^ 2 * E / h + P * L ^ 4 * (E / h) := by ring
    rw [e]
    have : P * L ^ 4 * (E / h) ≤ P * L ^ 4 / h := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hh.le
      nlinarith
    linarith
  have hM1 : 0 ≤ 162 * (M + 1) := by positivity
  have c1 := mul_le_mul_of_nonneg_left fa (by positivity : (0:ℝ) ≤ 108 * q₁)
  have c2 := mul_le_mul_of_nonneg_left fb (by positivity : (0:ℝ) ≤ 96 * q₂)
  have c3 := mul_le_mul_of_nonneg_left fc hM1
  have hsum : 2 * ((27 * b * E) * (1 / 2 + C0 * (2 * L) * (1 + 8 * (1 + 8 * C0 * (2 * L))) + C0 * (2 * L)) * 2) +
        24 * P * (5 / 2 + 4 * (Real.log 4 + Real.log (67 * (1 + (5 * T) * C0 * (2 * L)))) *
          (C0 * (2 * L)) + C0 * (2 * L)) * (2 * (1 + L)) +
        (54 * b * (M + L)) * E * (3 / h) ≤
      (96 * q₂ + 108 * q₁ + 162 * (M + 1)) * (P * L ^ 4 / h + b ^ 2 * E / h) := by
    have s1 := add_le_add (add_le_add t1 t2) t3
    have c3' : 162 * (M + 1) * (b ^ 2 + P * L ^ 4) * (E / h) ≤
        162 * (M + 1) * (b ^ 2 * E / h + P * L ^ 4 / h) := by
      rw [mul_assoc]; exact c3
    have s2 : 108 * q₁ * (b ^ 2 * E + P * L ^ 4 * E) + 96 * q₂ * (P * L ^ 4) +
        162 * (M + 1) * (b ^ 2 + P * L ^ 4) * (E / h) ≤
        108 * q₁ * (b ^ 2 * E / h + P * L ^ 4 / h) + 96 * q₂ * (P * L ^ 4 / h) +
        162 * (M + 1) * (b ^ 2 * E / h + P * L ^ 4 / h) :=
      add_le_add (add_le_add c1 c2) c3'
    have e : (96 * q₂ + 108 * q₁ + 162 * (M + 1)) * (P * L ^ 4 / h + b ^ 2 * E / h) =
        (108 * q₁ * (b ^ 2 * E / h + P * L ^ 4 / h) + 96 * q₂ * (P * L ^ 4 / h) +
        162 * (M + 1) * (b ^ 2 * E / h + P * L ^ 4 / h)) + 96 * q₂ * (b ^ 2 * E / h) := by ring
    have hX : 0 ≤ 96 * q₂ * (b ^ 2 * E / h) := by positivity
    rw [e]
    linarith
  have hlg4 : 0 ≤ Real.log 4 := by linarith [log_four_ge_one]
  have hlgA : 0 ≤ Real.log (67 * (1 + (5 * T) * C0 * (2 * L))) :=
    Real.log_nonneg (by nlinarith [mul_pos hC0 hL0, mul_pos (mul_pos hC0 hL0) (by linarith : (0:ℝ) < T)])
  generalize Real.log 4 = g4 at *
  generalize Real.log (67 * (1 + (5 * T) * C0 * (2 * L))) = gA at *
  have hin : 0 ≤ 2 * ((27 * b * E) * (1 / 2 + C0 * (2 * L) * (1 + 8 * (1 + 8 * C0 * (2 * L))) + C0 * (2 * L)) * 2) +
        24 * P * (5 / 2 + 4 * (g4 + gA) * (C0 * (2 * L)) + C0 * (2 * L)) * (2 * (1 + L)) +
        (54 * b * (M + L)) * E * (3 / h) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hpi hin
  rw [one_mul] at hmul
  refine hmul.trans (hsum.trans ?_)
  have hZ : 0 ≤ P * L ^ 4 / h + b ^ 2 * E / h := by positivity
  exact mul_le_mul_of_nonneg_right (by linarith) hZ

end W5c

-- ===== piece H2 =====

open Complex Filter Topology Set Metric MeasureTheory

/-- W5 from the two analytic inputs (Mellin inversion hA and the local formula hB). -/
theorem W5_explicit_of
    (hA : ∀ a b h : ℝ, 2 ≤ a → a < b → 0 < h → h ≤ 1 → ∀ c : ℝ, 1 / 2 ≤ c → c ≤ 3 →
      ((∀ n : ℕ, 1 ≤ n → ((gW a b h n : ℝ) : ℂ) =
        (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, wW a b h (c + t * Complex.I) * (n : ℂ) ^ (-(c + t * Complex.I))) ∧
      (∀ t : ℝ, ‖wW a b h (c + t * Complex.I)‖ ≤
        2 * b ^ c / ‖(c : ℂ) + t * Complex.I‖ * Real.exp ((c ^ 2 - t ^ 2) * h ^ 2 / 2))))
    (hB : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (t : ℝ),
    ∃ F : Finset ℂ, (∀ ρ ∈ F, χ.LFunction ρ = 0 ∧ 1 / 4 ≤ ρ.re ∧ |ρ.im - t| ≤ 2) ∧
      ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤ C * Real.log (d * (|t| + 3)) ∧
      ∀ s : ℂ, 2 / 5 ≤ s.re → s.re ≤ 2 → |s.im - t| ≤ 1 → s ≠ 1 → χ.LFunction s ≠ 0 →
        ‖deriv χ.LFunction s / χ.LFunction s + (if χ = 1 then 1 / (s - 1) else 0) -
            ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat : ℂ) / (s - ρ)‖ ≤
          C * Real.log (d * (|t| + 3))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d)
    (a b h T : ℝ), 2 ≤ a → a < b → 0 < h → h ≤ 1 → 2 ≤ T →
    ∃ S : Finset ℂ, (∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T + 1) ∧
      ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) * (gW a b h n : ℂ)) -
          (if χ = 1 then wW a b h 1 else 0)‖ ≤
        ∑ ρ ∈ S, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * ‖wW a b h ρ‖ +
          C * (b ^ (3 / 5 : ℝ) * Real.log (d * b * T) ^ 4 / h +
            b ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h) := by
  obtain ⟨C0, hC0, hBd⟩ := hB
  obtain ⟨M, hM0, hM⟩ := W5c.Lam_sum_le
  refine ⟨96 * (5 / 2 + 8 * (3 + Real.log (67 * (1 + 10 * C0))) * C0 + 2 * C0) +
        108 * (1 / 2 + 20 * C0 + 256 * C0 ^ 2) + 162 * (M + 1) + 1, ?_, ?_⟩
  · have : 0 ≤ Real.log (67 * (1 + 10 * C0)) := Real.log_nonneg (by nlinarith)
    positivity
  · intro d _ χ a b h T ha hab hh hh1 hT
    obtain ⟨S, hS, hineq⟩ := W5c.core_setup χ hC0 hM0 hM (fun t => hBd d χ t) hA a b h T ha hab hh
      hh1 hT
    refine ⟨S, hS, hineq.trans ?_⟩
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
    obtain ⟨hL1, hLb, hLT, h4⟩ := W5c.Lfacts hd1 (by linarith : 2 ≤ b) hT
    have hlog4 : Real.log 4 ≤ Real.log (d * b * T) := Real.log_le_log (by norm_num) h4
    have hE1 : Real.exp (-(T * h) ^ 2 / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := sq_nonneg (T * h)
      linarith
    have := W5c.final_arith (C0 := C0) (M := M) (b := b) (L := Real.log (d * b * T)) (T := T)
      (h := h) (E := Real.exp (-(T * h) ^ 2 / 2)) hC0 hM0 (by linarith) hL1 hT hh hh1
      (Real.exp_pos _) hE1 hLT hlog4
    linarith



lemma W5a_inner (h : ℝ) (hh : 0 < h) (c x : ℝ) :
    ∫ t : ℝ, Complex.exp ((x : ℂ) * ((c : ℂ) + t * Complex.I) +
        ((c : ℂ) + t * Complex.I) ^ 2 * (h : ℂ) ^ 2 / 2) =
      ((Real.sqrt (2 * Real.pi) / h * Real.exp (-x ^ 2 / (2 * h ^ 2)) : ℝ) : ℂ) := by
  have hb : ((-((h : ℂ) ^ 2 / 2)) : ℂ).re < 0 := by
    simp [pow_two]; positivity
  have key := integral_cexp_quadratic hb (Complex.I * ((x : ℂ) + c * (h : ℂ) ^ 2))
    ((x : ℂ) * c + (c : ℂ) ^ 2 * (h : ℂ) ^ 2 / 2)
  have e1 : ∀ t : ℝ, Complex.exp ((x : ℂ) * ((c : ℂ) + t * Complex.I) +
        ((c : ℂ) + t * Complex.I) ^ 2 * (h : ℂ) ^ 2 / 2) =
      Complex.exp ((-((h : ℂ) ^ 2 / 2)) * (t : ℂ) ^ 2 +
        Complex.I * ((x : ℂ) + c * (h : ℂ) ^ 2) * t +
        ((x : ℂ) * c + (c : ℂ) ^ 2 * (h : ℂ) ^ 2 / 2)) := by
    intro t
    congr 1
    ring_nf
    simp only [Complex.I_sq]
    ring
  simp_rw [e1]
  rw [key]
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have e2 : ((x : ℂ) * c + (c : ℂ) ^ 2 * (h : ℂ) ^ 2 / 2 -
      (Complex.I * ((x : ℂ) + c * (h : ℂ) ^ 2)) ^ 2 / (4 * (-((h : ℂ) ^ 2 / 2)))) =
      (((-x ^ 2 / (2 * h ^ 2) : ℝ)) : ℂ) := by
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [e2]
  have e3 : (Real.pi : ℂ) / -(-((h : ℂ) ^ 2 / 2)) = ((2 * Real.pi / h ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp
  have e4 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [e3, e4, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  congr 1
  rw [← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_sq hh.le]

lemma W5a_u (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (s : ℂ) (hs : s ≠ 0) :
    ((b : ℂ) ^ s - (a : ℂ) ^ s) / s = ∫ u in Real.log a..Real.log b, Complex.exp (s * u) := by
  rw [integral_exp_mul_complex hs]
  have h1 : ∀ x : ℝ, 0 < x → (x : ℂ) ^ s = Complex.exp (s * (Real.log x : ℝ)) := by
    intro x hx
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le]
    ring_nf
  rw [h1 a ha, h1 b hb]

lemma W5a_bound (a b h : ℝ) (ha : 2 ≤ a) (hab : a < b) (c : ℝ) (hc : 1 / 2 ≤ c) (t : ℝ) :
    ‖wW a b h (c + t * Complex.I)‖ ≤
      2 * b ^ c / ‖(c : ℂ) + t * Complex.I‖ * Real.exp ((c ^ 2 - t ^ 2) * h ^ 2 / 2) := by
  unfold wW
  rw [norm_mul, norm_div]
  have hs : (c + t * Complex.I : ℂ).re = c := by simp
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have n1 : ‖(b : ℂ) ^ ((c : ℂ) + t * Complex.I)‖ = b ^ c := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hb0]; simp
  have n2 : ‖(a : ℂ) ^ ((c : ℂ) + t * Complex.I)‖ = a ^ c := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ha0]; simp
  have n3 : a ^ c ≤ b ^ c := Real.rpow_le_rpow ha0.le hab.le (by linarith)
  have n4 : ‖(b : ℂ) ^ ((c : ℂ) + t * Complex.I) - (a : ℂ) ^ ((c : ℂ) + t * Complex.I)‖ ≤ 2 * b ^ c := by
    calc _ ≤ ‖(b : ℂ) ^ ((c : ℂ) + t * Complex.I)‖ + ‖(a : ℂ) ^ ((c : ℂ) + t * Complex.I)‖ :=
          norm_sub_le _ _
      _ ≤ 2 * b ^ c := by rw [n1, n2]; linarith
  have n5 : ‖Complex.exp (((c : ℂ) + t * Complex.I) ^ 2 * (h : ℂ) ^ 2 / 2)‖ =
      Real.exp ((c ^ 2 - t ^ 2) * h ^ 2 / 2) := by
    rw [Complex.norm_exp]
    congr 1
    simp [pow_two]
  rw [n5]
  gcongr

lemma W5a_id (a b h : ℝ) (ha : 2 ≤ a) (hab : a < b) (hh : 0 < h)
    (c : ℝ) (hc : 1 / 2 ≤ c) (n : ℕ) (hn : 1 ≤ n) :
    ((gW a b h n : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, wW a b h (c + t * Complex.I) * (n : ℂ) ^ (-(c + t * Complex.I)) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hlab : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab.le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set L := Real.log n with hL
  let F : ℝ → ℝ → ℂ := fun t u =>
    Complex.exp (((u : ℂ) - L) * ((c : ℂ) + t * Complex.I) +
      ((c : ℂ) + t * Complex.I) ^ 2 * (h : ℂ) ^ 2 / 2)
  have hint : ∀ t : ℝ, wW a b h (c + t * Complex.I) * (n : ℂ) ^ (-(c + t * Complex.I)) =
      ∫ u in Set.Ioc (Real.log a) (Real.log b), F t u := by
    intro t
    have hs : ((c : ℂ) + t * Complex.I) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
    unfold wW
    rw [W5a_u a b ha0 hb0 _ hs, intervalIntegral.integral_of_le hlab,
      ← MeasureTheory.integral_mul_const, ← MeasureTheory.integral_mul_const]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [F]
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn0.ne'), ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [show Complex.log (n : ℂ) = (L : ℂ) by rw [hL, Complex.ofReal_log hn0.le]; simp]
    ring
  simp_rw [hint]
  have hfi : MeasureTheory.Integrable (Function.uncurry F)
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).prod
        (MeasureTheory.volume.restrict (Set.Ioc (Real.log a) (Real.log b)))) := by
    have f1 : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-(h ^ 2 / 2) * t ^ 2)) := 
      integrable_exp_neg_mul_sq (by positivity)
    have g1 : MeasureTheory.Integrable (fun u : ℝ => Real.exp ((u - L) * c + c ^ 2 * h ^ 2 / 2))
        (MeasureTheory.volume.restrict (Set.Ioc (Real.log a) (Real.log b))) := by
      apply Continuous.integrableOn_Ioc
      fun_prop
    refine (f1.mul_prod g1).mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      simp only [F, Function.uncurry]
      fun_prop
    · refine Filter.Eventually.of_forall fun p => ?_
      obtain ⟨t, u⟩ := p
      simp only [F, Function.uncurry_apply_pair]
      rw [Complex.norm_exp]
      apply le_of_eq
      rw [← Real.exp_add]
      congr 1
      simp [pow_two]
      ring
  rw [MeasureTheory.integral_integral_swap hfi]
  have hin : ∀ u : ℝ, ∫ t : ℝ, F t u =
      ((Real.sqrt (2 * Real.pi) / h * Real.exp (-(u - L) ^ 2 / (2 * h ^ 2)) : ℝ) : ℂ) := by
    intro u
    rw [← W5a_inner h hh c (u - L)]
    simp only [F]
    push_cast
    rfl
  simp_rw [hin]
  unfold gW
  rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le hlab,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have hs2 : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi := 
    Real.mul_self_sqrt (by positivity)
  have hsp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have e : (-(Real.log n - u) ^ 2 / (2 * h ^ 2)) = (-(u - L) ^ 2 / (2 * h ^ 2)) := by
    rw [← hL]; ring
  simp only []
  rw [e]
  push_cast
  field_simp
  have hs3 : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ^ 2 = 2 * (Real.pi : ℂ) := by
    rw [pow_two, ← Complex.ofReal_mul, hs2]; push_cast; ring
  rw [hs3]

theorem W5a_mellin (a b h : ℝ) (ha : 2 ≤ a) (hab : a < b) (hh : 0 < h) (hh1 : h ≤ 1)
    (c : ℝ) (hc : 1 / 2 ≤ c) (hc3 : c ≤ 3) :
    (∀ n : ℕ, 1 ≤ n → ((gW a b h n : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, wW a b h (c + t * Complex.I) * (n : ℂ) ^ (-(c + t * Complex.I))) ∧
    (∀ t : ℝ, ‖wW a b h (c + t * Complex.I)‖ ≤
      2 * b ^ c / ‖(c : ℂ) + t * Complex.I‖ * Real.exp ((c ^ 2 - t ^ 2) * h ^ 2 / 2)) :=
  ⟨fun n hn => W5a_id a b h ha hab hh c hc n hn, fun t => W5a_bound a b h ha hab c hc t⟩

-- Adapted from open-math-agents proofs/Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.lean and proofs/Erdos32.erdos_32.variants.log_squared.lean (Apache-2.0).

section
open Complex Filter LSeries Metric Set Topology
open Complex Filter LSeries Metric Set Topology
namespace BVHeight
noncomputable section
variable (t : ℝ)
lemma hre {s : ℂ} (hs : s ∈ (ball (2+I*t : ℂ) (49/25 : ℝ))) : 1/25 < s.re := by
  have h := Complex.abs_re_le_norm (s-(2+I*t))
  rw [mem_ball, dist_eq_norm] at hs
  norm_num [sub_re, add_re, mul_re] at h
  linarith [neg_abs_le (s.re-2)]
lemma hnorm {s : ℂ} (hs : s ∈ (ball (2+I*t : ℂ) (49/25 : ℝ))) : ‖s‖ ≤ (4+|t|) := by
  rw [mem_ball, dist_eq_norm] at hs
  have h := norm_sub_norm_le s (2+I*t)
  have h' := norm_add_le (2:ℂ) (I*t)
  simp [Real.norm_eq_abs] at h'
  linarith

noncomputable def characterLBlock {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (k : ℕ) (s : ℂ) : ℂ :=
  ∑ j : ZMod N, χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)

theorem characterLBlock_recenter {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) (s : ℂ) :
    characterLBlock χ k s =
      ∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) := by
  rw [characterLBlock]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [χ.sum_eq_zero_of_ne_one hχ, zero_mul, sub_zero]

theorem characterLBlock_differentiableOn {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) :
    DifferentiableOn ℂ (characterLBlock χ k) (ball (2+I*t : ℂ) (49/25 : ℝ)) := by
  have hN : N ≠ 1 := by
    intro h
    subst N
    exact hχ (Subsingleton.elim _ _)
  rw [show characterLBlock χ k = fun s ↦
      ∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s)) by
    funext s
    exact characterLBlock_recenter χ hχ k s]
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.fun_sum
  intro j hj
  by_cases hj0 : j = 0
  · subst j
    rw [χ.map_zero' hN]
    simp
  · have hx : ((k * N + j.val : ℕ) : ℂ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (by
        have hjv : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr hj0
        omega)
    have hy : ((((k + 1) * N : ℕ) : ℂ)) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (NeZero.ne N))
    exact (((differentiableAt_id.neg).const_cpow (Or.inl hx)).sub
      ((differentiableAt_id.neg).const_cpow (Or.inl hy))).const_mul (χ j)

theorem norm_cpow_neg_sub_le {s : ℂ} {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y)
    (hre : (1 / 25 : ℝ) ≤ s.re) (hs : ‖s‖ ≤ (4+|t|)) :
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖ ≤
      (4+|t|) * (y - x) * x ^ (-26 / 25 : ℝ) := by
  have hs0 : -s ≠ 0 := by
    intro h
    have : s = 0 := neg_eq_zero.mp h
    subst s
    norm_num at hre
  have hderiv (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivWithinAt (fun u : ℝ ↦ (u : ℂ) ^ (-s))
        ((-s) * (t : ℂ) ^ (-s - 1)) (Icc x y) t := by
    exact (hasDerivAt_ofReal_cpow_const (ne_of_gt (lt_of_lt_of_le zero_lt_one (hx.trans ht.1)))
      hs0).hasDerivWithinAt
  have hbound (u : ℝ) (ht : u ∈ Icc x y) :
      ‖(-s) * (u : ℂ) ^ (-s - 1)‖ ≤ (4+|t|) * x ^ (-26 / 25 : ℝ) := by
    have htpos : 0 < u := lt_of_lt_of_le zero_lt_one (hx.trans ht.1)
    have hpow_exp : u ^ (-s.re - 1) ≤ u ^ (-26 / 25 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le
      · exact hx.trans ht.1
      · linarith
    have hpow_base : u ^ (-26 / 25 : ℝ) ≤ x ^ (-26 / 25 : ℝ) := by
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx) ht.1 (by norm_num)
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    exact mul_le_mul hs (hpow_exp.trans hpow_base) (Real.rpow_nonneg htpos.le _) (by positivity)
  have hmv := (convex_Icc x y : Convex ℝ (Icc x y)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
  rw [norm_sub_rev, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] at hmv
  calc
    ‖(x : ℂ) ^ (-s) - (y : ℂ) ^ (-s)‖
        ≤ ((4+|t|) * x ^ (-26 / 25 : ℝ)) * (y - x) := hmv
    _ = (4+|t|) * (y - x) * x ^ (-26 / 25 : ℝ) := by ring

noncomputable def characterLBlockMajorant (N k : ℕ) : ℝ :=
  (4+|t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-26 / 25 : ℝ)

theorem norm_characterLBlock_le {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (k : ℕ) {s : ℂ}
    (hs : s ∈ (ball (2+I*t : ℂ) (49/25 : ℝ))) :
    ‖characterLBlock χ k s‖ ≤ characterLBlockMajorant t N k := by
  have hN : N ≠ 1 := by
    intro h
    subst N
    exact hχ (Subsingleton.elim _ _)
  rw [characterLBlock_recenter χ hχ]
  calc
    ‖∑ j : ZMod N, χ j *
        (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s))‖
        ≤ ∑ j : ZMod N, ‖χ j *
          (((k * N + j.val : ℕ) : ℂ) ^ (-s) - (((k + 1) * N : ℕ) : ℂ) ^ (-s))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : ZMod N,
        (4+|t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-26 / 25 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      by_cases hj0 : j = 0
      · subst j
        rw [χ.map_zero' hN]
        simp only [zero_mul, norm_zero]
        positivity
      · have hjv : j.val ≠ 0 := (ZMod.val_ne_zero j).mpr hj0
        have hxoneNat : 1 ≤ k * N + j.val := by omega
        have hxyNat : k * N + j.val ≤ (k + 1) * N := by
          have hjlt := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have hlenNat : (k + 1) * N - (k * N + j.val) ≤ N := by
          have hjlt := j.val_lt
          rw [Nat.add_mul, one_mul]
          omega
        have hxkNat : k + 1 ≤ k * N + j.val := by
          have hNp := NeZero.pos N
          have hk : k ≤ k * N := by
            simpa using Nat.mul_le_mul_left k hNp
          omega
        have hxone : (1 : ℝ) ≤ (k * N + j.val : ℕ) := by exact_mod_cast hxoneNat
        have hxy : ((k * N + j.val : ℕ) : ℝ) ≤ ((k + 1) * N : ℕ) := by
          exact_mod_cast hxyNat
        have hlen : (((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ) ≤ N := by
          rw [← Nat.cast_sub hxyNat]
          exact_mod_cast hlenNat
        have hxk : (((k + 1 : ℕ) : ℝ)) ≤ (k * N + j.val : ℕ) := by
          exact_mod_cast hxkNat
        have hpow : ((k * N + j.val : ℕ) : ℝ) ^ (-26 / 25 : ℝ) ≤
            ((k + 1 : ℕ) : ℝ) ^ (-26 / 25 : ℝ) := by
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hxk (by norm_num)
        have hvar := norm_cpow_neg_sub_le t hxone hxy
          (le_of_lt (hre t hs))
          (hnorm t hs)
        rw [norm_mul]
        calc
          ‖χ j‖ * ‖((k * N + j.val : ℕ) : ℂ) ^ (-s) -
              (((k + 1) * N : ℕ) : ℂ) ^ (-s)‖
              ≤ ‖χ j‖ * ((4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-26 / 25 : ℝ)) :=
            mul_le_mul_of_nonneg_left hvar (norm_nonneg _)
          _ ≤ 1 * ((4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-26 / 25 : ℝ)) := by
            gcongr
            exact χ.norm_le_one j
          _ = (4+|t|) *
                ((((k + 1) * N : ℕ) : ℝ) - (k * N + j.val : ℕ)) *
                  ((k * N + j.val : ℕ) : ℝ) ^ (-26 / 25 : ℝ) := by ring
          _ ≤ (4+|t|) * (N : ℝ) *
                ((k * N + j.val : ℕ) : ℝ) ^ (-26 / 25 : ℝ) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlen (by positivity)) (Real.rpow_nonneg (by positivity) _)
          _ ≤ (4+|t|) * (N : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-26 / 25 : ℝ) := by
            exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = characterLBlockMajorant t N k := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      rw [characterLBlockMajorant]
      ring

noncomputable def characterLBlockSeries {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑' k : ℕ, characterLBlock χ k s

theorem characterLBlockMajorant_summable (N : ℕ) :
    Summable (characterLBlockMajorant t N) := by
  have hp : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-26 / 25 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hshift := (summable_nat_add_iff 1).mpr hp
  change Summable (fun k : ℕ ↦
    (4+|t|) * (N : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ (-26 / 25 : ℝ))
  exact hshift.mul_left ((4+|t|) * (N : ℝ) ^ 2)

theorem characterLBlockSeries_differentiableOn {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (characterLBlockSeries χ) (ball (2+I*t : ℂ) (49/25 : ℝ)) := by
  change DifferentiableOn ℂ (fun s ↦ ∑' k : ℕ, characterLBlock χ k s)
    (ball (2+I*t : ℂ) (49/25 : ℝ))
  exact Complex.differentiableOn_tsum_of_summable_norm
    (characterLBlockMajorant_summable t N)
    (fun k ↦ characterLBlock_differentiableOn t χ hχ k)
    (by exact Metric.isOpen_ball)
    (fun k s hs ↦ norm_characterLBlock_le t χ hχ k hs)

theorem LFunction_eq_characterLBlockSeries_of_one_lt_re {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hN : N ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s = characterLBlockSeries χ s ∧ Summable (fun k => characterLBlock χ k s) := by
  have hzero : (fun n : ℕ ↦ χ n) 0 = 0 := by
    simpa using χ.map_zero' hN
  have hsum : Summable (fun n : ℕ ↦ χ n * (n : ℂ) ^ (-s)) := by
    rw [← funext (LSeries.term_def₀ hzero s)]
    exact DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hterm (j : ZMod N) (k : ℕ) :
      χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) =
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
    have hcast : ((j.val + N * k : ℕ) : ZMod N) = j := by
      simp [Nat.cast_add, Nat.cast_mul]
    rw [hcast]
    congr 2
    simp only [Nat.add_comm, Nat.mul_comm]
  have hsub (j : ZMod N) :
      Summable (fun k : ℕ ↦ χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s)) := by
    have hinj : Function.Injective (fun k : ℕ ↦ j.val + N * k) := by
      intro a b hab
      exact Nat.mul_left_cancel (NeZero.pos N) (Nat.add_left_cancel hab)
    have h := hsum.comp_injective hinj
    exact h.congr (hterm j)
  have hswap := Summable.tsum_finsetSum (s := Finset.univ)
    (fun j _hj ↦ hsub j)
  refine ⟨?_, ?_⟩
  · exact calc
    χ.LFunction s = LSeries (χ ·) s := DirichletCharacter.LFunction_eq_LSeries χ hs
    _ = ∑' n : ℕ, χ n * (n : ℂ) ^ (-s) := by
      rw [LSeries_def₀ hzero]
      congr 1
      funext n
      rw [Complex.cpow_neg, div_eq_mul_inv]
    _ = ∑ j : ZMod N, ∑' k : ℕ,
        χ ((j.val + N * k : ℕ) : ZMod N) * ((j.val + N * k : ℕ) : ℂ) ^ (-s) :=
      Nat.sumByResidueClasses hsum N
    _ = ∑ j : ZMod N, ∑' k : ℕ,
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact tsum_congr (hterm j)
    _ = ∑' k : ℕ, ∑ j : ZMod N,
        χ j * ((k * N + j.val : ℕ) : ℂ) ^ (-s) := by
      simpa only [Finset.mem_univ, ↓reduceIte] using hswap.symm
    _ = characterLBlockSeries χ s := rfl

  · classical
    have aux (S : Finset (ZMod N)) : Summable (fun k : ℕ => ∑ j ∈ S, χ j * ((k*N+j.val:ℕ):ℂ)^(-s)) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj ih => simpa [Finset.sum_insert hj] using (hsub j).add ih
    exact aux _

theorem LFunction_eq_characterLBlockSeries {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : s ∈ (ball (2+I*t : ℂ) (49/25 : ℝ))) : χ.LFunction s = characterLBlockSeries χ s := by
  have hL : AnalyticOnNhd ℂ (χ.LFunction) (ball (2+I*t : ℂ) (49/25 : ℝ)) :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd
      Metric.isOpen_ball
  have hB : AnalyticOnNhd ℂ (characterLBlockSeries χ) (ball (2+I*t : ℂ) (49/25 : ℝ)) :=
    (characterLBlockSeries_differentiableOn t χ hχ).analyticOnNhd Metric.isOpen_ball
  have h2 : (2+I*t : ℂ) ∈ (ball (2+I*t : ℂ) (49/25 : ℝ)) := by
    rw [mem_ball]
    norm_num
  have heq : χ.LFunction =ᶠ[𝓝 (2+I*t : ℂ)] characterLBlockSeries χ := by
    have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2+I*t : ℂ) :=
      (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num [mul_re])
    filter_upwards [hV] with z hz
    exact (LFunction_eq_characterLBlockSeries_of_one_lt_re χ (by rintro rfl; exact hχ (Subsingleton.elim _ _)) hz).1
  exact hL.eqOn_of_preconnected_of_eventuallyEq hB
    (convex_ball (2+I*t : ℂ) (49 / 25 : ℝ)).isPreconnected h2 heq hs


end
end BVHeight
end
-- Adapted from open-math-agents proofs/Erdos32.erdos_32.variants.log_squared.lean (Apache-2.0).
open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval
noncomputable section
namespace W5bZ
abbrev Z : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ 1

theorem Z_diff : Differentiable ℂ Z := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1

theorem Z_eq {s : ℂ} (hs : s ≠ 1) : Z s = (s - 1) * riemannZeta s := by
  simp [Z, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
    DirichletCharacter.LFunctionTrivChar]

theorem Z_one : Z 1 = 1 := by
  simp [Z, DirichletCharacter.LFunctionTrivChar₁]

/-! ### Polynomial growth of `Z` on `Re s ≥ 1/20` -/

/-- Euler–Maclaurin term: `(s-1) n^{-s} + (n+1)^{1-s} - n^{1-s}`. -/
def En (n : ℕ) (s : ℂ) : ℂ :=
  (s - 1) * (n : ℂ) ^ (-s) + ((n : ℂ) + 1) ^ (1 - s) - (n : ℂ) ^ (1 - s)

theorem En_differentiable (n : ℕ) (hn : 0 < n) : Differentiable ℂ (En n) := by
  have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  intro s
  unfold En
  apply DifferentiableAt.sub
  · apply DifferentiableAt.add
    · exact (differentiableAt_id.sub_const 1).mul
        ((differentiableAt_id.neg).const_cpow (Or.inl h1))
    · exact ((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl h2)
  · exact ((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl h1)

theorem En_bound (n : ℕ) (hn : 0 < n) (s : ℂ) (hs : 0 < s.re) :
    ‖En n s‖ ≤ ‖s - 1‖ * ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hs1 : s = 1
  · subst hs1; simp [En]
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
  have hns : -s ≠ 0 := neg_ne_zero.2 hs0
  -- f u = u^(1-s), f' u = (1-s) u^(-s), f'' u = (1-s)(-s) u^(-s-1)
  set f' : ℝ → ℂ := fun u => (1 - s) * (u : ℂ) ^ (-s) with hf'
  have hderf : ∀ u : ℝ, 0 < u → HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s)) (f' u) u := by
    intro u hu
    have := hasDerivAt_ofReal_cpow_const hu.ne' h1s
    simpa [hf', sub_sub, add_comm] using this
  have hderf' : ∀ u : ℝ, 0 < u →
      HasDerivAt f' ((1 - s) * (-s * (u : ℂ) ^ (-s - 1))) u := by
    intro u hu
    exact (hasDerivAt_ofReal_cpow_const hu.ne' hns).const_mul (1 - s)
  have hbd2 : ∀ u ∈ Ico (n : ℝ) (n + 1), ‖(1 - s) * (-s * (u : ℂ) ^ (-s - 1))‖ ≤
      ‖s - 1‖ * ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
    intro u hu
    have hu0 : 0 < u := hn0.trans_le hu.1
    rw [norm_mul, norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hu0, norm_sub_rev]
    have : u ^ (-s - 1).re ≤ (n : ℝ) ^ (-s.re - 1) := by
      simp only [sub_re, neg_re, one_re]
      exact Real.rpow_le_rpow_of_nonpos hn0 hu.1 (by linarith)
    rw [mul_assoc]
    gcongr
  -- step 1: ‖f' u - f' n‖ ≤ K (u - n)
  set K := ‖s - 1‖ * ‖s‖ * (n : ℝ) ^ (-s.re - 1) with hK
  have step1 : ∀ u ∈ Icc (n : ℝ) (n + 1), ‖f' u - f' n‖ ≤ K * (u - n) := by
    apply norm_image_sub_le_of_norm_deriv_le_segment' _ hbd2
    intro u hu
    exact (hderf' u (hn0.trans_le hu.1)).hasDerivWithinAt
  -- step 2: g u = u^(1-s) - f' n * u
  have step2 := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun u : ℝ => (u : ℂ) ^ (1 - s) - f' n * u) (f' := fun u => f' u - f' n) (C := K)
    (a := n) (b := n + 1) (fun u hu => by
      have h := (hderf u (hn0.trans_le hu.1)).sub ((hasDerivAt_id u).ofReal_comp.const_mul (f' n))
      convert h.hasDerivWithinAt using 1
      · funext y; simp
      · simp)
    (fun u hu => (step1 u (Ico_subset_Icc_self hu)).trans (by
      have : u - n ≤ 1 := by linarith [hu.2]
      have hK0 : 0 ≤ K := by positivity
      nlinarith [hu.1]))
    (n + 1) ⟨by linarith, le_refl _⟩
  have e : En n s = ((((n : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s) - f' n * (((n : ℝ) + 1 : ℝ) : ℂ)) -
      ((((n : ℝ)) : ℂ) ^ (1 - s) - f' n * ((n : ℝ) : ℂ)) := by
    simp only [En, hf']
    push_cast
    ring
  rw [e]
  simpa using step2

theorem summable_shift_rpow {p : ℝ} (hp : p < -1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ p) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 hp)
  simpa using h

/-- The Euler–Maclaurin series. -/
def Sser (s : ℂ) : ℂ := ∑' n : ℕ, En (n + 1) s

theorem En_bound' (n : ℕ) (s : ℂ) (hs : 0 < s.re) :
    ‖En (n + 1) s‖ ≤ ‖s - 1‖ * ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) := by
  have := En_bound (n + 1) (Nat.succ_pos n) s hs
  simpa using this

theorem En_summable (s : ℂ) (hs : 0 < s.re) : Summable (fun n : ℕ => ‖En (n + 1) s‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => En_bound' n s hs)
    ((summable_shift_rpow (by linarith : -s.re - 1 < -1)).mul_left _)

theorem En_sum_part (s : ℂ) (N : ℕ) : ∑ n ∈ Finset.range N, En (n + 1) s =
    (s - 1) * ∑ n ∈ Finset.range N, ((n : ℂ) + 1) ^ (-s) + ((N : ℂ) + 1) ^ (1 - s) - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [En]
    push_cast
    ring

theorem Sser_eq (s : ℂ) (hs : 1 < s.re) : Sser s = (s - 1) * riemannZeta s - 1 := by
  have hsum := (En_summable s (by linarith)).of_norm.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((n : ℂ) + 1) ^ (-s)) atTop
      (𝓝 (riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have hs' : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
      have := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hs)
      simpa using this
    have := hs'.hasSum.tendsto_sum_nat
    simpa [cpow_neg, one_div] using this
  have h3 : Tendsto (fun N : ℕ => ((N : ℂ) + 1) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : (fun N : ℕ => ‖((N : ℂ) + 1) ^ (1 - s)‖) = fun N : ℕ => ((N : ℝ) + 1) ^ (1 - s.re) := by
      funext N
      have : ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp
    rw [this]
    have := (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    refine this.congr (fun N => ?_)
    simp only [Function.comp]
    ring_nf
  have h4 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, En (n + 1) s) atTop
      (𝓝 ((s - 1) * riemannZeta s + 0 - 1)) := by
    simp_rw [En_sum_part]
    exact ((h2.const_mul _).add h3).sub_const 1
  rw [Sser]
  rw [tendsto_nhds_unique hsum h4]
  ring

theorem Sser_diffOn {a K : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ Sser ({s : ℂ | a < s.re} ∩ ball 0 K) := by
  have hU : IsOpen ({s : ℂ | a < s.re} ∩ ball 0 K) :=
    (isOpen_lt continuous_const continuous_re).inter isOpen_ball
  refine differentiableOn_tsum_of_summable_norm
    ((summable_shift_rpow (by linarith : -a - 1 < -1)).mul_left ((K + 1) * K))
    (fun n => (En_differentiable (n + 1) (Nat.succ_pos n)).differentiableOn) hU ?_
  intro n w hw
  have hw1 : a < w.re := hw.1
  have hw2 : ‖w‖ < K := by simpa using hw.2
  refine (En_bound' n w (by linarith)).trans ?_
  have h1 : ‖w - 1‖ ≤ K + 1 := by
    calc ‖w - 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ K + 1 := by simp; linarith
  have h2 : ((n : ℝ) + 1) ^ (-w.re - 1) ≤ ((n : ℝ) + 1) ^ (-a - 1) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) (by linarith)
  have h3 : 0 ≤ ((n : ℝ) + 1) ^ (-w.re - 1) := by positivity
  calc ‖w - 1‖ * ‖w‖ * ((n : ℝ) + 1) ^ (-w.re - 1) ≤ (K + 1) * K * ((n : ℝ) + 1) ^ (-a - 1) := by
        have hK : 0 < K := lt_of_le_of_lt (norm_nonneg w) hw2
        gcongr

theorem Z_eq_series {s : ℂ} (hs : 0 < s.re) : Z s = 1 + Sser s := by
  set a := min (s.re / 2) 1
  set K := ‖s‖ + 3
  have ha : 0 < a := lt_min (by positivity) one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  have has : a < s.re := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  set V := {s : ℂ | a < s.re} ∩ ball 0 K
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_re).inter isOpen_ball
  have hVc : IsPreconnected V :=
    ((convex_halfSpace_re_gt a).inter (convex_ball 0 K)).isPreconnected
  have h2V : (2 : ℂ) ∈ V := by
    refine ⟨?_, ?_⟩
    · show a < (2 : ℂ).re
      simp only [re_ofNat]
      linarith
    · simp [K]; linarith [norm_nonneg s]
  have hsV : s ∈ V := ⟨has, by simp [K]⟩
  have hf : AnalyticOnNhd ℂ Z V := fun z _ => Z_diff.analyticAt z
  have hg : AnalyticOnNhd ℂ (fun s => 1 + Sser s) V :=
    ((differentiableOn_const 1).add (Sser_diffOn ha)).analyticOnNhd hV
  have heq : Z =ᶠ[𝓝 (2 : ℂ)] (fun s => 1 + Sser s) := by
    have : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
    filter_upwards [this] with w hw
    have hw1 : w ≠ 1 := fun h => by rw [h] at hw; simp at hw
    rw [Z_eq hw1, Sser_eq w hw]; ring
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hVc h2V heq hsV

theorem Z_bound : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 20 ≤ s.re → ‖Z s‖ ≤ C * (‖s‖ + 1) ^ 2 := by
  set C0 := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(21 / 20 : ℝ))
  have hC0 : 0 ≤ C0 := tsum_nonneg fun n => by positivity
  refine ⟨C0 + 1, by linarith, fun s hs => ?_⟩
  have hs0 : 0 < s.re := by linarith
  rw [Z_eq_series hs0, Sser]
  have hsum := En_summable s hs0
  have hb : ∑' n : ℕ, ‖En (n + 1) s‖ ≤ ‖s - 1‖ * ‖s‖ * C0 := by
    rw [← tsum_mul_left]
    refine hsum.tsum_le_tsum (fun n => (En_bound' n s hs0).trans ?_)
      ((summable_shift_rpow (by norm_num)).mul_left _)
    gcongr
    · linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    · linarith
  have h1 : ‖s - 1‖ ≤ ‖s‖ + 1 := by
    calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖s‖ + 1 := by simp
  calc ‖1 + ∑' n : ℕ, En (n + 1) s‖ ≤ 1 + ‖s - 1‖ * ‖s‖ * C0 := by
        refine (norm_add_le _ _).trans ?_
        simp only [norm_one]
        gcongr
        exact (norm_tsum_le_tsum_norm hsum).trans hb
    _ ≤ (C0 + 1) * (‖s‖ + 1) ^ 2 := by
        have : ‖s - 1‖ * ‖s‖ ≤ (‖s‖ + 1) ^ 2 := by nlinarith [norm_nonneg s, norm_nonneg (s - 1)]
        nlinarith [norm_nonneg s]

end W5bZ
end
-- Adapted from open-math-agents proofs/Erdos32.erdos_32.variants.log_squared.lean (Apache-2.0).
open Complex Filter Topology Set Metric MeasureTheory
noncomputable section
namespace W5bZ

theorem div_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) (n : ℕ)
    (hn : analyticOrderAt f a = n) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g a ≠ 0 ∧ ∀ s, f s = (s - a) ^ n * g s := by
  obtain ⟨h, hh, hha, hev⟩ := ((hf.analyticAt a).analyticOrderAt_eq_natCast).1 hn
  refine ⟨fun s => if s = a then h a else f s / (s - a) ^ n, ?_, by simpa using hha, ?_⟩
  · intro s
    by_cases hs : s = a
    · rw [hs]
      have : (fun s => if s = a then h a else f s / (s - a) ^ n) =ᶠ[𝓝 a] h := by
        filter_upwards [hev] with w hw
        by_cases hwa : w = a
        · simp [hwa]
        · simp only [hwa, if_false]
          rw [hw, smul_eq_mul]
          have : (w - a) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hwa)
          field_simp
      exact (hh.differentiableAt).congr_of_eventuallyEq this
    · have : (fun s => if s = a then h a else f s / (s - a) ^ n) =ᶠ[𝓝 s]
          (fun s => f s / (s - a) ^ n) := by
        filter_upwards [isOpen_ne.mem_nhds hs] with w hw
        simp [hw]
      apply DifferentiableAt.congr_of_eventuallyEq _ this
      exact (hf s).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.2 hs))
  · intro s
    by_cases hs : s = a
    · rw [hs]
      have := hev.self_of_nhds
      simpa using this
    · simp only [hs, if_false]
      have : (s - a) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hs)
      field_simp

theorem order_mul_unit {g : ℂ → ℂ} (hg : Differentiable ℂ g) {a u : ℂ} (hua : u ≠ a) (n : ℕ) :
    analyticOrderAt (fun s => (s - a) ^ n * g s) u = analyticOrderAt g u := by
  have h1 : AnalyticAt ℂ (fun s : ℂ => (s - a) ^ n) u := by fun_prop
  have h2 := analyticOrderAt_mul h1 (hg.analyticAt u)
  have h3 : analyticOrderAt (fun s : ℂ => (s - a) ^ n) u = 0 :=
    analyticOrderAt_eq_zero.2 (Or.inr (pow_ne_zero _ (sub_ne_zero.2 hua)))
  rw [h3, zero_add] at h2
  exact h2

/-- Factor `f = (∏_{u ∈ F} (s - u)^{ord_u f}) g` with `g` entire and nonzero on `F`. -/
theorem factor (F : Finset ℂ) : ∀ f : ℂ → ℂ, Differentiable ℂ f →
    (∀ u ∈ F, analyticOrderAt f u ≠ ⊤) →
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ u ∈ F, g u ≠ 0) ∧
      ∀ s, f s = (∏ u ∈ F, (s - u) ^ analyticOrderNatAt f u) * g s := by
  induction F using Finset.induction_on with
  | empty => intro f hf _; exact ⟨f, hf, by simp, by simp⟩
  | insert a F haF ih =>
    intro f hf hfin
    have ha := hfin a (Finset.mem_insert_self a F)
    obtain ⟨g1, hg1, hg1a, hfg1⟩ := div_zero hf a (analyticOrderNatAt f a)
      (Nat.cast_analyticOrderNatAt ha).symm
    have hord : ∀ u ∈ F, analyticOrderAt g1 u = analyticOrderAt f u := by
      intro u hu
      have hua : u ≠ a := fun h => haF (h ▸ hu)
      have : f = fun s => (s - a) ^ analyticOrderNatAt f a * g1 s := funext hfg1
      rw [this, order_mul_unit hg1 hua]
    obtain ⟨g, hg, hgF, hg1g⟩ := ih g1 hg1 (fun u hu => by
      rw [hord u hu]; exact hfin u (Finset.mem_insert_of_mem hu))
    refine ⟨g, hg, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · intro h0
        apply hg1a
        rw [hg1g, h0, mul_zero]
      · exact hgF u hu
    · intro s
      rw [hfg1, hg1g, Finset.prod_insert haF]
      have : ∀ u ∈ F, analyticOrderNatAt g1 u = analyticOrderNatAt f u := by
        intro u hu; unfold analyticOrderNatAt; rw [hord u hu]
      rw [Finset.prod_congr rfl (fun u hu => by rw [this u hu])]
      ring
/-- The log-derivative of a factorization. -/
theorem logDeriv_factor {g : ℂ → ℂ} (hg : Differentiable ℂ g) (F : Finset ℂ) (m : ℂ → ℕ)
    {s : ℂ} (hsF : ∀ u ∈ F, s ≠ u) (hgs : g s ≠ 0) :
    logDeriv (fun z => (∏ u ∈ F, (z - u) ^ m u) * g z) s =
      ∑ u ∈ F, (m u : ℂ) / (s - u) + deriv g s / g s := by
  have hP : (∏ u ∈ F, (s - u) ^ m u) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ (sub_ne_zero.2 (hsF u hu))
  rw [logDeriv_mul s hP hgs (by fun_prop) (hg s)]
  rw [logDeriv_prod (f := fun u z => (z - u) ^ m u) (x := s)
    (fun u hu => pow_ne_zero _ (sub_ne_zero.2 (hsF u hu))) (fun u _ => by fun_prop)]
  rw [logDeriv_apply g s]
  congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [logDeriv_fun_pow (by fun_prop), logDeriv_apply]
  have : deriv (fun z : ℂ => z - u) s = 1 := by simp
  rw [this]
  field_simp

theorem bc_at {h : ℂ → ℂ} {c : ℂ} {R Λ : ℝ} (hR : 0 < R) (hΛ : 0 < Λ)
    (hd : DifferentiableOn ℂ h (ball c R)) (hre : ∀ w ∈ ball c R, (h w).re ≤ Λ) (h0 : h c = 0)
    {w : ℂ} (hw : w ∈ ball c R) : ‖h w‖ ≤ 2 * Λ * ‖w - c‖ / (R - ‖w - c‖) := by
  have hmaps : ∀ z ∈ ball (0 : ℂ) R, c + z ∈ ball c R := by
    intro z hz; simpa [dist_eq_norm] using hz
  have hd' : DifferentiableOn ℂ (fun z => h (c + z)) (ball 0 R) :=
    hd.comp (by fun_prop) hmaps
  have := Complex.borelCaratheodory_zero (f := fun z => h (c + z)) (z := w - c) hΛ hd'
    (fun z hz => hre _ (hmaps z hz)) hR (by simpa [dist_eq_norm] using hw) (by simpa using h0)
  simpa using this

/-- Primitive of `g'/g` on a disc where `g ≠ 0`, with `g = g(c) exp(h)`. -/
theorem log_on_ball {g : ℂ → ℂ} (hg : Differentiable ℂ g) {c : ℂ} {R : ℝ}
    (hne : ∀ w ∈ ball c R, g w ≠ 0) (hc : c ∈ ball c R) :
    ∃ h : ℂ → ℂ, h c = 0 ∧ (∀ w ∈ ball c R, HasDerivAt h (deriv g w / g w) w) ∧
      ∀ w ∈ ball c R, g w = g c * Complex.exp (h w) := by
  have hdg : Differentiable ℂ (deriv g) := fun w => ((hg.analyticAt w).deriv).differentiableAt
  have hdiff : DifferentiableOn ℂ (fun w => deriv g w / g w) (ball c R) :=
    fun w hw => ((hdg w).div (hg w) (hne w hw)).differentiableWithinAt
  obtain ⟨H, hH0, hH⟩ := (hdiff.isExactOn_ball).with_val_at c 0
  refine ⟨H, hH0, hH, ?_⟩
  have hφd : ∀ w ∈ ball c R, HasDerivAt (fun w => g w * Complex.exp (-H w)) 0 w := by
    intro w hw
    have h1 := (hg w).hasDerivAt
    have h2 := ((hH w hw).neg).cexp
    have h3 := h1.mul h2
    refine h3.congr_deriv ?_
    have := hne w hw
    field_simp
    ring
  intro w hw
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected
    (f := fun w => g w * Complex.exp (-H w))
    (fun z hz => (hφd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hφd z hz).deriv) hw hc
  simp only [hH0, neg_zero, Complex.exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← Complex.exp_add]
  simp


theorem zeros_finite {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : ∃ z, f z ≠ 0) {K : Set ℂ}
    (hK : IsCompact K) : {s : ℂ | f s = 0 ∧ s ∈ K}.Finite := by
  by_contra hinf
  obtain ⟨a, haK, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK
    (fun x hx => hx.2)
  rw [accPt_iff_frequently] at hacc
  have hfr : ∃ᶠ z in 𝓝[≠] a, f z = 0 := by
    rw [frequently_nhdsWithin_iff]
    refine hacc.mono fun y hy => ⟨hy.2.1, hy.1⟩
  obtain ⟨z, hz⟩ := hne
  have h0 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (fun w _ => hf.analyticAt w) isPreconnected_univ (mem_univ a) hfr (mem_univ z)
  exact hz h0

theorem sum_order_le {g : ℂ → ℂ} {c : ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hM : 1 ≤ M) (hg : AnalyticOnNhd ℂ g (closedBall c R)) (hgc : g c ≠ 0)
    (hb : ∀ z ∈ sphere c R, ‖g z‖ ≤ M) (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ ∈ closedBall c r) :
    ∑ ρ ∈ S, ((analyticOrderAt g ρ).toNat : ℝ) ≤ Real.log (M / ‖g c‖) / Real.log (R / r) := by
  have hR : 0 < R := hr.trans hrR
  have key := AnalyticOnNhd.sum_divisor_le (c := c) (r := r) (R := R) (M := M) (f := g)
    (by rwa [abs_of_pos hr]) (by rw [abs_of_pos hr, abs_of_pos hR]; exact hrR) hM
    (by rwa [abs_of_pos hR]) hgc (by rwa [abs_of_pos hR])
  rw [abs_of_pos hr] at key
  refine le_trans ?_ key
  have hgr : AnalyticOnNhd ℂ g (closedBall c r) := hg.mono (closedBall_subset_closedBall hrR.le)
  have hDval : ∀ u ∈ closedBall c r,
      (MeromorphicOn.divisor g (closedBall c r)) u = ((analyticOrderAt g u).toNat : ℤ) := by
    intro u hu
    rw [MeromorphicOn.divisor_apply hgr.meromorphicOn hu, (hgr u hu).meromorphicOrderAt_eq]
    generalize analyticOrderAt g u = o
    induction o using ENat.recTopCoe with
    | top => simp
    | coe n => simp
  have hfin := (MeromorphicOn.divisor g (closedBall c r)).finiteSupport (isCompact_closedBall c r)
  have hnn : ∀ u, 0 ≤ (MeromorphicOn.divisor g (closedBall c r)) u := by
    intro u
    by_cases hu : u ∈ closedBall c r
    · rw [hDval u hu]; exact Int.natCast_nonneg _
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  have hZ : ∑ ρ ∈ S, (((analyticOrderAt g ρ).toNat : ℤ)) ≤
      ∑ᶠ u, (MeromorphicOn.divisor g (closedBall c r)) u := by
    rw [finsum_eq_sum_of_support_subset _
      (show Function.support (fun u => (MeromorphicOn.divisor g (closedBall c r)) u) ⊆
        ↑(hfin.toFinset ∪ S) from fun u hu => Finset.mem_coe.mpr
          (Finset.mem_union_left _ (hfin.mem_toFinset.mpr hu)))]
    calc ∑ ρ ∈ S, (((analyticOrderAt g ρ).toNat : ℤ))
        = ∑ ρ ∈ S, (MeromorphicOn.divisor g (closedBall c r)) ρ :=
          Finset.sum_congr rfl (fun ρ hρ => (hDval ρ (hS ρ hρ)).symm)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
          (fun u _ _ => hnn u)
  have hZ' : ((∑ ρ ∈ S, (((analyticOrderAt g ρ).toNat : ℤ)) : ℤ) : ℝ) ≤
      ((∑ᶠ u, (MeromorphicOn.divisor g (closedBall c r)) u : ℤ) : ℝ) := by exact_mod_cast hZ
  push_cast at hZ'
  exact hZ'


theorem core {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hfin : ∀ u, analyticOrderAt f u ≠ ⊤)
    (c : ℂ) (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) (hM1 : 1 ≤ M) (hfc : m ≤ ‖f c‖)
    (hfb : ∀ z ∈ closedBall c (39 / 20), ‖f z‖ ≤ M) :
    ∃ F : Finset ℂ, (∀ u ∈ F, f u = 0 ∧ ‖u - c‖ ≤ 48 / 25) ∧
      (∑ u ∈ F, (analyticOrderNatAt f u : ℝ) ≤ Real.log (M / m) / Real.log (65 / 64)) ∧
      ∀ s : ℂ, ‖s - c‖ ≤ 19 / 10 → f s ≠ 0 →
        ‖deriv f s / f s - ∑ u ∈ F, (analyticOrderNatAt f u : ℂ) / (s - u)‖ ≤
          152400 * ((1 + Real.log 64 / Real.log (65 / 64)) * Real.log (M / m) + 1) := by
  have hM0 : 0 < M := lt_of_lt_of_le hm hmM
  have hlogM : 0 ≤ Real.log (M / m) := Real.log_nonneg ((one_le_div hm).mpr hmM)
  have hℓ : 0 < Real.log (65 / 64) := Real.log_pos (by norm_num)
  have hne : ∃ z, f z ≠ 0 := ⟨c, fun h => by rw [h] at hfc; simp at hfc; linarith⟩
  have hfc0 : f c ≠ 0 := fun h => by rw [h] at hfc; simp at hfc; linarith
  set F : Finset ℂ := (zeros_finite hf hne (isCompact_closedBall c (48 / 25))).toFinset with hF
  have hmemF : ∀ u, u ∈ F ↔ f u = 0 ∧ u ∈ closedBall c (48 / 25) := by
    intro u; simp [hF]
  have hFc : ∀ u ∈ F, ‖u - c‖ ≤ 48 / 25 := by
    intro u hu
    have := ((hmemF u).1 hu).2
    rwa [mem_closedBall, dist_eq_norm] at this
  obtain ⟨g, hg, hgF, hZg⟩ := factor F f hf (fun u _ => hfin u)
  set n := ∑ u ∈ F, analyticOrderNatAt f u with hn
  have hnA : (n : ℝ) ≤ Real.log (M / m) / Real.log (65 / 64) := by
    have h1 := sum_order_le (g := f) (c := c) (r := 48 / 25) (R := 39 / 20) (M := M)
      (by norm_num) (by norm_num) hM1 (fun z _ => hf.analyticAt z) hfc0
      (fun z hz => hfb z (sphere_subset_closedBall hz)) F
      (fun ρ hρ => by rw [mem_closedBall, dist_eq_norm]; exact hFc ρ hρ)
    have e : (39 / 20 : ℝ) / (48 / 25) = 65 / 64 := by norm_num
    rw [e] at h1
    have h2 : (n : ℝ) = ∑ ρ ∈ F, ((analyticOrderAt f ρ).toNat : ℝ) := by
      rw [hn]; push_cast; rfl
    rw [h2]
    refine h1.trans ?_
    gcongr
  have hPsph : ∀ z ∈ sphere c (39 / 20), (3 / 100 : ℝ) ^ n ≤
      ‖∏ u ∈ F, (z - u) ^ analyticOrderNatAt f u‖ := by
    intro z hz
    rw [mem_sphere, dist_eq_norm] at hz
    rw [norm_prod, hn, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro u hu
    rw [norm_pow]
    apply pow_le_pow_left₀ (by norm_num)
    have hu' := hFc u hu
    have := norm_sub_norm_le (z - c) (u - c)
    rw [show z - c - (u - c) = z - u by ring] at this
    linarith
  have hPc : ‖∏ u ∈ F, (c - u) ^ analyticOrderNatAt f u‖ ≤ (48 / 25 : ℝ) ^ n := by
    rw [norm_prod, hn, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro u hu
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [norm_sub_rev]; exact hFc u hu
  have hgsph : ∀ z ∈ frontier (ball c (39 / 20)), ‖g z‖ ≤ M / (3 / 100) ^ n := by
    intro z hz
    rw [frontier_ball c (by norm_num)] at hz
    have h1 := hPsph z hz
    have h2 := hfb z (sphere_subset_closedBall hz)
    rw [hZg z, norm_mul] at h2
    rw [le_div_iff₀ (by positivity)]
    calc ‖g z‖ * (3 / 100) ^ n ≤ ‖g z‖ * ‖∏ u ∈ F, (z - u) ^ analyticOrderNatAt f u‖ := by gcongr
      _ = ‖∏ u ∈ F, (z - u) ^ analyticOrderNatAt f u‖ * ‖g z‖ := by ring
      _ ≤ M := h2
  have hgball : ∀ w ∈ closedBall c (39 / 20), ‖g w‖ ≤ M / (3 / 100) ^ n := by
    intro w hw
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      hg.diffContOnCl hgsph
    rwa [closure_ball c (by norm_num)]
  have hgc : m / (48 / 25) ^ n ≤ ‖g c‖ := by
    rw [div_le_iff₀ (by positivity)]
    calc m ≤ ‖f c‖ := hfc
      _ = ‖∏ u ∈ F, (c - u) ^ analyticOrderNatAt f u‖ * ‖g c‖ := by rw [hZg c, norm_mul]
      _ ≤ (48 / 25) ^ n * ‖g c‖ := by gcongr
      _ = ‖g c‖ * (48 / 25) ^ n := by ring
  have hgc0 : 0 < ‖g c‖ := lt_of_lt_of_le (by positivity) hgc
  have hgne : ∀ w ∈ ball c (191 / 100), g w ≠ 0 := by
    intro w hw hgw
    have hwF : w ∈ F := by
      rw [hmemF]
      refine ⟨by rw [hZg w, hgw, mul_zero], ?_⟩
      exact ball_subset_closedBall (ball_subset_ball (by norm_num) hw)
    exact hgF w hwF hgw
  obtain ⟨h, hh0, hhd, hhg⟩ := log_on_ball hg hgne (mem_ball_self (by norm_num))
  set κ : ℝ := 1 + Real.log 64 / Real.log (65 / 64) with hκ
  set Λ2 : ℝ := κ * Real.log (M / m) + 1 with hΛ2
  have hlog64 : 0 ≤ Real.log 64 := Real.log_nonneg (by norm_num)
  have hκ1 : 1 ≤ κ := by
    have : 0 ≤ Real.log 64 / Real.log (65 / 64) := by positivity
    linarith
  have hΛ2pos : 0 < Λ2 := by positivity
  have hre : ∀ w ∈ ball c (191 / 100), (h w).re ≤ Λ2 := by
    intro w hw
    have hw' : w ∈ closedBall c (39 / 20) :=
      ball_subset_closedBall (ball_subset_ball (by norm_num) hw)
    have h1 := hgball w hw'
    have h2 : ‖g w‖ = ‖g c‖ * Real.exp (h w).re := by
      rw [hhg w hw, norm_mul, Complex.norm_exp]
    have h3 : Real.exp (h w).re ≤ (M / m) * (64 : ℝ) ^ n := by
      have h4 : ‖g c‖ * Real.exp (h w).re ≤ M / (3 / 100) ^ n := h2 ▸ h1
      have h5 : Real.exp (h w).re ≤ (M / (3 / 100) ^ n) / ‖g c‖ := by
        rw [le_div_iff₀ hgc0]; linarith
      refine h5.trans ?_
      calc (M / (3 / 100) ^ n) / ‖g c‖ ≤ (M / (3 / 100) ^ n) / (m / (48 / 25) ^ n) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hgc
        _ = (M / m) * (64 : ℝ) ^ n := by
            have e : (64 : ℝ) ^ n = (48 / 25) ^ n / (3 / 100) ^ n := by
              rw [← div_pow]; norm_num
            rw [e]
            field_simp
    have h6 : (h w).re ≤ Real.log ((M / m) * (64 : ℝ) ^ n) :=
      (Real.le_log_iff_exp_le (by positivity)).2 h3
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h6
    have h7 : (n : ℝ) * Real.log 64 ≤ Real.log (M / m) / Real.log (65 / 64) * Real.log 64 :=
      mul_le_mul_of_nonneg_right hnA hlog64
    have h8 : Real.log (M / m) / Real.log (65 / 64) * Real.log 64 =
        (Real.log 64 / Real.log (65 / 64)) * Real.log (M / m) := by ring
    have h9 : κ * Real.log (M / m) = Real.log (M / m) +
        (Real.log 64 / Real.log (65 / 64)) * Real.log (M / m) := by rw [hκ]; ring
    linarith
  have hdiffh : DifferentiableOn ℂ h (ball c (191 / 100)) :=
    fun w hw => (hhd w hw).differentiableAt.differentiableWithinAt
  refine ⟨F, fun u hu => ⟨((hmemF u).1 hu).1, hFc u hu⟩, ?_, ?_⟩
  · calc (∑ u ∈ F, (analyticOrderNatAt f u : ℝ)) = n := by rw [hn]; push_cast; rfl
      _ ≤ _ := hnA
  intro s hs hfs
  have hsball : s ∈ ball c (191 / 100) := by
    rw [mem_ball, dist_eq_norm]; linarith
  have hsub : closedBall s (1 / 200) ⊆ ball c (191 / 100) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm]
    calc ‖z - c‖ ≤ ‖z - s‖ + ‖s - c‖ := by simpa using norm_add_le (z - s) (s - c)
      _ < 191 / 100 := by linarith
  have hcauchy : ‖deriv h s‖ ≤ 762 * Λ2 / (1 / 200) := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
    · exact DifferentiableOn.diffContOnCl
        (hdiffh.mono (closure_ball s (by norm_num : (1 / 200 : ℝ) ≠ 0) ▸ hsub))
    · intro z hz
      have hz' : z ∈ ball c (191 / 100) := hsub (sphere_subset_closedBall hz)
      have hzc : ‖z - c‖ ≤ 381 / 200 := by
        rw [mem_sphere, dist_eq_norm] at hz
        calc ‖z - c‖ ≤ ‖z - s‖ + ‖s - c‖ := by simpa using norm_add_le (z - s) (s - c)
          _ ≤ 381 / 200 := by linarith
      have hzc' : ‖z - c‖ < 191 / 100 := by
        rw [mem_ball, dist_eq_norm] at hz'; exact hz'
      have hbc := bc_at (by norm_num) hΛ2pos hdiffh hre hh0 hz'
      refine hbc.trans ?_
      rw [div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg (z - c), mul_nonneg hΛ2pos.le (sub_nonneg.2 hzc),
        mul_nonneg hΛ2pos.le (sub_nonneg.2 hzc'.le)]
  have hderiv : deriv h s = deriv g s / g s := (hhd s hsball).deriv
  have hsF : ∀ u ∈ F, s ≠ u := by
    intro u hu hsu
    exact hfs (hsu ▸ ((hmemF u).1 hu).1)
  have hlog : deriv f s / f s =
      ∑ u ∈ F, (analyticOrderNatAt f u : ℂ) / (s - u) + deriv g s / g s := by
    have hfun : (fun z => (∏ u ∈ F, (z - u) ^ analyticOrderNatAt f u) * g z) = f :=
      (funext hZg).symm
    have := logDeriv_factor hg F (fun u => analyticOrderNatAt f u) hsF (hgne s hsball)
    rw [hfun, logDeriv_apply] at this
    exact this
  rw [hlog, add_sub_cancel_left, ← hderiv]
  refine hcauchy.trans ?_
  rw [div_eq_mul_inv]; norm_num; nlinarith


def Cw (A : ℝ) : ℝ :=
  A / Real.log (65 / 64) * (23 / 3) + 152400 * ((1 + Real.log 64 / Real.log (65 / 64)) * A + 1)

theorem assemble {Lf f extra : ℂ → ℂ} (hf : Differentiable ℂ f) (hfin : ∀ u, analyticOrderAt f u ≠ ⊤)
    (t : ℝ) (m M A Lval : ℝ) (hm : 0 < m) (hmM : m ≤ M) (hM1 : 1 ≤ M)
    (hfc : m ≤ ‖f (2 + I * t)‖)
    (hfb : ∀ z ∈ closedBall (2 + I * t : ℂ) (39 / 20), ‖f z‖ ≤ M)
    (hA : 0 < A) (hL1 : 1 ≤ Lval) (hlog : Real.log (M / m) ≤ A * Lval)
    (hzero : ∀ u, f u = 0 → Lf u = 0)
    (hord : ∀ u, f u = 0 → (analyticOrderAt Lf u).toNat = analyticOrderNatAt f u)
    (hder : ∀ s, s ≠ 1 → Lf s ≠ 0 →
      f s ≠ 0 ∧ deriv f s / f s = deriv Lf s / Lf s + extra s) :
    ∃ F : Finset ℂ, (∀ ρ ∈ F, Lf ρ = 0 ∧ 1 / 4 ≤ ρ.re ∧ |ρ.im - t| ≤ 2) ∧
      ∑ ρ ∈ F, ((analyticOrderAt Lf ρ).toNat : ℝ) ≤ Cw A * Lval ∧
      ∀ s : ℂ, 2 / 5 ≤ s.re → s.re ≤ 2 → |s.im - t| ≤ 1 → s ≠ 1 → Lf s ≠ 0 →
        ‖deriv Lf s / Lf s + extra s -
            ∑ ρ ∈ F, ((analyticOrderAt Lf ρ).toNat : ℂ) / (s - ρ)‖ ≤ Cw A * Lval := by
  obtain ⟨F', hF'1, hF'2, hF'3⟩ := core hf hfin (2 + I * t) m M hm hmM hM1 hfc hfb
  have hℓ : 0 < Real.log (65 / 64) := Real.log_pos (by norm_num)
  have hlog64 : 0 ≤ Real.log 64 := Real.log_nonneg (by norm_num)
  set κ : ℝ := 1 + Real.log 64 / Real.log (65 / 64) with hκ
  have hκ1 : 1 ≤ κ := by
    have : 0 ≤ Real.log 64 / Real.log (65 / 64) := by positivity
    linarith
  have hlogM : 0 ≤ Real.log (M / m) := Real.log_nonneg ((one_le_div hm).mpr hmM)
  have hCw : Cw A = A / Real.log (65 / 64) * (23 / 3) + 152400 * (κ * A + 1) := rfl
  rw [hCw]
  set n : ℝ := ∑ u ∈ F', (analyticOrderNatAt f u : ℝ) with hn
  have hn0 : 0 ≤ n := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hnB : n ≤ A / Real.log (65 / 64) * Lval := by
    refine hF'2.trans ?_
    rw [div_le_iff₀ hℓ]
    calc Real.log (M / m) ≤ A * Lval := hlog
      _ = A / Real.log (65 / 64) * Lval * Real.log (65 / 64) := by field_simp
  set F : Finset ℂ := F'.filter (fun u => 1 / 4 ≤ u.re) with hF
  have hordF : ∀ u ∈ F', ((analyticOrderAt Lf u).toNat : ℝ) = (analyticOrderNatAt f u : ℝ) := by
    intro u hu
    rw [hord u (hF'1 u hu).1]
  refine ⟨F, ?_, ?_, ?_⟩
  · intro ρ hρ
    rw [hF, Finset.mem_filter] at hρ
    obtain ⟨h1, h2⟩ := hρ
    refine ⟨hzero ρ (hF'1 ρ h1).1, h2, ?_⟩
    have h3 := (hF'1 ρ h1).2
    have h4 := Complex.abs_im_le_norm (ρ - (2 + I * t))
    have : (ρ - (2 + I * t : ℂ)).im = ρ.im - t := by simp
    rw [this] at h4
    linarith
  · have hsub : ∑ ρ ∈ F, ((analyticOrderAt Lf ρ).toNat : ℝ) ≤ n := by
      calc ∑ ρ ∈ F, ((analyticOrderAt Lf ρ).toNat : ℝ) ≤ ∑ ρ ∈ F', ((analyticOrderAt Lf ρ).toNat : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Nat.cast_nonneg _)
        _ = n := Finset.sum_congr rfl hordF
    have : A / Real.log (65 / 64) * Lval ≤
        ((A / Real.log (65 / 64)) * (23 / 3) + 152400 * (κ * A + 1)) * Lval := by
      have h1 : 0 ≤ A / Real.log (65 / 64) := by positivity
      have h2 : 0 ≤ 152400 * (κ * A + 1) := by positivity
      nlinarith
    linarith
  · intro s hs1 hs2 hs3 hs4 hLs
    have hsc : ‖s - (2 + I * t)‖ ≤ 19 / 10 := by
      have hn2 : ‖s - (2 + I * t : ℂ)‖ ^ 2 = (s.re - 2) ^ 2 + (s.im - t) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [sub_re, sub_im, mul_re, mul_im]; ring
      have h5 : (s.im - t) ^ 2 ≤ 1 := by
        have := abs_le.mp hs3
        nlinarith
      have h6 : (s.re - 2) ^ 2 ≤ 64 / 25 := by nlinarith
      have : ‖s - (2 + I * t : ℂ)‖ ^ 2 ≤ (19 / 10) ^ 2 := by nlinarith
      exact le_of_sq_le_sq this (by norm_num) 
    obtain ⟨hfs, hder'⟩ := hder s hs4 hLs
    have hmain := hF'3 s hsc hfs
    rw [← hder']
    have hsplit := Finset.sum_filter_add_sum_filter_not F' (fun u => 1 / 4 ≤ u.re)
      (fun u => (analyticOrderNatAt f u : ℂ) / (s - u))
    have hcast : ∀ u ∈ F', ((analyticOrderAt Lf u).toNat : ℂ) = (analyticOrderNatAt f u : ℂ) := by
      intro u hu
      have := hord u (hF'1 u hu).1
      rw [this]
    have hFeq : ∑ ρ ∈ F, ((analyticOrderAt Lf ρ).toNat : ℂ) / (s - ρ) =
        ∑ ρ ∈ F, (analyticOrderNatAt f ρ : ℂ) / (s - ρ) :=
      Finset.sum_congr rfl fun u hu => by
        rw [hcast u (Finset.mem_filter.mp hu).1]
    rw [hFeq]
    set T := ∑ u ∈ F'.filter (fun u => ¬ 1 / 4 ≤ u.re), (analyticOrderNatAt f u : ℂ) / (s - u)
      with hT
    have hTb : ‖T‖ ≤ 20 / 3 * n := by
      refine (norm_sum_le _ _).trans ?_
      have : ∑ u ∈ F'.filter (fun u => ¬ 1 / 4 ≤ u.re), ‖(analyticOrderNatAt f u : ℂ) / (s - u)‖ ≤
          ∑ u ∈ F', 20 / 3 * (analyticOrderNatAt f u : ℝ) := by
        calc _ ≤ ∑ u ∈ F'.filter (fun u => ¬ 1 / 4 ≤ u.re), 20 / 3 * (analyticOrderNatAt f u : ℝ) := by
              apply Finset.sum_le_sum
              intro u hu
              rw [Finset.mem_filter] at hu
              have hre : 3 / 20 ≤ ‖s - u‖ := by
                have := Complex.abs_re_le_norm (s - u)
                rw [sub_re] at this
                have h7 := le_abs_self (s.re - u.re)
                push Not at hu
                linarith [hu.2]
              rw [norm_div, Complex.norm_natCast]
              rw [div_le_iff₀ (by linarith)]
              have : (0 : ℝ) ≤ (analyticOrderNatAt f u : ℝ) := Nat.cast_nonneg _
              nlinarith
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)
      refine this.trans ?_
      rw [← Finset.mul_sum]
    have heq : deriv f s / f s - ∑ ρ ∈ F, (analyticOrderNatAt f ρ : ℂ) / (s - ρ) =
        (deriv f s / f s - ∑ u ∈ F', (analyticOrderNatAt f u : ℂ) / (s - u)) + T := by
      rw [← hsplit]; ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    have h1 : 152400 * (κ * Real.log (M / m) + 1) ≤ 152400 * (κ * A * Lval + Lval) := by
      have : κ * Real.log (M / m) ≤ κ * (A * Lval) := mul_le_mul_of_nonneg_left hlog (by linarith)
      nlinarith
    have h2 : 20 / 3 * n ≤ 20 / 3 * (A / Real.log (65 / 64) * Lval) := by linarith
    have h3 : 0 ≤ A / Real.log (65 / 64) := by positivity
    nlinarith [mul_nonneg hA.le (by linarith : (0 : ℝ) ≤ Lval), mul_nonneg (by linarith : (0:ℝ) ≤ κ) (mul_nonneg hA.le (by linarith : (0 : ℝ) ≤ Lval))]
end W5bZ
end

open Complex Filter Metric Set Topology

noncomputable section
namespace W5bZ

theorem ord_ne_top {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ} (hc : f c ≠ 0) :
    ∀ u, analyticOrderAt f u ≠ ⊤ := by
  intro u
  have h1 : analyticOrderAt f c ≠ ⊤ := by
    rw [(analyticOrderAt_eq_zero).2 (Or.inr hc)]
    exact ENat.zero_ne_top
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
    (fun z _ => hf.analyticAt z) isPreconnected_univ (mem_univ c) (mem_univ u) h1

theorem log_bound {K0 M X : ℝ} (hK0 : 0 < K0) (hM : 0 < M) (hX : 3 ≤ X)
    (h : 3 * M ≤ K0 * X ^ 2) :
    Real.log (M / (1 / 3)) ≤ (|Real.log K0| + 2) * Real.log X := by
  have hX0 : 0 < X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    have := Real.exp_one_lt_d9; linarith
  have e : M / (1 / 3) = 3 * M := by field_simp
  rw [e]
  have h1 : Real.log (3 * M) ≤ Real.log (K0 * X ^ 2) :=
    Real.log_le_log (by positivity) h
  rw [Real.log_mul hK0.ne' (by positivity), Real.log_pow] at h1
  push_cast at h1
  have h2 : Real.log K0 ≤ |Real.log K0| * Real.log X := by
    nlinarith [le_abs_self (Real.log K0), abs_nonneg (Real.log K0)]
  nlinarith

theorem norm_L_center {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s.re = 2) :
    1 / 3 ≤ ‖χ.LFunction s‖ := by

  have h1 : 1 < s.re := by rw [hs]; norm_num
  rw [DirichletCharacter.LFunction_eq_LSeries χ h1, LSeries]
  set f : ℕ → ℂ := fun n => LSeries.term (fun n => χ n) s n with hf
  have hbd : ∀ n : ℕ, ‖f n‖ ≤ 1 / (n : ℝ) ^ 2 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hf, LSeries.term_zero]
    · have hn' : n ≠ 0 := hn.ne'
      rw [hf]
      simp only [LSeries.term_of_ne_zero hn', norm_div]
      rw [Complex.norm_natCast_cpow_of_pos hn, hs]
      have hχ : ‖χ n‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have hpos : (0 : ℝ) < (n : ℝ) ^ (2 : ℝ) := by positivity
      rw [div_le_div_iff₀ hpos (by positivity)]
      calc ‖χ n‖ * (n : ℝ) ^ 2 ≤ 1 * (n : ℝ) ^ 2 := by gcongr
        _ = 1 * (n : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]
  have hsum : Summable f := by
    refine Summable.of_norm_bounded (hasSum_zeta_two.summable) hbd
  have hsplit := hsum.sum_add_tsum_nat_add 2
  have hshift : HasSum (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ) ^ 2)
      (Real.pi ^ 2 / 6 - ∑ i ∈ Finset.range 2, 1 / (i : ℝ) ^ 2) :=
    (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
  have hnorm := tsum_of_norm_bounded hshift (fun n => hbd (n + 2))
  have hf0 : f 0 = 0 := by simp [hf, LSeries.term_zero]
  have hf1 : f 1 = 1 := by simp [hf, LSeries.term_of_ne_zero]
  rw [← hsplit]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hf0, hf1, zero_add] at hnorm ⊢
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have h2 : Real.pi ^ 2 / 6 - (1 / ((0:ℕ) : ℝ) ^ 2 + 1 / ((1:ℕ) : ℝ) ^ 2) ≤ 2 / 3 := by
    norm_num
    nlinarith
  have h3 : ‖(1 : ℂ) + ∑' i, f (i + 2)‖ ≥ ‖(1 : ℂ)‖ - ‖∑' i, f (i + 2)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(∑' i, f (i + 2)))
    simpa [sub_neg_eq_add] using this
  simp only [norm_one] at h3
  linarith

theorem P_bound (q : ℕ) [NeZero q] {z : ℂ} (hz : 0 < z.re) :
    ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))‖ ≤ q := by
  have h1 : ∀ p ∈ q.primeFactors, ‖1 - (p : ℂ) ^ (-z)‖ ≤ 2 := by
    intro p hp
    have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp0
    have : ‖(p : ℂ) ^ (-z)‖ ≤ 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hp0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (by simp; linarith)
    calc ‖1 - (p : ℂ) ^ (-z)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-z)‖ := norm_sub_le _ _
      _ ≤ 2 := by simp; linarith
  have h2 : ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))‖ ≤ ∏ p ∈ q.primeFactors, (2 : ℝ) := by
    rw [norm_prod]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) h1
  have h3 : 2 ^ q.primeFactors.card ≤ q := by
    have := Finset.pow_card_le_prod q.primeFactors (fun p => p) 2
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    exact this.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q))
      (Nat.prod_primeFactors_dvd q))
  have h4 : ∏ p ∈ q.primeFactors, (2 : ℝ) = 2 ^ q.primeFactors.card := by simp
  rw [h4] at h2
  exact h2.trans (by exact_mod_cast h3)



def Sc : ℝ := ∑' k : ℕ, (((k + 1 : ℕ) : ℝ)) ^ (-26 / 25 : ℝ)

theorem Sc_nonneg : 0 ≤ Sc := tsum_nonneg fun k => by positivity

theorem nonprin {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) (t : ℝ)
    (K0 : ℝ) (hK0 : 0 < K0) (hKS : 4 * Sc + 3 ≤ K0) :
    ∃ F : Finset ℂ, (∀ ρ ∈ F, χ.LFunction ρ = 0 ∧ 1 / 4 ≤ ρ.re ∧ |ρ.im - t| ≤ 2) ∧
      ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤
        Cw (|Real.log K0| + 2) * Real.log (d * (|t| + 3)) ∧
      ∀ s : ℂ, 2 / 5 ≤ s.re → s.re ≤ 2 → |s.im - t| ≤ 1 → s ≠ 1 → χ.LFunction s ≠ 0 →
        ‖deriv χ.LFunction s / χ.LFunction s + (if χ = 1 then 1 / (s - 1) else 0) -
            ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat : ℂ) / (s - ρ)‖ ≤
          Cw (|Real.log K0| + 2) * Real.log (d * (|t| + 3)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have ht0 := abs_nonneg t
  have hSc := Sc_nonneg
  set M : ℝ := (4 + |t|) * (d : ℝ) ^ 2 * Sc + 1 with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ (4 + |t|) * (d : ℝ) ^ 2 * Sc := by positivity
    linarith
  have hdiff := BVHeight.characterLBlockSeries_differentiableOn t χ hχ
  have hbd : ∀ z ∈ closedBall (2 + I * t : ℂ) (39 / 20), ‖χ.LFunction z‖ ≤ M := by
    intro z hz
    have hz' : z ∈ ball (2 + I * t : ℂ) (49 / 25) := closedBall_subset_ball (by norm_num) hz
    rw [BVHeight.LFunction_eq_characterLBlockSeries t χ hχ hz']
    have hsum := (BVHeight.characterLBlockMajorant_summable t d).hasSum
    have h := tsum_of_norm_bounded hsum (fun k => BVHeight.norm_characterLBlock_le t χ hχ k hz')
    have : ∑' k, BVHeight.characterLBlockMajorant t d k = (4 + |t|) * (d : ℝ) ^ 2 * Sc := by
      unfold BVHeight.characterLBlockMajorant Sc
      rw [tsum_mul_left]
    rw [this] at h
    exact h.trans (by linarith)
  have hfc : 1 / 3 ≤ ‖χ.LFunction (2 + I * t)‖ := norm_L_center χ (by simp)
  have hf : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ
  have hc0 : χ.LFunction (2 + I * t) ≠ 0 := fun h => by rw [h] at hfc; simp at hfc; linarith
  have hX : (3 : ℝ) ≤ d * (|t| + 3) := by nlinarith
  have hMX : 3 * M ≤ K0 * ((d : ℝ) * (|t| + 3)) ^ 2 := by
    have h1 : (4 + |t|) * (d : ℝ) ^ 2 ≤ 4 / 3 * ((d : ℝ) * (|t| + 3)) ^ 2 := by
      have : (4 + |t|) ≤ 4 / 3 * (|t| + 3) := by linarith
      have h2 : (|t| + 3) ≤ (|t| + 3) ^ 2 := by nlinarith
      calc (4 + |t|) * (d : ℝ) ^ 2 ≤ 4 / 3 * (|t| + 3) * (d : ℝ) ^ 2 := by gcongr
        _ ≤ 4 / 3 * (|t| + 3) ^ 2 * (d : ℝ) ^ 2 := by gcongr
        _ = 4 / 3 * ((d : ℝ) * (|t| + 3)) ^ 2 := by ring
    have h3 : (1 : ℝ) ≤ ((d : ℝ) * (|t| + 3)) ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h1 hSc
    have h5 : 4 * Sc + 3 ≤ K0 := hKS
    nlinarith [mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ ((d : ℝ) * (|t| + 3)) ^ 2)]
  have hlog := log_bound hK0 (by linarith) hX hMX
  obtain ⟨F, hF1, hF2, hF3⟩ := assemble (Lf := χ.LFunction) (f := χ.LFunction)
    (extra := fun s => if χ = 1 then 1 / (s - 1) else 0) hf (ord_ne_top hf hc0) t (1 / 3) M
    (|Real.log K0| + 2) (Real.log ((d : ℝ) * (|t| + 3))) (by norm_num) (by linarith) hM1 hfc hbd
    (by positivity)
    (by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have := Real.exp_one_lt_d9; linarith)
    hlog (fun u hu => hu) (fun u _ => rfl)
    (fun s _ hs => ⟨hs, by simp [hχ]⟩)
  exact ⟨F, hF1, hF2, hF3⟩


theorem prin_bound {CZ : ℝ} (hCZ : 0 < CZ) (hZ : ∀ s : ℂ, 1 / 20 ≤ s.re → ‖Z s‖ ≤ CZ * (‖s‖ + 1) ^ 2)
    (d : ℕ) [NeZero d] (t : ℝ) {z : ℂ} (hz : z ∈ closedBall (2 + I * t : ℂ) (39 / 20)) :
    ‖DirichletCharacter.LFunctionTrivChar₁ d z‖ ≤ d * CZ * (|t| + 6) ^ 2 + d := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have ht0 := abs_nonneg t
  have hdz : ‖z - (2 + I * t : ℂ)‖ ≤ 39 / 20 := by
    rw [mem_closedBall, dist_eq_norm] at hz; exact hz
  have hre : 1 / 20 ≤ z.re := by
    have h := Complex.abs_re_le_norm (z - (2 + I * t : ℂ))
    simp only [sub_re, add_re, re_ofNat, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im,
      mul_zero, sub_zero, add_zero] at h
    have := (abs_le.mp (h.trans hdz)).1
    linarith
  have hc0 : ‖(2 + I * t : ℂ)‖ ≤ 2 + |t| := by
    calc ‖(2 + I * t : ℂ)‖ ≤ ‖(2 : ℂ)‖ + ‖I * (t : ℂ)‖ := norm_add_le _ _
      _ = 2 + |t| := by simp
  have hzn : ‖z‖ + 1 ≤ |t| + 6 := by
    have : ‖z‖ ≤ ‖z - (2 + I * t : ℂ)‖ + ‖(2 + I * t : ℂ)‖ := by
      simpa using norm_add_le (z - (2 + I * t : ℂ)) (2 + I * t : ℂ)
    linarith
  have hP := P_bound d (z := z) (by linarith)
  rcases eq_or_ne z 1 with rfl | hz1
  · simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_self]
    have : ∏ p ∈ d.primeFactors, (1 - (p : ℂ)⁻¹) =
        ∏ p ∈ d.primeFactors, (1 - (p : ℂ) ^ (-(1 : ℂ))) := by
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [Complex.cpow_neg_one]
    rw [this]
    have h1 := P_bound d (z := 1) (by simp)
    have : 0 ≤ (d : ℝ) * CZ * (|t| + 6) ^ 2 := by positivity
    linarith
  · have hg : DirichletCharacter.LFunctionTrivChar₁ d z =
        (∏ p ∈ d.primeFactors, (1 - (p : ℂ) ^ (-z))) * Z z := by
      rw [Z_eq hz1]
      simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hz1]
      rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hz1]; ring
    rw [hg, norm_mul]
    have h2 := hZ z hre
    have h3 : CZ * (‖z‖ + 1) ^ 2 ≤ CZ * (|t| + 6) ^ 2 := by
      gcongr
    calc ‖∏ p ∈ d.primeFactors, (1 - (p : ℂ) ^ (-z))‖ * ‖Z z‖
        ≤ (d : ℝ) * (CZ * (|t| + 6) ^ 2) :=
          mul_le_mul hP (h2.trans h3) (norm_nonneg _) (by linarith)
      _ ≤ _ := by nlinarith

theorem prin {d : ℕ} [NeZero d] (t : ℝ) {CZ : ℝ} (hCZ : 0 < CZ)
    (hZ : ∀ s : ℂ, 1 / 20 ≤ s.re → ‖Z s‖ ≤ CZ * (‖s‖ + 1) ^ 2)
    (K0 : ℝ) (hK0 : 0 < K0) (hKC : 12 * CZ + 6 ≤ K0) :
    ∃ F : Finset ℂ, (∀ ρ ∈ F, (1 : DirichletCharacter ℂ d).LFunction ρ = 0 ∧ 1 / 4 ≤ ρ.re ∧
        |ρ.im - t| ≤ 2) ∧
      ∑ ρ ∈ F, ((analyticOrderAt (1 : DirichletCharacter ℂ d).LFunction ρ).toNat : ℝ) ≤
        Cw (|Real.log K0| + 2) * Real.log (d * (|t| + 3)) ∧
      ∀ s : ℂ, 2 / 5 ≤ s.re → s.re ≤ 2 → |s.im - t| ≤ 1 → s ≠ 1 →
        (1 : DirichletCharacter ℂ d).LFunction s ≠ 0 →
        ‖deriv (1 : DirichletCharacter ℂ d).LFunction s / (1 : DirichletCharacter ℂ d).LFunction s +
            (if (1 : DirichletCharacter ℂ d) = 1 then 1 / (s - 1) else 0) -
            ∑ ρ ∈ F, ((analyticOrderAt (1 : DirichletCharacter ℂ d).LFunction ρ).toNat : ℂ) / (s - ρ)‖ ≤
          Cw (|Real.log K0| + 2) * Real.log (d * (|t| + 3)) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have ht0 := abs_nonneg t
  set G := DirichletCharacter.LFunctionTrivChar₁ d with hG
  set L := (1 : DirichletCharacter ℂ d).LFunction with hL
  set M : ℝ := d * CZ * (|t| + 6) ^ 2 + d + 1 with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ (d : ℝ) * CZ * (|t| + 6) ^ 2 := by positivity
    linarith
  have hGd : Differentiable ℂ G := DirichletCharacter.differentiable_LFunctionTrivChar₁ d
  have hc1 : (2 + I * t : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hGc : (G (2 + I * t : ℂ)) = ((2 + I * t : ℂ) - 1) * L (2 + I * t : ℂ) := by
    simp only [hG, hL, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hc1]
  have hfc : 1 / 3 ≤ ‖G (2 + I * t : ℂ)‖ := by
    rw [hGc, norm_mul]
    have h1 : 1 ≤ ‖(2 + I * t : ℂ) - 1‖ := by
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      simp; norm_num
    have h2 := norm_L_center (1 : DirichletCharacter ℂ d) (s := (2 + I * t : ℂ)) (by simp)
    nlinarith [norm_nonneg (L (2 + I * t : ℂ))]
  have hc0 : G (2 + I * t : ℂ) ≠ 0 := fun h => by rw [h] at hfc; simp at hfc; linarith
  have hbd : ∀ z ∈ closedBall (2 + I * t : ℂ) (39 / 20), ‖G z‖ ≤ M := by
    intro z hz
    have := prin_bound hCZ hZ d t hz
    simp only [hM]; linarith
  have hX : (3 : ℝ) ≤ d * (|t| + 3) := by nlinarith
  have hMX : 3 * M ≤ K0 * ((d : ℝ) * (|t| + 3)) ^ 2 := by
    have h1 : (d : ℝ) * (|t| + 6) ^ 2 ≤ 4 * ((d : ℝ) * (|t| + 3)) ^ 2 := by
      have : (|t| + 6) ≤ 2 * (|t| + 3) := by linarith
      have h2 : (|t| + 6) ^ 2 ≤ (2 * (|t| + 3)) ^ 2 := pow_le_pow_left₀ (by linarith) this 2
      have h3 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      calc (d : ℝ) * (|t| + 6) ^ 2 ≤ (d : ℝ) ^ 2 * (2 * (|t| + 3)) ^ 2 := by gcongr
        _ = 4 * ((d : ℝ) * (|t| + 3)) ^ 2 := by ring
    have hX2 : (1 : ℝ) ≤ ((d : ℝ) * (|t| + 3)) ^ 2 := by nlinarith
    have hdX : (d : ℝ) ≤ ((d : ℝ) * (|t| + 3)) ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left h1 hCZ.le
    nlinarith [mul_le_mul_of_nonneg_right hKC (by positivity : (0 : ℝ) ≤ ((d : ℝ) * (|t| + 3)) ^ 2)]
  have hlog := log_bound hK0 (by linarith) hX hMX
  have hLdiff : ∀ w, w ≠ 1 → DifferentiableAt ℂ L w := fun w hw =>
    DirichletCharacter.differentiableAt_LFunction (1 : DirichletCharacter ℂ d) w (Or.inl hw)
  have hGL : ∀ w, w ≠ 1 → G w = (w - 1) * L w := by
    intro w hw
    simp only [hG, hL, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hw]
  have hG1 : G 1 ≠ 0 := by
    have := DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero d
    exact this
  have hnz : ∀ u, G u = 0 → u ≠ 1 ∧ L u = 0 := by
    intro u hu
    have hu1 : u ≠ 1 := fun h => hG1 (h ▸ hu)
    refine ⟨hu1, ?_⟩
    rw [hGL u hu1] at hu
    exact (mul_eq_zero.mp hu).resolve_left (sub_ne_zero.mpr hu1)
  obtain ⟨F, hF1, hF2, hF3⟩ := assemble (Lf := L) (f := G)
    (extra := fun s => if (1 : DirichletCharacter ℂ d) = 1 then 1 / (s - 1) else 0) hGd
    (ord_ne_top hGd hc0) t (1 / 3) M
    (|Real.log K0| + 2) (Real.log ((d : ℝ) * (|t| + 3))) (by norm_num) (by linarith) hM1 hfc hbd
    (by positivity)
    (by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have := Real.exp_one_lt_d9; linarith)
    hlog (fun u hu => (hnz u hu).2)
    (by
      intro u hu
      have hu1 := (hnz u hu).1
      have hLan : AnalyticAt ℂ L u := by
        refine DifferentiableOn.analyticAt (s := {(1 : ℂ)}ᶜ) ?_
          (isOpen_compl_singleton.mem_nhds hu1)
        intro w hw
        exact (hLdiff w hw).differentiableWithinAt
      have hev : G =ᶠ[nhds u] fun s => (s - 1) * L s := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hu1] with w hw
        exact hGL w hw
      have hA1 : AnalyticAt ℂ (fun s : ℂ => s - 1) u := analyticAt_id.sub analyticAt_const
      have : analyticOrderAt G u = analyticOrderAt L u := by
        rw [analyticOrderAt_congr hev,
          show (fun s : ℂ => (s - 1) * L s) = (fun s : ℂ => s - 1) * L from rfl,
          analyticOrderAt_mul hA1 hLan]
        have h0 : analyticOrderAt (fun s : ℂ => s - 1) u = 0 :=
          hA1.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hu1)
        simp [h0]
      unfold analyticOrderNatAt
      rw [this])
    (by
      intro s hs1 hs
      have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      have hGs : G s ≠ 0 := by rw [hGL s hs1]; exact mul_ne_zero hsub hs
      refine ⟨hGs, ?_⟩
      have hev : G =ᶠ[nhds s] fun w => (w - 1) * L w := by
        filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with w hw
        exact hGL w hw
      have hd : deriv G s = L s + (s - 1) * deriv L s := by
        have h2 : HasDerivAt (fun w => (w - 1) * L w) (1 * L s + (s - 1) * deriv L s) s := by
          simpa using ((hasDerivAt_id s).sub_const 1).fun_mul (hLdiff s hs1).hasDerivAt
        rw [hev.deriv_eq, h2.deriv]; ring
      rw [hd, hGL s hs1]
      simp only [if_true]
      field_simp
      ring)
  exact ⟨F, hF1, hF2, hF3⟩

theorem W5b_main : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (t : ℝ),
    ∃ F : Finset ℂ, (∀ ρ ∈ F, χ.LFunction ρ = 0 ∧ 1 / 4 ≤ ρ.re ∧ |ρ.im - t| ≤ 2) ∧
      ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤ C * Real.log (d * (|t| + 3)) ∧
      ∀ s : ℂ, 2 / 5 ≤ s.re → s.re ≤ 2 → |s.im - t| ≤ 1 → s ≠ 1 → χ.LFunction s ≠ 0 →
        ‖deriv χ.LFunction s / χ.LFunction s + (if χ = 1 then 1 / (s - 1) else 0) -
            ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat : ℂ) / (s - ρ)‖ ≤
          C * Real.log (d * (|t| + 3)) := by
  obtain ⟨CZ, hCZ, hZ⟩ := Z_bound
  have hSc := Sc_nonneg
  set K0 : ℝ := 12 * Sc + 12 * CZ + 12 with hK0
  have hK0p : 0 < K0 := by positivity
  refine ⟨Cw (|Real.log K0| + 2), ?_, ?_⟩
  · unfold Cw
    have hℓ : 0 < Real.log (65 / 64) := Real.log_pos (by norm_num)
    have hlog64 : 0 ≤ Real.log 64 := Real.log_nonneg (by norm_num)
    have : 0 < |Real.log K0| + 2 := by positivity
    positivity
  · intro d _ χ t
    by_cases hχ : χ = 1
    · subst hχ
      exact prin t hCZ hZ K0 hK0p (by rw [hK0]; linarith)
    · exact nonprin χ hχ t K0 hK0p (by rw [hK0]; linarith)

end W5bZ
end

/-- W5b: local formula for L′/L on 2/5 ≤ Re s ≤ 2 (zeros near 2+it, pole at 1 for χ = 1). -/
theorem W5b_local : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (t : ℝ),
    ∃ F : Finset ℂ, (∀ ρ ∈ F, χ.LFunction ρ = 0 ∧ 1 / 4 ≤ ρ.re ∧ |ρ.im - t| ≤ 2) ∧
      ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) ≤ C * Real.log (d * (|t| + 3)) ∧
      ∀ s : ℂ, 2 / 5 ≤ s.re → s.re ≤ 2 → |s.im - t| ≤ 1 → s ≠ 1 → χ.LFunction s ≠ 0 →
        ‖deriv χ.LFunction s / χ.LFunction s + (if χ = 1 then 1 / (s - 1) else 0) -
            ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat : ℂ) / (s - ρ)‖ ≤
          C * Real.log (d * (|t| + 3)) := W5bZ.W5b_main


theorem P4_solution : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d)
    (a b h T : ℝ), 2 ≤ a → a < b → 0 < h → h ≤ 1 → 2 ≤ T →
    ∃ S : Finset ℂ, (∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T + 1) ∧
      ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d) * ((∫ u in Real.log a..Real.log b, Real.exp (-(Real.log n - u) ^ 2 / (2 * h ^ 2)) / (h * Real.sqrt (2 * Real.pi))) : ℂ)) -
          (if χ = 1 then (((((b : ℂ) ^ (1) - (a : ℂ) ^ (1)) / (1)) * Complex.exp ((1) ^ 2 * (h : ℂ) ^ 2 / 2))) else 0)‖ ≤
        ∑ ρ ∈ S, ((analyticOrderAt χ.LFunction ρ).toNat : ℝ) * ‖((((b : ℂ) ^ (ρ) - (a : ℂ) ^ (ρ)) / (ρ)) * Complex.exp ((ρ) ^ 2 * (h : ℂ) ^ 2 / 2))‖ +
          C * (b ^ (3 / 5 : ℝ) * Real.log (d * b * T) ^ 4 / h +
            b ^ 2 * Real.exp (-(T * h) ^ 2 / 2) / h) := by
  have h := W5_explicit_of (fun a b h ha hab hh hh1 c hc hc3 => W5a_mellin a b h ha hab hh hh1 c hc hc3) W5b_local
  obtain ⟨C, hC, H⟩ := h
  refine ⟨C, hC, fun d _ χ a b h' T ha hab hh hh1 hT => ?_⟩
  obtain ⟨S, hS, hle⟩ := H d χ a b h' T ha hab hh hh1 hT
  have e : wW a b h' 1 = (((b : ℂ) ^ (1) - (a : ℂ) ^ (1)) / (1)) * Complex.exp ((1) ^ 2 * (h' : ℂ) ^ 2 / 2) := by
    simp [wW]
  rw [e] at hle
  have eg : ∀ n : ℕ, ((gW a b h' n : ℝ) : ℂ) = ((∫ u in Real.log a..Real.log b, Real.exp (-(Real.log n - u) ^ 2 / (2 * h' ^ 2)) / (h' * Real.sqrt (2 * Real.pi))) : ℂ) := by
    intro n
    simp only [gW]
    rw [← intervalIntegral.integral_ofReal]
    push_cast
    rfl
  simp only [eg] at hle
  exact ⟨S, hS, hle⟩

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R3_H1_R1_H1_R1.H4 := P4_solution
