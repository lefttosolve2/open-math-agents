import OMAReductions.R_oeis_a174846_R1

-- Step oeis-a174846.R1.H2: hypothesis H2 of reduction oeis-a174846.R1
-- Credit: @Carson1903
-- Reuses the analytic continuation and Cauchy coefficient infrastructure (namespace Pendulum)
-- from the merged Apache-2.0 proof proofs/oeis-a174846.lean by @tmarkovich.

section
open MeasureTheory Set Filter
open scoped Topology Real

namespace Pendulum

noncomputable def agmStep (p : ℝ × ℝ) : ℝ × ℝ := ((p.1 + p.2) / 2, Real.sqrt (p.1 * p.2))
noncomputable def agm (x y : ℝ) : ℝ := ⨆ k : ℕ, (agmStep^[k + 1] (x, y)).2

noncomputable def Kl (a b : ℝ) : ℝ := ∫ x in Ioi (0:ℝ), (√((x^2 + a^2) * (x^2 + b^2)))⁻¹
noncomputable def El (a b : ℝ) : ℝ := ∫ θ in (0:ℝ)..(π/2), (√(a^2 * Real.cos θ ^ 2 + b^2 * Real.sin θ ^ 2))⁻¹

theorem El_eq_Kl (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : El a b = Kl a b := by
  have hsub := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0:ℝ) (π/2)) (f := fun θ => b * Real.tan θ)
    (f' := fun θ => b * (1 / Real.cos θ ^ 2)) measurableSet_Ioo
    (fun θ hθ => by
      have hc : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).ne'
      exact ((Real.hasDerivAt_tan hc).const_mul b).hasDerivWithinAt)
    (by
      intro x hx y hy h
      have h' := mul_left_cancel₀ hb.ne' h
      exact Real.injOn_tan ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩ ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩ h')
    (fun x => (√((x^2 + a^2) * (x^2 + b^2)))⁻¹)
  have himg : (fun θ => b * Real.tan θ) '' Ioo (0:ℝ) (π/2) = Ioi 0 := by
    ext x; simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      exact mul_pos hb (Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2)
    · intro hx
      refine ⟨Real.arctan (x/b), ⟨Real.arctan_pos.2 (by positivity), Real.arctan_lt_pi_div_two _⟩, ?_⟩
      rw [Real.tan_arctan]; field_simp
  rw [himg] at hsub
  rw [Kl, hsub, El, intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hX : 0 < a^2 * Real.cos θ ^ 2 + b^2 * Real.sin θ ^ 2 := by positivity
  simp only [smul_eq_mul]
  rw [abs_of_pos (by positivity)]
  have e : ((b * Real.tan θ)^2 + a^2) * ((b * Real.tan θ)^2 + b^2) =
      (a^2 * Real.cos θ ^ 2 + b^2 * Real.sin θ ^ 2) * (b / Real.cos θ ^ 2)^2 := by
    rw [Real.tan_eq_sin_div_cos]
    have hs := Real.sin_sq_add_cos_sq θ
    field_simp
    linear_combination (a^2 * Real.cos θ ^ 2 + b^2 * Real.sin θ ^ 2) * hs
  rw [e, Real.sqrt_mul hX.le, Real.sqrt_sq (by positivity)]
  have := (Real.sqrt_pos.2 hX).ne'
  field_simp

theorem Kl_even (a b : ℝ) : ∫ u : ℝ, (√((u^2 + a^2) * (u^2 + b^2)))⁻¹ = 2 * Kl a b := by
  have := integral_comp_abs (f := fun u : ℝ => (√((u^2 + a^2) * (u^2 + b^2)))⁻¹)
  simp only [sq_abs] at this
  rw [this, Kl]

theorem Kl_landen (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : Kl ((a+b)/2) (√(a*b)) = Kl a b := by
  have hab : 0 < a * b := mul_pos ha hb
  have hsub := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0:ℝ)) (f := fun x => (x - a*b/x)/2)
    (f' := fun x => (1 + a*b/x^2)/2) measurableSet_Ioi
    (fun x hx => by
      have hx0 : x ≠ 0 := (ne_of_gt hx)
      have h1 : HasDerivAt (fun x : ℝ => a*b/x) (-(a*b)/x^2) x := by
        have := (hasDerivAt_inv hx0).const_mul (a*b)
        simp only [div_eq_mul_inv]
        refine this.congr_deriv ?_
        ring
      refine (((hasDerivAt_id x).sub h1).div_const 2).hasDerivWithinAt.congr_deriv ?_
      ring)
    (by
      intro x hx y hy h
      have hx0 : 0 < x := hx
      have hy0 : 0 < y := hy
      simp only at h
      have h2 : (x - y) * (x*y + a*b) = 0 := by
        field_simp at h; linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · have : 0 < x*y + a*b := by positivity
        linarith)
    (fun u => (√((u^2 + ((a+b)/2)^2) * (u^2 + (√(a*b))^2)))⁻¹)
  have himg : (fun x => (x - a*b/x)/2) '' Ioi (0:ℝ) = univ := by
    ext u; simp only [mem_image, mem_univ, iff_true, mem_Ioi]
    have hs : |u| < √(u^2 + a*b) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    have hp : 0 < u + √(u^2 + a*b) := by linarith [neg_abs_le u]
    refine ⟨u + √(u^2 + a*b), hp, ?_⟩
    have := Real.sq_sqrt (by positivity : 0 ≤ u^2 + a*b)
    rw [div_eq_iff two_ne_zero, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', eq_div_iff hp.ne']
    linear_combination this
  rw [himg, setIntegral_univ, Kl_even] at hsub
  have : ∫ x in Ioi (0:ℝ), |(1 + a*b/x^2)/2| • (√((((x - a*b/x)/2)^2 + ((a+b)/2)^2) * (((x - a*b/x)/2)^2 + (√(a*b))^2)))⁻¹
      = 2 * Kl a b := by
    rw [Kl, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    have hY : 0 < (x^2 + a^2) * (x^2 + b^2) := by positivity
    simp only [smul_eq_mul]
    rw [abs_of_pos (by positivity), Real.sq_sqrt hab.le]
    have e : (((x - a*b/x)/2)^2 + ((a+b)/2)^2) * (((x - a*b/x)/2)^2 + a*b) =
        ((x^2 + a^2) * (x^2 + b^2)) * ((x + a*b/x)/(4*x))^2 := by field_simp; ring
    rw [e, Real.sqrt_mul hY.le, Real.sqrt_sq (by positivity)]
    have := (Real.sqrt_pos.2 hY).ne'
    field_simp
    ring
  rw [this] at hsub
  linarith

theorem El_landen (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : El ((a+b)/2) (√(a*b)) = El a b := by
  rw [El_eq_Kl _ _ (by positivity) (by positivity), El_eq_Kl a b ha hb, Kl_landen a b ha hb]

theorem El_bounds (a b : ℝ) (hb : 0 < b) (hab : b ≤ a) : π / (2 * a) ≤ El a b ∧ El a b ≤ π / (2 * b) := by
  have ha : 0 < a := by linarith
  have hc : Continuous fun θ : ℝ => (√(a^2 * Real.cos θ ^ 2 + b^2 * Real.sin θ ^ 2))⁻¹ := by
    refine Continuous.inv₀ (by fun_prop) fun θ => ?_
    apply (Real.sqrt_pos.2 _).ne'
    nlinarith [Real.sin_sq_add_cos_sq θ, mul_pos hb hb, mul_nonneg (by nlinarith : 0 ≤ a^2 - b^2) (sq_nonneg (Real.cos θ))]
  have hp : (0:ℝ) ≤ π/2 := by positivity
  have key : ∀ θ : ℝ, a⁻¹ ≤ (√(a^2 * Real.cos θ ^ 2 + b^2 * Real.sin θ ^ 2))⁻¹ ∧
      (√(a^2 * Real.cos θ ^ 2 + b^2 * Real.sin θ ^ 2))⁻¹ ≤ b⁻¹ := by
    intro θ
    have hs := Real.sin_sq_add_cos_sq θ
    have h0 : 0 ≤ a^2 - b^2 := by nlinarith
    have l1 : b ≤ √(a^2 * Real.cos θ ^ 2 + b^2 * Real.sin θ ^ 2) := by
      apply Real.le_sqrt_of_sq_le; nlinarith [mul_nonneg h0 (sq_nonneg (Real.cos θ))]
    have l2 : √(a^2 * Real.cos θ ^ 2 + b^2 * Real.sin θ ^ 2) ≤ a := by
      rw [Real.sqrt_le_left ha.le]; nlinarith [mul_nonneg h0 (sq_nonneg (Real.sin θ))]
    exact ⟨inv_anti₀ (by linarith) l2, inv_anti₀ hb l1⟩
  constructor
  · have := intervalIntegral.integral_mono_on hp (intervalIntegrable_const (μ := volume) (c := a⁻¹)) (hc.intervalIntegrable 0 (π/2)) (fun θ _ => (key θ).1)
    rw [intervalIntegral.integral_const] at this
    refine le_trans (le_of_eq ?_) this
    rw [smul_eq_mul]; field_simp; ring
  · have := intervalIntegral.integral_mono_on hp (hc.intervalIntegrable 0 (π/2)) (intervalIntegrable_const (μ := volume) (c := b⁻¹)) (fun θ _ => (key θ).2)
    rw [intervalIntegral.integral_const] at this
    refine le_trans this (le_of_eq ?_)
    rw [smul_eq_mul]; field_simp; ring

theorem agm_iter (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (k : ℕ) :
    0 < (agmStep^[k+1] (x, y)).2 ∧ (agmStep^[k+1] (x, y)).2 ≤ (agmStep^[k+1] (x, y)).1 ∧
    El (agmStep^[k+1] (x, y)).1 (agmStep^[k+1] (x, y)).2 = El x y ∧
    (agmStep^[k+1] (x, y)).1 - (agmStep^[k+1] (x, y)).2 ≤ (x + y) / 2 ^ k := by
  have amgm : ∀ a b : ℝ, 0 < a → 0 < b → √(a*b) ≤ (a+b)/2 := by
    intro a b ha hb
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_nonneg (a - b)]
  induction k with
  | zero =>
    simp only [zero_add, Function.iterate_one, agmStep, pow_zero, div_one]
    refine ⟨by positivity, amgm x y hx hy, El_landen x y hx hy, ?_⟩
    have := Real.sqrt_nonneg (x*y)
    linarith
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [Function.iterate_succ_apply']
    set p := agmStep^[k+1] (x, y)
    have hp1 : 0 < p.1 := by linarith
    simp only [agmStep]
    refine ⟨by positivity, amgm _ _ hp1 h1, by rw [El_landen _ _ hp1 h1, h3], ?_⟩
    have : p.2 ≤ √(p.1 * p.2) := by apply Real.le_sqrt_of_sq_le; nlinarith
    rw [pow_succ, ← div_div]
    linarith

theorem agm_gauss (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : agm x y = π / (2 * El x y) := by
  have hE : 0 < El x y := by
    obtain ⟨h1, h2, h3, _⟩ := agm_iter x y hx hy 0
    rw [← h3]
    exact lt_of_lt_of_le (by have := Real.pi_pos; have : 0 < (agmStep^[0+1] (x, y)).1 := by linarith
                             positivity) (El_bounds _ _ h1 h2).1
  have hb : ∀ k : ℕ, (agmStep^[k+1] (x, y)).2 ≤ π / (2 * El x y) ∧ π / (2 * El x y) ≤ (agmStep^[k+1] (x, y)).1 := by
    intro k
    obtain ⟨h1, h2, h3, _⟩ := agm_iter x y hx hy k
    have h0 : 0 < (agmStep^[k+1] (x, y)).1 := by linarith
    obtain ⟨l, u⟩ := El_bounds _ _ h1 h2
    rw [h3] at l u
    rw [div_le_iff₀ (by positivity)] at l
    rw [le_div_iff₀ (by positivity)] at u
    rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> linarith
  unfold agm
  apply le_antisymm
  · exact ciSup_le fun k => (hb k).1
  · have hbdd : BddAbove (range fun k : ℕ => (agmStep^[k+1] (x, y)).2) := ⟨_, by rintro _ ⟨k, rfl⟩; exact (hb k).1⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt ((x+y)/ε)
    have h2k : (k:ℝ) < 2^k := by exact_mod_cast Nat.lt_two_pow_self
    have : (x+y)/2^k ≤ ε := by
      rw [div_le_iff₀ (by positivity)]; rw [div_lt_iff₀ hε] at hk; nlinarith
    have h4 := (agm_iter x y hx hy k).2.2.2
    have := le_ciSup hbdd k
    linarith [(hb k).2]

end Pendulum
end

section
open MeasureTheory Set Filter Complex
open scoped Topology Real ComplexConjugate

namespace Pendulum

theorem El_symm (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : El a b = El b a := by
  rw [El_eq_Kl a b ha hb, El_eq_Kl b a hb ha, Kl, Kl]; simp only [mul_comm]

theorem El_smul (a b s : ℝ) (hs : 0 < s) : El (s * a) (s * b) = s⁻¹ * El a b := by
  rw [El, El, ← intervalIntegral.integral_const_mul]
  congr 1; ext θ
  rw [← mul_inv]; congr 1
  rw [show (s*a)^2 * Real.cos θ ^ 2 + (s*b)^2 * Real.sin θ ^ 2 = s^2 * (a^2 * Real.cos θ ^ 2 + b^2 * Real.sin θ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]

theorem El_two (c : ℝ) (hc : 0 < c) : El 1 c = El (((1 + √c)/2)^2) (√(√c * (1 + c)/2)) := by
  have hs := Real.sqrt_pos.2 hc
  rw [← El_landen 1 c one_pos hc, one_mul, ← El_landen _ _ (by positivity) hs]
  have := Real.sq_sqrt hc.le
  congr 1
  · nlinarith
  · congr 1; ring

theorem agm_exp (x : ℝ) : agm 1 (Real.exp (4*x)) = Real.exp (2*x) * (π / (2 * El (((1 + √(Real.cosh (2*x)))/2)^2)
    (√(√(Real.cosh (2*x)) * (1 + Real.cosh (2*x))/2)))) := by
  have hc := Real.cosh_pos (2*x)
  rw [agm_gauss _ _ one_pos (Real.exp_pos _), ← El_two _ hc, ← El_landen 1 _ one_pos (Real.exp_pos _), one_mul]
  have e1 : √(Real.exp (4*x)) = Real.exp (2*x) * 1 := by
    rw [mul_one, show 4*x = 2*x + 2*x by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  have e2 : (1 + Real.exp (4*x))/2 = Real.exp (2*x) * Real.cosh (2*x) := by
    rw [Real.cosh_eq, show 4*x = 2*x + 2*x by ring, Real.exp_add, Real.exp_neg]
    have := Real.exp_pos (2*x)
    field_simp; ring
  rw [e1, e2, El_smul _ _ _ (Real.exp_pos _), El_symm _ _ hc one_pos]
  have := Real.exp_pos (2*x)
  field_simp

noncomputable def Af (w : ℂ) : ℂ := ((1 + w)/2)^4
noncomputable def Bfn (w : ℂ) : ℂ := w * (1 + w^2)/2
noncomputable def Xf (w : ℂ) (θ : ℝ) : ℂ := Af w * ((Real.cos θ ^ 2 : ℝ) : ℂ) + Bfn w * ((Real.sin θ ^ 2 : ℝ) : ℂ)
noncomputable def Nf (w : ℂ) : ℂ := ∫ θ in (0:ℝ)..(π/2), Xf w θ ^ ((-1/2 : ℝ) : ℂ)

/-- the cone `-π < arg z ≤ 0` -/
def Lc (z : ℂ) : Prop := z.im < 0 ∨ (z.im = 0 ∧ 0 < z.re)

def ell (ε : ℝ) (z : ℂ) : ℝ := ε * z.re - z.im

theorem Lc_ell (z : ℂ) (hz : Lc z) : ∃ ε0 > 0, ∀ ε, 0 < ε → ε ≤ ε0 → 0 < ell ε z := by
  rcases hz with h | ⟨h1, h2⟩
  · refine ⟨-z.im / (2 * (|z.re| + 1)), by have := abs_nonneg z.re; apply div_pos <;> linarith, fun ε h0 h1 => ?_⟩
    have ha := abs_nonneg z.re
    rw [le_div_iff₀ (by positivity)] at h1
    have : -(ε * |z.re|) ≤ ε * z.re := by nlinarith [neg_abs_le z.re]
    unfold ell; nlinarith
  · exact ⟨1, one_pos, fun ε h0 _ => by unfold ell; rw [h1]; nlinarith⟩

theorem ell_slit (ε m : ℝ) (hε : 0 < ε) (hm : 0 < m) (z : ℂ) (h : m ≤ ell ε z) : z ∈ slitPlane ∧ m / (ε + 1) ≤ ‖z‖ := by
  constructor
  · rw [mem_slitPlane_iff]
    by_cases hi : z.im = 0
    · left; unfold ell at h; rw [hi] at h; nlinarith
    · exact Or.inr hi
  · rw [div_le_iff₀ (by positivity)]
    have h1 := Complex.abs_re_le_norm z
    have h2 := Complex.abs_im_le_norm z
    have h3 := le_abs_self z.re
    have h4 := neg_abs_le z.im
    unfold ell at h; nlinarith

theorem ell_X (ε m : ℝ) (w : ℂ) (h1 : m ≤ ell ε (Af w)) (h2 : m ≤ ell ε (Bfn w)) (θ : ℝ) : m ≤ ell ε (Xf w θ) := by
  have e : ell ε (Xf w θ) = ell ε (Af w) * Real.cos θ ^ 2 + ell ε (Bfn w) * Real.sin θ ^ 2 := by
    simp only [ell, Xf, add_re, add_im, re_mul_ofReal, im_mul_ofReal]; ring
  rw [e]
  have hs := Real.sin_sq_add_cos_sq θ
  have h3 := add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.cos θ))) (mul_le_mul_of_nonneg_right h2 (sq_nonneg (Real.sin θ)))
  have h4 : m = m * Real.cos θ ^ 2 + m * Real.sin θ ^ 2 := by rw [← mul_add, add_comm, hs, mul_one]
  linarith

theorem X_cont (w : ℂ) : Continuous (Xf w) := by unfold Xf; fun_prop

theorem Af_cont : Continuous Af := by unfold Af; fun_prop
theorem Bfn_cont : Continuous Bfn := by unfold Bfn; fun_prop

theorem common (w : ℂ) (hA : Lc (Af w)) (hB : Lc (Bfn w)) : ∃ ε m : ℝ, 0 < ε ∧ 0 < m ∧ m < ell ε (Af w) ∧ m < ell ε (Bfn w) := by
  obtain ⟨e1, h1, H1⟩ := Lc_ell _ hA
  obtain ⟨e2, h2, H2⟩ := Lc_ell _ hB
  have he : 0 < min e1 e2 := lt_min h1 h2
  have a := H1 _ he (min_le_left _ _)
  have b := H2 _ he (min_le_right _ _)
  refine ⟨min e1 e2, min (ell (min e1 e2) (Af w)) (ell (min e1 e2) (Bfn w)) / 2, he, by have := lt_min a b; linarith, ?_, ?_⟩
  · have := min_le_left (ell (min e1 e2) (Af w)) (ell (min e1 e2) (Bfn w)); have := lt_min a b; linarith
  · have := min_le_right (ell (min e1 e2) (Af w)) (ell (min e1 e2) (Bfn w)); have := lt_min a b; linarith

theorem Nf_diff_ev (w : ℂ) (hA : Lc (Af w)) (hB : Lc (Bfn w)) : ∀ᶠ v in 𝓝 w, DifferentiableAt ℂ Nf v := by
  obtain ⟨ε, m, hε, hm, h1, h2⟩ := common w hA hB
  set s : Set ℂ := {v | ‖v - w‖ < 1 ∧ m < ell ε (Af v) ∧ m < ell ε (Bfn v)}
  have hso : IsOpen s := by
    have o1 : IsOpen {v : ℂ | ‖v - w‖ < 1} := isOpen_lt (by fun_prop) continuous_const
    have o2 : IsOpen {v : ℂ | m < ell ε (Af v)} := isOpen_lt continuous_const (by
      unfold ell; have := Af_cont; exact ((continuous_re.comp this).const_mul ε).sub (continuous_im.comp this))
    have o3 : IsOpen {v : ℂ | m < ell ε (Bfn v)} := isOpen_lt continuous_const (by
      unfold ell; have := Bfn_cont; exact ((continuous_re.comp this).const_mul ε).sub (continuous_im.comp this))
    exact o1.inter (o2.inter o3)
  have hsw : s ∈ 𝓝 w := hso.mem_nhds ⟨by simp, h1, h2⟩
  have hX : ∀ v ∈ s, ∀ θ, Xf v θ ∈ slitPlane ∧ m / (ε + 1) ≤ ‖Xf v θ‖ := fun v hv θ =>
    ell_slit ε m hε hm _ (ell_X ε m v hv.2.1.le hv.2.2.le θ)
  have hcont : ∀ v ∈ s, ∀ p : ℂ, Continuous fun θ => Xf v θ ^ p := fun v hv p =>
    (X_cont v).cpow continuous_const fun θ => (hX v hv θ).1
  set X' : ℂ → ℝ → ℂ := fun v θ => (2 * ((1+v)/2)^3) * ((Real.cos θ ^ 2 : ℝ) : ℂ) + ((1 + 3 * v^2)/2) * ((Real.sin θ ^ 2 : ℝ) : ℂ)
  set ρ := ‖w‖ + 1
  filter_upwards [hsw] with v0 hv0
  have hs : s ∈ 𝓝 v0 := hso.mem_nhds hv0
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := π/2)
    (F := fun v θ => Xf v θ ^ ((-1/2 : ℝ) : ℂ))
    (F' := fun v θ => ((-1/2 : ℝ) : ℂ) * Xf v θ ^ (((-1/2 : ℝ) : ℂ) - 1) * X' v θ)
    (bound := fun _ => (1/2) * (m/(ε+1)) ^ (-3/2 : ℝ) * (2 * ((1+ρ)/2)^3 + (1 + 3*ρ^2)/2)) (x₀ := v0) (s := s) hs
    (by
      filter_upwards [hs] with v hv
      exact (hcont v hv _).aestronglyMeasurable)
    ((hcont v0 hv0 _).intervalIntegrable _ _)
    (by
      refine Continuous.aestronglyMeasurable ?_
      refine ((continuous_const).mul (hcont v0 hv0 _)).mul ?_
      simp only [X']; fun_prop)
    (ae_of_all _ fun θ _ v hv => by
      have hv1 : ‖v‖ ≤ ρ := by
        have : v = (v - w) + w := by ring
        rw [this]; refine (norm_add_le _ _).trans ?_
        have := hv.1; simp only [ρ]; linarith
      have hXn := (hX v hv θ).2
      have hpos : 0 < m/(ε+1) := by positivity
      rw [norm_mul, norm_mul]
      have e1 : ‖((-1/2 : ℝ) : ℂ)‖ = 1/2 := by rw [Complex.norm_real]; norm_num
      have e2 : ‖Xf v θ ^ (((-1/2 : ℝ) : ℂ) - 1)‖ ≤ (m/(ε+1)) ^ (-3/2 : ℝ) := by
        rw [show ((-1/2 : ℝ) : ℂ) - 1 = ((-3/2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]
        exact Real.rpow_le_rpow_of_nonpos hpos hXn (by norm_num)
      have e3 : ‖X' v θ‖ ≤ 2 * ((1+ρ)/2)^3 + (1 + 3*ρ^2)/2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul (2 * ((1+v)/2)^3), norm_mul ((1 + 3 * v^2)/2), Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
        have c1 := Real.cos_sq_le_one θ
        have c2 := Real.sin_sq_le_one θ
        have b1 : ‖2 * ((1+v)/2)^3‖ ≤ 2 * ((1+ρ)/2)^3 := by
          rw [norm_mul, norm_pow, norm_div]
          have : ‖1 + v‖ ≤ 1 + ρ := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
          simp only [Complex.norm_ofNat]
          gcongr
        have b2 : ‖(1 + 3 * v^2)/2‖ ≤ (1 + 3*ρ^2)/2 := by
          rw [norm_div]
          have : ‖1 + 3 * v^2‖ ≤ 1 + 3*ρ^2 := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_one, norm_mul, norm_pow]
            simp only [Complex.norm_ofNat]; gcongr
          simp only [Complex.norm_ofNat]
          gcongr
        exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) c1).trans b1) ((mul_le_of_le_one_right (norm_nonneg _) c2).trans b2)
      rw [e1]; gcongr)
    intervalIntegrable_const
    (ae_of_all _ fun θ _ v hv => by
      have d : HasDerivAt (fun v => Xf v θ) (X' v θ) v := by
        have hA : HasDerivAt Af (2 * ((1+v)/2)^3) v := by
          have h := ((((hasDerivAt_id v).const_add 1).div_const 2).pow 4)
          refine h.congr_deriv ?_
          simp; ring
        have hB : HasDerivAt Bfn ((1 + 3 * v^2)/2) v := by
          have h := ((hasDerivAt_id v).mul (((hasDerivAt_id v).pow 2).const_add 1)).div_const 2
          refine h.congr_deriv ?_
          simp; ring
        exact (hA.mul_const _).add (hB.mul_const _)
      exact d.cpow_const (hX v hv θ).1)
  exact this.2.differentiableAt

theorem Nf_diff (w : ℂ) (hA : Lc (Af w)) (hB : Lc (Bfn w)) : DifferentiableAt ℂ Nf w :=
  (Nf_diff_ev w hA hB).self_of_nhds

/-- sign information -/
theorem cpow_quadrant (z : ℂ) (hz : Lc z) : 0 < (z ^ ((-1/2 : ℝ) : ℂ)).re ∧ 0 ≤ (z ^ ((-1/2 : ℝ) : ℂ)).im ∧
    (z.im < 0 → 0 < (z ^ ((-1/2 : ℝ) : ℂ)).im) := by
  have hz0 : z ≠ 0 := by rintro rfl; rcases hz with h | h <;> simp at h
  have harg : -π < z.arg := Complex.neg_pi_lt_arg z
  have harg0 : z.arg ≤ 0 := by
    rcases hz with h | ⟨h1, h2⟩
    · exact (Complex.arg_neg_iff.2 h).le
    · have : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h1)
      rw [this, arg_ofReal_of_nonneg h2.le]
  have e : z ^ ((-1/2 : ℝ) : ℂ) = ((‖z‖ ^ (-1/2 : ℝ) : ℝ) : ℂ) * cexp (((-(z.arg)/2 : ℝ) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero hz0, Complex.log, Real.rpow_def_of_pos (norm_pos_iff.2 hz0)]
    rw [ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have hn : 0 < ‖z‖ ^ (-1/2 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.2 hz0) _
  rw [e, re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  refine ⟨mul_pos hn (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩),
    mul_nonneg hn.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)), fun h => ?_⟩
  have := Complex.arg_neg_iff.2 h
  exact mul_pos hn (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

theorem X_Lc (w : ℂ) (hA : Lc (Af w)) (hB : Lc (Bfn w)) (θ : ℝ) : Lc (Xf w θ) := by
  have e1 : (Xf w θ).im = (Af w).im * Real.cos θ ^ 2 + (Bfn w).im * Real.sin θ ^ 2 := by
    simp only [Xf, add_im, im_mul_ofReal]
  have e2 : (Xf w θ).re = (Af w).re * Real.cos θ ^ 2 + (Bfn w).re * Real.sin θ ^ 2 := by
    simp only [Xf, add_re, re_mul_ofReal]
  obtain ⟨ε, m, hε, hm, h1, h2⟩ := common w hA hB
  have hl := ell_X ε m w h1.le h2.le θ
  have a1 : (Af w).im ≤ 0 := by rcases hA with h | h; exacts [h.le, h.1.le]
  have b1 : (Bfn w).im ≤ 0 := by rcases hB with h | h; exacts [h.le, h.1.le]
  have hi : (Xf w θ).im ≤ 0 := by rw [e1]; nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
  rcases hi.lt_or_eq with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    unfold ell at hl; rw [h] at hl; nlinarith

theorem Nf_int (w : ℂ) (hA : Lc (Af w)) (hB : Lc (Bfn w)) : Continuous fun θ => Xf w θ ^ ((-1/2 : ℝ) : ℂ) := by
  obtain ⟨ε, m, hε, hm, h1, h2⟩ := common w hA hB
  exact (X_cont w).cpow continuous_const fun θ => (ell_slit ε m hε hm _ (ell_X ε m w h1.le h2.le θ)).1

theorem Nf_re_im (w : ℂ) (hA : Lc (Af w)) (hB : Lc (Bfn w)) : (Nf w).re = ∫ θ in (0:ℝ)..(π/2), (Xf w θ ^ ((-1/2 : ℝ) : ℂ)).re ∧
    (Nf w).im = ∫ θ in (0:ℝ)..(π/2), (Xf w θ ^ ((-1/2 : ℝ) : ℂ)).im := by
  have hi := (Nf_int w hA hB).intervalIntegrable (μ := volume) 0 (π/2)
  exact ⟨(Complex.reCLM.intervalIntegral_comp_comm hi).symm, (Complex.imCLM.intervalIntegral_comp_comm hi).symm⟩

theorem Nf_re_pos (w : ℂ) (hA : Lc (Af w)) (hB : Lc (Bfn w)) : 0 < (Nf w).re := by
  rw [(Nf_re_im w hA hB).1]
  exact intervalIntegral.intervalIntegral_pos_of_pos ((continuous_re.comp (Nf_int w hA hB)).intervalIntegrable _ _)
    (fun θ => (cpow_quadrant _ (X_Lc w hA hB θ)).1) (by positivity)

theorem Nf_im_pos (w : ℂ) (hA : Lc (Af w)) (hB : Lc (Bfn w)) (h : (Af w).im < 0) (h' : (Bfn w).im < 0) : 0 < (Nf w).im := by
  rw [(Nf_re_im w hA hB).2]
  refine intervalIntegral.intervalIntegral_pos_of_pos ((continuous_im.comp (Nf_int w hA hB)).intervalIntegrable _ _)
    (fun θ => (cpow_quadrant _ (X_Lc w hA hB θ)).2.2 ?_) (by positivity)
  have e1 : (Xf w θ).im = (Af w).im * Real.cos θ ^ 2 + (Bfn w).im * Real.sin θ ^ 2 := by
    simp only [Xf, add_im, im_mul_ofReal]
  rw [e1]
  have hs := Real.sin_sq_add_cos_sq θ
  rcases eq_or_ne (Real.cos θ) 0 with hc | hc
  · have : Real.sin θ ^ 2 = 1 := by rw [hc] at hs; linarith
    rw [hc, this]; linarith
  · have : 0 < Real.cos θ ^ 2 := by positivity
    nlinarith [sq_nonneg (Real.sin θ)]

theorem Nf_lower (w : ℂ) (hA : Lc (Af w)) (hB : Lc (Bfn w)) :
    ∫ θ in (0:ℝ)..(π/2), ‖Xf w θ‖ ^ (-1/2 : ℝ) ≤ 2 * ‖Nf w‖ := by
  have hi := Nf_int w hA hB
  have h1 : ∫ θ in (0:ℝ)..(π/2), ‖Xf w θ‖ ^ (-1/2 : ℝ) ≤ ∫ θ in (0:ℝ)..(π/2), ((Xf w θ ^ ((-1/2 : ℝ) : ℂ)).re + (Xf w θ ^ ((-1/2 : ℝ) : ℂ)).im) := by
    refine intervalIntegral.integral_mono_on (by positivity) ?_
      (((continuous_re.comp hi).add (continuous_im.comp hi)).intervalIntegrable _ _) fun θ _ => ?_
    · have : (fun θ => ‖Xf w θ‖ ^ (-1/2 : ℝ)) = fun θ => ‖Xf w θ ^ ((-1/2 : ℝ) : ℂ)‖ := by
        ext θ; rw [Complex.norm_cpow_real]
      rw [this]; exact hi.norm.intervalIntegrable _ _
    · obtain ⟨p1, p2, _⟩ := cpow_quadrant _ (X_Lc w hA hB θ)
      rw [← Complex.norm_cpow_real]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [abs_of_pos p1, abs_of_nonneg p2]
  have i1 : IntervalIntegrable (fun θ => (Xf w θ ^ ((-1/2 : ℝ) : ℂ)).re) volume 0 (π/2) := (continuous_re.comp hi).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => (Xf w θ ^ ((-1/2 : ℝ) : ℂ)).im) volume 0 (π/2) := (continuous_im.comp hi).intervalIntegrable _ _
  rw [intervalIntegral.integral_add i1 i2,
    ← (Nf_re_im w hA hB).1, ← (Nf_re_im w hA hB).2] at h1
  have := Complex.re_le_norm (Nf w)
  have := Complex.im_le_norm (Nf w)
  linarith

/-- real values -/
theorem Nf_real (s : ℝ) (hs : 0 < s) : Nf s = (El (((1 + s)/2)^2) (√(s * (1 + s^2)/2)) : ℂ) := by
  rw [El, ← intervalIntegral.integral_ofReal, Nf]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hX : 0 ≤ (((1 + s)/2)^2)^2 * Real.cos θ ^ 2 + (√(s * (1 + s^2)/2))^2 * Real.sin θ ^ 2 := by positivity
  have e : Xf s θ = (((((1 + s)/2)^2)^2 * Real.cos θ ^ 2 + (√(s * (1 + s^2)/2))^2 * Real.sin θ ^ 2 : ℝ) : ℂ) := by
    rw [Real.sq_sqrt (by positivity), Xf, Af, Bfn]; push_cast; ring
  rw [e, ← ofReal_cpow hX, show (-1/2 : ℝ) = -(1/2) by norm_num, Real.rpow_neg hX, ← Real.sqrt_eq_rpow]

end Pendulum
end

section
open MeasureTheory Set Filter Complex
open scoped Topology Real ComplexConjugate

namespace Pendulum

/-- geometric conditions on `w = p - i q` -/
theorem cone_cond (w : ℂ) (hp : 0 ≤ w.re) (hq : w.im ≤ 0) (h0 : w ≠ 0) (h1 : -w.im < 1 + w.re) (h2 : w.im^2 < 1 + 3 * w.re^2) :
    Lc (Af w) ∧ Lc (Bfn w) ∧ (w.im < 0 → (Af w).im < 0 ∧ (Bfn w).im < 0) := by
  obtain ⟨p, v⟩ := w
  simp only at *
  have eA : (Af ⟨p, v⟩).im = (1+p) * v * ((1+p)^2 - v^2) / 4 := by
    have : (⟨p, v⟩ : ℂ) = p + v * I := by apply Complex.ext <;> simp
    rw [this, Af]
    have : ((1 + (p + v * I))/2 : ℂ)^4 = (((1+p)^4 - 6 * (1+p)^2 * v^2 + v^4)/16 : ℝ) + ((1+p) * v * ((1+p)^2 - v^2) / 4 : ℝ) * I := by
      push_cast
      have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
      linear_combination ((1+(p:ℂ))^2 * v^2 * 6/16) * I_sq + ((1+(p:ℂ)) * v^3 * 4/16) * h3 + (v:ℂ)^4/16 * I_pow_four
    rw [this, add_im, ofReal_im, im_ofReal_mul, I_im]; ring
  have eB : (Bfn ⟨p, v⟩).im = v * (1 + 3 * p^2 - v^2)/2 := by
    simp [Bfn, pow_two]; ring
  have hneg : v < 0 → (Af ⟨p, v⟩).im < 0 ∧ (Bfn ⟨p, v⟩).im < 0 := by
    intro hv
    constructor
    · rw [eA]
      have : 0 < (1+p)^2 - v^2 := by nlinarith
      have : 0 < (1+p) * (-v) * ((1+p)^2 - v^2) := by
        have : 0 < -v := by linarith
        positivity
      linarith
    · rw [eB]; nlinarith
  rcases hq.lt_or_eq with h | h
  · exact ⟨Or.inl (hneg h).1, Or.inl (hneg h).2, hneg⟩
  · subst h
    have hp0 : 0 < p := by
      rcases hp.lt_or_eq with h | h
      · exact h
      · subst h; exact absurd rfl h0
    refine ⟨Or.inr ⟨by rw [eA]; ring, ?_⟩, Or.inr ⟨by rw [eB]; ring, ?_⟩, hneg⟩
    · have : (⟨p, 0⟩ : ℂ) = (p : ℂ) := rfl
      rw [this, Af, show ((1 + (p:ℂ))/2)^4 = (((1+p)/2)^4 : ℝ) by push_cast; ring, ofReal_re]; positivity
    · have : (⟨p, 0⟩ : ℂ) = (p : ℂ) := rfl
      rw [this, Bfn, show (p:ℂ) * (1 + p^2)/2 = (p * (1 + p^2)/2 : ℝ) by push_cast; ring, ofReal_re]; positivity

noncomputable def om : ℂ := (√2/2 : ℝ) - (√2/2 : ℝ) * I
theorem sq2 : (√2/2 : ℝ) * (√2/2) = 1/2 := by
  have hq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith
theorem om_sq : om * om = -I := by
  have h : ((√2/2 : ℝ) : ℂ) * (√2/2 : ℝ) = 1/2 := by rw [← ofReal_mul, sq2]; simp
  rw [om]; linear_combination (1 - 2 * I) * h + ((√2/2 : ℝ) : ℂ) * (√2/2 : ℝ) * I_sq - h
theorem om_re : om.re = √2/2 := by simp [om]
theorem om_im : om.im = -(√2/2) := by simp [om]

/-- branch of `√c` on the closed lower half plane -/
noncomputable def wf (c : ℂ) : ℂ := om * (I * c) ^ ((1/2 : ℝ) : ℂ)

theorem wf_sq (c : ℂ) : wf c * wf c = c := by
  have : (I * c) ^ ((1/2 : ℝ) : ℂ) * (I * c) ^ ((1/2 : ℝ) : ℂ) = I * c := by
    rcases eq_or_ne (I * c) 0 with h | h
    · rw [h, ofReal_div]; simp
    · rw [← Complex.cpow_add _ _ h, ← ofReal_add]; norm_num
  rw [wf]
  linear_combination om * om * this + I * c * om_sq - c * I_sq

theorem wf_quad (c : ℂ) (hc : c.im ≤ 0) : 0 ≤ (wf c).re ∧ (wf c).im ≤ 0 := by
  set v := (I * c) ^ ((1/2 : ℝ) : ℂ) with hv
  have hvv : v * v = I * c := by
    rcases eq_or_ne (I * c) 0 with h | h
    · rw [hv, h, ofReal_div]; simp
    · rw [hv, ← Complex.cpow_add _ _ h, ← ofReal_add]; norm_num
  have hre : 0 ≤ v.re := by
    rcases eq_or_ne (I * c) 0 with h | h
    · have : v = 0 := by rw [hv, h, ofReal_div]; simp
      rw [this]; simp
    · have e : v = ((‖I * c‖ ^ (1/2 : ℝ) : ℝ) : ℂ) * cexp ((((I*c).arg/2 : ℝ) : ℂ) * I) := by
        rw [hv, Complex.cpow_def_of_ne_zero h, Complex.log, Real.rpow_def_of_pos (norm_pos_iff.2 h), ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [e, re_ofReal_mul, exp_ofReal_mul_I_re]
      have h1 := Complex.neg_pi_lt_arg (I * c)
      have h2 := Complex.arg_le_pi (I * c)
      exact mul_nonneg (by positivity) (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))
  have hsq : v.im^2 ≤ v.re^2 := by
    have := congrArg Complex.re hvv
    simp [mul_re] at this
    nlinarith
  have habs : |v.im| ≤ v.re := abs_le_of_sq_le_sq hsq hre
  obtain ⟨a1, a2⟩ := abs_le.1 habs
  have h2 : 0 < √2 := by positivity
  have e1 : (wf c).re = √2/2 * (v.re + v.im) := by rw [wf, mul_re, om_re, om_im]; ring
  have e2 : (wf c).im = √2/2 * (v.im - v.re) := by rw [wf, mul_im, om_re, om_im]; ring
  rw [e1, e2]
  constructor
  · exact mul_nonneg (by positivity) (by linarith)
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

theorem alg (p v C S ch sh : ℝ) (hp : 0 ≤ p) (hv : v ≤ 0) (hC : -(1/10) ≤ C) (hSC : S^2 + C^2 = 1)
    (hch : ch^2 = 1 + sh^2) (hch1 : 1 ≤ ch) (hsh : 0 ≤ sh) (hsh4 : sh ≤ 4) (r1 : p^2 - v^2 = C * ch)
    (r2 : 2 * p * v = -(S * sh)) : -v < 1 + p ∧ v^2 < 1 + 3 * p^2 := by
  have hD : (p^2 + v^2)^2 = C^2 + sh^2 := by
    have e : (p^2+v^2)^2 = (p^2 - v^2)^2 + (2*p*v)^2 := by ring
    have e2 : S^2 = 1 - C^2 := by linarith
    rw [e, r1, r2, mul_pow, neg_sq, mul_pow, hch, e2]; ring
  have hD0 : 0 ≤ p^2 + v^2 := by positivity
  have hDs : sh ≤ p^2 + v^2 := abs_le_of_sq_le_sq' (by rw [hD]; nlinarith [sq_nonneg C]) hD0 |>.2
  have hDC : -C ≤ p^2 + v^2 := by
    have := (abs_le_of_sq_le_sq' (a := C) (by rw [hD]; nlinarith [sq_nonneg sh]) hD0).1; linarith
  have hchs : ch ≤ 1 + sh := (abs_le_of_sq_le_sq' (by rw [hch]; nlinarith) (by linarith)).2
  constructor
  · by_contra hcon
    push Not at hcon
    have k1 : 0 ≤ p - v := by linarith
    have k2 : (p - v) ≤ -(C * ch) := by rw [← r1]; nlinarith
    have k3 : (p - v)^2 ≤ (C * ch)^2 := by
      have := mul_self_le_mul_self k1 k2
      nlinarith
    have k4 : p^2 + v^2 ≤ (p - v)^2 := by nlinarith [mul_nonneg hp (neg_nonneg.2 hv)]
    have hCneg : C ≤ 0 := by
      by_contra h; push Not at h
      have : 0 < C * ch := mul_pos h (by linarith)
      linarith
    have k5 : (C*ch)^2 = C^2 + C^2 * sh^2 := by rw [mul_pow, hch]; ring
    have k6 : C^2 ≤ (1/10) * (-C) := by nlinarith
    have k7 : C^2 * sh^2 ≤ (1/100) * (4 * sh) := by
      have c1 : C^2 ≤ 1/100 := by nlinarith
      have c2 : sh^2 ≤ 4 * sh := by nlinarith
      exact mul_le_mul c1 c2 (sq_nonneg sh) (by norm_num)
    have k8 : 1 ≤ v^2 := by nlinarith
    have k9 := sq_nonneg p
    linarith
  · have e : 1 + 3 * p^2 - v^2 = 1 + (p^2+v^2) + 2 * (C * ch) := by rw [← r1]; ring
    have e2 : -(1/10) * ch ≤ C * ch := mul_le_mul_of_nonneg_right hC (by linarith)
    linarith

/-- `cos 2y` in the closed square `[0,4/5]²`, off the zero -/
theorem square_cond (a b : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 4/5) (hb : 0 ≤ b) (hb' : b ≤ 4/5) (hne : Complex.cos (2 * (a + b * I)) ≠ 0) :
    (Complex.cos (2 * (a + b * I))).im ≤ 0 ∧ (0 < a → 0 < b → (Complex.cos (2 * (a + b * I))).im < 0) ∧
    wf (Complex.cos (2 * (a + b * I))) ≠ 0 ∧ -(wf (Complex.cos (2 * (a + b * I)))).im < 1 + (wf (Complex.cos (2 * (a + b * I)))).re ∧
    (wf (Complex.cos (2 * (a + b * I)))).im^2 < 1 + 3 * (wf (Complex.cos (2 * (a + b * I)))).re^2 := by
  have hπ := Real.pi_gt_d2
  set c := Complex.cos (2 * (a + b * I)) with hc
  have hcos : c = ((Real.cos (2*a) * Real.cosh (2*b) : ℝ) : ℂ) - ((Real.sin (2*a) * Real.sinh (2*b) : ℝ) : ℂ) * I := by
    rw [hc, show (2:ℂ) * (a + b * I) = (2*a : ℝ) + (2*b : ℝ) * I by push_cast; ring, Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I]
    push_cast; ring
  have hre : c.re = Real.cos (2*a) * Real.cosh (2*b) := by
    rw [hcos, sub_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, sub_zero]
  have him : c.im = -(Real.sin (2*a) * Real.sinh (2*b)) := by
    rw [hcos, sub_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_sub]
  have hsin : 0 ≤ Real.sin (2*a) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsh : 0 ≤ Real.sinh (2*b) := Real.sinh_nonneg_iff.2 (by linarith)
  have hcim : c.im ≤ 0 := by rw [him]; have := mul_nonneg hsin hsh; linarith
  have hC : -(1/10) ≤ Real.cos (2*a) := by
    rw [← Real.sin_pi_div_two_sub]
    rcases le_total 0 (π/2 - 2*a) with h | h
    · have := Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith); linarith
    · have h3 : π/2 - 2*a ≤ Real.sin (π/2 - 2*a) := by
        have := Real.sin_le (x := -(π/2 - 2*a)) (by linarith)
        rw [Real.sin_neg] at this; linarith
      linarith
  set S := Real.sin (2*a)
  set C := Real.cos (2*a)
  set ch := Real.cosh (2*b)
  set sh := Real.sinh (2*b) with hshdef
  have hSC : S^2 + C^2 = 1 := Real.sin_sq_add_cos_sq _
  have hch : ch^2 = 1 + sh^2 := by have := Real.cosh_sq (2*b); simp only [ch, sh]; linarith
  have hch1 : 1 ≤ ch := Real.one_le_cosh _
  have hsh4 : sh ≤ 4 := by
    have h1 : Real.sinh (2*b) ≤ Real.sinh 2 := Real.sinh_le_sinh.2 (by linarith)
    have h2 : Real.sinh 2 ≤ Real.exp 2 / 2 := by rw [Real.sinh_eq]; have := Real.exp_pos (-2); linarith
    have h3 : Real.exp 2 ≤ 7.5 := by
      have e0 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have e1 : Real.exp 1 ≤ 2.72 := by have := Real.exp_one_lt_d9; linarith
      have e2 := Real.exp_pos 1
      rw [e0]; nlinarith
    linarith
  obtain ⟨hp, hv⟩ := wf_quad c hcim
  have hw := wf_sq c
  have hw0 : wf c ≠ 0 := by
    intro h; rw [h] at hw; apply hne; simpa using hw.symm
  have r1 : (wf c).re^2 - (wf c).im^2 = C * ch := by
    have := congrArg Complex.re hw; rw [mul_re, hre] at this; linarith
  have r2 : 2 * (wf c).re * (wf c).im = -(S * sh) := by
    have := congrArg Complex.im hw; rw [mul_im, him] at this; linarith
  refine ⟨hcim, fun h1 h2 => ?_, hw0, ?_, ?_⟩
  · rw [him]
    have : 0 < S := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have : 0 < sh := Real.sinh_pos_iff.2 (by linarith)
    have : 0 < S * sh := by positivity
    linarith
  · exact (alg _ _ C S ch sh hp hv hC hSC hch hch1 hsh hsh4 r1 r2).1
  · exact (alg _ _ C S ch sh hp hv hC hSC hch hch1 hsh hsh4 r1 r2).2

end Pendulum
end

section
open MeasureTheory Set Filter Complex
open scoped Topology Real ComplexConjugate

namespace Pendulum

/-- closed square -/
def Sq : Set ℂ := {y | 0 ≤ y.re ∧ y.re ≤ 4/5 ∧ 0 ≤ y.im ∧ y.im ≤ 4/5}

noncomputable def Gt (y : ℂ) : ℂ := if Complex.cos (2 * y) = 0 then 0 else (π/2 : ℝ) / Nf (wf (Complex.cos (2 * y)))

theorem Sq_facts (y : ℂ) (hy : y ∈ Sq) (hne : Complex.cos (2 * y) ≠ 0) :
    (Complex.cos (2*y)).im ≤ 0 ∧ (0 < y.re → 0 < y.im → (Complex.cos (2*y)).im < 0) ∧ wf (Complex.cos (2*y)) ≠ 0 ∧
    Lc (Af (wf (Complex.cos (2*y)))) ∧ Lc (Bfn (wf (Complex.cos (2*y)))) := by
  have e : y = (y.re : ℂ) + y.im * I := (re_add_im y).symm
  obtain ⟨h1, h2, h3, h4⟩ := hy
  rw [e] at hne
  obtain ⟨k1, k2, k3, k4, k5⟩ := square_cond y.re y.im h1 h2 h3 h4 hne
  rw [← e] at k1 k2 k3 k4 k5
  obtain ⟨q1, q2⟩ := wf_quad _ k1
  obtain ⟨c1, c2, _⟩ := cone_cond _ q1 q2 k3 k4 k5
  exact ⟨k1, k2, k3, c1, c2⟩

theorem wf_diff (c : ℂ) (hc : c.im ≤ 0) (h0 : c ≠ 0) : DifferentiableAt ℂ wf c := by
  have hs : I * c ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    have e1 : (I * c).re = -c.im := by simp
    have e2 : (I * c).im = c.re := by simp
    rw [e1, e2]
    rcases hc.lt_or_eq with h | h
    · left; linarith
    · right; intro hr; exact h0 (Complex.ext hr h)
  unfold wf
  exact (DifferentiableAt.cpow_const (by fun_prop) hs).const_mul _

theorem Gt_diff (y : ℂ) (hy : y ∈ Sq) (hne : Complex.cos (2 * y) ≠ 0) : DifferentiableAt ℂ Gt y := by
  obtain ⟨h1, _, h3, h4, h5⟩ := Sq_facts y hy hne
  have hev : Gt =ᶠ[𝓝 y] fun y => (π/2 : ℝ) / Nf (wf (Complex.cos (2 * y))) := by
    have : ∀ᶠ z in 𝓝 y, Complex.cos (2 * z) ≠ 0 :=
      (by fun_prop : Continuous fun z : ℂ => Complex.cos (2*z)).continuousAt.eventually_ne hne
    filter_upwards [this] with z hz
    rw [Gt, if_neg hz]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have d1 : DifferentiableAt ℂ (fun y : ℂ => Complex.cos (2*y)) y := by fun_prop
  have d2 : DifferentiableAt ℂ (fun y : ℂ => wf (Complex.cos (2*y))) y :=
    DifferentiableAt.comp (g := wf) y (wf_diff _ h1 hne) d1
  have d3 : DifferentiableAt ℂ (fun y : ℂ => Nf (wf (Complex.cos (2*y)))) y :=
    DifferentiableAt.comp (g := Nf) y (Nf_diff _ h4 h5) d2
  refine (differentiableAt_const _).div d3 ?_
  intro h0
  have := Nf_re_pos _ h4 h5
  rw [h0] at this; simp at this

theorem Nf_log (w : ℂ) (hA : Lc (Af w)) (hB : Lc (Bfn w)) (hw : 0 < ‖w‖) (hw2 : ‖w‖ ≤ 1/2) :
    Real.log (1 / √‖w‖) ≤ 2 * ‖Nf w‖ := by
  refine le_trans ?_ (Nf_lower w hA hB)
  set d := √‖w‖ with hd
  have hd0 : 0 < d := Real.sqrt_pos.2 hw
  have hdd : d * d = ‖w‖ := Real.mul_self_sqrt hw.le
  have hi : Continuous fun θ => ‖Xf w θ‖ ^ (-1/2 : ℝ) := by
    have : (fun θ => ‖Xf w θ‖ ^ (-1/2 : ℝ)) = fun θ => ‖Xf w θ ^ ((-1/2 : ℝ) : ℂ)‖ := by
      ext θ; rw [Complex.norm_cpow_real]
    rw [this]; exact (Nf_int w hA hB).norm
  have hint : ∫ θ in (0:ℝ)..(π/2), (π/2 - θ + d)⁻¹ = Real.log ((π/2 + d)/d) := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := π/2) (fun x : ℝ => x⁻¹) (π/2 + d)
    have e : ∀ θ : ℝ, π/2 - θ + d = π/2 + d - θ := fun θ => by ring
    simp only [e]
    rw [this, integral_inv_of_pos (by linarith) (by have := Real.pi_pos; linarith)]
    congr 2 <;> ring
  have hmono : ∫ θ in (0:ℝ)..(π/2), (π/2 - θ + d)⁻¹ ≤ ∫ θ in (0:ℝ)..(π/2), ‖Xf w θ‖ ^ (-1/2 : ℝ) := by
    refine intervalIntegral.integral_mono_on (by positivity) ?_ (hi.intervalIntegrable _ _) fun θ hθ => ?_
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by positivity)]
      refine ContinuousOn.inv₀ (by fun_prop) fun θ hθ => ?_
      have := hθ.2; linarith
    · have hc0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hθ.1, Real.pi_pos]) hθ.2
      have hc1 : Real.cos θ ≤ π/2 - θ := by
        rw [← Real.sin_pi_div_two_sub]; exact Real.sin_le (by linarith [hθ.2])
      have hX : ‖Xf w θ‖ ≤ (π/2 - θ + d)^2 := by
        have hA' : ‖Af w‖ ≤ 1 := by
          rw [Af, norm_pow, norm_div, Complex.norm_ofNat]
          apply pow_le_one₀ (by positivity)
          have : ‖1 + w‖ ≤ 1 + 1/2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
          linarith
        have hB' : ‖Bfn w‖ ≤ ‖w‖ := by
          rw [Bfn, norm_div, norm_mul, Complex.norm_ofNat]
          have : ‖1 + w^2‖ ≤ 1 + 1 := (norm_add_le _ _).trans (by rw [norm_one, norm_pow]; nlinarith)
          nlinarith
        have : ‖Xf w θ‖ ≤ Real.cos θ ^ 2 + ‖w‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
          have a1 : ‖Af w‖ * Real.cos θ ^ 2 ≤ 1 * Real.cos θ ^ 2 := by gcongr
          have a2 : ‖Bfn w‖ * Real.sin θ ^ 2 ≤ ‖w‖ * 1 := by gcongr; exact Real.sin_sq_le_one θ
          linarith
        nlinarith
      have hpos : 0 < π/2 - θ + d := by have := hθ.2; linarith
      have hX0 : 0 < ‖Xf w θ‖ := by
        rw [norm_pos_iff]; intro h
        have := X_Lc w hA hB θ
        rw [h] at this; rcases this with h | h <;> simp at h
      calc (π/2 - θ + d)⁻¹ = ((π/2 - θ + d)^2) ^ (-1/2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, ← Real.rpow_neg_one]; norm_num
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos hX0 hX (by norm_num)
  rw [hint] at hmono
  refine le_trans ?_ hmono
  apply Real.log_le_log (by positivity)
  gcongr
  have := Real.pi_gt_three; linarith

theorem Gt_small (y : ℂ) (hy : y ∈ Sq) (hne : Complex.cos (2 * y) ≠ 0) (hs : ‖Complex.cos (2*y)‖ ≤ 1/4) :
    ‖Gt y‖ ≤ π / Real.log (1 / √√‖Complex.cos (2*y)‖) := by
  obtain ⟨h1, _, h3, h4, h5⟩ := Sq_facts y hy hne
  set c := Complex.cos (2*y)
  have hw : ‖wf c‖ = √‖c‖ := by
    have := congrArg norm (wf_sq c); rw [norm_mul] at this
    rw [← this, Real.sqrt_mul_self (norm_nonneg _)]
  have hw0 : 0 < ‖wf c‖ := norm_pos_iff.2 h3
  have hw2 : ‖wf c‖ ≤ 1/2 := by
    rw [hw, Real.sqrt_le_left (by norm_num)]; linarith
  have hl := Nf_log _ h4 h5 hw0 hw2
  rw [hw] at hl
  have hlp : 0 < Real.log (1 / √√‖c‖) := by
    apply Real.log_pos
    rw [← hw, lt_div_iff₀ (Real.sqrt_pos.2 hw0), one_mul, Real.sqrt_lt' one_pos]; linarith
  rw [Gt, if_neg hne, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [div_le_div_iff₀ (by linarith) hlp]
  nlinarith [Real.pi_pos]

theorem Gt_cont : ContinuousOn Gt Sq := by
  intro y hy
  by_cases hne : Complex.cos (2*y) = 0
  · rw [ContinuousWithinAt, Gt, if_pos hne]
    have hc : Tendsto (fun z : ℂ => ‖Complex.cos (2*z)‖) (𝓝[Sq] y) (𝓝 0) := by
      have : Continuous fun z : ℂ => ‖Complex.cos (2*z)‖ := by fun_prop
      have h := this.tendsto y
      rw [hne, norm_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hb : ∀ᶠ z in 𝓝[Sq] y, ‖Gt z‖ ≤ π * (Real.log (1 / √√‖Complex.cos (2*z)‖))⁻¹ := by
      filter_upwards [self_mem_nhdsWithin, hc.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with z hz hz2
      by_cases h0 : Complex.cos (2*z) = 0
      · rw [Gt, if_pos h0, h0]; simp
      · rw [← div_eq_mul_inv]; exact Gt_small z hz h0 hz2.le
    refine squeeze_zero_norm' hb ?_
    have key : Tendsto (fun t : ℝ => π * (Real.log (1 / √√t))⁻¹) (𝓝[≥] 0) (𝓝 0) := by
      have hcont : ContinuousWithinAt (fun t : ℝ => π * (Real.log (1 / √√t))⁻¹) (Ioi 0) 0 := by
        rw [ContinuousWithinAt]
        simp only [Real.sqrt_zero, div_zero, Real.log_zero, inv_zero, mul_zero]
        have h1 : Tendsto (fun t : ℝ => √√t) (𝓝[>] 0) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have : Continuous fun t : ℝ => √√t := by fun_prop
            have h := this.tendsto 0
            simp at h
            exact h.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t ht
            exact Real.sqrt_pos.2 (Real.sqrt_pos.2 ht)
        have h2 : Tendsto (fun t : ℝ => Real.log (1 / √√t)) (𝓝[>] 0) atTop := by
          have := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h1)
          refine this.congr fun t => ?_
          simp [one_div]
        simpa using h2.inv_tendsto_atTop.const_mul π
      have h3 := continuousWithinAt_Ioi_iff_Ici.1 hcont
      rw [ContinuousWithinAt] at h3
      simpa using h3
    refine key.comp (tendsto_nhdsWithin_iff.2 ⟨hc, Eventually.of_forall fun z => norm_nonneg _⟩)
  · exact (Gt_diff y hy hne).continuousAt.continuousWithinAt

/-- values where `cos 2y` is a positive real -/
theorem Gt_pos (y : ℂ) (c : ℝ) (hc : 0 < c) (h : Complex.cos (2*y) = c) :
    Gt y = ((π / (2 * El (((1 + √c)/2)^2) (√(√c * (1 + c)/2))) : ℝ) : ℂ) := by
  have hne : Complex.cos (2*y) ≠ 0 := by rw [h]; exact_mod_cast hc.ne'
  have hs := Real.sqrt_pos.2 hc
  have hss := Real.mul_self_sqrt hc.le
  have hw : wf (c:ℂ) = (√c : ℝ) := by
    obtain ⟨q1, q2⟩ := wf_quad (c:ℂ) (by simp)
    have hm := wf_sq (c:ℂ)
    have : (wf (c:ℂ) - (√c : ℝ)) * (wf (c:ℂ) + (√c : ℝ)) = 0 := by
      have e : ((√c : ℝ) : ℂ) * (√c : ℝ) = c := by rw [← ofReal_mul, hss]
      linear_combination hm - e
    rcases mul_eq_zero.1 this with h1 | h1
    · linear_combination h1
    · exfalso
      have := congrArg Complex.re h1
      rw [add_re, ofReal_re, zero_re] at this
      linarith
  rw [Gt, if_neg hne, h, hw, Nf_real _ hs, Real.sq_sqrt hc.le]
  push_cast; rw [div_div]

theorem Gt_neg (t : ℝ) (h1 : π/4 < t) (h2 : t ≤ 4/5) : (Gt t).im < 0 := by
  have hπ := Real.pi_gt_d2
  have hcn : Real.cos (2*t) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have hc : Complex.cos (2 * (t:ℂ)) = ((Real.cos (2*t) : ℝ) : ℂ) := by push_cast; rfl
  have hne : Complex.cos (2 * (t:ℂ)) ≠ 0 := by rw [hc]; exact_mod_cast hcn.ne
  have hmem : (t : ℂ) ∈ Sq := ⟨by simp; linarith, by simpa using h2, by simp, by simp; norm_num⟩
  obtain ⟨k1, _, k3, k4, k5⟩ := Sq_facts _ hmem hne
  have e : (t:ℂ) = (t:ℂ) + (0:ℝ) * I := by simp
  obtain ⟨_, _, _, j4, j5⟩ := square_cond t 0 (by linarith) h2 le_rfl (by norm_num) (by rw [← e]; exact hne)
  rw [← e] at j4 j5
  obtain ⟨q1, q2⟩ := wf_quad _ k1
  have hw := wf_sq (Complex.cos (2 * (t:ℂ)))
  have him : (wf (Complex.cos (2 * (t:ℂ)))).im < 0 := by
    rcases q2.lt_or_eq with h | h
    · exact h
    · exfalso
      have := congrArg Complex.re hw
      rw [mul_re, h] at this
      rw [hc] at this; rw [ofReal_re] at this
      nlinarith [mul_self_nonneg (wf ((Real.cos (2*t) : ℝ) : ℂ)).re]
  obtain ⟨_, _, c3⟩ := cone_cond _ q1 q2 k3 j4 j5
  have hN := Nf_im_pos _ k4 k5 (c3 him).1 (c3 him).2
  have hN0 : Nf (wf (Complex.cos (2 * (t:ℂ)))) ≠ 0 := by intro h; rw [h] at hN; simp at hN
  rw [Gt, if_neg hne, div_eq_mul_inv, im_ofReal_mul, inv_im]
  have : 0 < normSq (Nf (wf (Complex.cos (2 * (t:ℂ))))) := normSq_pos.2 hN0
  have : 0 < (Nf (wf (Complex.cos (2 * (t:ℂ))))).im / normSq (Nf (wf (Complex.cos (2 * (t:ℂ))))) := by positivity
  have hp := Real.pi_pos
  rw [neg_div]
  nlinarith

theorem Gt_even (y : ℂ) : Gt (-y) = Gt y := by rw [Gt, Gt, mul_neg, Complex.cos_neg]

theorem cos_imag (x : ℝ) : Complex.cos (2 * (x * I)) = ((Real.cosh (2*x) : ℝ) : ℂ) := by
  rw [← mul_assoc, Complex.cos_mul_I]; push_cast; rfl

theorem agm_Gt (x : ℝ) : ((agm 1 (Real.exp (4*x)) : ℝ) : ℂ) = cexp (2*x) * Gt (x * I) := by
  rw [agm_exp, Gt_pos _ _ (Real.cosh_pos _) (cos_imag x)]
  push_cast; rfl

end Pendulum
end

section
open MeasureTheory Set Filter Complex
open scoped Topology Real ComplexConjugate

namespace Pendulum

/-- primitive of `z ^ k` -/
noncomputable def Qk (k : ℤ) (z : ℂ) : ℂ := if k = -1 then Complex.log z else z ^ (k + 1) / (k + 1)

theorem Qk_deriv (k : ℤ) (z : ℂ) (hz : z ∈ slitPlane) : HasDerivAt (Qk k) (z ^ k) z := by
  have h0 : z ≠ 0 := slitPlane_ne_zero hz
  by_cases h : k = -1
  · have : Qk k = Complex.log := by ext w; simp [Qk, h]
    rw [this, h, zpow_neg_one]
    exact hasDerivAt_log hz
  · have e : Qk k = fun w : ℂ => w ^ (k + 1) / ((k : ℂ) + 1) := by ext w; simp [Qk, h]
    rw [e]
    have hk : ((k : ℂ) + 1) ≠ 0 := by
      intro hc; apply h
      have : ((k + 1 : ℤ) : ℂ) = 0 := by push_cast; exact hc
      have := Int.cast_eq_zero.1 this; omega
    have := (hasDerivAt_zpow (k + 1) z (Or.inl h0)).div_const ((k:ℂ) + 1)
    refine this.congr_deriv ?_
    push_cast
    rw [add_sub_cancel_right]; field_simp

theorem path (k : ℤ) (R : ℝ) (hR : 0 < R) :
    IntervalIntegrable (fun x : ℝ => ((x:ℂ) + R * I) ^ k) volume 0 R ∧
    IntervalIntegrable (fun y : ℝ => ((R:ℂ) + y * I) ^ k) volume 0 R ∧
    (∫ x in (0:ℝ)..R, ((x:ℂ) + R * I) ^ k) - I * ∫ y in (0:ℝ)..R, ((R:ℂ) + y * I) ^ k = Qk k R - Qk k (R * I) := by
  have s1 : ∀ x : ℝ, (x:ℂ) + R * I ∈ slitPlane := fun x => by
    rw [mem_slitPlane_iff]; right; simp [hR.ne']
  have s2 : ∀ y : ℝ, (R:ℂ) + y * I ∈ slitPlane := fun y => by
    rw [mem_slitPlane_iff]; left; simp [hR]
  have c1 : Continuous (fun x : ℝ => ((x:ℂ) + R * I) ^ k) :=
    Continuous.zpow₀ (by fun_prop) k fun x => Or.inl (slitPlane_ne_zero (s1 x))
  have c2 : Continuous (fun y : ℝ => ((R:ℂ) + y * I) ^ k) :=
    Continuous.zpow₀ (by fun_prop) k fun x => Or.inl (slitPlane_ne_zero (s2 x))
  refine ⟨c1.intervalIntegrable _ _, c2.intervalIntegrable _ _, ?_⟩
  have i1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R) (f := fun x : ℝ => Qk k ((x:ℂ) + R * I))
    (f' := fun x : ℝ => ((x:ℂ) + R * I) ^ k) (by
      intro x _
      have := (Qk_deriv k _ (s1 x)).comp (x:ℂ) ((hasDerivAt_id (x:ℂ)).add_const (R * I))
      simpa using this.comp_ofReal) (c1.intervalIntegrable _ _)
  have i2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R) (f := fun y : ℝ => Qk k ((R:ℂ) + y * I))
    (f' := fun y : ℝ => I * ((R:ℂ) + y * I) ^ k) (by
      intro y _
      have := (Qk_deriv k _ (s2 y)).comp (y:ℂ) (((hasDerivAt_id (y:ℂ)).mul_const I).const_add (R:ℂ))
      have h := this.comp_ofReal
      simp only [one_mul] at h
      rw [mul_comm]
      exact h) ((c2.const_mul I).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at i2
  rw [i1, i2]
  simp

theorem Qk_im (k : ℤ) (R : ℝ) (hR : 0 < R) (hk : k = -1 ∨ ∃ j : ℤ, k + 1 = 2 * j) :
    (Qk k R - Qk k (R * I)).im = if k = -1 then -(π/2) else 0 := by
  by_cases h : k = -1
  · simp only [Qk, h, if_true]
    rw [sub_im, log_im, log_im, arg_ofReal_of_nonneg hR.le, Complex.arg_real_mul _ hR, arg_I]; ring
  · obtain ⟨j, hj⟩ := hk.resolve_left h
    simp only [Qk, h, if_false]
    rw [mul_zpow, hj, zpow_mul I, show (I:ℂ) ^ (2:ℤ) = -1 by exact_mod_cast I_sq]
    have : (R:ℂ) ^ (2 * j) / ((k:ℂ) + 1) - (R:ℂ) ^ (2 * j) * (-1) ^ j / ((k:ℂ) + 1) =
        ((R ^ (2*j) / ((k:ℝ) + 1) - R ^ (2*j) * (-1) ^ j / ((k:ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [this, ofReal_im]


theorem rect_side (h : ℂ → ℂ) (R : ℝ) (hR : 0 < R) (hc : ContinuousOn h {y | 0 ≤ y.re ∧ y.re ≤ R ∧ 0 ≤ y.im ∧ y.im ≤ R})
    (hd : ∀ y : ℂ, 0 < y.re → y.re < R → 0 < y.im → y.im < R → DifferentiableAt ℂ h y)
    (hi : ∀ y : ℝ, 0 ≤ y → y ≤ R → (I * h (y * I)).im = 0) :
    ∫ t in (0:ℝ)..R, (h t).im = ((∫ x in (0:ℝ)..R, h (x + R * I)) - I * ∫ y in (0:ℝ)..R, h (R + y * I)).im := by
  have hr := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn h (0 : ℂ) (⟨R, R⟩ : ℂ)
    (by
      refine hc.mono ?_
      intro w hw
      rw [mem_reProdIm] at hw
      simp only [zero_re, zero_im, uIcc_of_le hR.le] at hw
      exact ⟨hw.1.1, hw.1.2, hw.2.1, hw.2.2⟩)
    (by
      intro w hw
      rw [mem_reProdIm] at hw
      simp only [zero_re, zero_im, min_eq_left hR.le, max_eq_right hR.le] at hw
      exact (hd w hw.1.1 hw.1.2 hw.2.1 hw.2.2).differentiableWithinAt)
  simp only [zero_re, zero_im, smul_eq_mul] at hr
  have h2 : (I * ∫ y in (0:ℝ)..R, h ((0:ℝ) + y * I)).im = 0 := by
    rw [← intervalIntegral.integral_const_mul]
    have : ∀ y ∈ uIcc 0 R, I * h ((0:ℝ) + y * I) = (((I * h ((0:ℝ) + y * I)).re : ℝ) : ℂ) := by
      intro y hy
      rw [uIcc_of_le hR.le] at hy
      apply Complex.ext
      · simp
      · rw [ofReal_im, ofReal_zero, zero_add]; exact hi y hy.1 hy.2
    rw [intervalIntegral.integral_congr this, intervalIntegral.integral_ofReal, ofReal_im]
  have h3 : ∫ x in (0:ℝ)..R, h x = ∫ x in (0:ℝ)..R, h (x + (0:ℝ) * I) := by simp
  have hint : IntervalIntegrable (fun x : ℝ => h x) volume 0 R := by
    refine ContinuousOn.intervalIntegrable (hc.comp (by fun_prop) ?_)
    intro x hx
    rw [uIcc_of_le hR.le] at hx
    exact ⟨by simpa using hx.1, by simpa using hx.2, by simp, by simpa using hR.le⟩
  have e1 : (∫ x in (0:ℝ)..R, (h x).im) = (∫ x in (0:ℝ)..R, h x).im := (Complex.imCLM.intervalIntegral_comp_comm hint)
  rw [e1, h3]
  have h4 := congrArg Complex.im hr
  simp only [sub_im, add_im, zero_im] at h4
  rw [h2] at h4
  rw [sub_im]
  linarith

/-- coefficient formula -/
theorem coeff_formula (h : ℂ → ℂ) (R M : ℝ) (hR : 0 < R) (n : ℕ) (a : ℕ → ℝ)
    (hc : ContinuousOn h {y | 0 ≤ y.re ∧ y.re ≤ R ∧ 0 ≤ y.im ∧ y.im ≤ R})
    (hM : ∀ y : ℂ, 0 ≤ y.re → y.re ≤ R → 0 ≤ y.im → y.im ≤ R → ‖h y‖ ≤ M)
    (hd : ∀ y : ℂ, 0 < y.re → y.re < R → 0 < y.im → y.im < R → DifferentiableAt ℂ h y)
    (hO : (fun y : ℂ => h y - ∑ k ∈ Finset.range (n+2), (a k : ℂ) * y ^ k) =O[𝓝 0] fun y => ‖y‖ ^ (n+2))
    (hpar : ∀ k, Odd (k + n) → a k = 0)
    (hconj : ∀ y : ℝ, 0 ≤ y → y ≤ R → conj (h (y * I)) = (-1) ^ n * h (y * I)) :
    |(∫ t in (0:ℝ)..R, (h t).im / t ^ (n+1)) - π/2 * a n| ≤ 2 * M * R⁻¹ ^ n := by
  set P : ℂ → ℂ := fun y => ∑ k ∈ Finset.range (n+2), (a k : ℂ) * y ^ k with hP
  set k : ℂ → ℂ := fun y => (h y - P y) * (y ^ (n+1))⁻¹ with hk
  have hPc : Continuous P := by simp only [hP]; fun_prop
  have hPd : Differentiable ℂ P := by simp only [hP]; fun_prop
  have k0 : k 0 = 0 := by simp [hk]
  have hkc : ContinuousOn k {y | 0 ≤ y.re ∧ y.re ≤ R ∧ 0 ≤ y.im ∧ y.im ≤ R} := by
    intro y hy
    by_cases h0 : y = 0
    · subst h0
      obtain ⟨C, hC⟩ := hO.bound
      rw [ContinuousWithinAt, k0]
      have hb : ∀ᶠ y : ℂ in 𝓝 0, ‖k y‖ ≤ C * ‖y‖ := by
        filter_upwards [hC] with y hy
        by_cases hy0 : y = 0
        · rw [hy0, k0]; simp
        · have hn : 0 < ‖y‖ := norm_pos_iff.2 hy0
          rw [hk]; simp only
          rw [norm_mul, norm_inv, norm_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          refine hy.trans (le_of_eq ?_)
          rw [Real.norm_of_nonneg (by positivity)]; ring
      refine squeeze_zero_norm' (hb.filter_mono nhdsWithin_le_nhds) ?_
      have : Continuous fun y : ℂ => C * ‖y‖ := by fun_prop
      have h := this.tendsto 0
      simp only [norm_zero, mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · exact ((hc y hy).sub hPc.continuousWithinAt).mul
        (((by fun_prop : ContinuousAt (fun y : ℂ => y ^ (n+1)) y).inv₀ (pow_ne_zero _ h0)).continuousWithinAt)
  have hkd : ∀ y : ℂ, 0 < y.re → y.re < R → 0 < y.im → y.im < R → DifferentiableAt ℂ k y := by
    intro y h1 h2 h3 h4
    have h0 : y ≠ 0 := by rintro rfl; simp at h1
    exact ((hd y h1 h2 h3 h4).sub (hPd y)).mul (DifferentiableAt.inv (by fun_prop) (pow_ne_zero _ h0))
  have hki : ∀ y : ℝ, 0 ≤ y → y ≤ R → (I * k (y * I)).im = 0 := by
    intro y hy hy2
    rw [← Complex.conj_eq_iff_im]
    have c1 : conj (y * I : ℂ) = -(y * I) := by simp
    have c2 : conj (P (y * I)) = (-1) ^ n * P (y * I) := by
      simp only [hP]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, conj_ofReal, map_pow, c1, neg_pow (y * I : ℂ)]
      rcases Nat.even_or_odd (j + n) with he | ho
      · have : ((-1:ℂ)) ^ j = (-1) ^ n := by
          have h1 : ((-1:ℂ)) ^ (j + n) = 1 := he.neg_one_pow
          have h2 : ((-1:ℂ)) ^ n * (-1) ^ n = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
          rw [pow_add] at h1
          calc ((-1:ℂ)) ^ j = (-1) ^ j * ((-1) ^ n * (-1) ^ n) := by rw [h2, mul_one]
            _ = ((-1) ^ j * (-1) ^ n) * (-1) ^ n := by ring
            _ = _ := by rw [h1, one_mul]
        rw [this]; ring
      · rw [hpar j ho]; simp
    simp only [hk]
    have e1 : ((-(y * I : ℂ)) ^ (n+1))⁻¹ = -((-1) ^ n * ((y * I : ℂ) ^ (n+1))⁻¹) := by
      rw [neg_pow (y * I : ℂ), mul_inv, ← inv_pow, inv_neg_one, pow_succ (-1 : ℂ)]; ring
    rw [map_mul, conj_I, map_mul, map_sub, hconj y hy hy2, c2, map_inv₀, map_pow, c1, e1]
    have h2 : ((-1:ℂ)) ^ n * (-1) ^ n = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
    linear_combination (I * (h (y*I) - P (y*I)) * ((y * I : ℂ) ^ (n+1))⁻¹) * h2
  have main := rect_side k R hR hkc hkd hki
  have hreal : ∀ t : ℝ, (k t).im = (h t).im / t ^ (n+1) := by
    intro t
    have : P t = ((∑ j ∈ Finset.range (n+2), a j * t ^ j : ℝ) : ℂ) := by simp only [hP]; push_cast; rfl
    simp only [hk]
    rw [this, ← ofReal_pow, ← ofReal_inv, im_mul_ofReal, sub_im, ofReal_im, sub_zero, div_eq_mul_inv]
  simp only [hreal] at main
  -- far sides
  have s1 : ∀ x : ℝ, (x:ℂ) + R * I ≠ 0 := fun x => by
    apply slitPlane_ne_zero; rw [mem_slitPlane_iff]; right; simp [hR.ne']
  have s2 : ∀ y : ℝ, (R:ℂ) + y * I ≠ 0 := fun y => by
    apply slitPlane_ne_zero; rw [mem_slitPlane_iff]; left; simp [hR]
  have hsplit : ∀ y : ℂ, y ≠ 0 → k y = h y * (y ^ (n+1))⁻¹ - ∑ j ∈ Finset.range (n+2), (a j : ℂ) * y ^ ((j:ℤ) - n - 1) := by
    intro y hy
    simp only [hk, hP]
    rw [sub_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (j:ℤ) - n - 1 = j - ((n+1 : ℕ) : ℤ) by push_cast; ring, zpow_sub₀ hy, zpow_natCast, zpow_natCast, div_eq_mul_inv, mul_assoc]
  have m1 : ∀ x ∈ uIcc 0 R, ((x:ℂ) + R * I) ∈ {y : ℂ | 0 ≤ y.re ∧ y.re ≤ R ∧ 0 ≤ y.im ∧ y.im ≤ R} := by
    intro x hx; rw [uIcc_of_le hR.le] at hx
    exact ⟨by simpa using hx.1, by simpa using hx.2, by simpa using hR.le, by simp⟩
  have m2 : ∀ x ∈ uIcc 0 R, ((R:ℂ) + x * I) ∈ {y : ℂ | 0 ≤ y.re ∧ y.re ≤ R ∧ 0 ≤ y.im ∧ y.im ≤ R} := by
    intro x hx; rw [uIcc_of_le hR.le] at hx
    exact ⟨by simpa using hR.le, by simp, by simpa using hx.1, by simpa using hx.2⟩
  have i1 : IntervalIntegrable (fun x : ℝ => h ((x:ℂ) + R * I) * (((x:ℂ) + R * I) ^ (n+1))⁻¹) volume 0 R := by
    refine ContinuousOn.intervalIntegrable ((hc.comp (by fun_prop) m1).mul ?_)
    exact ContinuousOn.inv₀ (by fun_prop) fun x _ => pow_ne_zero _ (s1 x)
  have i2 : IntervalIntegrable (fun x : ℝ => h ((R:ℂ) + x * I) * (((R:ℂ) + x * I) ^ (n+1))⁻¹) volume 0 R := by
    refine ContinuousOn.intervalIntegrable ((hc.comp (by fun_prop) m2).mul ?_)
    exact ContinuousOn.inv₀ (by fun_prop) fun x _ => pow_ne_zero _ (s2 x)
  have Pth := fun j : ℕ => path ((j:ℤ) - n - 1) R hR
  have p1 : IntervalIntegrable (fun x : ℝ => ∑ j ∈ Finset.range (n+2), (a j : ℂ) * ((x:ℂ) + R * I) ^ ((j:ℤ) - n - 1)) volume 0 R := by
    have h := IntervalIntegrable.sum (μ := volume) (Finset.range (n+2)) (fun j _ => (Pth j).1.const_mul (a j : ℂ))
    rwa [Finset.sum_fn] at h
  have p2 : IntervalIntegrable (fun x : ℝ => ∑ j ∈ Finset.range (n+2), (a j : ℂ) * ((R:ℂ) + x * I) ^ ((j:ℤ) - n - 1)) volume 0 R := by
    have h := IntervalIntegrable.sum (μ := volume) (Finset.range (n+2)) (fun j _ => (Pth j).2.1.const_mul (a j : ℂ))
    rwa [Finset.sum_fn] at h
  simp only [fun x => hsplit _ (s1 x), fun x => hsplit _ (s2 x)] at main
  rw [intervalIntegral.integral_sub i1 p1, intervalIntegral.integral_sub i2 p2] at main
  have hPsum : ((∫ x in (0:ℝ)..R, ∑ j ∈ Finset.range (n+2), (a j : ℂ) * ((x:ℂ) + R * I) ^ ((j:ℤ) - n - 1)) -
      I * ∫ x in (0:ℝ)..R, ∑ j ∈ Finset.range (n+2), (a j : ℂ) * ((R:ℂ) + x * I) ^ ((j:ℤ) - n - 1)).im = -(π/2) * a n := by
    rw [intervalIntegral.integral_finsetSum fun j _ => (Pth j).1.const_mul _,
      intervalIntegral.integral_finsetSum fun j _ => (Pth j).2.1.const_mul _, Finset.mul_sum, ← Finset.sum_sub_distrib, im_sum]
    have hterm : ∀ j ∈ Finset.range (n+2), ((∫ x in (0:ℝ)..R, (a j : ℂ) * ((x:ℂ) + R * I) ^ ((j:ℤ) - n - 1)) -
        I * ∫ x in (0:ℝ)..R, (a j : ℂ) * ((R:ℂ) + x * I) ^ ((j:ℤ) - n - 1)).im = if j = n then -(π/2) * a n else 0 := by
      intro j _
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        show ∀ c u v : ℂ, c * u - I * (c * v) = c * (u - I * v) from fun c u v => by ring, (Pth j).2.2, im_ofReal_mul]
      rcases Nat.even_or_odd (j + n) with he | ho
      · obtain ⟨m, hm⟩ := he
        rw [Qk_im _ R hR (Or.inr ⟨(m:ℤ) - n, by omega⟩)]
        by_cases hj : j = n
        · rw [if_pos hj, if_pos (by omega), hj]; ring
        · rw [if_neg hj, if_neg (by omega), mul_zero]
      · rw [hpar j ho, zero_mul]
        have : j ≠ n := by rintro rfl; exact Nat.not_even_iff_odd.2 ho ⟨j, rfl⟩
        rw [if_neg this]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp
  have hfar : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ R → 0 ≤ w.im → w.im ≤ R → R ≤ ‖w‖ → ‖h w * (w ^ (n+1))⁻¹‖ ≤ M * R⁻¹ ^ (n+1) := by
    intro w h1 h2 h3 h4 h5
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM w h1 h2 h3 h4)
    rw [norm_mul, norm_inv, norm_pow, ← inv_pow]
    have := hM w h1 h2 h3 h4
    have : ‖w‖⁻¹ ≤ R⁻¹ := inv_anti₀ hR h5
    gcongr
  have n1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := R) (C := M * R⁻¹ ^ (n+1))
    (f := fun x : ℝ => h ((x:ℂ) + R * I) * (((x:ℂ) + R * I) ^ (n+1))⁻¹) (by
      intro x hx
      rw [uIoc_of_le hR.le] at hx
      have hm := m1 x (by rw [uIcc_of_le hR.le]; exact ⟨hx.1.le, hx.2⟩)
      refine hfar _ hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 ?_
      have := Complex.abs_im_le_norm ((x:ℂ) + R * I)
      simp at this; exact (le_abs_self R).trans this)
  have n2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := R) (C := M * R⁻¹ ^ (n+1))
    (f := fun x : ℝ => h ((R:ℂ) + x * I) * (((R:ℂ) + x * I) ^ (n+1))⁻¹) (by
      intro x hx
      rw [uIoc_of_le hR.le] at hx
      have hm := m2 x (by rw [uIcc_of_le hR.le]; exact ⟨hx.1.le, hx.2⟩)
      refine hfar _ hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 ?_
      have := Complex.abs_re_le_norm ((R:ℂ) + x * I)
      simp at this; exact (le_abs_self R).trans this)
  rw [sub_zero, abs_of_pos hR] at n1 n2
  have e : M * R⁻¹ ^ (n+1) * R = M * R⁻¹ ^ n := by rw [pow_succ]; field_simp
  rw [e] at n1 n2
  set T1 := ∫ x in (0:ℝ)..R, h ((x:ℂ) + R * I) * (((x:ℂ) + R * I) ^ (n+1))⁻¹
  set T2 := ∫ x in (0:ℝ)..R, h ((R:ℂ) + x * I) * (((R:ℂ) + x * I) ^ (n+1))⁻¹
  have final : (∫ t in (0:ℝ)..R, (h t).im / t ^ (n+1)) - π/2 * a n = (T1 - I * T2).im := by
    rw [main]
    simp only [sub_im, mul_sub] at hPsum ⊢
    linarith
  rw [final]
  refine (Complex.abs_im_le_norm _).trans ((norm_sub_le _ _).trans ?_)
  rw [norm_mul, norm_I, one_mul]
  linarith

end Pendulum
end

section
open MeasureTheory Set Filter Complex
open scoped Topology Real ComplexConjugate

namespace Pendulum

theorem uniq {𝕜 : Type*} [NontriviallyNormedField 𝕜] (c : ℕ → 𝕜)
    (h : ∀ᶠ z in 𝓝 (0:𝕜), HasSum (fun k => z ^ k * c k) 0) : ∀ k, c k = 0 := by
  have hp : HasFPowerSeriesAt (fun _ : 𝕜 => (0:𝕜)) (FormalMultilinearSeries.ofScalars 𝕜 c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    simpa [FormalMultilinearSeries.coeff_ofScalars] using h
  intro k
  have h0 := hp.eq_zero
  have := congrArg (fun p : FormalMultilinearSeries 𝕜 𝕜 𝕜 => p.coeff k) h0
  simp only [FormalMultilinearSeries.coeff_ofScalars] at this
  rw [this]; simp [FormalMultilinearSeries.coeff]

theorem Gt_an : AnalyticAt ℂ Gt 0 := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have hmem : (0:ℂ) ∈ Sq := ⟨by simp, by simp; norm_num, by simp, by simp; norm_num⟩
  have hne : Complex.cos (2 * (0:ℂ)) ≠ 0 := by simp
  obtain ⟨h1, _, h3, h4, h5⟩ := Sq_facts 0 hmem hne
  have c1 : ContinuousAt (fun y : ℂ => Complex.cos (2*y)) 0 := by fun_prop
  have c2 : ContinuousAt (fun y : ℂ => wf (Complex.cos (2*y))) 0 :=
    ContinuousAt.comp (g := wf) (wf_diff _ h1 hne).continuousAt c1
  have c3 : ContinuousAt (fun y : ℂ => Nf (wf (Complex.cos (2*y)))) 0 :=
    ContinuousAt.comp (g := Nf) (Nf_diff _ h4 h5).continuousAt c2
  have hN0 : Nf (wf (Complex.cos (2 * (0:ℂ)))) ≠ 0 := by
    intro h0
    have := Nf_re_pos _ h4 h5
    rw [h0] at this; simp at this
  have e1 := c2.eventually (Nf_diff_ev _ h4 h5)
  have e2 := c1.eventually_ne hne
  have e3 := c3.eventually_ne hN0
  have e4 : ∀ᶠ y : ℂ in 𝓝 0, (I * Complex.cos (2*y)) ∈ slitPlane := by
    have : ContinuousAt (fun y : ℂ => I * Complex.cos (2*y)) 0 := by fun_prop
    refine this.eventually (isOpen_slitPlane.mem_nhds ?_)
    rw [mem_slitPlane_iff]; right; simp
  filter_upwards [e1, e2.eventually_nhds, e3, e4] with y k1 k2 k3 k4
  have hev : Gt =ᶠ[𝓝 y] fun y => (π/2 : ℝ) / Nf (wf (Complex.cos (2 * y))) := by
    filter_upwards [k2] with z hz
    rw [Gt, if_neg hz]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  have d1 : DifferentiableAt ℂ (fun y : ℂ => Complex.cos (2*y)) y := by fun_prop
  have d2 : DifferentiableAt ℂ (fun y : ℂ => wf (Complex.cos (2*y))) y := by
    unfold wf
    have d3 : DifferentiableAt ℂ (fun y : ℂ => I * Complex.cos (2*y)) y := by fun_prop
    exact (d3.cpow_const k4).const_mul _
  exact (differentiableAt_const _).div (DifferentiableAt.comp (g := Nf) y k1 d2) k3

/-- `h = t(2y) G(y)` with a trigonometric factor -/
theorem series (h : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) (σ : ℂ) (hσ : ∀ y, h (-y) = σ * h y)
    (hreal : ∀ᶠ x : ℝ in 𝓝 0, (h x).im = 0) :
    ∃ a : ℕ → ℝ, (∀ᶠ z in 𝓝 (0:ℂ), HasSum (fun k => z ^ k * (a k : ℂ)) (h z)) ∧
      (∀ k, (-1) ^ k ≠ σ → a k = 0) ∧
      ∀ n, (fun y : ℂ => h y - ∑ k ∈ Finset.range n, (a k : ℂ) * y ^ k) =O[𝓝 0] fun y => ‖y‖ ^ n := by
  obtain ⟨p, hp⟩ := hh
  have hs := hasFPowerSeriesAt_iff.1 hp
  simp only [smul_eq_mul, zero_add] at hs
  have hcast : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using continuous_ofReal.tendsto (0:ℝ)
  have him : ∀ k, (p.coeff k).im = 0 := by
    apply uniq
    filter_upwards [hcast.eventually hs, hreal] with x hx hx0
    have := Complex.hasSum_im hx
    rw [hx0] at this
    refine this.congr_fun ?_ |> fun h => h
    intro k
    rw [← ofReal_pow, im_ofReal_mul]
  have hcoe : ∀ k, (((p.coeff k).re : ℝ) : ℂ) = p.coeff k := fun k => Complex.ext (by simp) (by simp [him k])
  refine ⟨fun k => (p.coeff k).re, ?_, ?_, ?_⟩
  · simpa only [hcoe] using hs
  · have hneg : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg (G := ℂ)).tendsto 0
    have := uniq (fun k => ((-1) ^ k - σ) * p.coeff k) (by
      filter_upwards [hs, hneg.eventually hs] with z h1 h2
      rw [hσ] at h2
      have h3 := h2.sub (h1.mul_left σ)
      rw [sub_self] at h3
      refine h3.congr_fun ?_ |> fun h => h
      intro k
      rw [neg_pow]; ring)
    intro k hk
    have h4 := this k
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact absurd (sub_eq_zero.1 h5) hk
    · simp only [h5, zero_re]
  · intro n
    have := hp.isBigO_sub_partialSum_pow n
    simp only [zero_add] at this
    refine this.congr_left fun y => ?_
    rw [FormalMultilinearSeries.partialSum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcoe, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]


end Pendulum
end

section
open MeasureTheory Set Filter Complex
open scoped Topology Real ComplexConjugate

namespace Pendulum

noncomputable def hE (y : ℂ) : ℂ := Complex.cos (2*y) * Gt y
noncomputable def hO (y : ℂ) : ℂ := Complex.sin (2*y) * Gt y

theorem Gt_real_small (x : ℝ) (h : |x| < π/4) : (Gt x).im = 0 := by
  have hx := abs_lt.1 h
  have hc : 0 < Real.cos (2*x) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have : Complex.cos (2 * (x:ℂ)) = ((Real.cos (2*x) : ℝ) : ℂ) := by push_cast; rfl
  rw [Gt_pos _ _ hc this, ofReal_im]

theorem Gt_imag (x : ℝ) : ∃ r : ℝ, Gt (x * I) = r := ⟨_, Gt_pos _ _ (Real.cosh_pos _) (cos_imag x)⟩

theorem hE_real (t : ℝ) : (hE t).im = Real.cos (2*t) * (Gt t).im := by
  have : Complex.cos (2 * (t:ℂ)) = ((Real.cos (2*t) : ℝ) : ℂ) := by push_cast; rfl
  rw [hE, this, im_ofReal_mul]
theorem hO_real (t : ℝ) : (hO t).im = Real.sin (2*t) * (Gt t).im := by
  have : Complex.sin (2 * (t:ℂ)) = ((Real.sin (2*t) : ℝ) : ℂ) := by push_cast; rfl
  rw [hO, this, im_ofReal_mul]

theorem Gt_im_zero (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ π/4) : (Gt t).im = 0 := by
  rcases h1.lt_or_eq with h | h
  · exact Gt_real_small t (by rwa [abs_of_nonneg h0])
  · have : Complex.cos (2 * (t:ℂ)) = 0 := by
      rw [h]; push_cast
      rw [show (2:ℂ) * (π/4) = π/2 by ring, Complex.cos_pi_div_two]
    rw [Gt, if_pos this]; simp

theorem small_ev : ∀ᶠ x : ℝ in 𝓝 0, |x| < π/4 := by
  have : Continuous fun x : ℝ => |x| := continuous_abs
  have h := this.tendsto 0
  rw [abs_zero] at h
  exact h.eventually (gt_mem_nhds (by positivity))

theorem Sq_compact_bound (h : ℂ → ℂ) (hc : ContinuousOn h Sq) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Sq, ‖h y‖ ≤ M := by
  have hSq : Sq = Icc (0:ℝ) (4/5) ×ℂ Icc (0:ℝ) (4/5) := by
    ext y; rw [mem_reProdIm]; simp only [Sq, mem_ofPred_eq, mem_Icc]; tauto
  have hk : IsCompact Sq := by rw [hSq]; exact isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn hc
  exact ⟨max M 0, le_max_right _ _, fun y hy => (hM y hy).trans (le_max_left _ _)⟩

theorem hE_an : AnalyticAt ℂ hE 0 := by
  have : AnalyticAt ℂ (fun y : ℂ => Complex.cos (2*y)) 0 := by fun_prop
  exact this.mul Gt_an
theorem hO_an : AnalyticAt ℂ hO 0 := by
  have : AnalyticAt ℂ (fun y : ℂ => Complex.sin (2*y)) 0 := by fun_prop
  exact this.mul Gt_an

theorem hE_cont : ContinuousOn hE Sq := (by fun_prop : ContinuousOn (fun y : ℂ => Complex.cos (2*y)) Sq).mul Gt_cont
theorem hO_cont : ContinuousOn hO Sq := (by fun_prop : ContinuousOn (fun y : ℂ => Complex.sin (2*y)) Sq).mul Gt_cont

theorem Gt_diff_in (y : ℂ) (h1 : 0 < y.re) (h2 : y.re < 4/5) (h3 : 0 < y.im) (h4 : y.im < 4/5) : DifferentiableAt ℂ Gt y := by
  have hmem : y ∈ Sq := ⟨h1.le, h2.le, h3.le, h4.le⟩
  refine Gt_diff y hmem fun h0 => ?_
  have e : (Complex.cos (2*y)).im = -(Real.sin (2*y.re) * Real.sinh (2*y.im)) := by
    have : (2:ℂ) * y = (2*y.re : ℝ) + (2*y.im : ℝ) * I := by
      conv_lhs => rw [← re_add_im y]
      push_cast; ring
    rw [this, Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cosh, ← ofReal_sinh,
      ← mul_assoc, ← ofReal_mul, ← ofReal_mul, sub_im, ofReal_im, im_ofReal_mul, I_im]
    ring
  rw [h0, zero_im] at e
  have hπ := Real.pi_gt_three
  have : 0 < Real.sin (2*y.re) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have : 0 < Real.sinh (2*y.im) := Real.sinh_pos_iff.2 (by linarith)
  have : 0 < Real.sin (2*y.re) * Real.sinh (2*y.im) := by positivity
  linarith

end Pendulum
end

section
open MeasureTheory Set Filter Complex
open scoped Topology Real ContDiff

namespace Pendulum

private theorem wf_neg_real (c : ℝ) (hc : 0 < c) : wf (-(c : ℂ)) = ((-(√c) : ℝ) : ℂ) * I := by
  have hsq := wf_sq (-(c : ℂ))
  have hq := wf_quad (-(c : ℂ)) (by simp)
  set w := wf (-(c : ℂ))
  have hre : w.re ^ 2 - w.im ^ 2 = -c := by
    have := congrArg Complex.re hsq
    simp only [mul_re, neg_re, ofReal_re] at this
    linarith
  have him : 2 * w.re * w.im = 0 := by
    have := congrArg Complex.im hsq
    simp only [mul_im, neg_im, ofReal_im, neg_zero] at this
    linarith
  have hwim_ne : w.im ≠ 0 := by
    intro h0
    rw [h0] at hre
    nlinarith [sq_nonneg w.re]
  have hwre : w.re = 0 := by
    rcases mul_eq_zero.1 him with h | h
    · linarith
    · exact absurd h hwim_ne
  rw [hwre] at hre
  have hwim_sq : w.im ^ 2 = c := by linarith
  have hwim : w.im = -√c := by
    have h1 : (-w.im) ^ 2 = (√c) ^ 2 := by rw [neg_sq, hwim_sq, Real.sq_sqrt hc.le]
    have h2 : -w.im = √c := by
      nlinarith [hq.2, Real.sqrt_nonneg c]
    linarith
  apply Complex.ext
  · simp [hwre]
  · simp [hwim]

private theorem cpow_half_lower (z : ℂ) (hz : z.im < 0) :
    0 < (z ^ ((1/2 : ℝ) : ℂ)).re ∧ (z ^ ((1/2 : ℝ) : ℂ)).im < 0 ∧
      (z ^ ((1/2 : ℝ) : ℂ)) * (z ^ ((1/2 : ℝ) : ℂ)) = z := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have harg : -π < z.arg := Complex.neg_pi_lt_arg z
  have harg0 : z.arg < 0 := Complex.arg_neg_iff.2 hz
  have e : z ^ ((1/2 : ℝ) : ℂ) = ((‖z‖ ^ (1/2 : ℝ) : ℝ) : ℂ) * cexp (((z.arg / 2 : ℝ) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero hz0, Complex.log, Real.rpow_def_of_pos (norm_pos_iff.2 hz0)]
    rw [ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have hn : 0 < ‖z‖ ^ (1/2 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.2 hz0) _
  refine ⟨?_, ?_, ?_⟩
  · rw [e, re_ofReal_mul, exp_ofReal_mul_I_re]
    exact mul_pos hn (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  · rw [e, im_ofReal_mul, exp_ofReal_mul_I_im]
    have hs : Real.sin (z.arg / 2) < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (show 0 < -(z.arg / 2) by linarith) (by linarith)
      rw [Real.sin_neg] at this; linarith
    exact mul_neg_of_pos_of_neg hn hs
  · rw [← Complex.cpow_add _ _ hz0]
    norm_num

private theorem cpow_neg_half_diff_bound (z₁ z₂ : ℂ) (h1 : z₁.im < 0) (h2 : z₂.im < 0)
    {m : ℝ} (hm : 0 < m) (hm1 : m ≤ ‖z₁‖) (hm2 : m ≤ ‖z₂‖) :
    ‖z₁ ^ ((-1/2 : ℝ) : ℂ) - z₂ ^ ((-1/2 : ℝ) : ℂ)‖ ≤ ‖z₁ - z₂‖ / (m * √m) := by
  have hz1 : z₁ ≠ 0 := by rintro rfl; simp at h1
  have hz2 : z₂ ≠ 0 := by rintro rfl; simp at h2
  set r₁ := z₁ ^ ((1/2 : ℝ) : ℂ)
  set r₂ := z₂ ^ ((1/2 : ℝ) : ℂ)
  obtain ⟨hr1_re, hr1_im, hr1_sq⟩ := cpow_half_lower z₁ h1
  obtain ⟨hr2_re, hr2_im, hr2_sq⟩ := cpow_half_lower z₂ h2
  change 0 < r₁.re at hr1_re
  change r₁.im < 0 at hr1_im
  change r₁ * r₁ = z₁ at hr1_sq
  change 0 < r₂.re at hr2_re
  change r₂.im < 0 at hr2_im
  change r₂ * r₂ = z₂ at hr2_sq
  have hneg1 : z₁ ^ ((-1/2 : ℝ) : ℂ) = r₁⁻¹ := by
    rw [show ((-1/2 : ℝ) : ℂ) = -((1/2 : ℝ) : ℂ) by push_cast; ring, Complex.cpow_neg]
  have hneg2 : z₂ ^ ((-1/2 : ℝ) : ℂ) = r₂⁻¹ := by
    rw [show ((-1/2 : ℝ) : ℂ) = -((1/2 : ℝ) : ℂ) by push_cast; ring, Complex.cpow_neg]
  have hr1_ne : r₁ ≠ 0 := by intro h; rw [h, zero_re] at hr1_re; linarith
  have hr2_ne : r₂ ≠ 0 := by intro h; rw [h, zero_re] at hr2_re; linarith
  have hsum_ne : r₁ + r₂ ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp only [add_re, zero_re] at this; linarith
  have hdiff : z₁ ^ ((-1/2 : ℝ) : ℂ) - z₂ ^ ((-1/2 : ℝ) : ℂ) = (z₂ - z₁) / (r₁ * r₂ * (r₁ + r₂)) := by
    rw [hneg1, hneg2]
    field_simp [hr1_ne, hr2_ne, hsum_ne]
    linear_combination hr2_sq - hr1_sq
  have hnr1 : ‖r₁‖ = √‖z₁‖ := by
    rw [Complex.norm_cpow_real, Real.sqrt_eq_rpow]
  have hnr2 : ‖r₂‖ = √‖z₂‖ := by
    rw [Complex.norm_cpow_real, Real.sqrt_eq_rpow]
  have hnsum : √m ≤ ‖r₁ + r₂‖ := by
    have hsq1 : ‖r₁‖ ^ 2 ≤ ‖r₁ + r₂‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [add_re, add_im]
      nlinarith
    have hsq2 : m ≤ ‖r₁‖ ^ 2 := by
      rw [hnr1, Real.sq_sqrt (norm_nonneg _)]; exact hm1
    have hsq3 : (√m) ^ 2 ≤ ‖r₁ + r₂‖ ^ 2 := by
      rw [Real.sq_sqrt hm.le]; linarith
    nlinarith [Real.sqrt_nonneg m, norm_nonneg (r₁ + r₂)]
  have hprod : m * √m ≤ ‖r₁ * r₂ * (r₁ + r₂)‖ := by
    rw [norm_mul, norm_mul, hnr1, hnr2]
    have a1 : √m ≤ √‖z₁‖ := Real.sqrt_le_sqrt hm1
    have a2 : √m ≤ √‖z₂‖ := Real.sqrt_le_sqrt hm2
    calc m * √m = √m * √m * √m := by rw [Real.mul_self_sqrt hm.le]
      _ ≤ √‖z₁‖ * √‖z₂‖ * ‖r₁ + r₂‖ := by gcongr
  rw [hdiff, norm_div, norm_sub_rev]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hprod

private theorem cpow_scale_sixteen (z : ℂ) (hz : z ≠ 0) :
    (((1/16 : ℝ) : ℂ) * z) ^ ((-1/2 : ℝ) : ℂ) = (4 : ℂ) * z ^ ((-1/2 : ℝ) : ℂ) := by
  have h16 : ((1/16 : ℝ) : ℂ) ≠ 0 := by norm_num
  have hmul : ((1/16 : ℝ) : ℂ) * z ≠ 0 := mul_ne_zero h16 hz
  rw [Complex.cpow_def_of_ne_zero hmul, Complex.cpow_def_of_ne_zero hz,
    Complex.log_ofReal_mul (by norm_num : (0 : ℝ) < 1 / 16) hz,
    add_mul, Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
  have hreal : (1 / 16 : ℝ) ^ (-1 / 2 : ℝ) = 4 := by
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 16), neg_div,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16), inv_inv, ← Real.sqrt_eq_rpow]
    norm_num
  rw [hreal]; norm_num

private theorem cpow_neg_I_mul_half (c : ℝ) (hc : 0 < c) :
    (-(c : ℂ) * I) ^ ((1/2 : ℝ) : ℂ) = ((√c : ℝ) : ℂ) * om := by
  set w₁ := (-(c : ℂ) * I) ^ ((1/2 : ℝ) : ℂ)
  set w₂ := ((√c : ℝ) : ℂ) * om
  have h1 := cpow_half_lower (-(c : ℂ) * I) (by simp [hc])
  have h2_sq : w₂ * w₂ = -(c : ℂ) * I := by
    simp only [w₂]
    calc ((√c : ℝ) : ℂ) * om * (((√c : ℝ) : ℂ) * om)
        = (((√c * √c : ℝ) : ℂ)) * (om * om) := by push_cast; ring
      _ = (c : ℂ) * (-I) := by rw [Real.mul_self_sqrt hc.le, om_sq]
      _ = -(c : ℂ) * I := by ring
  have h2_re : 0 < w₂.re := by
    simp only [w₂, re_ofReal_mul, om_re]
    positivity
  have hmul : (w₁ - w₂) * (w₁ + w₂) = 0 := by
    linear_combination h1.2.2 - h2_sq
  have hsum_ne : w₁ + w₂ ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp only [add_re, zero_re] at this; linarith [h1.1]
  exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_right hsum_ne)

private theorem log_om : Complex.log om = ((-(π / 4) : ℝ) : ℂ) * I := by
  have hcexp : cexp (((-(π / 4) : ℝ) : ℂ) * I) = om := by
    rw [Complex.exp_mul_I]
    apply Complex.ext
    · simp only [add_re, mul_re, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ofReal_re, ofReal_im, Real.cos_neg,
        Real.cos_pi_div_four, om_re]
    · simp only [add_im, mul_im, I_re, I_im, mul_zero, mul_one, add_zero, zero_add,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ofReal_re, ofReal_im, Real.sin_neg,
        Real.sin_pi_div_four, om_im]
  rw [← hcexp, Complex.log_exp]
  · simp; linarith [Real.pi_pos]
  · simp; linarith [Real.pi_pos]

private theorem model_integral (c : ℝ) (hc : 0 < c) :
    ∫ u in (0:ℝ)..(π/2), ((u : ℂ)^2 - (c : ℂ) * I) ^ ((-1/2 : ℝ) : ℂ) =
      Complex.log ((π/2 : ℂ) + ((π/2 : ℂ)^2 - (c : ℂ) * I) ^ ((1/2 : ℝ) : ℂ)) -
      (((Real.log c / 2 : ℝ) : ℂ) - ((π/4 : ℝ) : ℂ) * I) := by
  let F : ℝ → ℂ := fun u => Complex.log ((u : ℂ) + ((u : ℂ)^2 - (c : ℂ) * I) ^ ((1/2 : ℝ) : ℂ))
  have hderiv : ∀ u ∈ uIcc (0:ℝ) (π/2),
      HasDerivAt F (((u : ℂ)^2 - (c : ℂ) * I) ^ ((-1/2 : ℝ) : ℂ)) u := by
    intro u hu
    rw [uIcc_of_le (by positivity)] at hu
    set z : ℂ := (u : ℂ)^2 - (c : ℂ) * I
    have hzim : z.im < 0 := by
      simp only [z, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, sq]
      linarith
    have hz0 : z ≠ 0 := by rintro h; rw [h, zero_im] at hzim; linarith
    have hzslit : z ∈ slitPlane := Or.inr hzim.ne
    have hhalf := cpow_half_lower z hzim
    have hsum_re : 0 < ((u : ℂ) + z ^ ((1/2 : ℝ) : ℂ)).re := by
      simp only [add_re, ofReal_re]; linarith [hu.1, hhalf.1]
    have hsum_ne : (u : ℂ) + z ^ ((1/2 : ℝ) : ℂ) ≠ 0 := by
      intro h; rw [h, zero_re] at hsum_re; linarith
    have hsum_slit : (u : ℂ) + z ^ ((1/2 : ℝ) : ℂ) ∈ slitPlane := Or.inl hsum_re
    have d1 : HasDerivAt (fun w : ℂ => w ^ 2 - (c : ℂ) * I) (2 * (u : ℂ)) (u : ℂ) := by
      simpa using (hasDerivAt_pow 2 (u : ℂ)).sub_const ((c : ℂ) * I)
    have d2 : HasDerivAt (fun w : ℂ => (w ^ 2 - (c : ℂ) * I) ^ ((1/2 : ℝ) : ℂ))
        (((1/2 : ℝ) : ℂ) * z ^ (((1/2 : ℝ) : ℂ) - 1) * (2 * (u : ℂ))) (u : ℂ) :=
      d1.cpow_const hzslit
    have d3 : HasDerivAt (fun w : ℂ => w + (w ^ 2 - (c : ℂ) * I) ^ ((1/2 : ℝ) : ℂ))
        (1 + ((1/2 : ℝ) : ℂ) * z ^ (((1/2 : ℝ) : ℂ) - 1) * (2 * (u : ℂ))) (u : ℂ) :=
      (hasDerivAt_id (u : ℂ)).add d2
    have d4 : HasDerivAt (fun w : ℂ => Complex.log (w + (w ^ 2 - (c : ℂ) * I) ^ ((1/2 : ℝ) : ℂ)))
        ((1 + ((1/2 : ℝ) : ℂ) * z ^ (((1/2 : ℝ) : ℂ) - 1) * (2 * (u : ℂ))) /
          ((u : ℂ) + z ^ ((1/2 : ℝ) : ℂ))) (u : ℂ) :=
      d3.clog hsum_slit
    have d5 := d4.comp_ofReal
    convert d5 using 1
    have hexp : (((1/2 : ℝ) : ℂ) - 1) = ((-1/2 : ℝ) : ℂ) := by push_cast; ring
    have hmul_pow : z ^ ((-1/2 : ℝ) : ℂ) * z ^ ((1/2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.cpow_add _ _ hz0]
      norm_num
    rw [hexp, eq_div_iff hsum_ne, mul_add, hmul_pow]
    push_cast; ring
  have hcont : ContinuousOn (fun u : ℝ => ((u : ℂ)^2 - (c : ℂ) * I) ^ ((-1/2 : ℝ) : ℂ)) (uIcc 0 (π/2)) := by
    intro u _
    have hzim : (((u : ℂ)^2 - (c : ℂ) * I)).im < 0 := by
      simp only [sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, sq]; linarith
    have h1 : ContinuousAt (fun x : ℝ => (x : ℂ)^2 - (c : ℂ) * I) u := by fun_prop
    have h2 : ContinuousAt (fun z : ℂ => z ^ ((-1/2 : ℝ) : ℂ)) ((u : ℂ)^2 - (c : ℂ) * I) :=
      (Complex.hasStrictDerivAt_cpow_const (Or.inr hzim.ne)).hasDerivAt.continuousAt
    exact (h2.comp (f := fun x : ℝ => (x : ℂ)^2 - (c : ℂ) * I) h1).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [hftc]
  dsimp [F]
  have hF0 : Complex.log ((0 : ℂ) + ((0 : ℂ)^2 - (c : ℂ) * I) ^ ((1/2 : ℝ) : ℂ)) =
      ((Real.log c / 2 : ℝ) : ℂ) - ((π/4 : ℝ) : ℂ) * I := by
    have hzero : (0 : ℂ) + ((0 : ℂ)^2 - (c : ℂ) * I) ^ ((1/2 : ℝ) : ℂ) = ((√c : ℝ) : ℂ) * om := by
      rw [zero_add, zero_pow (by norm_num : 2 ≠ 0), zero_sub, ← neg_mul, cpow_neg_I_mul_half c hc]
    have hom_ne : om ≠ 0 := by intro h; have := congrArg Complex.re h; simp [om_re] at this
    rw [hzero, Complex.log_ofReal_mul (Real.sqrt_pos.2 hc) hom_ne, log_om, Real.log_sqrt hc.le]
    push_cast; ring
  rw [show ((π/2 : ℝ) : ℂ) = (π/2 : ℂ) by push_cast; rfl, hF0]

private theorem model_integral_asymp :
    Tendsto (fun s : ℝ =>
      (∫ u in (0:ℝ)..(π/2), (((1/16 : ℂ) * (u : ℂ)^2 - ((s/2 : ℝ) : ℂ) * I) ^ ((-1/2 : ℝ) : ℂ))).re /
        (-2 * Real.log s)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun s : ℝ =>
      (∫ u in (0:ℝ)..(π/2), (((1/16 : ℂ) * (u : ℂ)^2 - ((s/2 : ℝ) : ℂ) * I) ^ ((-1/2 : ℝ) : ℂ))).im)
      (𝓝[>] 0) (𝓝 π) := by
  let top (s : ℝ) : ℂ :=
    Complex.log ((π/2 : ℂ) + ((π/2 : ℂ)^2 - ((8 * s : ℝ) : ℂ) * I) ^ ((1/2 : ℝ) : ℂ))
  have htop : Tendsto top (𝓝[>] 0) (𝓝 (Complex.log (π : ℂ))) := by
    have h1 : Tendsto (fun s : ℝ => (π/2 : ℂ)^2 - ((8 * s : ℝ) : ℂ) * I) (𝓝[>] 0) (𝓝 ((π/2 : ℂ)^2)) := by
      have : Continuous fun s : ℝ => (π/2 : ℂ)^2 - ((8 * s : ℝ) : ℂ) * I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have hpi2_slit : ((π/2 : ℂ)^2) ∈ slitPlane := by
      left
      have : ((π/2 : ℂ)^2) = (((π/2)^2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, ofReal_re]; positivity
    have h2 : Tendsto (fun s : ℝ => ((π/2 : ℂ)^2 - ((8 * s : ℝ) : ℂ) * I) ^ ((1/2 : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (((π/2 : ℂ)^2) ^ ((1/2 : ℝ) : ℂ))) :=
      (Complex.hasStrictDerivAt_cpow_const hpi2_slit).hasDerivAt.continuousAt.tendsto.comp h1
    have hsq_val : ((π/2 : ℂ)^2) ^ ((1/2 : ℝ) : ℂ) = (π/2 : ℂ) := by
      have : ((π/2 : ℂ)^2) = (((π/2)^2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (by positivity)]
      push_cast; rfl
    rw [hsq_val] at h2
    have h3 : Tendsto (fun s : ℝ => (π/2 : ℂ) + ((π/2 : ℂ)^2 - ((8 * s : ℝ) : ℂ) * I) ^ ((1/2 : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (π : ℂ)) := by
      simpa [show (π/2 : ℂ) + (π/2 : ℂ) = (π : ℂ) by ring] using h2.const_add (π/2 : ℂ)
    have hpi_slit : (π : ℂ) ∈ slitPlane := Or.inl (by simp [Real.pi_pos])
    exact (Complex.hasStrictDerivAt_log hpi_slit).hasDerivAt.continuousAt.tendsto.comp h3
  have heq : ∀ s : ℝ, 0 < s →
      (∫ u in (0:ℝ)..(π/2), (((1/16 : ℂ) * (u : ℂ)^2 - ((s/2 : ℝ) : ℂ) * I) ^ ((-1/2 : ℝ) : ℂ))) =
        ((4 : ℝ) : ℂ) * (top s - (((Real.log (8 * s) / 2 : ℝ) : ℂ) - ((π/4 : ℝ) : ℂ) * I)) := by
    intro s hs
    have hcongr : ∀ u : ℝ,
        ((1/16 : ℂ) * (u : ℂ)^2 - ((s/2 : ℝ) : ℂ) * I) ^ ((-1/2 : ℝ) : ℂ) =
          (4 : ℂ) * ((u : ℂ)^2 - ((8 * s : ℝ) : ℂ) * I) ^ ((-1/2 : ℝ) : ℂ) := by
      intro u
      have hz : (u : ℂ)^2 - ((8 * s : ℝ) : ℂ) * I ≠ 0 := by
        intro h
        have := congrArg Complex.im h
        simp only [sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, sq, zero_im] at this
        linarith
      have hfac : (1/16 : ℂ) * (u : ℂ)^2 - ((s/2 : ℝ) : ℂ) * I =
          ((1/16 : ℝ) : ℂ) * ((u : ℂ)^2 - ((8 * s : ℝ) : ℂ) * I) := by push_cast; ring
      rw [hfac, cpow_scale_sixteen _ hz]
    simp_rw [hcongr, intervalIntegral.integral_const_mul]
    rw [model_integral (8 * s) (by linarith)]
    congr 1
  have hre_top : Tendsto (fun s : ℝ => (top s).re) (𝓝[>] 0) (𝓝 (Real.log π)) := by
    have := (Complex.continuous_re.tendsto _).comp htop
    rwa [← Complex.ofReal_log Real.pi_pos.le, ofReal_re] at this
  have him_top : Tendsto (fun s : ℝ => (top s).im) (𝓝[>] 0) (𝓝 0) := by
    have := (Complex.continuous_im.tendsto _).comp htop
    rwa [← Complex.ofReal_log Real.pi_pos.le, ofReal_im] at this
  constructor
  · have hlog : Tendsto (fun s : ℝ => -2 * Real.log s) (𝓝[>] 0) atTop := by
      have h1 := Real.tendsto_log_nhdsGT_zero
      have h2 : Tendsto (fun s : ℝ => (-2 : ℝ) * Real.log s) (𝓝[>] 0) atTop :=
        Tendsto.const_mul_atBot_of_neg (by norm_num : (-2 : ℝ) < 0) h1
      exact h2
    have hnum : Tendsto (fun s : ℝ => 4 * (top s).re - 2 * Real.log 8) (𝓝[>] 0)
        (𝓝 (4 * Real.log π - 2 * Real.log 8)) :=
      (hre_top.const_mul 4).sub_const _
    have hzero := hnum.div_atTop hlog
    have htarget : Tendsto (fun s : ℝ => 1 + (4 * (top s).re - 2 * Real.log 8) / (-2 * Real.log s))
        (𝓝[>] 0) (𝓝 1) := by
      simpa using hzero.const_add 1
    refine htarget.congr' ?_
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs hlt
    have hlog_ne : Real.log s ≠ 0 := (Real.log_neg hs (by linarith [hlt.2])).ne
    rw [heq s hs]
    simp only [mul_re, sub_re, ofReal_re, ofReal_im, I_re, I_im, mul_im, sub_im]
    rw [Real.log_mul (by norm_num) hs.ne']
    field_simp [hlog_ne]
    ring
  · have htarget : Tendsto (fun s : ℝ => 4 * (top s).im + π) (𝓝[>] 0) (𝓝 π) := by
      simpa using (him_top.const_mul 4).add_const π
    refine htarget.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [heq s hs]
    simp only [mul_im, sub_im, ofReal_re, ofReal_im, I_re, I_im, mul_re, sub_re]
    ring

private theorem Af_neg_I_re_im (s : ℝ) :
    (Af (-(s : ℝ) * I)).re = (1 - 6 * s ^ 2 + s ^ 4) / 16 ∧
    (Af (-(s : ℝ) * I)).im = -s * (1 - s ^ 2) / 4 := by
  have h : Af (-(s : ℝ) * I) =
      (((1 - 6 * s ^ 2 + s ^ 4) / 16 : ℝ) : ℂ) + (((-s * (1 - s ^ 2) / 4 : ℝ) : ℂ)) * I := by
    apply Complex.ext <;>
      simp only [Af, pow_succ, pow_zero, add_re, add_im, mul_re, mul_im, div_ofNat_re, div_ofNat_im,
        neg_re, neg_im, ofReal_re, ofReal_im, I_re, I_im, one_re, one_im] <;> ring
  rw [h]
  exact ⟨by simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring,
    by simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring⟩

private theorem Bfn_neg_I_re_im (s : ℝ) :
    (Bfn (-(s : ℝ) * I)).re = 0 ∧
    (Bfn (-(s : ℝ) * I)).im = -s * (1 - s ^ 2) / 2 := by
  have h : Bfn (-(s : ℝ) * I) = (((-s * (1 - s ^ 2) / 2 : ℝ) : ℂ)) * I := by
    apply Complex.ext <;>
      simp only [Bfn, pow_succ, pow_zero, add_re, add_im, mul_re, mul_im, div_ofNat_re, div_ofNat_im,
        neg_re, neg_im, ofReal_re, ofReal_im, I_re, I_im, one_re, one_im] <;> ring
  rw [h]
  exact ⟨by simp only [mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring,
    by simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring⟩

set_option maxHeartbeats 400000 in
private theorem Nf_neg_I_diff_bound (s : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1 / 8)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ π / 2) :
    ‖(Af (-(s : ℝ) * I) * ((Real.sin u ^ 2 : ℝ) : ℂ) +
        Bfn (-(s : ℝ) * I) * ((Real.cos u ^ 2 : ℝ) : ℂ)) ^ ((-1/2 : ℝ) : ℂ) -
      ((1/16 : ℂ) * (u : ℂ)^2 - ((s/2 : ℝ) : ℂ) * I) ^ ((-1/2 : ℝ) : ℂ)‖ ≤ 16384 := by
  set z₁ : ℂ := Af (-(s : ℝ) * I) * ((Real.sin u ^ 2 : ℝ) : ℂ) +
    Bfn (-(s : ℝ) * I) * ((Real.cos u ^ 2 : ℝ) : ℂ)
  set z₂ : ℂ := (1/16 : ℂ) * (u : ℂ)^2 - ((s/2 : ℝ) : ℂ) * I
  obtain ⟨hAf_re, hAf_im⟩ := Af_neg_I_re_im s
  obtain ⟨hBfn_re, hBfn_im⟩ := Bfn_neg_I_re_im s
  have hz1_re : z₁.re = ((1 - 6 * s ^ 2 + s ^ 4) / 16) * Real.sin u ^ 2 := by
    simp only [z₁, add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, hAf_re, hBfn_re, zero_mul, add_zero]
  have hz1_im : z₁.im = (-s * (1 - s ^ 2) / 4) * Real.sin u ^ 2 + (-s * (1 - s ^ 2) / 2) * Real.cos u ^ 2 := by
    simp only [z₁, add_im, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, hAf_im, hBfn_im]
  have hz2_eq : z₂ = (((u ^ 2 / 16 : ℝ) : ℂ)) + (((-s / 2 : ℝ) : ℂ)) * I := by
    simp only [z₂]; push_cast; ring
  have hz2_re : z₂.re = u ^ 2 / 16 := by
    rw [hz2_eq]; simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have hz2_im : z₂.im = -s / 2 := by
    rw [hz2_eq]; simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
  have hsin_lb : u / 2 ≤ Real.sin u := by
    have h1 := Real.mul_le_sin hu0 hu1
    have hpi : π < 4 := by linarith [Real.pi_lt_d2]
    have h2 : (1 / 2 : ℝ) ≤ 2 / π := by rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith
    nlinarith
  have hsin_ub : Real.sin u ≤ u := Real.sin_le hu0
  have hsin_diff : 0 ≤ u - Real.sin u ∧ u - Real.sin u ≤ u ^ 3 / 6 := by
    refine ⟨by linarith, ?_⟩
    rcases hu0.eq_or_lt with rfl | hu_pos
    · simp
    · linarith [Real.sin_gt_sub_cube hu_pos]
  have hsc : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
  have hz1_im_ub : z₁.im ≤ -s / 8 := by
    rw [hz1_im]
    have h1 : 1 / 2 ≤ 1 - s ^ 2 := by nlinarith
    have hs12 : 0 ≤ s * (1 - s ^ 2) := by nlinarith
    have h2 : (-s * (1 - s ^ 2) / 4) * Real.sin u ^ 2 + (-s * (1 - s ^ 2) / 2) * Real.cos u ^ 2
        ≤ (-s * (1 - s ^ 2) / 4) * (Real.sin u ^ 2 + Real.cos u ^ 2) := by
      have hc : 0 ≤ (s * (1 - s ^ 2) / 4) * Real.cos u ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    rw [hsc, mul_one] at h2
    nlinarith
  have hz1_re_lb : u ^ 2 / 128 ≤ z₁.re := by
    rw [hz1_re]
    have h1 : 1 / 32 ≤ (1 - 6 * s ^ 2 + s ^ 4) / 16 := by nlinarith [sq_nonneg s, sq_nonneg (s ^ 2)]
    have h2 : u ^ 2 / 4 ≤ Real.sin u ^ 2 := by nlinarith
    nlinarith
  have hm_pos : 0 < (u ^ 2 + s) / 256 := by positivity
  have hm1 : (u ^ 2 + s) / 256 ≤ ‖z₁‖ := by
    have ha : |z₁.re| ≤ ‖z₁‖ := Complex.abs_re_le_norm z₁
    have hb : |z₁.im| ≤ ‖z₁‖ := Complex.abs_im_le_norm z₁
    rw [abs_of_nonneg (by linarith [sq_nonneg u])] at ha
    rw [abs_of_nonpos (by linarith)] at hb
    linarith
  have hm2 : (u ^ 2 + s) / 256 ≤ ‖z₂‖ := by
    have ha : |z₂.re| ≤ ‖z₂‖ := Complex.abs_re_le_norm z₂
    have hb : |z₂.im| ≤ ‖z₂‖ := Complex.abs_im_le_norm z₂
    rw [hz2_re, abs_of_nonneg (by positivity)] at ha
    rw [hz2_im, abs_of_nonpos (by linarith)] at hb
    linarith
  have hdiff_re : |(z₁ - z₂).re| ≤ u ^ 4 + s ^ 2 * u ^ 2 := by
    rw [sub_re, hz1_re, hz2_re]
    have hsin2 : |Real.sin u ^ 2 - u ^ 2| ≤ u ^ 4 := by
      have hfac : Real.sin u ^ 2 - u ^ 2 = -(u - Real.sin u) * (u + Real.sin u) := by ring
      rw [hfac, abs_mul, abs_neg, abs_of_nonneg hsin_diff.1, abs_of_nonneg (by linarith)]
      have hprod : (u - Real.sin u) * (u + Real.sin u) ≤ (u ^ 3 / 6) * (2 * u) :=
        mul_le_mul hsin_diff.2 (by linarith) (by linarith) (by positivity)
      have hu4 : 0 ≤ u ^ 4 := by positivity
      linarith
    have hsplit : (1 - 6 * s ^ 2 + s ^ 4) / 16 * Real.sin u ^ 2 - u ^ 2 / 16 =
        (Real.sin u ^ 2 - u ^ 2) / 16 + ((-6 * s ^ 2 + s ^ 4) / 16) * Real.sin u ^ 2 := by ring
    rw [hsplit]
    have h1 : |(Real.sin u ^ 2 - u ^ 2) / 16| ≤ u ^ 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]; linarith [sq_nonneg (u ^ 2)]
    have h2 : |((-6 * s ^ 2 + s ^ 4) / 16) * Real.sin u ^ 2| ≤ s ^ 2 * u ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sin u))]
      have h3 : |(-6 * s ^ 2 + s ^ 4) / 16| ≤ s ^ 2 := by
        have hs2_le : s ^ 2 ≤ 1 := by nlinarith only [hs0, hs1]
        have hs4_nn : 0 ≤ s ^ 4 := by positivity
        have hs4_le : s ^ 4 ≤ s ^ 2 := by
          calc s ^ 4 = s ^ 2 * s ^ 2 := by ring
            _ ≤ s ^ 2 * 1 := mul_le_mul_of_nonneg_left hs2_le (sq_nonneg s)
            _ = s ^ 2 := mul_one _
        rw [abs_le]; constructor <;> linarith only [sq_nonneg s, hs4_nn, hs4_le]
      have h4 : Real.sin u ^ 2 ≤ u ^ 2 := by nlinarith only [hsin_lb, hsin_ub, hu0]
      exact mul_le_mul h3 h4 (sq_nonneg _) (sq_nonneg _)
    exact (abs_add_le _ _).trans (by linarith)
  have hdiff_im : |(z₁ - z₂).im| ≤ s * u ^ 2 + s ^ 3 := by
    rw [sub_im, hz1_im, hz2_im]
    have halg : (-s * (1 - s ^ 2) / 4) * Real.sin u ^ 2 + (-s * (1 - s ^ 2) / 2) * Real.cos u ^ 2 - (-s / 2) =
        (s * (1 + s ^ 2) / 4) * Real.sin u ^ 2 + (s ^ 3 / 2) * Real.cos u ^ 2 := by
      linear_combination -(s / 2) * hsc
    rw [halg, abs_of_nonneg (by positivity)]
    have h1 : Real.sin u ^ 2 ≤ u ^ 2 := by nlinarith only [hsin_lb, hsin_ub, hu0]
    have h2 : Real.cos u ^ 2 ≤ 1 := Real.cos_sq_le_one u
    have h3 : s * (1 + s ^ 2) / 4 ≤ s := by nlinarith only [hs0, hs1]
    have h4 : s ^ 3 / 2 ≤ s ^ 3 := by linarith [pow_nonneg hs0.le 3]
    calc (s * (1 + s ^ 2) / 4) * Real.sin u ^ 2 + (s ^ 3 / 2) * Real.cos u ^ 2
        ≤ s * u ^ 2 + s ^ 3 * 1 := add_le_add
            (mul_le_mul h3 h1 (sq_nonneg _) hs0.le)
            (mul_le_mul h4 h2 (sq_nonneg _) (by positivity))
      _ = s * u ^ 2 + s ^ 3 := by ring
  have hdiff_norm : ‖z₁ - z₂‖ ≤ 4 * ((u ^ 2 + s) * √(u ^ 2 + s)) := by
    have htri : ‖z₁ - z₂‖ ≤ |(z₁ - z₂).re| + |(z₁ - z₂).im| := Complex.norm_le_abs_re_add_abs_im _
    set v := √(u ^ 2 + s)
    have hv0 : 0 ≤ v := Real.sqrt_nonneg _
    have hvsq : v ^ 2 = u ^ 2 + s := Real.sq_sqrt (by positivity)
    have hu_le_v : u ≤ v := by
      have : u ^ 2 ≤ v ^ 2 := by rw [hvsq]; linarith
      nlinarith
    have hs_le_v2 : s ≤ u ^ 2 + s := by linarith [sq_nonneg u]
    have hsr : √s ≤ v := Real.sqrt_le_sqrt hs_le_v2
    have h1 : u ^ 4 ≤ 2 * ((u ^ 2 + s) * v) := by
      have hu2 : u ≤ 2 := by linarith [Real.pi_lt_d2]
      have h3 : u ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ hu0 hu_le_v 3
      have hv3 : v ^ 3 = (u ^ 2 + s) * v := by rw [pow_succ, hvsq]
      calc u ^ 4 = u * u ^ 3 := by ring
        _ ≤ 2 * v ^ 3 := mul_le_mul hu2 h3 (by positivity) (by norm_num)
        _ = 2 * ((u ^ 2 + s) * v) := by rw [hv3]
    have h2 : (s ^ 2 + s) * u ^ 2 ≤ (u ^ 2 + s) * v := by
      have hss : s ^ 2 + s ≤ 2 * s := by nlinarith
      have hsr2 : 2 * √s ≤ 1 := by
        have : √s ≤ 1 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
        linarith
      have hu2_le : u ^ 2 ≤ u ^ 2 + s := by linarith
      calc (s ^ 2 + s) * u ^ 2 ≤ (2 * s) * u ^ 2 := mul_le_mul_of_nonneg_right hss (sq_nonneg u)
        _ = (2 * √s) * (u ^ 2 * √s) := by
            have : √s * √s = s := Real.mul_self_sqrt hs0.le
            linear_combination -2 * u ^ 2 * this
        _ ≤ 1 * ((u ^ 2 + s) * v) := mul_le_mul hsr2
            (mul_le_mul hu2_le hsr (Real.sqrt_nonneg s) (by positivity)) (by positivity) zero_le_one
        _ = (u ^ 2 + s) * v := one_mul _
    have h3 : s ^ 3 ≤ (u ^ 2 + s) * v := by
      have hs1' : s * √s ≤ 1 := by
        have : √s ≤ 1 := by rw [Real.sqrt_le_one]; linarith
        nlinarith
      calc s ^ 3 = (s * √s) * (s * √s) := by
            have : √s * √s = s := Real.mul_self_sqrt hs0.le
            calc s ^ 3 = s * s * (√s * √s) := by rw [this]; ring
              _ = (s * √s) * (s * √s) := by ring
        _ ≤ 1 * ((u ^ 2 + s) * v) := mul_le_mul hs1'
            (mul_le_mul hs_le_v2 hsr (Real.sqrt_nonneg s) (by positivity)) (by positivity) zero_le_one
        _ = (u ^ 2 + s) * v := one_mul _
    linarith
  have hmain := cpow_neg_half_diff_bound z₁ z₂ (by linarith) (by linarith) hm_pos hm1 hm2
  have hdenom : ((u ^ 2 + s) / 256) * √((u ^ 2 + s) / 256) = ((u ^ 2 + s) * √(u ^ 2 + s)) / 4096 := by
    rw [Real.sqrt_div (by positivity), show √(256 : ℝ) = 16 by norm_num]; ring
  rw [hdenom] at hmain
  refine hmain.trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith

private theorem Nf_neg_I_asymp :
    Tendsto (fun s : ℝ => (Nf (-(s : ℝ) * I)).re / (-2 * Real.log s)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun s : ℝ => (Nf (-(s : ℝ) * I)).im) (𝓝[>] 0) (𝓝 π) := by
  let X₁ : ℝ → ℝ → ℂ := fun s u =>
    Af (-(s : ℝ) * I) * ((Real.sin u ^ 2 : ℝ) : ℂ) +
      Bfn (-(s : ℝ) * I) * ((Real.cos u ^ 2 : ℝ) : ℂ)
  let M₀ : ℝ → ℝ → ℂ := fun s u => (1/16 : ℂ) * (u : ℂ)^2 - ((s/2 : ℝ) : ℂ) * I
  let D : ℝ → ℝ → ℂ := fun s u => (X₁ s u) ^ ((-1/2 : ℝ) : ℂ) - (M₀ s u) ^ ((-1/2 : ℝ) : ℂ)
  have hNf_eq : ∀ s : ℝ, Nf (-(s : ℝ) * I) = ∫ u in (0:ℝ)..(π/2), (X₁ s u) ^ ((-1/2 : ℝ) : ℂ) := by
    intro s
    rw [Nf]
    have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := π / 2)
      (fun θ => Xf (-(s : ℝ) * I) θ ^ ((-1/2 : ℝ) : ℂ)) (π / 2)
    simp only [sub_self, sub_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [Xf, X₁, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  have hcont_X₁ : ∀ s : ℝ, 0 < s → s ≤ 1/8 →
      ContinuousOn (fun u => (X₁ s u) ^ ((-1/2 : ℝ) : ℂ)) (Icc 0 (π/2)) := by
    intro s hs0 hs1 u _
    obtain ⟨_, hAf_im⟩ := Af_neg_I_re_im s
    obtain ⟨_, hBfn_im⟩ := Bfn_neg_I_re_im s
    have him : (X₁ s u).im < 0 := by
      simp only [X₁, add_im, mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, hAf_im, hBfn_im]
      have h1 : 0 < s * (1 - s ^ 2) := by nlinarith
      have h2 : 0 ≤ (s * (1 - s ^ 2) / 4) * Real.cos u ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have hsc : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
      linarith [show (-s * (1 - s ^ 2) / 4) * (Real.sin u ^ 2 + Real.cos u ^ 2) = -(s * (1 - s ^ 2) / 4) by rw [hsc]; ring]
    have hc1 : ContinuousAt (X₁ s) u := by unfold X₁; fun_prop
    exact ((Complex.hasStrictDerivAt_cpow_const (Or.inr him.ne)).hasDerivAt.continuousAt.comp (f := X₁ s) hc1).continuousWithinAt
  have hcont_M₀ : ∀ s : ℝ, 0 < s →
      ContinuousOn (fun u => (M₀ s u) ^ ((-1/2 : ℝ) : ℂ)) (Icc 0 (π/2)) := by
    intro s hs0 u _
    have him : (M₀ s u).im < 0 := by
      have heq : M₀ s u = (((u ^ 2 / 16 : ℝ) : ℂ)) + (((-s / 2 : ℝ) : ℂ)) * I := by
        simp only [M₀]; push_cast; ring
      rw [heq]; simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; linarith
    have hc1 : ContinuousAt (M₀ s) u := by unfold M₀; fun_prop
    exact ((Complex.hasStrictDerivAt_cpow_const (Or.inr him.ne)).hasDerivAt.continuousAt.comp (f := M₀ s) hc1).continuousWithinAt
  have hsplit : ∀ s : ℝ, 0 < s → s ≤ 1/8 →
      Nf (-(s : ℝ) * I) =
        (∫ u in (0:ℝ)..(π/2), (M₀ s u) ^ ((-1/2 : ℝ) : ℂ)) + ∫ u in (0:ℝ)..(π/2), D s u := by
    intro s hs0 hs1
    rw [hNf_eq s]
    have hi1 : IntervalIntegrable (fun u => (X₁ s u) ^ ((-1/2 : ℝ) : ℂ)) volume 0 (π/2) :=
      (hcont_X₁ s hs0 hs1).mono (by rw [uIcc_of_le (by positivity)]) |>.intervalIntegrable
    have hi2 : IntervalIntegrable (fun u => (M₀ s u) ^ ((-1/2 : ℝ) : ℂ)) volume 0 (π/2) :=
      (hcont_M₀ s hs0).mono (by rw [uIcc_of_le (by positivity)]) |>.intervalIntegrable
    rw [← intervalIntegral.integral_add hi2 (hi1.sub hi2)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp
  have hD_re_bd : ∀ s : ℝ, 0 < s → s ≤ 1/8 →
      |(∫ u in (0:ℝ)..(π/2), D s u).re| ≤ 16384 * (π/2) := by
    intro s hs0 hs1
    refine (Complex.abs_re_le_norm _).trans ?_
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := π/2)
      (C := (16384 : ℝ)) (f := D s) fun u hu => by
        rw [uIoc_of_le (by positivity)] at hu
        exact Nf_neg_I_diff_bound s hs0 hs1 u hu.1.le hu.2
    simpa [abs_of_pos (show (0 : ℝ) < π / 2 by positivity)] using this
  have hD_im_tendsto : Tendsto (fun s : ℝ => (∫ u in (0:ℝ)..(π/2), D s u).im) (𝓝[>] 0) (𝓝 0) := by
    have heq_set : ∀ s : ℝ, 0 < s → s ≤ 1/8 →
        (∫ u in (0:ℝ)..(π/2), D s u).im = ∫ u in Ioc (0:ℝ) (π/2), (D s u).im := by
      intro s hs0 hs1
      have hiD : IntervalIntegrable (D s) volume 0 (π/2) :=
        ((hcont_X₁ s hs0 hs1).sub (hcont_M₀ s hs0)).mono (by rw [uIcc_of_le (by positivity)]) |>.intervalIntegrable
      rw [intervalIntegral.integral_of_le (by positivity)]
      exact (Complex.imCLM.integral_comp_comm ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).1 hiD)).symm
    have hdom : Tendsto (fun s : ℝ => ∫ u in Ioc (0:ℝ) (π/2), (D s u).im) (𝓝[>] 0)
        (𝓝 (∫ _u in Ioc (0:ℝ) (π/2), (0 : ℝ))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => (16384 : ℝ)) ?_ ?_ ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/8)] with s hs
        have hc : ContinuousOn (fun u => (D s u).im) (Icc 0 (π/2)) :=
          Complex.continuous_im.comp_continuousOn ((hcont_X₁ s hs.1 hs.2.le).sub (hcont_M₀ s hs.1))
        exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/8)] with s hs
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Real.norm_eq_abs]
        exact (Complex.abs_im_le_norm _).trans (Nf_neg_I_diff_bound s hs.1 hs.2.le u hu.1.le hu.2)
      · exact integrableOn_const (by simp)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
        have h1 : Tendsto (fun s : ℝ => X₁ s u) (𝓝[>] 0) (𝓝 (((1/16 : ℝ) * Real.sin u ^ 2 : ℝ) : ℂ)) := by
          have hc : Continuous fun s : ℝ => X₁ s u := by unfold X₁ Af Bfn; fun_prop
          have h0 : X₁ 0 u = (((1/16 : ℝ) * Real.sin u ^ 2 : ℝ) : ℂ) := by
            simp only [X₁, Af, Bfn]; push_cast; ring
          rw [← h0]
          exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun s : ℝ => M₀ s u) (𝓝[>] 0) (𝓝 (((1/16 : ℝ) * u ^ 2 : ℝ) : ℂ)) := by
          have hc : Continuous fun s : ℝ => M₀ s u := by unfold M₀; fun_prop
          have h0 : M₀ 0 u = (((1/16 : ℝ) * u ^ 2 : ℝ) : ℂ) := by
            simp only [M₀]; push_cast; ring
          rw [← h0]
          exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        have hs1 : ((((1/16 : ℝ) * Real.sin u ^ 2 : ℝ) : ℂ)) ∈ slitPlane :=
          Or.inl (by rw [ofReal_re]; positivity)
        have hs2 : ((((1/16 : ℝ) * u ^ 2 : ℝ) : ℂ)) ∈ slitPlane :=
          Or.inl (by rw [ofReal_re]; exact mul_pos (by norm_num) (sq_pos_of_pos hu.1))
        have h3 := ((Complex.hasStrictDerivAt_cpow_const (c := ((-1/2 : ℝ) : ℂ)) hs1).hasDerivAt.continuousAt.tendsto.comp h1).sub
          ((Complex.hasStrictDerivAt_cpow_const (c := ((-1/2 : ℝ) : ℂ)) hs2).hasDerivAt.continuousAt.tendsto.comp h2)
        have h4 := (Complex.continuous_im.tendsto _).comp h3
        have him0 : (((((1/16 : ℝ) * Real.sin u ^ 2 : ℝ) : ℂ) ^ ((-1/2 : ℝ) : ℂ)) -
            ((((1/16 : ℝ) * u ^ 2 : ℝ) : ℂ) ^ ((-1/2 : ℝ) : ℂ))).im = 0 := by
          rw [← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_cpow (by positivity),
            sub_im, ofReal_im, ofReal_im, sub_self]
        rwa [him0] at h4
    simp only [integral_zero] at hdom
    refine hdom.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/8)] with s hs
    exact (heq_set s hs.1 hs.2.le).symm
  obtain ⟨hM_re, hM_im⟩ := model_integral_asymp
  constructor
  · have hD_div : Tendsto (fun s : ℝ => (∫ u in (0:ℝ)..(π/2), D s u).re / (-2 * Real.log s)) (𝓝[>] 0) (𝓝 0) := by
      have hlog : Tendsto (fun s : ℝ => -2 * Real.log s) (𝓝[>] 0) atTop :=
        Tendsto.const_mul_atBot_of_neg (by norm_num : (-2 : ℝ) < 0) Real.tendsto_log_nhdsGT_zero
      have hzero : Tendsto (fun s : ℝ => (16384 * (π/2)) / (-2 * Real.log s)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlog
      refine squeeze_zero_norm' ?_ hzero
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/8)] with s hs
      have hlp : 0 < -2 * Real.log s := by
        have := Real.log_neg hs.1 (by linarith [hs.2]); linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hlp]
      exact div_le_div_of_nonneg_right (hD_re_bd s hs.1 hs.2.le) hlp.le
    have hsum : Tendsto (fun s : ℝ =>
        (∫ u in (0:ℝ)..(π/2), (M₀ s u) ^ ((-1/2 : ℝ) : ℂ)).re / (-2 * Real.log s) +
        (∫ u in (0:ℝ)..(π/2), D s u).re / (-2 * Real.log s)) (𝓝[>] 0) (𝓝 1) := by
      simpa [M₀] using hM_re.add hD_div
    refine hsum.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/8)] with s hs
    rw [hsplit s hs.1 hs.2.le, add_re, add_div]
  · have hsum : Tendsto (fun s : ℝ =>
        (∫ u in (0:ℝ)..(π/2), (M₀ s u) ^ ((-1/2 : ℝ) : ℂ)).im +
        (∫ u in (0:ℝ)..(π/2), D s u).im) (𝓝[>] 0) (𝓝 π) := by
      simpa [M₀] using hM_im.add hD_im_tendsto
    refine hsum.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/8)] with s hs
    rw [hsplit s hs.1 hs.2.le, add_im]

private theorem Gt_im_asymp :
    Tendsto (fun t : ℝ => (Real.log (t - π/4)) ^ 2 * (Gt t).im) (𝓝[>] (π/4)) (𝓝 (-(π ^ 2 / 2))) := by
  let s : ℝ → ℝ := fun t => √(-Real.cos (2 * t))
  have hs_tendsto : Tendsto s (𝓝[>] (π/4)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous fun t : ℝ => √(-Real.cos (2 * t)) := by fun_prop
      have h0 : s (π/4) = 0 := by
        simp only [s, show 2 * (π/4) = π/2 by ring, Real.cos_pi_div_two, neg_zero, Real.sqrt_zero]
      rw [← h0]
      exact (hc.tendsto (π/4)).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show π/4 < 4/5 by linarith [Real.pi_lt_d2])] with t ht
      have hcos : Real.cos (2 * t) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [ht.1]) (by linarith [ht.2, Real.pi_gt_three])
      exact Real.sqrt_pos.2 (by linarith)
  obtain ⟨hNf_re, hNf_im⟩ := Nf_neg_I_asymp
  have hre_s : Tendsto (fun t : ℝ => (Nf (-(s t : ℝ) * I)).re / (-2 * Real.log (s t))) (𝓝[>] (π/4)) (𝓝 1) :=
    hNf_re.comp hs_tendsto
  have him_s : Tendsto (fun t : ℝ => (Nf (-(s t : ℝ) * I)).im) (𝓝[>] (π/4)) (𝓝 π) :=
    hNf_im.comp hs_tendsto
  have hratio_log : Tendsto (fun t : ℝ => (-2 * Real.log (s t)) / (-Real.log (t - π/4))) (𝓝[>] (π/4)) (𝓝 1) := by
    have hsin_div : Tendsto (fun t : ℝ => (-Real.cos (2 * t)) / (t - π/4)) (𝓝[>] (π/4)) (𝓝 2) := by
      have hd : HasDerivAt (fun t : ℝ => -Real.cos (2 * t)) 2 (π/4) := by
        have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 (π/4) := by
          simpa using (hasDerivAt_id (π/4)).const_mul 2
        have h2 : HasDerivAt (fun t : ℝ => Real.cos (2 * t)) (-Real.sin (2 * (π/4)) * 2) (π/4) :=
          (Real.hasDerivAt_cos (2 * (π/4))).comp (π/4) h1
        have h3 : HasDerivAt (fun t : ℝ => -Real.cos (2 * t)) (-(-Real.sin (2 * (π/4)) * 2)) (π/4) :=
          h2.neg
        have hval : -(-Real.sin (2 * (π/4)) * 2) = 2 := by
          rw [show 2 * (π/4) = π/2 by ring, Real.sin_pi_div_two]; ring
        rwa [hval] at h3
      have hs' := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
        (nhdsWithin_mono (π/4) (fun t (ht : t > π/4) => ne_of_gt ht))
      refine hs'.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      simp only [slope_def_field, show 2 * (π/4) = π/2 by ring, Real.cos_pi_div_two, neg_zero, sub_zero]
    have hlog_div : Tendsto (fun t : ℝ => Real.log ((-Real.cos (2 * t)) / (t - π/4))) (𝓝[>] (π/4)) (𝓝 (Real.log 2)) :=
      (Real.continuousAt_log (by norm_num)).tendsto.comp hsin_div
    have hlog_denom : Tendsto (fun t : ℝ => -Real.log (t - π/4)) (𝓝[>] (π/4)) atTop := by
      have hsub : Tendsto (fun t : ℝ => t - π/4) (𝓝[>] (π/4)) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have : Continuous fun t : ℝ => t - π/4 := by fun_prop
          simpa using (this.tendsto (π/4)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht; exact sub_pos.2 (mem_Ioi.1 ht)
      exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub)
    have htarget : Tendsto (fun t : ℝ => 1 - Real.log ((-Real.cos (2 * t)) / (t - π/4)) / (-Real.log (t - π/4)))
        (𝓝[>] (π/4)) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hlog_div.div_atTop hlog_denom)
    refine htarget.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show π/4 < 4/5 by linarith [Real.pi_lt_d2])] with t ht
    have hcos : Real.cos (2 * t) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [ht.1]) (by linarith [ht.2, Real.pi_gt_three])
    have ht0 : 0 < t - π/4 := sub_pos.2 ht.1
    have ht1 : t - π/4 < 1 := by linarith [ht.2, Real.pi_gt_three]
    have hlog_ne : Real.log (t - π/4) ≠ 0 := (Real.log_neg ht0 ht1).ne
    have hs_log : 2 * Real.log (s t) = Real.log (-Real.cos (2 * t)) := by
      simp only [s, Real.log_sqrt (show 0 ≤ -Real.cos (2 * t) by linarith)]; ring
    rw [show -2 * Real.log (s t) = -(2 * Real.log (s t)) by ring, hs_log,
      Real.log_div (by linarith) ht0.ne', sub_div, div_neg, div_neg, div_self hlog_ne]
    ring
  have hx_div : Tendsto (fun t : ℝ => (Nf (-(s t : ℝ) * I)).re / (-Real.log (t - π/4))) (𝓝[>] (π/4)) (𝓝 1) := by
    have hprod := hre_s.mul hratio_log
    simp only [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show π/4 < 4/5 by linarith [Real.pi_lt_d2])] with t ht
    have hcos : Real.cos (2 * t) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [ht.1]) (by linarith [ht.2, Real.pi_gt_three])
    have hs_pos : 0 < s t := Real.sqrt_pos.2 (by linarith)
    have hcos_gt : -1 < Real.cos (2 * t) := by
      have h1 : 2 * t < π := by linarith [ht.2, Real.pi_gt_three]
      have h2 := Real.strictAntiOn_cos (show 2 * t ∈ Icc 0 π by constructor <;> linarith [ht.1, Real.pi_pos])
        (show π ∈ Icc 0 π by constructor <;> linarith [Real.pi_pos]) h1
      rwa [Real.cos_pi] at h2
    have hlog_s_ne : Real.log (s t) ≠ 0 := by
      have : s t < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
      exact (Real.log_neg hs_pos this).ne
    field_simp [hlog_s_ne]
  have hy_div : Tendsto (fun t : ℝ => (Nf (-(s t : ℝ) * I)).im / (-Real.log (t - π/4))) (𝓝[>] (π/4)) (𝓝 0) := by
    have hsub : Tendsto (fun t : ℝ => t - π/4) (𝓝[>] (π/4)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have : Continuous fun t : ℝ => t - π/4 := by fun_prop
        simpa using (this.tendsto (π/4)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht; exact sub_pos.2 (mem_Ioi.1 ht)
    have hlog_denom : Tendsto (fun t : ℝ => -Real.log (t - π/4)) (𝓝[>] (π/4)) atTop :=
      tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub)
    exact him_s.div_atTop hlog_denom
  have hcomb : Tendsto (fun t : ℝ =>
      (-(π / 2) * (Nf (-(s t : ℝ) * I)).im) /
        (((Nf (-(s t : ℝ) * I)).re / (-Real.log (t - π/4))) ^ 2 +
          ((Nf (-(s t : ℝ) * I)).im / (-Real.log (t - π/4))) ^ 2))
      (𝓝[>] (π/4)) (𝓝 (-(π ^ 2 / 2))) := by
    have hnum := him_s.const_mul (-(π / 2))
    have hden := (hx_div.pow 2).add (hy_div.pow 2)
    have hq : Tendsto (fun t : ℝ =>
        (-(π / 2) * (Nf (-(s t : ℝ) * I)).im) /
          (((Nf (-(s t : ℝ) * I)).re / (-Real.log (t - π/4))) ^ 2 +
            ((Nf (-(s t : ℝ) * I)).im / (-Real.log (t - π/4))) ^ 2))
        (𝓝[>] (π/4)) (𝓝 ((-(π / 2) * π) / (1 ^ 2 + 0 ^ 2))) :=
      hnum.div hden (by norm_num)
    have hlim_eq : (-(π / 2) * π) / (1 ^ 2 + 0 ^ 2) = -(π ^ 2 / 2) := by ring
    rwa [hlim_eq] at hq
  refine hcomb.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show π/4 < 4/5 by linarith [Real.pi_lt_d2])] with t ht
  have hcos : Real.cos (2 * t) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [ht.1]) (by linarith [ht.2, Real.pi_gt_three])
  have hcos_c : Complex.cos (2 * (t : ℂ)) = -((-Real.cos (2 * t) : ℝ) : ℂ) := by
    push_cast; simp
  have hcos_ne : Complex.cos (2 * (t : ℂ)) ≠ 0 := by
    intro h; rw [hcos_c, neg_eq_zero, ofReal_eq_zero] at h; linarith
  have hwf : wf (Complex.cos (2 * (t : ℂ))) = (-(s t : ℝ) : ℂ) * I := by
    rw [hcos_c, wf_neg_real (-Real.cos (2 * t)) (by linarith)]; push_cast; rfl
  have hGt : Gt (t : ℂ) = ((π / 2 : ℝ) : ℂ) / Nf (-(s t : ℝ) * I) := by
    rw [Gt, if_neg hcos_ne, hwf]
  have ht0 : 0 < t - π/4 := sub_pos.2 ht.1
  have ht1 : t - π/4 < 1 := by linarith [ht.2, Real.pi_gt_three]
  have hlog_ne : Real.log (t - π/4) ≠ 0 := (Real.log_neg ht0 ht1).ne
  set z := Nf (-(s t : ℝ) * I)
  have hz_im_eq : (Gt (t : ℂ)).im = -(π / 2) * z.im / (z.re ^ 2 + z.im ^ 2) := by
    rw [hGt, div_im, ofReal_re, ofReal_im, Complex.normSq_apply]
    ring
  rw [hz_im_eq]
  field_simp [hlog_ne]

private theorem hO_im_asymp :
    Tendsto (fun t : ℝ => (Real.log (t - π/4)) ^ 2 * (hO t).im) (𝓝[>] (π/4)) (𝓝 (-(π ^ 2 / 2))) := by
  have hsin : Tendsto (fun t : ℝ => Real.sin (2 * t)) (𝓝[>] (π/4)) (𝓝 1) := by
    have hc : Continuous fun t : ℝ => Real.sin (2 * t) := by fun_prop
    have h0 : Real.sin (2 * (π/4)) = 1 := by rw [show 2 * (π/4) = π/2 by ring, Real.sin_pi_div_two]
    rw [← h0]
    exact (hc.tendsto (π/4)).mono_left nhdsWithin_le_nhds
  have hprod := hsin.mul Gt_im_asymp
  simp only [one_mul] at hprod
  refine hprod.congr fun t => ?_
  rw [hO_real]; ring

-- ============================================================
-- Lemma B: Laplace-type asymptotic transfer for (log(t-R))^-2
-- ============================================================

private theorem inv_one_add_le_exp_neg_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 + x)⁻¹ ≤ Real.exp (-x / 2) := by
  have h1 : 1 - x / (1 + x) = (1 + x)⁻¹ := by
    field_simp [show 1 + x ≠ 0 by linarith]; ring
  have h2 : 1 - x / (1 + x) ≤ Real.exp (-x / (1 + x)) := by
    have hle := Real.add_one_le_exp (-x / (1 + x))
    have hneg : -x / (1 + x) + 1 = 1 - x / (1 + x) := by ring
    linarith
  have h3 : -x / (1 + x) ≤ -x / 2 := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hx0 (by linarith) (by linarith)
  exact h1 ▸ h2.trans (Real.exp_le_exp.2 h3)

private theorem tendsto_mul_log_sq_pow_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun m : ℕ => (m : ℝ) * (Real.log m) ^ 2 * r ^ (2 * m + 1)) atTop (𝓝 0) := by
  have hr2 : 1 < (r ^ 2)⁻¹ := one_lt_inv_iff₀.2 ⟨sq_pos_of_pos hr0, by nlinarith⟩
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt 3 hr2).const_mul r
  simp only [mul_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards with m; positivity
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hlog_le : 0 ≤ Real.log (m : ℝ) ∧ Real.log (m : ℝ) ≤ m :=
      ⟨Real.log_nonneg (by exact_mod_cast hm), (Real.log_le_sub_one_of_pos hm_pos).trans (by linarith)⟩
    have hpow : r ^ (2 * m + 1) = r * ((r ^ 2)⁻¹ ^ m)⁻¹ := by
      rw [pow_succ, pow_mul, inv_pow, inv_inv]; ring
    rw [hpow, div_eq_mul_inv]
    have hsq : (Real.log (m : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith
    have : (m : ℝ) * (Real.log m) ^ 2 ≤ (m : ℝ) ^ 3 := by nlinarith
    have hnn : 0 ≤ r * ((r ^ 2)⁻¹ ^ m)⁻¹ := by positivity
    nlinarith

private theorem tendsto_inv_one_add_pow_exp (y : ℝ) (hy : 0 < y) :
    Tendsto (fun m : ℕ => ((1 + y / (2 * (m : ℝ) + 1))⁻¹) ^ (2 * m + 2)) atTop (𝓝 (Real.exp (-y))) := by
  have hd : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
  have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hd
  have hx : Tendsto (fun m : ℕ => y / (2 * (m : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · exact tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds)
    · filter_upwards with m
      exact div_ne_zero hy.ne' (by positivity)
  have hlog_ratio : Tendsto (fun m : ℕ => Real.log (1 + y / (2 * (m : ℝ) + 1)) / (y / (2 * (m : ℝ) + 1)))
      atTop (𝓝 1) := by
    have := hslope.comp hx
    refine this.congr fun m => ?_
    simp [smul_eq_mul, div_eq_inv_mul]
  have hfrac : Tendsto (fun m : ℕ => ((2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 1))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ => (1 : ℝ) + 1 / (2 * (m : ℝ) + 1)) atTop (𝓝 1) := by
      have hd1 : Tendsto (fun m : ℕ => (1 : ℝ) / (2 * (m : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
            (tendsto_const_nhds (x := (1 : ℝ))))
      simpa using hd1.const_add (1 : ℝ)
    refine h1.congr fun m => ?_
    field_simp [show 2 * (m : ℝ) + 1 ≠ 0 by positivity]; ring
  have hexp_arg : Tendsto (fun m : ℕ => -((2 * (m : ℝ) + 2) * Real.log (1 + y / (2 * (m : ℝ) + 1))))
      atTop (𝓝 (-y)) := by
    have hprod := (hfrac.mul hlog_ratio).const_mul (-y)
    simp only [mul_one] at hprod
    refine hprod.congr fun m => ?_
    have hN : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hN, hy.ne']
  have hce := (Real.continuous_exp.tendsto _).comp hexp_arg
  refine hce.congr fun m => ?_
  dsimp only [Function.comp_apply]
  have hpos : 0 < 1 + y / (2 * (m : ℝ) + 1) := by positivity
  rw [Real.exp_neg, show (2 * (m : ℝ) + 2) = ((2 * m + 2 : ℕ) : ℝ) by push_cast; ring,
    Real.exp_nat_mul, Real.exp_log hpos, inv_pow]

private theorem log_laplace_base (R δ : ℝ) (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    Tendsto (fun m : ℕ =>
      R ^ (2 * m + 1) * (m : ℝ) * (Real.log m) ^ 2 *
        ∫ t in R..(R + δ), ((Real.log (t - R)) ^ 2)⁻¹ / t ^ (2 * m + 2))
      atTop (𝓝 (1 / 2)) := by
  let g_m : ℕ → ℝ → ℝ := fun m y =>
    ((Real.log m) / Real.log (R * y / (2 * (m : ℝ) + 1))) ^ 2 *
      ((1 + y / (2 * (m : ℝ) + 1))⁻¹) ^ (2 * m + 2)
  let F_m : ℕ → ℝ → ℝ := fun m y =>
    if y ≤ √(2 * (m : ℝ) + 1) then g_m m y else 0
  have hsub : ∀ m : ℕ, 2 ≤ m →
      R ^ (2 * m + 1) * (m : ℝ) * (Real.log m) ^ 2 *
        ∫ t in R..(R + δ), ((Real.log (t - R)) ^ 2)⁻¹ / t ^ (2 * m + 2) =
      ((m : ℝ) / (2 * (m : ℝ) + 1)) *
        ∫ y in (0 : ℝ)..((2 * (m : ℝ) + 1) * δ / R), g_m m y := by
    intro m hm
    set N : ℝ := 2 * (m : ℝ) + 1
    have hN : 0 < N := by positivity
    have hRN : R / N ≠ 0 := div_ne_zero hR.ne' hN.ne'
    have hch := intervalIntegral.integral_comp_add_mul (a := (0 : ℝ)) (b := N * δ / R)
      (f := fun t => ((Real.log (t - R)) ^ 2)⁻¹ / t ^ (2 * m + 2)) hRN R
    have he1 : R + R / N * 0 = R := by ring
    have he2 : R + R / N * (N * δ / R) = R + δ := by field_simp [hR.ne', hN.ne']
    rw [he1, he2, smul_eq_mul] at hch
    have hint : ∫ t in R..(R + δ), ((Real.log (t - R)) ^ 2)⁻¹ / t ^ (2 * m + 2) =
        (R / N) * ∫ y in (0 : ℝ)..(N * δ / R),
          ((Real.log (R * y / N)) ^ 2)⁻¹ / (R * (1 + y / N)) ^ (2 * m + 2) := by
      have := congrArg (fun v => (R / N) * v) hch
      rw [← mul_assoc, mul_inv_cancel₀ hRN, one_mul] at this
      rw [← this]
      congr 1
      refine intervalIntegral.integral_congr fun y _ => ?_
      have e1 : R + R / N * y - R = R * y / N := by ring
      have e2 : R + R / N * y = R * (1 + y / N) := by ring
      rw [e1, e2]
    have hfac : R ^ (2 * m + 1) * (m : ℝ) * (Real.log m) ^ 2 * (R / N) =
        ((m : ℝ) / N) * ((Real.log m) ^ 2 * R ^ (2 * m + 2)) := by
      rw [pow_succ]; ring
    rw [hint, ← mul_assoc, hfac, mul_assoc, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun y _ => ?_
    dsimp only [g_m, N]
    rw [mul_pow, inv_pow, div_pow]
    field_simp [hR.ne']
  -- Main integral on (0, √N] tends to 1 via Dominated Convergence
  have hmain_lim : Tendsto (fun m : ℕ => ∫ y in Ioi (0 : ℝ), F_m m y) atTop (𝓝 1) := by
    rw [← integral_exp_neg_Ioi_zero]
    have hN_atTop : Tendsto (fun m : ℕ => (2 * (m : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds
    have hsqrtN_atTop : Tendsto (fun m : ℕ => √(2 * (m : ℝ) + 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hN_atTop
    have hev_log : ∀ᶠ m : ℕ in atTop,
        2 ≤ m ∧ R / √(2 * (m : ℝ) + 1) ≤ 1 / 2 ∧
        Real.log R ≤ (1 / 6) * Real.log (2 * (m : ℝ) + 1) := by
      have h1 : ∀ᶠ m : ℕ in atTop, R / √(2 * (m : ℝ) + 1) ≤ 1 / 2 :=
        (tendsto_const_nhds.div_atTop hsqrtN_atTop).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1/2))
      have h2 : ∀ᶠ m : ℕ in atTop, Real.log R ≤ (1 / 6) * Real.log (2 * (m : ℝ) + 1) :=
        ((Real.tendsto_log_atTop.comp hN_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 1/6)).eventually_ge_atTop (Real.log R)
      exact (eventually_ge_atTop 2).and (h1.and h2)
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun y => (9 : ℝ) * Real.exp (-y / 2)) ?_ ?_ ?_ ?_
    · filter_upwards [hev_log] with m hm
      set N : ℝ := 2 * (m : ℝ) + 1
      have hcont_g : ContinuousOn (g_m m) (Ioc 0 (√N)) := by
        intro y hy
        have hy0 : 0 < y := hy.1
        have hpos : 0 < R * y / N := by positivity
        have hlt : R * y / N < 1 := by
          have hyN : y / N ≤ 1 / √N := by
            rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.2 (by positivity))]
            calc y * √N ≤ √N * √N := by gcongr; exact hy.2
              _ = N := Real.mul_self_sqrt (by positivity)
              _ = 1 * N := by ring
          have h1 : R * y / N = R * (y / N) := by ring
          have h2 : R * (y / N) ≤ R / √N := by
            rw [show R / √N = R * (1 / √N) by ring]
            exact mul_le_mul_of_nonneg_left hyN hR.le
          linarith [hm.2.1]
        have hlog_ne : Real.log (R * y / N) ≠ 0 := (Real.log_neg hpos hlt).ne
        have h1 : ContinuousAt (fun z : ℝ => R * z / N) y := by fun_prop
        have h2 : ContinuousAt (fun z : ℝ => Real.log (R * z / N)) y :=
          (Real.continuousAt_log hpos.ne').comp (f := fun z : ℝ => R * z / N) h1
        have h3 : ContinuousAt (fun z : ℝ => ((Real.log m) / Real.log (R * z / N)) ^ 2) y :=
          (continuousAt_const.div h2 hlog_ne).pow 2
        have h4 : ContinuousAt (fun z : ℝ => ((1 + z / N)⁻¹) ^ (2 * m + 2)) y := by
          have hpos2 : 1 + y / N ≠ 0 := by positivity
          exact ((by fun_prop : ContinuousAt (fun z : ℝ => 1 + z / N) y).inv₀ hpos2).pow _
        exact (h3.mul h4).continuousWithinAt
      have heq_ind : Set.EqOn (F_m m) (Set.indicator (Ioc 0 (√N)) (g_m m)) (Ioi 0) := by
        intro y hy
        have hy0 : 0 < y := mem_Ioi.1 hy
        simp only [F_m, Set.indicator, mem_Ioc, hy0, true_and, N]
      refine AEStronglyMeasurable.congr ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => (heq_ind hy).symm)
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.2 Ioc_subset_Ioi_self]
      exact hcont_g.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [hev_log] with m hm
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := mem_Ioi.1 hy
      set N : ℝ := 2 * (m : ℝ) + 1
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hN1 : 1 ≤ N := by linarith
      have hNpos : 0 < N := by positivity
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
      simp only [F_m]
      split_ifs with hyle
      · have hyN_le1 : y / N ≤ 1 := by
          have hsq : √N ≤ N := by
            rw [Real.sqrt_le_left hNpos.le]; nlinarith
          exact (div_le_one hNpos).2 (hyle.trans hsq)
        have hexp : ((1 + y / N)⁻¹) ^ (2 * m + 2) ≤ Real.exp (-y / 2) := by
          have h1 := inv_one_add_le_exp_neg_half (by positivity) hyN_le1
          calc ((1 + y / N)⁻¹) ^ (2 * m + 2)
              ≤ (Real.exp (-(y / N) / 2)) ^ (2 * m + 2) := pow_le_pow_left₀ (by positivity) h1 _
            _ = Real.exp (((2 * m + 2 : ℕ) : ℝ) * (-(y / N) / 2)) := by rw [← Real.exp_nat_mul]
            _ ≤ Real.exp (-y / 2) := by
              apply Real.exp_le_exp.2
              have : ((2 * m + 2 : ℕ) : ℝ) = N + 1 := by push_cast; ring
              rw [this]
              have : 0 ≤ y / (2 * N) := by positivity
              have e : (N + 1) * (-(y / N) / 2) = -y / 2 - y / (2 * N) := by field_simp [hNpos.ne']; ring
              linarith
        have hRyN_pos : 0 < R * y / N := by positivity
        have hRyN_le : R * y / N ≤ R / √N := by
          rw [div_le_div_iff₀ hNpos (Real.sqrt_pos.2 hNpos)]
          calc R * y * √N ≤ R * √N * √N := by gcongr
            _ = R * (√N * √N) := by ring
            _ = R * N := by rw [Real.mul_self_sqrt hNpos.le]
        have hlog_ub : Real.log (R * y / N) ≤ -(1 / 3) * Real.log N := by
          have h1 : Real.log (R * y / N) ≤ Real.log (R / √N) := Real.log_le_log hRyN_pos hRyN_le
          rw [Real.log_div hR.ne' (Real.sqrt_pos.2 hNpos).ne', Real.log_sqrt hNpos.le] at h1
          linarith [hm.2.2]
        have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith)
        have hlogm_le : Real.log (m : ℝ) ≤ Real.log N := Real.log_le_log hm_pos (by linarith)
        have hratio : ((Real.log m) / Real.log (R * y / N)) ^ 2 ≤ 9 := by
          have habs : (1 / 3) * Real.log m ≤ -Real.log (R * y / N) := by linarith
          have hden : 0 < -Real.log (R * y / N) := by linarith
          have hq : Real.log m / (-Real.log (R * y / N)) ≤ 3 := by
            rw [div_le_iff₀ hden]; linarith
          have hq_nn : 0 ≤ Real.log m / (-Real.log (R * y / N)) := div_nonneg hlogm_nn hden.le
          calc (Real.log m / Real.log (R * y / N)) ^ 2
              = (Real.log m / (-Real.log (R * y / N))) ^ 2 := by rw [div_neg, neg_sq]
            _ ≤ 3 ^ 2 := pow_le_pow_left₀ hq_nn hq 2
            _ = 9 := by norm_num
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul hratio hexp (by positivity) (by norm_num)
      · rw [norm_zero]; positivity
    · have := integrableOn_exp_mul_Ioi (a := (-1 / 2 : ℝ)) (by norm_num) 0
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this.const_mul (9 : ℝ)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hlog_ratio : Tendsto (fun m : ℕ => ((Real.log m) / Real.log (R * y / (2 * (m : ℝ) + 1))) ^ 2)
          atTop (𝓝 1) := by
        have h1 : Tendsto (fun m : ℕ => Real.log (R * y / (2 * (m : ℝ) + 1)) / Real.log m) atTop (𝓝 (-1)) := by
          have hlog_m : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
            Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
          have hconst : Tendsto (fun m : ℕ => Real.log (R * y) / Real.log m) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop hlog_m
          have hratio2 : Tendsto (fun m : ℕ => Real.log ((2 * (m : ℝ) + 1) / m) / Real.log m) atTop (𝓝 0) := by
            have h2 : Tendsto (fun m : ℕ => (2 * (m : ℝ) + 1) / m) atTop (𝓝 2) := by
              have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
                (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
              have : Tendsto (fun m : ℕ => (2 : ℝ) + 1 / (m : ℝ)) atTop (𝓝 2) := by
                simpa using hinv.const_add (2 : ℝ)
              refine this.congr' ?_
              filter_upwards [eventually_ge_atTop 1] with m hm
              have hm0 : (m : ℝ) ≠ 0 := by positivity
              field_simp [hm0]
            exact ((Real.continuousAt_log (by norm_num)).tendsto.comp h2).div_atTop hlog_m
          have hcomb : Tendsto (fun m : ℕ => Real.log (R * y) / Real.log m - 1 - Real.log ((2 * (m : ℝ) + 1) / m) / Real.log m)
              atTop (𝓝 (-1)) := by
            simpa using (hconst.sub tendsto_const_nhds).sub hratio2
          refine hcomb.congr' ?_
          filter_upwards [eventually_ge_atTop 2] with m hm
          have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
          have hlog0 : Real.log (m : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < m by omega))).ne'
          rw [Real.log_div (mul_pos hR hy).ne' (by positivity),
            Real.log_div (by positivity) hm0.ne']
          field_simp [hlog0]
          ring
        have h2 := (h1.inv₀ (by norm_num)).pow 2
        simpa using h2.congr fun m => by rw [inv_div]
      have hprod := hlog_ratio.mul (tendsto_inv_one_add_pow_exp y hy)
      simp only [one_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [hsqrtN_atTop.eventually_ge_atTop y] with m hm
      simp only [F_m, if_pos hm, g_m]
  -- Tail integral on (√N, N*δ/R] tends to 0
  have htail_lim : Tendsto (fun m : ℕ =>
      ∫ y in (√(2 * (m : ℝ) + 1))..((2 * (m : ℝ) + 1) * δ / R), g_m m y) atTop (𝓝 0) := by
    have hN_atTop : Tendsto (fun m : ℕ => (2 * (m : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds
    have hsqrtN_atTop : Tendsto (fun m : ℕ => √(2 * (m : ℝ) + 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hN_atTop
    have hbd_lim : Tendsto (fun m : ℕ =>
        ((2 * (m : ℝ) + 1) * δ / R) * (Real.log m / Real.log 2) ^ 2 * Real.exp (-√(2 * (m : ℝ) + 1) / 2))
        atTop (𝓝 0) := by
      have hzero : Tendsto (fun m : ℕ =>
          ((δ / R) / (Real.log 2) ^ 2 * 16 ^ 8) / (2 * (m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hN_atTop
      refine squeeze_zero' ?_ ?_ hzero
      · filter_upwards with m; positivity
      · filter_upwards [eventually_ge_atTop 2] with m hm
        set N : ℝ := 2 * (m : ℝ) + 1
        have hNpos : 0 < N := by positivity
        have hlogm : 0 ≤ Real.log (m : ℝ) ∧ Real.log (m : ℝ) ≤ N := by
          have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
          exact ⟨Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega)),
            (Real.log_le_sub_one_of_pos hm_pos).trans (by linarith)⟩
        have hexp_lb : (√N / 16) ^ 8 ≤ Real.exp (√N / 2) := by
          have h1 : √N / 16 ≤ √N / 16 + 1 := by linarith
          have h2 : √N / 16 + 1 ≤ Real.exp (√N / 16) := Real.add_one_le_exp _
          calc (√N / 16) ^ 8 ≤ (Real.exp (√N / 16)) ^ 8 :=
                pow_le_pow_left₀ (by positivity) (h1.trans h2) 8
            _ = Real.exp ((8 : ℕ) * (√N / 16)) := by rw [← Real.exp_nat_mul]
            _ = Real.exp (√N / 2) := by congr 1; push_cast; ring
        have hpow8 : (√N / 16) ^ 8 = N ^ 4 / 16 ^ 8 := by
          rw [div_pow, show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, Real.sq_sqrt hNpos.le]
        have hexp_ub : Real.exp (-√N / 2) ≤ 16 ^ 8 / N ^ 4 := by
          rw [neg_div, Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
          have h3 : N ^ 4 / 16 ^ 8 ≤ Real.exp (√N / 2) := hpow8 ▸ hexp_lb
          have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 16 ^ 8 by positivity)
          rw [div_mul_cancel₀ _ (by positivity)] at h4
          linarith
        have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        calc (N * δ / R) * (Real.log m / Real.log 2) ^ 2 * Real.exp (-√N / 2)
            ≤ (N * δ / R) * (N / Real.log 2) ^ 2 * (16 ^ 8 / N ^ 4) := by
              gcongr; exact hlogm.2
          _ = ((δ / R) / (Real.log 2) ^ 2 * 16 ^ 8) / N := by
              field_simp [hR.ne', hNpos.ne', hlog2.ne']
    refine squeeze_zero_norm' ?_ hbd_lim
    have hev_ord : ∀ᶠ m : ℕ in atTop, 2 ≤ m ∧ √(2 * (m : ℝ) + 1) ≤ (2 * (m : ℝ) + 1) * δ / R := by
      have h1 : ∀ᶠ m : ℕ in atTop, R / δ ≤ √(2 * (m : ℝ) + 1) :=
        hsqrtN_atTop.eventually_ge_atTop (R / δ)
      refine (eventually_ge_atTop 2).and ?_
      filter_upwards [h1] with m hm
      have hNpos : 0 < 2 * (m : ℝ) + 1 := by positivity
      rw [le_div_iff₀ hR]
      calc √(2 * (m : ℝ) + 1) * R = (R / δ) * (√(2 * (m : ℝ) + 1) * δ) := by field_simp [hδ0.ne']
        _ ≤ √(2 * (m : ℝ) + 1) * (√(2 * (m : ℝ) + 1) * δ) := by gcongr
        _ = (√(2 * (m : ℝ) + 1) * √(2 * (m : ℝ) + 1)) * δ := by ring
        _ = (2 * (m : ℝ) + 1) * δ := by rw [Real.mul_self_sqrt hNpos.le]
    filter_upwards [hev_ord] with m hm
    set N : ℝ := 2 * (m : ℝ) + 1
    have hNpos : 0 < N := by positivity
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := √N) (b := N * δ / R)
      (C := (Real.log m / Real.log 2) ^ 2 * Real.exp (-√N / 2)) (f := g_m m) fun y hy => by
        rw [uIoc_of_le hm.2] at hy
        have hy0 : 0 < y := lt_trans (Real.sqrt_pos.2 hNpos) hy.1
        have hRyN_pos : 0 < R * y / N := by positivity
        have hRyN_le : R * y / N ≤ 1 / 2 := by
          have : R * y / N ≤ δ := by
            rw [div_le_iff₀ hNpos]
            have := (le_div_iff₀ hR).1 hy.2; linarith
          linarith
        have hlog_le : Real.log (R * y / N) ≤ -Real.log 2 := by
          have := Real.log_le_log hRyN_pos hRyN_le
          rwa [one_div, Real.log_inv] at this
        have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
        have hratio : (Real.log m / Real.log (R * y / N)) ^ 2 ≤ (Real.log m / Real.log 2) ^ 2 := by
          rw [show (Real.log m / Real.log (R * y / N)) ^ 2 = (Real.log m / (-Real.log (R * y / N))) ^ 2 by
            rw [div_neg, neg_sq]]
          apply pow_le_pow_left₀ (div_nonneg hlogm_nn (by linarith))
          exact div_le_div_of_nonneg_left hlogm_nn hlog2 (by linarith)
        have h1N_le1 : 1 / √N ≤ 1 := by
          have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          rw [div_le_one (Real.sqrt_pos.2 hNpos)]
          exact Real.one_le_sqrt.2 (by linarith)
        have hyN_ge : 1 / √N ≤ y / N := by
          rw [div_le_div_iff₀ (Real.sqrt_pos.2 hNpos) hNpos]
          calc 1 * N = √N * √N := by rw [one_mul, Real.mul_self_sqrt hNpos.le]
            _ ≤ y * √N := by gcongr; exact hy.1.le
        have hexp : ((1 + y / N)⁻¹) ^ (2 * m + 2) ≤ Real.exp (-√N / 2) := by
          have hstep1 : (1 + y / N)⁻¹ ≤ (1 + 1 / √N)⁻¹ :=
            inv_anti₀ (by positivity) (by linarith)
          have hstep2 : (1 + 1 / √N)⁻¹ ≤ Real.exp (-(1 / √N) / 2) :=
            inv_one_add_le_exp_neg_half (by positivity) h1N_le1
          calc ((1 + y / N)⁻¹) ^ (2 * m + 2)
              ≤ (Real.exp (-(1 / √N) / 2)) ^ (2 * m + 2) := pow_le_pow_left₀ (by positivity) (hstep1.trans hstep2) _
            _ = Real.exp (((2 * m + 2 : ℕ) : ℝ) * (-(1 / √N) / 2)) := by rw [← Real.exp_nat_mul]
            _ ≤ Real.exp (-√N / 2) := by
              apply Real.exp_le_exp.2
              have : ((2 * m + 2 : ℕ) : ℝ) = N + 1 := by push_cast; ring
              rw [this]
              have hNsq : N / √N = √N := Real.div_sqrt
              have e : (N + 1) * (-(1 / √N) / 2) = -(N / √N) / 2 - 1 / (2 * √N) := by ring
              rw [e, hNsq]
              linarith [show (0 : ℝ) ≤ 1 / (2 * √N) by positivity]
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul hratio hexp (by positivity) (by positivity)
    refine hle.trans ?_
    rw [abs_of_nonneg (sub_nonneg.2 hm.2)]
    have hsub_le : N * δ / R - √N ≤ N * δ / R := by linarith [Real.sqrt_nonneg N]
    calc (Real.log m / Real.log 2) ^ 2 * Real.exp (-√N / 2) * (N * δ / R - √N)
        ≤ (Real.log m / Real.log 2) ^ 2 * Real.exp (-√N / 2) * (N * δ / R) := by gcongr
      _ = (N * δ / R) * (Real.log m / Real.log 2) ^ 2 * Real.exp (-√N / 2) := by ring
  -- Combine main + tail and multiply by m / (2m+1) -> 1/2
  have hm_frac : Tendsto (fun m : ℕ => (m : ℝ) / (2 * (m : ℝ) + 1)) atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / (2 + 1 / (m : ℝ))) atTop (𝓝 (1 / 2)) := by
      have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
      have hden : Tendsto (fun m : ℕ => (2 : ℝ) + 1 / (m : ℝ)) atTop (𝓝 2) := by
        simpa using hinv.const_add (2 : ℝ)
      exact tendsto_const_nhds.div hden (by norm_num)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    field_simp [hm0]
  have hsum := hm_frac.mul (hmain_lim.add htail_lim)
  simp only [add_zero, mul_one] at hsum
  refine hsum.congr' ?_
  have hN_atTop : Tendsto (fun m : ℕ => (2 * (m : ℝ) + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds
  have hsqrtN_atTop : Tendsto (fun m : ℕ => √(2 * (m : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hN_atTop
  have hev : ∀ᶠ m : ℕ in atTop, 2 ≤ m ∧ √(2 * (m : ℝ) + 1) ≤ (2 * (m : ℝ) + 1) * δ / R := by
    have h1 : ∀ᶠ m : ℕ in atTop, R / δ ≤ √(2 * (m : ℝ) + 1) :=
      hsqrtN_atTop.eventually_ge_atTop (R / δ)
    refine (eventually_ge_atTop 2).and ?_
    filter_upwards [h1] with m hm
    have hNpos : 0 < 2 * (m : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hR]
    calc √(2 * (m : ℝ) + 1) * R = (R / δ) * (√(2 * (m : ℝ) + 1) * δ) := by field_simp [hδ0.ne']
      _ ≤ √(2 * (m : ℝ) + 1) * (√(2 * (m : ℝ) + 1) * δ) := by gcongr
      _ = (√(2 * (m : ℝ) + 1) * √(2 * (m : ℝ) + 1)) * δ := by ring
      _ = (2 * (m : ℝ) + 1) * δ := by rw [Real.mul_self_sqrt hNpos.le]
  filter_upwards [hev] with m hm
  rw [hsub m hm.1]
  congr 1
  set N : ℝ := 2 * (m : ℝ) + 1
  have hNpos : 0 < N := by positivity
  have hcont_g : ContinuousOn (g_m m) (Ioc 0 (N * δ / R)) := by
    intro y hy
    have hy0 : 0 < y := hy.1
    have hpos : 0 < R * y / N := by positivity
    have hlt : R * y / N < 1 := by
      have : R * y / N ≤ δ := by
        rw [div_le_iff₀ hNpos]
        have := (le_div_iff₀ hR).1 hy.2; linarith
      linarith
    have hlog_ne : Real.log (R * y / N) ≠ 0 := (Real.log_neg hpos hlt).ne
    have h1 : ContinuousAt (fun z : ℝ => R * z / N) y := by fun_prop
    have h2 : ContinuousAt (fun z : ℝ => Real.log (R * z / N)) y :=
      (Real.continuousAt_log hpos.ne').comp (f := fun z : ℝ => R * z / N) h1
    have h3 : ContinuousAt (fun z : ℝ => ((Real.log m) / Real.log (R * z / N)) ^ 2) y :=
      (continuousAt_const.div h2 hlog_ne).pow 2
    have h4 : ContinuousAt (fun z : ℝ => ((1 + z / N)⁻¹) ^ (2 * m + 2)) y := by
      have hpos2 : 1 + y / N ≠ 0 := by positivity
      exact ((by fun_prop : ContinuousAt (fun z : ℝ => 1 + z / N) y).inv₀ hpos2).pow _
    exact (h3.mul h4).continuousWithinAt
  have hbd_g : ∀ y ∈ Ioc (0 : ℝ) (N * δ / R), ‖g_m m y‖ ≤ (Real.log m / Real.log 2) ^ 2 := by
    intro y hy
    have hy0 : 0 < y := hy.1
    have hpos : 0 < R * y / N := by positivity
    have hle : R * y / N ≤ 1 / 2 := by
      have : R * y / N ≤ δ := by
        rw [div_le_iff₀ hNpos]
        have := (le_div_iff₀ hR).1 hy.2; linarith
      linarith
    have hlog_le : Real.log (R * y / N) ≤ -Real.log 2 := by
      have := Real.log_le_log hpos hle
      rwa [one_div, Real.log_inv] at this
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
    have hratio : (Real.log m / Real.log (R * y / N)) ^ 2 ≤ (Real.log m / Real.log 2) ^ 2 := by
      rw [show (Real.log m / Real.log (R * y / N)) ^ 2 = (Real.log m / (-Real.log (R * y / N))) ^ 2 by
        rw [div_neg, neg_sq]]
      apply pow_le_pow_left₀ (div_nonneg hlogm_nn (by linarith))
      exact div_le_div_of_nonneg_left hlogm_nn hlog2 (by linarith)
    have hpow : ((1 + y / N)⁻¹) ^ (2 * m + 2) ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith [show 0 ≤ y / N by positivity]))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc g_m m y ≤ (Real.log m / Real.log 2) ^ 2 * 1 := mul_le_mul hratio hpow (by positivity) (by positivity)
      _ = (Real.log m / Real.log 2) ^ 2 := mul_one _
  have hint_full : IntegrableOn (g_m m) (Ioc 0 (N * δ / R)) := by
    refine Integrable.mono' (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => (Real.log m / Real.log 2) ^ 2) (Ioc 0 (N * δ / R)) volume)
      (hcont_g.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hbd_g y hy
  have hint_l : IntervalIntegrable (g_m m) volume 0 (√N) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (Real.sqrt_nonneg N)).2
      (hint_full.mono_set (Ioc_subset_Ioc_right hm.2))
  have hint_r : IntervalIntegrable (g_m m) volume (√N) (N * δ / R) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hm.2).2
      (hint_full.mono_set (Ioc_subset_Ioc_left (Real.sqrt_nonneg N)))
  have hmain_eq : ∫ y in Ioi (0 : ℝ), F_m m y = ∫ y in (0 : ℝ)..(√N), g_m m y := by
    rw [intervalIntegral.integral_of_le (Real.sqrt_nonneg N)]
    have hset : ∫ y in Ioi (0 : ℝ), F_m m y = ∫ y in Ioi (0 : ℝ), Set.indicator (Ioc 0 (√N)) (g_m m) y := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      have hy0 : 0 < y := mem_Ioi.1 hy
      simp only [F_m, Set.indicator, mem_Ioc, hy0, true_and, N]
    rw [hset, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 Ioc_subset_Ioi_self]
  rw [hmain_eq, intervalIntegral.integral_add_adjacent_intervals hint_l hint_r]

private theorem laplace_log_transfer (g : ℝ → ℝ) (R b L : ℝ) (hR : 0 < R) (hRb : R < b)
    (hcont : ContinuousOn g (Icc R b))
    (hasymp : Tendsto (fun t : ℝ => (Real.log (t - R)) ^ 2 * g t) (𝓝[>] R) (𝓝 L)) :
    Tendsto (fun m : ℕ =>
      R ^ (2 * m + 1) * (m : ℝ) * (Real.log m) ^ 2 * ∫ t in R..b, g t / t ^ (2 * m + 2))
      atTop (𝓝 (L / 2)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < ε / 4 := by linarith
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.tendsto_nhdsWithin_nhds.1 hasymp (ε / 4) hε'
  set δ := min (min (δ₀ / 2) (1 / 2)) ((b - R) / 2)
  have hδ0 : 0 < δ := by
    simp only [δ]; positivity
  have hδ1 : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_lt_δ0 : δ < δ₀ := by
    have : δ ≤ δ₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hRδ_lt_b : R + δ < b := by
    have : δ ≤ (b - R) / 2 := min_le_right _ _
    linarith
  have hbase := log_laplace_base R δ hR hδ0 hδ1
  have htail_r : R / (R + δ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have htail_lim := (tendsto_mul_log_sq_pow_zero (r := R / (R + δ)) (by positivity) htail_r).const_mul
    (max M 0 * (b - R) / (R + δ))
  simp only [mul_zero] at htail_lim
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hbase (min (1 / 4) (ε / (4 * (|L| + 1)))) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 htail_lim (ε / 4) hε'
  refine ⟨max N₁ N₂, fun m hm => ?_⟩
  set W : ℝ := R ^ (2 * m + 1) * (m : ℝ) * (Real.log m) ^ 2
  have hW : 0 ≤ W := by positivity
  have hcont_div : ContinuousOn (fun t : ℝ => g t / t ^ (2 * m + 2)) (Icc R b) :=
    hcont.div (by fun_prop) fun t ht => pow_ne_zero _ (by linarith [ht.1])
  have hi1 : IntervalIntegrable (fun t => g t / t ^ (2 * m + 2)) volume R (R + δ) :=
    (hcont_div.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right hRδ_lt_b.le)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t => g t / t ^ (2 * m + 2)) volume (R + δ) b :=
    (hcont_div.mono (by rw [uIcc_of_le hRδ_lt_b.le]; exact Icc_subset_Icc_left (by linarith))).intervalIntegrable
  have hsplit : ∫ t in R..b, g t / t ^ (2 * m + 2) =
      (∫ t in R..(R + δ), g t / t ^ (2 * m + 2)) + ∫ t in (R + δ)..b, g t / t ^ (2 * m + 2) :=
    (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  set I_base := ∫ t in R..(R + δ), ((Real.log (t - R)) ^ 2)⁻¹ / t ^ (2 * m + 2)
  have hi_base : IntegrableOn (fun t : ℝ => ((Real.log (t - R)) ^ 2)⁻¹ / t ^ (2 * m + 2)) (Ioc R (R + δ)) := by
    have hcont_b : ContinuousOn (fun t : ℝ => ((Real.log (t - R)) ^ 2)⁻¹ / t ^ (2 * m + 2)) (Ioc R (R + δ)) := by
      intro t ht
      have htR : 0 < t - R := sub_pos.2 ht.1
      have hlog_ne : Real.log (t - R) ≠ 0 := (Real.log_neg htR (by linarith [ht.2])).ne
      have h1 : ContinuousAt (fun x : ℝ => ((Real.log (x - R)) ^ 2)⁻¹) t :=
        (((Real.continuousAt_log htR.ne').comp (f := fun x : ℝ => x - R) (by fun_prop)).pow 2).inv₀ (pow_ne_zero 2 hlog_ne)
      exact (h1.div (continuousAt_id.pow (2 * m + 2))
        (pow_ne_zero _ (show id t ≠ 0 by simp only [id_eq]; linarith [ht.1]))).continuousWithinAt
    refine Integrable.mono'
      (integrableOn_const (by simp) : IntegrableOn (fun _ : ℝ => ((Real.log 2) ^ 2)⁻¹ / R ^ (2 * m + 2)) (Ioc R (R + δ)) volume)
      (hcont_b.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := lt_trans hR ht.1
    have htR : 0 < t - R := sub_pos.2 ht.1
    have hlog_le : Real.log (t - R) ≤ -Real.log 2 := by
      have := Real.log_le_log htR (show t - R ≤ 1 / 2 by linarith [ht.2])
      rwa [one_div, Real.log_inv] at this
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hsq : (Real.log 2) ^ 2 ≤ (Real.log (t - R)) ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_div₀ (by positivity) (inv_anti₀ (sq_pos_of_pos hlog2) hsq)
      (pow_pos hR _) (pow_le_pow_left₀ hR.le ht.1.le _)
  have hI_base_nn : 0 ≤ I_base :=
    intervalIntegral.integral_nonneg (by linarith) fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le hR ht.1
      positivity
  have hnear : |(∫ t in R..(R + δ), g t / t ^ (2 * m + 2)) - L * I_base| ≤ (ε / 4) * I_base := by
    have hi_base_int : IntervalIntegrable (fun t => ((Real.log (t - R)) ^ 2)⁻¹ / t ^ (2 * m + 2)) volume R (R + δ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2 hi_base
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 (hi_base_int.const_mul L),
      ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
      ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on ?_ (hi_base.const_mul (ε / 4)) measurableSet_Ioc fun t ht => ?_
    · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1
        (hi1.sub (hi_base_int.const_mul L))).norm
    · have ht0 : 0 < t := lt_trans hR ht.1
      have htR : 0 < t - R := sub_pos.2 ht.1
      have hdist : dist t R < δ₀ := by
        rw [Real.dist_eq, abs_of_pos htR]; linarith [ht.2]
      have hbound := hδ₀ ht.1 hdist
      rw [Real.dist_eq] at hbound
      have hlog_ne : Real.log (t - R) ≠ 0 := (Real.log_neg htR (by linarith [ht.2])).ne
      have hlog_sq_pos : 0 < (Real.log (t - R)) ^ 2 := sq_pos_of_ne_zero hlog_ne
      have hfac : g t / t ^ (2 * m + 2) - L * (((Real.log (t - R)) ^ 2)⁻¹ / t ^ (2 * m + 2)) =
          ((Real.log (t - R)) ^ 2 * g t - L) * (((Real.log (t - R)) ^ 2)⁻¹ / t ^ (2 * m + 2)) := by
        field_simp [hlog_ne]
      have hnn : 0 ≤ ((Real.log (t - R)) ^ 2)⁻¹ / t ^ (2 * m + 2) := by positivity
      rw [Real.norm_eq_abs, hfac, abs_mul, abs_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_right hbound.le hnn
  have htail_bd : |∫ t in (R + δ)..b, g t / t ^ (2 * m + 2)| ≤
      max M 0 * (b - R) / (R + δ) ^ (2 * m + 2) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := R + δ) (b := b)
      (C := max M 0 / (R + δ) ^ (2 * m + 2)) (f := fun t => g t / t ^ (2 * m + 2)) fun t ht => by
        rw [uIoc_of_le hRδ_lt_b.le] at ht
        have ht_pos : 0 < t := by linarith [ht.1, hR, hδ0]
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos ht_pos (2 * m + 2))]
        have hgt : |g t| ≤ max M 0 := (hM t ⟨by linarith [ht.1, hδ0], ht.2⟩).trans (le_max_left _ _)
        exact div_le_div₀ (le_max_right M 0) hgt (pow_pos (by linarith) _)
          (pow_le_pow_left₀ (by linarith) ht.1.le _)
    rw [Real.norm_eq_abs] at hle
    rw [abs_of_nonneg (show 0 ≤ b - (R + δ) by linarith)] at hle
    refine hle.trans ?_
    have : b - (R + δ) ≤ b - R := by linarith
    calc max M 0 / (R + δ) ^ (2 * m + 2) * (b - (R + δ))
        ≤ max M 0 / (R + δ) ^ (2 * m + 2) * (b - R) := by gcongr
      _ = max M 0 * (b - R) / (R + δ) ^ (2 * m + 2) := by ring
  have h1 := hN₁ m (le_trans (le_max_left _ _) hm)
  have h2 := hN₂ m (le_trans (le_max_right _ _) hm)
  rw [Real.dist_eq] at h1 h2 ⊢
  simp only [sub_zero] at h2
  have hbase_le : W * I_base ≤ 3 / 4 := by
    have : |W * I_base - 1 / 2| < 1 / 4 := lt_of_lt_of_le h1 (min_le_left _ _)
    linarith [(abs_lt.1 this).2]
  have hbase_err : |L| * |W * I_base - 1 / 2| < ε / 4 := by
    have h1' : |W * I_base - 1 / 2| < ε / (4 * (|L| + 1)) := lt_of_lt_of_le h1 (min_le_right _ _)
    calc |L| * |W * I_base - 1 / 2|
        < (|L| + 1) * (ε / (4 * (|L| + 1))) := by
          have : |L| * |W * I_base - 1 / 2| ≤ |L| * (ε / (4 * (|L| + 1))) :=
            mul_le_mul_of_nonneg_left h1'.le (abs_nonneg L)
          have : |L| * (ε / (4 * (|L| + 1))) < (|L| + 1) * (ε / (4 * (|L| + 1))) :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
          linarith
      _ = ε / 4 := by field_simp [show |L| + 1 ≠ 0 by positivity]
  have htail_err : W * |∫ t in (R + δ)..b, g t / t ^ (2 * m + 2)| < ε / 4 := by
    have h1' : W * (max M 0 * (b - R) / (R + δ) ^ (2 * m + 2)) =
        max M 0 * (b - R) / (R + δ) * ((m : ℝ) * (Real.log m) ^ 2 * (R / (R + δ)) ^ (2 * m + 1)) := by
      simp only [W, div_pow, pow_succ]; field_simp [show R + δ ≠ 0 by linarith]
    have h2' : max M 0 * (b - R) / (R + δ) * ((m : ℝ) * (Real.log m) ^ 2 * (R / (R + δ)) ^ (2 * m + 1)) < ε / 4 := by
      rwa [abs_of_nonneg (by positivity)] at h2
    calc W * |∫ t in (R + δ)..b, g t / t ^ (2 * m + 2)|
        ≤ W * (max M 0 * (b - R) / (R + δ) ^ (2 * m + 2)) := mul_le_mul_of_nonneg_left htail_bd hW
      _ < ε / 4 := h1' ▸ h2'
  have hdecomp : W * (∫ t in R..b, g t / t ^ (2 * m + 2)) - L / 2 =
      W * ((∫ t in R..(R + δ), g t / t ^ (2 * m + 2)) - L * I_base) +
      L * (W * I_base - 1 / 2) +
      W * (∫ t in (R + δ)..b, g t / t ^ (2 * m + 2)) := by
    rw [hsplit]; ring
  rw [hdecomp]
  have htri1 := abs_add_le (W * ((∫ t in R..(R + δ), g t / t ^ (2 * m + 2)) - L * I_base) + L * (W * I_base - 1 / 2))
    (W * (∫ t in (R + δ)..b, g t / t ^ (2 * m + 2)))
  have htri2 := abs_add_le (W * ((∫ t in R..(R + δ), g t / t ^ (2 * m + 2)) - L * I_base))
    (L * (W * I_base - 1 / 2))
  rw [abs_mul, abs_of_nonneg hW] at htri2
  rw [abs_mul, abs_of_nonneg hW] at htri1
  rw [abs_mul] at htri2
  have hnear_W : W * |(∫ t in R..(R + δ), g t / t ^ (2 * m + 2)) - L * I_base| ≤ (ε / 4) * (3 / 4) := by
    calc W * |(∫ t in R..(R + δ), g t / t ^ (2 * m + 2)) - L * I_base|
        ≤ W * ((ε / 4) * I_base) := mul_le_mul_of_nonneg_left hnear hW
      _ = (ε / 4) * (W * I_base) := by ring
      _ ≤ (ε / 4) * (3 / 4) := mul_le_mul_of_nonneg_left hbase_le (by positivity)
  linarith

-- ============================================================
-- Final proof of OMA.R_oeis_a174846_R1.H2
-- ============================================================

theorem H2_proof : OMA.R_oeis_a174846_R1.H2 := by
  dsimp only [OMA.R_oeis_a174846_R1.H2]
  set O : ℝ → ℝ := fun x => Real.sinh (2 * x) * OMA.S_oeis_a174846.agm 1 (Real.cosh (2 * x))
  have hπ := Real.pi_gt_d2
  have hπ' := Real.pi_lt_d2
  have hR : π / 4 < 4 / 5 := by linarith
  obtain ⟨β, hβ1, hβ2, hβ3⟩ := series hO hO_an (-1)
    (fun y => by rw [hO, hO, mul_neg, Complex.sin_neg, Gt_even]; ring)
    (by filter_upwards [small_ev] with x hx; rw [hO_real, Gt_real_small x hx, mul_zero])
  have hβ0 : ∀ k, Even k → β k = 0 := fun k hk => hβ2 k (by rw [hk.neg_one_pow]; norm_num)
  -- Identify O(x) = (-I * hO(x * I)).re
  have hO_eq : ∀ x : ℝ, -I * hO (x * I) = ((O x : ℝ) : ℂ) := by
    intro x
    have hGt_eq : Gt (x * I) = ((OMA.S_oeis_a174846.agm 1 (Real.cosh (2 * x)) : ℝ) : ℂ) := by
      have h1 := agm_Gt x
      have h2 : ((agm 1 (Real.exp (4 * x)) : ℝ) : ℂ) =
          ((OMA.S_oeis_a174846.agm 1 (Real.exp (4 * x)) : ℝ) : ℂ) := rfl
      have hexp : ((Real.exp (2 * x) : ℝ) : ℂ) = cexp (2 * (x : ℂ)) := by
        rw [Complex.ofReal_exp]; push_cast; rfl
      rw [h2, OMA.A174846Bridge.registered_factorization x, ofReal_mul, hexp] at h1
      exact mul_left_cancel₀ (Complex.exp_ne_zero _) h1.symm
    have hs : Complex.sin (2 * (x * I)) = ((Real.sinh (2 * x) : ℝ) : ℂ) * I := by
      rw [← mul_assoc, Complex.sin_mul_I]; push_cast; rfl
    rw [hO, hs, hGt_eq]
    simp only [O, ofReal_mul]
    linear_combination -((Real.sinh (2 * x) : ℝ) : ℂ) *
      ((OMA.S_oeis_a174846.agm 1 (Real.cosh (2 * x)) : ℝ) : ℂ) * I_sq
  set c : ℕ → ℂ := fun k => -I * (I ^ k * (β k : ℂ))
  have hser : HasFPowerSeriesAt O (FormalMultilinearSeries.ofScalars ℝ fun k => (c k).re) 0 := by
    rw [hasFPowerSeriesAt_iff]
    have hcast : Tendsto (fun x : ℝ => (x : ℂ) * I) (𝓝 0) (𝓝 0) := by
      have : Continuous fun x : ℝ => (x : ℂ) * I := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hcast.eventually hβ1] with x hx
    have h1 := hx.mul_left (-I)
    rw [hO_eq x] at h1
    have h2 := Complex.hasSum_re h1
    rw [ofReal_re] at h2
    simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add]
    refine h2.congr_fun fun k => ?_
    have : -I * (((x : ℂ) * I) ^ k * (β k : ℂ)) = ((x ^ k : ℝ) : ℂ) * c k := by
      simp only [c]; rw [mul_pow]; push_cast; ring
    rw [this, re_ofReal_mul]
  have hsmooth : ContDiffAt ℝ ∞ O 0 := hser.analyticAt.contDiffAt
  have hcoef : ∀ m : ℕ, iteratedDeriv (2 * m + 1) O 0 / ((2 * m + 1).factorial : ℝ) =
      (-1 : ℝ) ^ m * β (2 * m + 1) := by
    intro m
    obtain ⟨r, hr⟩ := hser
    have h1 := hr.factorial_smul 1 (2 * m + 1)
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, FormalMultilinearSeries.coeff_ofScalars,
      one_pow, one_smul] at h1
    rw [iteratedDeriv_eq_iteratedFDeriv, ← h1, nsmul_eq_mul]
    have hfac : ((2 * m + 1).factorial : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ hfac]
    have hcm : c (2 * m + 1) = (((-1 : ℝ) ^ m * β (2 * m + 1) : ℝ) : ℂ) := by
      dsimp only [c]
      rw [pow_succ, pow_mul, I_sq]
      push_cast
      linear_combination -((-1 : ℂ) ^ m * (β (2 * m + 1) : ℂ)) * I_sq
    rw [hcm, ofReal_re]
  refine ⟨hsmooth, ?_⟩
  -- Apply Cauchy coefficient formula for hO on [0, 4/5]
  obtain ⟨M, hM, hB⟩ := Sq_compact_bound hO hO_cont
  have F2 : ∀ m : ℕ,
      |(∫ t in (0 : ℝ)..(4 / 5), (hO t).im / t ^ (2 * m + 2)) - π / 2 * β (2 * m + 1)| ≤
        2 * M * (4 / 5 : ℝ)⁻¹ ^ (2 * m + 1) := by
    intro m
    have hn : Odd (2 * m + 1) := ⟨m, rfl⟩
    refine coeff_formula hO (4 / 5) M (by norm_num) (2 * m + 1) β hO_cont
      (fun y a b c d => hB y ⟨a, b, c, d⟩)
      (fun y a b c d => DifferentiableAt.mul (by fun_prop) (Gt_diff_in y a b c d))
      (hβ3 (2 * m + 1 + 2))
      (fun k hk => hβ0 k (by
        rcases Nat.even_or_odd k with h | h
        · exact h
        · exact absurd (h.add_odd hn) (Nat.not_even_iff_odd.2 hk)))
      (fun y _ _ => ?_)
    obtain ⟨r, hr⟩ := Gt_imag y
    have hs : Complex.sin (2 * (y * I)) = ((Real.sinh (2 * y) : ℝ) : ℂ) * I := by
      rw [← mul_assoc, Complex.sin_mul_I]; push_cast; rfl
    rw [hO, hs, hr, hn.neg_one_pow, map_mul, map_mul, conj_ofReal, conj_ofReal, conj_I]; ring
  have cpath : ∀ t ∈ Icc (0 : ℝ) (4 / 5), (t : ℂ) ∈ Sq :=
    fun t ht => ⟨by simpa using ht.1, by simpa using ht.2, by simp, by simp; norm_num⟩
  have hO_im_cont : ContinuousOn (fun t : ℝ => (hO t).im) (Icc 0 (4 / 5)) :=
    Complex.continuous_im.comp_continuousOn (hO_cont.comp (by fun_prop) cpath)
  -- The integral over [0, 4/5] equals the integral over [π/4, 4/5]
  have hint_eq : ∀ m : ℕ,
      ∫ t in (0 : ℝ)..(4 / 5), (hO t).im / t ^ (2 * m + 2) =
        ∫ t in (π / 4)..(4 / 5), (hO t).im / t ^ (2 * m + 2) := by
    intro m
    have hz : ∀ t ∈ Icc (0 : ℝ) (π / 4), (hO t).im / t ^ (2 * m + 2) = 0 := by
      intro t ht
      rw [hO_real, Gt_im_zero t ht.1 ht.2, mul_zero, zero_div]
    have hi1 : IntervalIntegrable (fun t : ℝ => (hO t).im / t ^ (2 * m + 2)) volume 0 (π / 4) := by
      have heq : EqOn (fun t : ℝ => (hO t).im / t ^ (2 * m + 2)) (fun _ => 0) (uIcc 0 (π / 4)) := by
        rw [uIcc_of_le (by positivity)]; exact hz
      exact intervalIntegrable_const.congr fun t ht => (heq (Ioc_subset_Icc_self ht)).symm
    have hi2 : IntervalIntegrable (fun t : ℝ => (hO t).im / t ^ (2 * m + 2)) volume (π / 4) (4 / 5) := by
      have hc : ContinuousOn (fun t : ℝ => (hO t).im / t ^ (2 * m + 2)) (Icc (π / 4) (4 / 5)) :=
        (hO_im_cont.mono (Icc_subset_Icc_left (by positivity))).div (by fun_prop)
          fun t ht => pow_ne_zero _ (by linarith [ht.1, Real.pi_pos])
      exact (hc.mono (by rw [uIcc_of_le hR.le])).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have h0 : ∫ t in (0 : ℝ)..(π / 4), (hO t).im / t ^ (2 * m + 2) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (by
        rw [uIcc_of_le (by positivity)]; exact hz), intervalIntegral.integral_zero]
    rw [h0, zero_add]
  -- Apply Laplace transfer lemma
  have hlap := laplace_log_transfer (fun t : ℝ => (hO t).im) (π / 4) (4 / 5) (-(π ^ 2 / 2))
    (by positivity) hR (hO_im_cont.mono (Icc_subset_Icc_left (by positivity))) hO_im_asymp
  have hscaled : Tendsto (fun m : ℕ =>
      -(2 / π) * ((π / 4) ^ (2 * m + 1) * (m : ℝ) * (Real.log m) ^ 2 *
        ∫ t in (π / 4)..(4 / 5), (hO t).im / t ^ (2 * m + 2))) atTop (𝓝 (π / 2)) := by
    have h1 := hlap.const_mul (-(2 / π))
    convert h1 using 2
    field_simp [Real.pi_pos.ne']
  have herr_lim : Tendsto (fun m : ℕ =>
      (2 / π) * (2 * M) * ((m : ℝ) * (Real.log m) ^ 2 * ((π / 4) / (4 / 5)) ^ (2 * m + 1)))
      atTop (𝓝 0) := by
    simpa using (tendsto_mul_log_sq_pow_zero (r := (π / 4) / (4 / 5))
      (by positivity) ((div_lt_one (by norm_num)).2 hR)).const_mul ((2 / π) * (2 * M))
  have hdiff_lim : Tendsto (fun m : ℕ =>
      ((-1 : ℝ) ^ (m + 1) * (π / 4) ^ (2 * m + 1) * (m : ℝ) * (Real.log m) ^ 2 *
        (iteratedDeriv (2 * m + 1) O 0 / ((2 * m + 1).factorial : ℝ))) -
      (-(2 / π) * ((π / 4) ^ (2 * m + 1) * (m : ℝ) * (Real.log m) ^ 2 *
        ∫ t in (π / 4)..(4 / 5), (hO t).im / t ^ (2 * m + 2)))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr_lim
    filter_upwards with m
    rw [hcoef m, ← hint_eq m]
    have hsign : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m = -1 := by
      rw [← pow_add, show m + 1 + m = 2 * m + 1 by ring, pow_succ, pow_mul]; norm_num
    have halg : (-1 : ℝ) ^ (m + 1) * (π / 4) ^ (2 * m + 1) * (m : ℝ) * (Real.log m) ^ 2 *
          ((-1 : ℝ) ^ m * β (2 * m + 1)) -
        -(2 / π) * ((π / 4) ^ (2 * m + 1) * (m : ℝ) * (Real.log m) ^ 2 *
          ∫ t in (0 : ℝ)..(4 / 5), (hO t).im / t ^ (2 * m + 2)) =
        (2 / π) * ((π / 4) ^ (2 * m + 1) * (m : ℝ) * (Real.log m) ^ 2) *
          ((∫ t in (0 : ℝ)..(4 / 5), (hO t).im / t ^ (2 * m + 2)) - π / 2 * β (2 * m + 1)) := by
      have h1 : (-1 : ℝ) ^ (m + 1) * (π / 4) ^ (2 * m + 1) * (m : ℝ) * (Real.log m) ^ 2 *
          ((-1 : ℝ) ^ m * β (2 * m + 1)) =
          -((π / 4) ^ (2 * m + 1) * (m : ℝ) * (Real.log m) ^ 2 * β (2 * m + 1)) := by
        calc _ = ((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m) *
              ((π / 4) ^ (2 * m + 1) * (m : ℝ) * (Real.log m) ^ 2 * β (2 * m + 1)) := by ring
          _ = -((π / 4) ^ (2 * m + 1) * (m : ℝ) * (Real.log m) ^ 2 * β (2 * m + 1)) := by rw [hsign]; ring
      rw [h1]
      field_simp [Real.pi_pos.ne']
      ring
    rw [halg, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    calc (2 / π) * ((π / 4) ^ (2 * m + 1) * (m : ℝ) * (Real.log m) ^ 2) *
          |(∫ t in (0 : ℝ)..(4 / 5), (hO t).im / t ^ (2 * m + 2)) - π / 2 * β (2 * m + 1)|
        ≤ (2 / π) * ((π / 4) ^ (2 * m + 1) * (m : ℝ) * (Real.log m) ^ 2) *
          (2 * M * (4 / 5 : ℝ)⁻¹ ^ (2 * m + 1)) := by gcongr; exact F2 m
      _ = (2 / π) * (2 * M) * ((m : ℝ) * (Real.log m) ^ 2 * ((π / 4) / (4 / 5)) ^ (2 * m + 1)) := by
          rw [div_eq_mul_inv (π / 4), mul_pow]; ring
  have hfinal := hdiff_lim.add hscaled
  simp only [zero_add, sub_add_cancel] at hfinal
  exact hfinal

end Pendulum
end

theorem OMA.solution : OMA.R_oeis_a174846_R1.H2 :=
  Pendulum.H2_proof
