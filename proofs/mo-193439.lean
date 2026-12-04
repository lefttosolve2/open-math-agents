import OMAStatements.S_mo_193439

open Filter
open scoped Topology

namespace OMA.S_mo_193439

private lemma gamma_bound {q : ℝ} (hq : 0 ≤ q) (k : ℕ) :
    (k.factorial : ℝ) * Real.Gamma (q + 1) ≤ Real.Gamma (q + k + 1) := by
  induction k with
  | zero => simp
  | succ k hk =>
    push_cast
    have hc : q + (k : ℝ) + 1 ≠ 0 := by positivity
    rw [show q + ((k : ℝ) + 1) + 1 = (q + (k : ℝ) + 1) + 1 by ring,
      Real.Gamma_add_one hc, Nat.factorial_succ]
    push_cast
    have ha : (k : ℝ) + 1 ≤ q + (k : ℝ) + 1 := by linarith
    have hg : 0 ≤ Real.Gamma (q + (k : ℝ) + 1) :=
      (Real.Gamma_pos_of_pos (by positivity)).le
    calc
      ((k : ℝ) + 1) * (k.factorial : ℝ) * Real.Gamma (q + 1) =
          ((k : ℝ) + 1) * ((k.factorial : ℝ) * Real.Gamma (q + 1)) := by ring
      _ ≤ (q + (k : ℝ) + 1) * Real.Gamma (q + (k : ℝ) + 1) :=
        mul_le_mul ha hk (by positivity) (by positivity)

private lemma series_bounds {q d x r : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ d)
    (hx : 0 < x) (hr : 0 < r) :
    1 / Real.Gamma (q+1) ≤ besselSeries q (d*x) ∧
      besselSeries q (d*x) ≤ (Real.exp (d/r) / Real.Gamma (q+1)) * Real.exp (r*x) := by
  let g := Real.Gamma (q+1)
  have hg : 0 < g := Real.Gamma_pos_of_pos (by positivity)
  let T := fun k : ℕ => (d*x)^k / ((k.factorial : ℝ) * Real.Gamma (q+k+1))
  let U := fun k : ℕ => (Real.exp (d/r) / g) * ((r*x)^k / (k.factorial : ℝ))
  have hT : ∀ k, 0 ≤ T k := by
    intro k
    have hG : 0 < Real.Gamma (q+(k:ℝ)+1) := Real.Gamma_pos_of_pos (by positivity)
    dsimp [T]
    positivity
  have hTU : ∀ k, T k ≤ U k := by
    intro k
    have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hG : (k.factorial : ℝ) * g ≤ Real.Gamma (q + k + 1) := gamma_bound hq k
    calc
      T k ≤ (d*x)^k / ((k.factorial : ℝ) * ((k.factorial : ℝ)*g)) := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hG hf.le)
      _ = ((d/r)^k / (k.factorial : ℝ) / g) * ((r*x)^k / (k.factorial : ℝ)) := by
        rw [show d*x=(d/r)*(r*x) by field_simp, mul_pow]
        field_simp
      _ ≤ U k := by
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (Real.pow_div_factorial_le_exp (d / r) (div_nonneg hd hr.le) k)
            hg.le) (by positivity)
  have hsum : HasSum U ((Real.exp (d/r) / g)*Real.exp (r*x)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (r*x)
    rw [← Real.exp_eq_exp_ℝ] at h
    simpa only [U, div_eq_mul_inv, mul_comm] using h.mul_left (Real.exp (d/r)/g)
  have hTs := Summable.of_nonneg_of_le hT hTU hsum.summable
  change 1 / g ≤ (∑' k, T k) ∧ (∑' k, T k) ≤ _
  constructor
  · simpa [T, g] using hTs.le_tsum 0 (fun k _ => hT k)
  · rw [← hsum.tsum_eq]
    exact hTs.tsum_le_tsum hTU hsum.summable

private lemma scaled_exp_diff (x b : ℝ) :
    Real.exp x * (Real.exp (-b * x)) = Real.exp ((1-b)*x) := by
  rw [← Real.exp_add]
  congr 1
  ring

private lemma rateObstruction {c b q : ℝ} (hc : 0 < c) (hq : 0 ≤ q)
    (hlow : ∀ x : ℝ, 0 < x →
      c * (x ^ q * Real.exp ((1-b)*x)) ≤ 2 * (1 - Real.exp (-x)))
    (hupp : ∀ r : ℝ, 0 < r → ∃ A : ℝ, ∀ x : ℝ, 0 < x →
      2 * (1 - Real.exp (-x)) ≤ A * (x ^ q * Real.exp ((1-b+r)*x))) :
    False := by
  have hq' : 0 < q := by
    by_contra! hn
    have hq0 : q = 0 := le_antisymm hn hq
    let C := c * Real.exp (-|1-b|)
    have hC : 0 < C := by dsimp [C]; positivity
    let x := min 1 (C / 4)
    have hx : 0 < x := lt_min (by norm_num) (by positivity)
    have hx₁ : x ≤ 1 := min_le_left .. 
    have hx₂ : x ≤ C / 4 := min_le_right ..
    have he : -|1-b| ≤ (1-b)*x := by
      calc
        -|1-b| = -|1-b| * 1 := by ring
        _ ≤ -|1-b| * x := mul_le_mul_of_nonpos_left hx₁ (neg_nonpos.mpr (abs_nonneg _))
        _ ≤ (1-b)*x := mul_le_mul_of_nonneg_right (neg_abs_le _) hx.le
    have hC' : C ≤ c * Real.exp ((1-b)*x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hc.le
    have hl := hlow x hx
    rw [hq0, Real.rpow_zero, one_mul] at hl
    have ha := Real.add_one_le_exp (-x)
    linarith
  have hb : 1 < b := by
    by_contra! hn
    have H := tendsto_atTop_atTop.mp (tendsto_rpow_atTop hq') (3/c)
    obtain ⟨X,hX⟩ := H
    let x := max X 1
    have hx : 0 < x := lt_of_lt_of_le zero_lt_one (le_max_right ..)
    have hx₁ : 3 / c ≤ x ^ q := hX x (le_max_left ..)
    have hx₂ : 1 ≤ Real.exp ((1-b)*x) := by
      calc
        1 = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp ((1-b)*x) := Real.exp_le_exp.mpr (mul_nonneg (sub_nonneg.mpr hn) hx.le)
    have hx₃ : x ^ q ≤ x ^ q * Real.exp ((1-b)*x) := by
      simpa using mul_le_mul_of_nonneg_left hx₂ (Real.rpow_nonneg hx.le q)
    have hx₄ : 3 ≤ x ^ q * c := (div_le_iff₀ hc).mp hx₁
    have hx₅ := mul_le_mul_of_nonneg_left hx₃ hc.le
    have := hlow x hx
    have := Real.exp_pos (-x)
    linarith
  let r := (b-1)/2
  have hr : 0 < r := by dsimp [r]; linarith
  obtain ⟨A,hA⟩ := hupp r hr
  have hlim : Tendsto (fun x : ℝ => A * (x ^ q * Real.exp ((1-b+r)*x))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q r hr).const_mul A
    have H : 1-b+r = -r := by dsimp [r]; ring
    simpa only [H, mul_zero] using h
  have hg : Tendsto (fun x : ℝ => 2 * (1 - Real.exp (-x))) atTop (𝓝 2) := by
    have h : Tendsto (fun x : ℝ => (1 : ℝ) - Real.exp (-x)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub Real.tendsto_exp_neg_atTop_nhds_zero
    convert h.const_mul (2 : ℝ) using 1
    norm_num
  have ineq : ∀ᶠ x : ℝ in atTop, 2 * (1 - Real.exp (-x)) ≤
      A * (x ^ q * Real.exp ((1-b+r)*x)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using hA x hx
  have := le_of_tendsto_of_tendsto hg hlim ineq
  norm_num at this


open MeasureTheory Set

private lemma density_formula (p : Parameters) (hp : p.Admissible) {x : ℝ} (hx : 0 < x) :
    p.density x =
      (p.α * p.γ ^ (p.order/2) * (p.δ/2)^p.order) *
        (x^p.order * Real.exp (-p.β*x)) * besselSeries p.order (p.δ^2/4*x) := by
  rcases hp with ⟨ha,hb,hg,hd,hq⟩
  rw [Parameters.density, if_pos hx, besselI]
  have hd' : 0 ≤ p.δ / 2 := by positivity
  have hs : Real.sqrt x ^ p.order = x ^ (p.order/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]
    congr 1
    ring
  have H : (p.δ * Real.sqrt x) ^ 2 / 4 = p.δ^2/4*x := by
    rw [mul_pow, Real.sq_sqrt hx.le]
    ring
  rw [H, show p.δ * Real.sqrt x / 2 = (p.δ/2)*Real.sqrt x by ring,
    Real.mul_rpow hd' (Real.sqrt_nonneg _), hs, Real.mul_rpow hg hx.le]
  have hxx : x ^ (p.order/2) * x ^ (p.order/2) = x ^ p.order := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  rw [← hxx]
  ring

private def pure (b : ℝ) : Parameters := ⟨b,b,1,0,0⟩

private lemma pure_admissible {b : ℝ} (hb : 0 < b) : (pure b).Admissible := by
  simp [pure, Parameters.Admissible, hb.le]

private lemma besselI_zero : besselI 0 0 = 1 := by
  unfold besselI besselSeries
  rw [Real.rpow_zero, one_mul, tsum_eq_single 0]
  · simp [Real.Gamma_one]
  · intro k hk
    simp [zero_pow hk]

private lemma pure_density (b x : ℝ) :
    (pure b).density x = (Ioi (0 : ℝ)).indicator (fun t => b * Real.exp (-b*t)) x := by
  by_cases h : 0 < x <;> simp [Parameters.density, pure, besselI_zero, h]

private lemma pure_norm {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ, (pure b).density x) = 1 := by
  simp_rw [pure_density b]
  rw [integral_indicator measurableSet_Ioi, integral_const_mul]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (by norm_num) hb
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] at h
  have he : (fun x : ℝ => Real.exp (-b*x)) = fun x => Real.exp (-(b*x)) := by
    ext x
    rw [neg_mul]
  rw [he, h]
  exact mul_div_cancel₀ _ hb.ne'

private lemma pure_convolution {z : ℝ} (hz : 0 < z) :
    (∫ x : ℝ, (pure 1).density x * (pure 2).density (z-x)) =
      2 * (Real.exp (-z) - Real.exp (-2*z)) := by
  have H : (fun x : ℝ => (pure 1).density x * (pure 2).density (z-x)) =
      (Ioo 0 z).indicator (fun x => (2 * Real.exp (-2*z))*Real.exp x) := by
    funext x
    by_cases h₁ : 0 < x
    · by_cases h₂ : x < z
      · have h₂' : 0 < z-x := sub_pos.mpr h₂
        simp only [pure_density, indicator_of_mem (show x ∈ Ioi (0 : ℝ) from h₁),
          indicator_of_mem (show z-x ∈ Ioi (0 : ℝ) from h₂'),
          indicator_of_mem (show x ∈ Ioo 0 z from ⟨h₁,h₂⟩), one_mul, neg_one_mul]
        have he : -(1:ℝ)*x + -2*(z-x) = -2*z+x := by ring
        calc
          Real.exp (-x) * (2 * Real.exp (-2 * (z-x))) =
              2 * Real.exp (-(1:ℝ)*x + -2*(z-x)) := by rw [Real.exp_add]; ring_nf
          _ = (2 * Real.exp (-2*z))*Real.exp x := by rw [he, Real.exp_add]; ring
      · have h₂' : ¬ 0 < z-x := by linarith
        simp [pure_density, h₁, h₂', h₂, mem_Ioo]
    · simp [pure_density, h₁, mem_Ioo]
  rw [H, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hz.le, intervalIntegral.integral_const_mul, integral_exp,
    Real.exp_zero]
  calc
    2 * Real.exp (-2*z) * (Real.exp z - 1) =
        2 * (Real.exp (-2*z) * Real.exp z - Real.exp (-2*z)) := by ring
    _ = _ := by
      rw [← Real.exp_add, show -2*z+z = -z by ring]

private lemma contradiction_of_output (p : Parameters) (hp : p.Admissible)
    (heq : ∀ x : ℝ, 0 < x →
      2 * (Real.exp (-x) - Real.exp (-2*x)) = p.density x) : False := by
  let C := p.α * p.γ ^ (p.order/2) * (p.δ/2)^p.order
  let D := p.δ^2/4
  let G := Real.Gamma (p.order+1)
  have hq := hp.2.2.2.2
  have hC : 0 ≤ C := by
    rcases hp with ⟨ha,hb,hg,hd,hq⟩
    dsimp [C]
    positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hG : 0 < G := Real.Gamma_pos_of_pos (by positivity)
  have scaled (x : ℝ) (hx : 0 < x) :
      2 * (1 - Real.exp (-x)) =
        C * (x^p.order * Real.exp ((1-p.β)*x)) * besselSeries p.order (D*x) := by
    have hh := congrArg (fun y : ℝ => Real.exp x * y) (heq x hx)
    change Real.exp x * (2 * (Real.exp (-x) - Real.exp (-2*x))) =
      Real.exp x * p.density x at hh
    rw [density_formula p hp hx] at hh
    have L : Real.exp x * (2 * (Real.exp (-x) - Real.exp (-2*x))) =
        2 * (1 - Real.exp (-x)) := by
      rw [show Real.exp x * (2 * (Real.exp (-x) - Real.exp (-2*x))) =
        2 * (Real.exp x*Real.exp (-x) - Real.exp x*Real.exp (-2*x)) by ring,
        ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        show x + -2*x = -x by ring]
    rw [L, show Real.exp x * ((p.α * p.γ ^ (p.order/2) * (p.δ/2)^p.order) *
        (x^p.order * Real.exp (-p.β*x)) * besselSeries p.order (D*x)) =
        C * (x^p.order * (Real.exp x * Real.exp (-p.β*x))) * besselSeries p.order (D*x)
      by dsimp [C]; ring, scaled_exp_diff] at hh
    exact hh
  have hCp : 0 < C := by
    by_contra! hn
    have hz := scaled 1 zero_lt_one
    have hh : Real.exp (-1 : ℝ) < 1 := by
      calc
        Real.exp (-1 : ℝ) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
        _ = 1 := Real.exp_zero
    rw [le_antisymm hn hC] at hz
    simp at hz
    linarith
  apply rateObstruction (c := C / G) (b := p.β) (q := p.order)
    (div_pos hCp hG) hq
  · intro x hx
    have HH := (series_bounds hq hD hx (r := 1) zero_lt_one).1
    rw [scaled x hx]
    calc
      C / G * (x ^ p.order * Real.exp ((1-p.β)*x)) =
          (C * (x ^ p.order * Real.exp ((1-p.β)*x))) * (1 / G) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left HH (by positivity)
  · intro r hr
    refine ⟨C * (Real.exp (D/r)/G), ?_⟩
    intro x hx
    have HH := (series_bounds hq hD hx hr).2
    rw [scaled x hx]
    calc
      _ ≤ (C * (x ^ p.order * Real.exp ((1-p.β)*x))) *
          ((Real.exp (D/r)/G)*Real.exp (r*x)) :=
        mul_le_mul_of_nonneg_left HH (by positivity)
      _ = _ := by
        rw [show (1-p.β+r)*x = (1-p.β)*x+r*x by ring, Real.exp_add]
        ring

theorem solve : type_of% @OMA.S_mo_193439.main := by
  refine ⟨pure 1, pure 2, pure_admissible (by norm_num), pure_admissible (by norm_num),
    pure_norm (by norm_num), pure_norm (by norm_num), ?_⟩
  rintro ⟨p,hp,hh⟩
  apply contradiction_of_output p hp
  intro x hx
  rw [← pure_convolution hx]
  exact hh x hx

end OMA.S_mo_193439

theorem OMA.solution : type_of% @OMA.S_mo_193439.main :=
  OMA.S_mo_193439.solve
