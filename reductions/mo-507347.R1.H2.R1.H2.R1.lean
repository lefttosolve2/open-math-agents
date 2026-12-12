import OMAReductions.R_mo_507347_R1_H2_R1

/-!
The substitution `t = u / (1 - u)` encodes the positive axis by `0 ≤ u < 1`.
Its Euler-reexpanded coefficients are finite binomial transforms of the
Hermite moments. A radius estimate and local agreement identify their sum
with any continuation. Lower bounds on arbitrarily late polynomial
truncations at rational points then imply positivity there and on the axis.

Credit: @para1lel. The continuation target is from @adammcarter (PR #226461).
-/

open Filter Set
open scoped Topology NNReal ENNReal

namespace OMA.R_mo_507347_R1_H2_R1_H2_R1

/-- The transformed series has radius at least one and agrees with the
original series near the origin, where the original terms are summable. -/
def H1 : Prop := ∀ k : ℕ, 3 ≤ k →
  let a (n : ℕ) : ℝ := (if n = 0 then 1 else 0) + 2 * (k : ℝ) *
    ∑ j ∈ Finset.Icc 2 n, (Nat.choose (n - 1) (j - 1) : ℝ) *
      OMA.S_mo_507347.term k (j - 2) 1
  (∀ r : ℝ, 0 < r → r < 1 → Summable (fun n => |a n| * r ^ n)) ∧
  ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ u ∈ Ioo (0 : ℝ) δ,
    Summable (fun n => OMA.S_mo_507347.term k n (u / (1 - u))) ∧
    (∑' n, a n * u ^ n) =
      1 + 2 * (k : ℝ) * ∑' n, OMA.S_mo_507347.term k n (u / (1 - u))

/-- Finite binomial-transform truncations at rational points admit
arbitrarily late lower bounds approaching zero. -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k →
  let a (n : ℕ) : ℝ := (if n = 0 then 1 else 0) + 2 * (k : ℝ) *
    ∑ j ∈ Finset.Icc 2 n, (Nat.choose (n - 1) (j - 1) : ℝ) *
      OMA.S_mo_507347.term k (j - 2) 1
  ∀ q : ℚ, 0 < q → q < 1 → ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
    -ε ≤ ∑ n ∈ Finset.range N, a n * (q : ℝ) ^ n

section

private noncomputable def eulerCoeff (k n : ℕ) : ℝ :=
  (if n = 0 then 1 else 0) + 2 * (k : ℝ) *
    ∑ j ∈ Finset.Icc 2 n, (Nat.choose (n - 1) (j - 1) : ℝ) *
      OMA.S_mo_507347.term k (j - 2) 1

private noncomputable def eulerSum (k : ℕ) (u : ℝ) : ℝ :=
  ∑' n, eulerCoeff k n * u ^ n

private theorem analytic_eulerSum {k : ℕ}
    (h : ∀ r : ℝ, 0 < r → r < 1 → Summable (fun n => |eulerCoeff k n| * r ^ n)) :
    AnalyticOnNhd ℝ (eulerSum k) (Ico 0 1) := by
  let p := FormalMultilinearSeries.ofScalars ℝ (eulerCoeff k)
  have heq : p.sum = eulerSum k := by
    funext u
    exact (FormalMultilinearSeries.ofScalars_sum_eq (eulerCoeff k) u).trans
      (tsum_congr fun n => smul_eq_mul _ _)
  intro u hu
  have h₀ : 0 ≤ u := hu.1
  have h₁ : u < 1 := hu.2
  let r : ℝ≥0 := ⟨(u + 1) / 2, by positivity⟩
  have hr₀ : 0 < (r : ℝ) := by
    change 0 < (u + 1) / 2
    linarith
  have hr₁ : (r : ℝ) < 1 := by
    change (u + 1) / 2 < 1
    linarith
  have hr : (r : ℝ≥0∞) ≤ p.radius := p.le_radius_of_summable_norm (by
    simpa only [p, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs] using h r hr₀ hr₁)
  have hu_r : ‖u‖₊ < r := by
    change (‖u‖₊ : ℝ) < r
    rw [coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg h₀]
    change u < (u + 1) / 2
    linarith
  have hmem : u ∈ Metric.eball (0 : ℝ) p.radius := by
    rw [Metric.mem_eball, edist_zero_right]
    exact (ENNReal.coe_lt_coe.mpr hu_r).trans_le hr
  rw [← heq]
  have hrad : 0 < p.radius := (ENNReal.coe_pos.mpr (show 0 < r from hr₀)).trans_le hr
  exact (p.hasFPowerSeriesOnBall hrad).analyticAt_of_mem hmem

private theorem nonneg_eulerSum {k : ℕ}
    (han : AnalyticOnNhd ℝ (eulerSum k) (Ico 0 1))
    (hs : ∀ r : ℝ, 0 < r → r < 1 → Summable (fun n => |eulerCoeff k n| * r ^ n))
    (hbound : ∀ q : ℚ, 0 < q → q < 1 → ∀ ε : ℝ, 0 < ε → ∃ᶠ N : ℕ in atTop,
      -ε ≤ ∑ n ∈ Finset.range N, eulerCoeff k n * (q : ℝ) ^ n) :
    ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ eulerSum k u := by
  have rat_nonneg (q : ℚ) (h₀ : 0 < (q : ℝ)) (h₁ : (q : ℝ) < 1) : 0 ≤ eulerSum k q := by
    have hn : Summable (fun n => ‖eulerCoeff k n * (q : ℝ) ^ n‖) := by
      simpa only [norm_mul, Real.norm_eq_abs, abs_pow, abs_of_pos h₀] using hs q h₀ h₁
    have hlim := hn.of_norm.hasSum.tendsto_sum_nat
    change Tendsto _ atTop (𝓝 (eulerSum k q)) at hlim
    by_contra! hneg
    have hε : 0 < -(eulerSum k q) / 2 := by linarith
    have hl := ge_of_tendsto_of_frequently hlim (hbound q (by exact_mod_cast h₀)
      (by exact_mod_cast h₁) _ hε)
    linarith
  intro u hu
  by_contra! hn
  have hc : ContinuousOn (eulerSum k) (Ioo (0 : ℝ) 1) :=
    han.continuousOn.mono (fun _ hx => ⟨hx.1.le, hx.2⟩)
  have ho : IsOpen (Ioo (0 : ℝ) 1 ∩ (eulerSum k) ⁻¹' Iio 0) :=
    hc.isOpen_inter_preimage isOpen_Ioo isOpen_Iio
  obtain ⟨q, hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open ho ⟨u, hu, hn⟩
  exact (not_lt_of_ge (rat_nonneg q hq.1.1 hq.1.2)) hq.2

theorem main : H1 → H2 → OMA.R_mo_507347_R1_H2_R1.H2 := by
  intro convergence bounds k hk F hF hagree t ht _
  obtain ⟨hsum, δ, hδ₀, hδ₁, hlocal⟩ := convergence k hk
  have han := analytic_eulerSum hsum
  let φ : ℝ → ℝ := fun u => u / (1 - u)
  have hφ {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : 0 ≤ φ u :=
    div_nonneg hu.1 (sub_nonneg.mpr hu.2.le)
  have hanF : AnalyticOnNhd ℝ (F ∘ φ) (Ico (0 : ℝ) 1) := by
    intro u hu
    have hφan : AnalyticAt ℝ φ u := analyticAt_id.fun_div
      (analyticAt_const.fun_sub analyticAt_id) (sub_ne_zero.mpr (ne_of_gt hu.2))
    exact (hF (φ u) (hφ hu)).comp hφan
  have hp : ∃ᶠ u in 𝓝[≠] (0 : ℝ), eulerSum k u = (F ∘ φ) u := by
    have : (𝓝[Ioo (0 : ℝ) δ] 0).NeBot := left_nhdsWithin_Ioo_neBot hδ₀
    have he : ∀ᶠ u in 𝓝[Ioo (0 : ℝ) δ] 0, eulerSum k u = (F ∘ φ) u := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact (hlocal u hu).2.trans
        (hagree _ (hφ ⟨hu.1.le, hu.2.trans hδ₁⟩) (hlocal u hu).1).symm
    exact he.frequently.filter_mono (nhdsWithin_mono _ fun u hu => ne_of_gt hu.1)
  have heq := han.eqOn_of_preconnected_of_frequently_eq hanF
    (convex_Ico (0 : ℝ) 1).isPreconnected (by norm_num : (0 : ℝ) ∈ Ico 0 1) hp
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) ht
  let u := t / (1 + t)
  have hu : u ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos ht₀ (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
  have hφu : φ u = t := by
    dsimp [φ, u]
    have hden : 1 + t ≠ 0 := by positivity
    have hsub : 1 - t / (1 + t) = (1 + t)⁻¹ := by field_simp; ring
    rw [hsub, div_inv_eq_mul, div_mul_cancel₀ _ hden]
  have hval := heq (show u ∈ Ico (0 : ℝ) 1 from ⟨hu.1.le, hu.2⟩)
  change eulerSum k u = F (φ u) at hval
  rw [hφu] at hval
  rw [← hval]
  exact nonneg_eulerSum han hsum (bounds k hk) u hu

end

end OMA.R_mo_507347_R1_H2_R1_H2_R1
