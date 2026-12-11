import OMAStatements.S_mo_359966

/-!
# Complete Proof of MO 359966: Near-zero asymptotics of a singular linear ODE system

Source: https://mathoverflow.net/questions/359966

We solve `-Y''(r) - r⁻¹ Y'(r) + r⁻² Y(r) + A Y(r) = 0` on `(0, ∞)` explicitly for every constant
real `n × n` matrix `A` via the convergent matrix Frobenius series
* `F(r) = ∑_{k ≥ 0} (4^k k! (k+1)!)⁻¹ r^(2k+1) A^k`,
* `G(r) = r⁻¹ I + (1/2) (log r) A F(r) - ∑_{k ≥ 1} c_k (4^k k! (k+1)!)⁻¹ r^(2k+1) A^(k+1)`,
where `c_0 = 0` and `c_k = c_{k-1} + (2k+1) / (4 k (k+1))`.
An elementary Grönwall energy estimate shows that `Y ↦ (Y(1), Y'(1))` is injective on the kernel
of `L`, so every `C²` solution on `(0, ∞)` has the unique representation `Y(r) = G(r) u + F(r) v`.
All five parts of `OMA.S_mo_359966.main` follow directly from this exact representation.
-/

namespace Mo359966Proof

open Filter Topology OMA.S_mo_359966

/-! ## Section 1: Elementary logarithm bounds and limits near `0⁺` -/

private lemma abs_log_le_two_div_sqrt {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    |Real.log r| ≤ 2 * Real.sqrt r⁻¹ := by
  have hlog_nonpos : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1
  rw [abs_of_nonpos hlog_nonpos, ← Real.log_inv]
  have hsq : Real.sqrt r⁻¹ ^ 2 = r⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hr0.le)
  have hsqrt_pos : 0 < Real.sqrt r⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr hr0)
  have h1 : Real.log r⁻¹ = 2 * Real.log (Real.sqrt r⁻¹) := by
    conv_lhs => rw [← hsq]
    rw [Real.log_pow]; ring
  have h2 : Real.log (Real.sqrt r⁻¹) ≤ Real.sqrt r⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos hsqrt_pos
  linarith

private lemma mul_abs_log_le_two_sqrt {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r * |Real.log r| ≤ 2 * Real.sqrt r := by
  have h := mul_le_mul_of_nonneg_left (abs_log_le_two_div_sqrt hr0 hr1) hr0.le
  have hsq : r * Real.sqrt r⁻¹ = Real.sqrt r := by
    rw [Real.sqrt_inv]
    have hmul : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr0.le
    calc r * (Real.sqrt r)⁻¹
        = (Real.sqrt r * Real.sqrt r) * (Real.sqrt r)⁻¹ := by rw [hmul]
      _ = Real.sqrt r * (Real.sqrt r * (Real.sqrt r)⁻¹) := by ring
      _ = Real.sqrt r := by rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hr0), mul_one]
  linarith

private lemma tendsto_mul_abs_log_zero :
    Tendsto (fun r : ℝ => r * |Real.log r|) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' (g := fun r : ℝ => 2 * Real.sqrt r) ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_nonneg (le_of_lt hr) (abs_nonneg _)
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with r hr
    exact mul_abs_log_le_two_sqrt hr.1 hr.2.le
  · have hsqrt : Tendsto (fun r : ℝ => 2 * Real.sqrt r) (𝓝[>] 0) (𝓝 (2 * Real.sqrt 0)) :=
      ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul 2
    simpa using hsqrt

private lemma tendsto_mul_log_zero :
    Tendsto (fun r : ℝ => r * Real.log r) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine tendsto_mul_abs_log_zero.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 < r := hr
  simp [Real.norm_eq_abs, abs_of_pos hr0]

private lemma tendsto_sq_one_add_abs_log_zero :
    Tendsto (fun r : ℝ => r ^ 2 * (1 + |Real.log r|)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun r : ℝ => r * (r * |Real.log r|)) (𝓝[>] 0) (𝓝 (0 * 0)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_mul_abs_log_zero
  have h3 := h1.add (by simpa using h2)
  simpa using h3.congr fun r => by ring

private lemma tendsto_div_log_zero :
    Tendsto (fun r : ℝ => r / Real.log r) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero' ?_ ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
  · filter_upwards with r; exact norm_nonneg _
  · have hlog : ∀ᶠ r in 𝓝[>] (0 : ℝ), Real.log r ≤ -1 :=
      Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1))
    filter_upwards [self_mem_nhdsWithin, hlog] with r hr hlr
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hr]
    have habs : 1 ≤ |Real.log r| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    exact div_le_self hr.le habs

private lemma tendsto_abs_log_atTop :
    Tendsto (fun r : ℝ => |Real.log r|) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun r : ℝ => -Real.log r) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with r hr
  exact (abs_of_nonpos (Real.log_nonpos hr.1.le hr.2.le)).symm

/-! ## Section 2: General odd power series and term-by-term differentiation -/

private noncomputable def oddSeries (a : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑' k : ℕ, a k * r ^ (2 * k + 1)

private noncomputable def oddSeriesDeriv (a : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑' k : ℕ, (2 * (k : ℝ) + 1) * a k * r ^ (2 * k)

private noncomputable def oddSeriesDeriv2 (a : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑' k : ℕ, (2 * (k : ℝ) + 1) * (2 * (k : ℝ)) * a k * r ^ (2 * k - 1)

private lemma poly_le_pow4 (k : ℕ) : (2 * (k : ℝ) + 1) * (2 * (k : ℝ)) ≤ 2 * (4 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ k =>
      have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hstep : (2 * ((k : ℝ) + 2) + 1) * (2 * ((k : ℝ) + 2)) ≤
          4 * ((2 * ((k : ℝ) + 1) + 1) * (2 * ((k : ℝ) + 1))) := by nlinarith
      calc (2 * ((k + 1 + 1 : ℕ) : ℝ) + 1) * (2 * ((k + 1 + 1 : ℕ) : ℝ))
          = (2 * ((k : ℝ) + 2) + 1) * (2 * ((k : ℝ) + 2)) := by push_cast; ring
        _ ≤ 4 * ((2 * ((k : ℝ) + 1) + 1) * (2 * ((k : ℝ) + 1))) := hstep
        _ = 4 * ((2 * ((k + 1 : ℕ) : ℝ) + 1) * (2 * ((k + 1 : ℕ) : ℝ))) := by push_cast; ring
        _ ≤ 4 * (2 * (4 : ℝ) ^ (k + 1)) := by linarith
        _ = 2 * (4 : ℝ) ^ (k + 1 + 1) := by ring

private lemma two_k_add_one_le_pow4 (k : ℕ) : (2 * (k : ℝ) + 1) ≤ (4 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ]
    linarith

private lemma summable_oddSeries_of_bound {a : ℕ → ℝ} {M K : ℝ} (_hM : 0 ≤ M) (_hK : 0 ≤ K)
    (ha : ∀ k, |a k| ≤ M * K ^ k / (k.factorial : ℝ)) (r : ℝ) :
    Summable (fun k : ℕ => a k * r ^ (2 * k + 1)) := by
  have hsum : Summable (fun k : ℕ => (M * |r|) * ((K * r ^ 2) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (K * r ^ 2)).mul_left (M * |r|)
  refine Summable.of_norm_bounded hsum fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_succ]
  have hr : |r| ^ (2 * k) = (r ^ 2) ^ k := by rw [pow_mul, sq_abs]
  rw [hr]
  calc |a k| * ((r ^ 2) ^ k * |r|)
      ≤ (M * K ^ k / (k.factorial : ℝ)) * ((r ^ 2) ^ k * |r|) :=
        mul_le_mul_of_nonneg_right (ha k) (by positivity)
    _ = (M * |r|) * ((K * r ^ 2) ^ k / (k.factorial : ℝ)) := by rw [mul_pow]; ring

private lemma summable_oddSeriesDeriv_of_bound {a : ℕ → ℝ} {M K : ℝ} (_hM : 0 ≤ M) (_hK : 0 ≤ K)
    (ha : ∀ k, |a k| ≤ M * K ^ k / (k.factorial : ℝ)) (r : ℝ) :
    Summable (fun k : ℕ => (2 * (k : ℝ) + 1) * a k * r ^ (2 * k)) := by
  have hsum : Summable (fun k : ℕ => M * ((4 * K * r ^ 2) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (4 * K * r ^ 2)).mul_left M
  refine Summable.of_norm_bounded hsum fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) + 1)]
  have hr : |r| ^ (2 * k) = (r ^ 2) ^ k := by rw [pow_mul, sq_abs]
  rw [hr]
  calc (2 * (k : ℝ) + 1) * |a k| * (r ^ 2) ^ k
      ≤ (4 : ℝ) ^ k * (M * K ^ k / (k.factorial : ℝ)) * (r ^ 2) ^ k := by
        gcongr
        · exact two_k_add_one_le_pow4 k
        · exact ha k
    _ = M * ((4 * K * r ^ 2) ^ k / (k.factorial : ℝ)) := by
        rw [mul_pow, mul_pow]; ring

private lemma summable_oddSeriesDeriv2_of_bound {a : ℕ → ℝ} {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (ha : ∀ k, |a k| ≤ M * K ^ k / (k.factorial : ℝ)) (r : ℝ) :
    Summable (fun k : ℕ => (2 * (k : ℝ) + 1) * (2 * (k : ℝ)) * a k * r ^ (2 * k - 1)) := by
  have hsum : Summable (fun k : ℕ =>
      (2 * M * (|r| + 1)) * ((4 * K * (|r| + 1) ^ 2) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (4 * K * (|r| + 1) ^ 2)).mul_left (2 * M * (|r| + 1))
  refine Summable.of_norm_bounded hsum fun k => ?_
  cases k with
  | zero => simp; positivity
  | succ k =>
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * ((k + 1 : ℕ) : ℝ) + 1) * (2 * (k + 1 : ℕ)))]
    have hpow : |r| ^ (2 * (k + 1) - 1) ≤ (|r| + 1) * ((|r| + 1) ^ 2) ^ (k + 1) := by
      have hle : |r| ≤ |r| + 1 := by linarith
      have h1 : |r| ^ (2 * (k + 1) - 1) ≤ (|r| + 1) ^ (2 * (k + 1) - 1) :=
        pow_le_pow_left₀ (abs_nonneg r) hle _
      have h2 : (|r| + 1) ^ (2 * (k + 1) - 1) ≤ (|r| + 1) ^ (2 * (k + 1) + 1) :=
        pow_le_pow_right₀ (by linarith [abs_nonneg r]) (by omega)
      have h3 : (|r| + 1) ^ (2 * (k + 1) + 1) = (|r| + 1) * ((|r| + 1) ^ 2) ^ (k + 1) := by
        rw [pow_succ, pow_mul]; ring
      linarith
    calc (2 * ((k + 1 : ℕ) : ℝ) + 1) * (2 * ((k + 1 : ℕ) : ℝ)) * |a (k + 1)| *
            |r| ^ (2 * (k + 1) - 1)
        ≤ (2 * (4 : ℝ) ^ (k + 1)) * (M * K ^ (k + 1) / ((k + 1).factorial : ℝ)) *
            ((|r| + 1) * ((|r| + 1) ^ 2) ^ (k + 1)) :=
          mul_le_mul
            (mul_le_mul (poly_le_pow4 (k + 1)) (ha (k + 1)) (abs_nonneg _) (by positivity))
            hpow (by positivity) (by positivity)
      _ = (2 * M * (|r| + 1)) *
            ((4 * K * (|r| + 1) ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
          rw [mul_pow, mul_pow]; ring

private lemma hasDerivAt_oddSeries {a : ℕ → ℝ} {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (ha : ∀ k, |a k| ≤ M * K ^ k / (k.factorial : ℝ)) (r : ℝ) :
    HasDerivAt (oddSeries a) (oddSeriesDeriv a r) r := by
  set R : ℝ := |r| + 1
  have hR : 0 < R := by positivity
  have hu : Summable (fun k : ℕ => M * ((4 * K * R ^ 2) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (4 * K * R ^ 2)).mul_left M
  unfold oddSeries oddSeriesDeriv
  refine hasDerivAt_tsum_of_isPreconnected (F := ℝ)
    (g := fun (k : ℕ) (z : ℝ) => a k * z ^ (2 * k + 1))
    (g' := fun (k : ℕ) (z : ℝ) => (2 * (k : ℝ) + 1) * a k * z ^ (2 * k))
    (t := Set.Ioo (-R) R) (y₀ := 0) hu isOpen_Ioo
    isPreconnected_Ioo ?_ ?_ (by constructor <;> linarith) ?_ ?_
  · intro k y _
    exact ((hasDerivAt_pow (2 * k + 1) y).const_mul (a k)).congr_deriv
      (by simp only [Nat.add_sub_cancel]; push_cast; ring)
  · intro k y hy
    have hyabs : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) + 1)]
    have hpow : |y| ^ (2 * k) ≤ (R ^ 2) ^ k := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg y]) k
    calc (2 * (k : ℝ) + 1) * |a k| * |y| ^ (2 * k)
        ≤ (4 : ℝ) ^ k * (M * K ^ k / (k.factorial : ℝ)) * (R ^ 2) ^ k := by
          gcongr
          · exact two_k_add_one_le_pow4 k
          · exact ha k
      _ = M * ((4 * K * R ^ 2) ^ k / (k.factorial : ℝ)) := by rw [mul_pow, mul_pow]; ring
  · exact summable_oddSeries_of_bound hM hK ha 0
  · exact ⟨by linarith [neg_abs_le r], by linarith [le_abs_self r]⟩

private lemma hasDerivAt_oddSeriesDeriv {a : ℕ → ℝ} {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (ha : ∀ k, |a k| ≤ M * K ^ k / (k.factorial : ℝ)) (r : ℝ) :
    HasDerivAt (oddSeriesDeriv a) (oddSeriesDeriv2 a r) r := by
  set R : ℝ := |r| + 1
  have hR : 0 < R := by positivity
  have hu : Summable (fun k : ℕ =>
      (2 * M * (R + 1)) * ((4 * K * (R + 1) ^ 2) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (4 * K * (R + 1) ^ 2)).mul_left (2 * M * (R + 1))
  unfold oddSeriesDeriv oddSeriesDeriv2
  refine hasDerivAt_tsum_of_isPreconnected (F := ℝ)
    (g := fun (k : ℕ) (z : ℝ) => (2 * (k : ℝ) + 1) * a k * z ^ (2 * k))
    (g' := fun (k : ℕ) (z : ℝ) => (2 * (k : ℝ) + 1) * (2 * (k : ℝ)) * a k * z ^ (2 * k - 1))
    (t := Set.Ioo (-R) R) (y₀ := 0) hu isOpen_Ioo
    isPreconnected_Ioo ?_ ?_ (by constructor <;> linarith) ?_ ?_
  · intro k y _
    cases k with
    | zero =>
      exact ((hasDerivAt_const y (a 0)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => by simp)).congr_deriv (by simp)
    | succ k =>
      have h := (hasDerivAt_pow (2 * (k + 1)) y).const_mul ((2 * ((k + 1 : ℕ) : ℝ) + 1) * a (k + 1))
      exact h.congr_deriv (by push_cast; ring)
  · intro k y hy
    cases k with
    | zero => simp; positivity
    | succ k =>
      have hyabs : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * ((k + 1 : ℕ) : ℝ) + 1) * (2 * (k + 1 : ℕ)))]
      have hpow : |y| ^ (2 * (k + 1) - 1) ≤ (R + 1) * ((R + 1) ^ 2) ^ (k + 1) := by
        have h1 : |y| ^ (2 * (k + 1) - 1) ≤ (R + 1) ^ (2 * (k + 1) - 1) :=
          pow_le_pow_left₀ (abs_nonneg y) (by linarith) _
        have h2 : (R + 1) ^ (2 * (k + 1) - 1) ≤ (R + 1) ^ (2 * (k + 1) + 1) :=
          pow_le_pow_right₀ (by linarith) (by omega)
        have h3 : (R + 1) ^ (2 * (k + 1) + 1) = (R + 1) * ((R + 1) ^ 2) ^ (k + 1) := by
          rw [pow_succ, pow_mul]; ring
        linarith
      calc (2 * ((k + 1 : ℕ) : ℝ) + 1) * (2 * ((k + 1 : ℕ) : ℝ)) * |a (k + 1)| *
              |y| ^ (2 * (k + 1) - 1)
          ≤ (2 * (4 : ℝ) ^ (k + 1)) * (M * K ^ (k + 1) / ((k + 1).factorial : ℝ)) *
              ((R + 1) * ((R + 1) ^ 2) ^ (k + 1)) :=
            mul_le_mul
              (mul_le_mul (poly_le_pow4 (k + 1)) (ha (k + 1)) (abs_nonneg _) (by positivity))
              hpow (by positivity) (by positivity)
        _ = (2 * M * (R + 1)) * ((4 * K * (R + 1) ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
            rw [mul_pow, mul_pow]; ring
  · exact summable_oddSeriesDeriv_of_bound hM hK ha 0
  · exact ⟨by linarith [neg_abs_le r], by linarith [le_abs_self r]⟩

private lemma continuous_oddSeriesDeriv2 {a : ℕ → ℝ} {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (ha : ∀ k, |a k| ≤ M * K ^ k / (k.factorial : ℝ)) :
    Continuous (oddSeriesDeriv2 a) := by
  refine continuous_iff_continuousAt.mpr fun r => ?_
  set R : ℝ := |r| + 1
  have hR : 0 < R := by positivity
  have hu : Summable (fun k : ℕ =>
      (2 * M * (R + 1)) * ((4 * K * (R + 1) ^ 2) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (4 * K * (R + 1) ^ 2)).mul_left (2 * M * (R + 1))
  have hcont : ContinuousOn (oddSeriesDeriv2 a) (Set.Ioo (-R) R) := by
    refine continuousOn_tsum (fun k => ?_) hu ?_
    · exact ((continuous_pow (2 * k - 1)).const_mul _).continuousOn
    · intro k y hy
      cases k with
      | zero => simp; positivity
      | succ k =>
        have hyabs : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
          abs_of_nonneg
            (by positivity : (0 : ℝ) ≤ (2 * ((k + 1 : ℕ) : ℝ) + 1) * (2 * (k + 1 : ℕ)))]
        have hpow : |y| ^ (2 * (k + 1) - 1) ≤ (R + 1) * ((R + 1) ^ 2) ^ (k + 1) := by
          have h1 : |y| ^ (2 * (k + 1) - 1) ≤ (R + 1) ^ (2 * (k + 1) - 1) :=
            pow_le_pow_left₀ (abs_nonneg y) (by linarith) _
          have h2 : (R + 1) ^ (2 * (k + 1) - 1) ≤ (R + 1) ^ (2 * (k + 1) + 1) :=
            pow_le_pow_right₀ (by linarith) (by omega)
          have h3 : (R + 1) ^ (2 * (k + 1) + 1) = (R + 1) * ((R + 1) ^ 2) ^ (k + 1) := by
            rw [pow_succ, pow_mul]; ring
          linarith
        calc (2 * ((k + 1 : ℕ) : ℝ) + 1) * (2 * ((k + 1 : ℕ) : ℝ)) * |a (k + 1)| *
                |y| ^ (2 * (k + 1) - 1)
            ≤ (2 * (4 : ℝ) ^ (k + 1)) * (M * K ^ (k + 1) / ((k + 1).factorial : ℝ)) *
                ((R + 1) * ((R + 1) ^ 2) ^ (k + 1)) :=
              mul_le_mul
                (mul_le_mul (poly_le_pow4 (k + 1)) (ha (k + 1)) (abs_nonneg _) (by positivity))
                hpow (by positivity) (by positivity)
          _ = (2 * M * (R + 1)) *
                ((4 * K * (R + 1) ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
              rw [mul_pow, mul_pow]; ring
  exact hcont.continuousAt (isOpen_Ioo.mem_nhds
    ⟨by linarith [neg_abs_le r], by linarith [le_abs_self r]⟩)

private lemma contDiffOn_two_oddSeries {a : ℕ → ℝ} {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (ha : ∀ k, |a k| ≤ M * K ^ k / (k.factorial : ℝ)) :
    ContDiffOn ℝ 2 (oddSeries a) (Set.Ioi 0) := by
  have hd1 : deriv (oddSeries a) = oddSeriesDeriv a :=
    funext fun r => (hasDerivAt_oddSeries hM hK ha r).deriv
  have hd2 : deriv (oddSeriesDeriv a) = oddSeriesDeriv2 a :=
    funext fun r => (hasDerivAt_oddSeriesDeriv hM hK ha r).deriv
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun r _ => (hasDerivAt_oddSeries hM hK ha r).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [hd1, show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun r _ => (hasDerivAt_oddSeriesDeriv hM hK ha r).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [hd2, contDiffOn_zero]
  exact (continuous_oddSeriesDeriv2 hM hK ha).continuousOn

private lemma euler_oddSeries {a : ℕ → ℝ} {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (ha : ∀ k, |a k| ≤ M * K ^ k / (k.factorial : ℝ)) {r : ℝ} (_hr : 0 < r) :
    r ^ 2 * oddSeriesDeriv2 a r + r * oddSeriesDeriv a r - oddSeries a r =
      ∑' k : ℕ, (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) * a (k + 1) * r ^ (2 * k + 3) := by
  have hs0 := summable_oddSeries_of_bound hM hK ha r
  have hs1 := summable_oddSeriesDeriv_of_bound hM hK ha r
  have hs2 := summable_oddSeriesDeriv2_of_bound hM hK ha r
  rw [oddSeriesDeriv2, oddSeriesDeriv, oddSeries, ← tsum_mul_left, ← tsum_mul_left]
  rw [← (hs2.mul_left (r ^ 2)).tsum_add (hs1.mul_left r)]
  rw [← ((hs2.mul_left (r ^ 2)).add (hs1.mul_left r)).tsum_sub hs0]
  have hterm : (fun k : ℕ =>
      r ^ 2 * ((2 * (k : ℝ) + 1) * (2 * (k : ℝ)) * a k * r ^ (2 * k - 1)) +
      r * ((2 * (k : ℝ) + 1) * a k * r ^ (2 * k)) -
      a k * r ^ (2 * k + 1)) =
      fun k : ℕ => (4 * (k : ℝ) * ((k : ℝ) + 1)) * a k * r ^ (2 * k + 1) := by
    funext k
    cases k with
    | zero => simp; ring
    | succ k =>
      have hp1 : r ^ 2 * r ^ (2 * (k + 1) - 1) = r ^ (2 * (k + 1) + 1) := by
        rw [← pow_add]; congr 1; omega
      have hp2 : r * r ^ (2 * (k + 1)) = r ^ (2 * (k + 1) + 1) := by
        rw [pow_succ]; ring
      calc r ^ 2 * ((2 * ((k + 1 : ℕ) : ℝ) + 1) * (2 * ((k + 1 : ℕ) : ℝ)) * a (k + 1) *
              r ^ (2 * (k + 1) - 1)) +
            r * ((2 * ((k + 1 : ℕ) : ℝ) + 1) * a (k + 1) * r ^ (2 * (k + 1))) -
            a (k + 1) * r ^ (2 * (k + 1) + 1)
          = (2 * ((k + 1 : ℕ) : ℝ) + 1) * (2 * ((k + 1 : ℕ) : ℝ)) * a (k + 1) *
              (r ^ 2 * r ^ (2 * (k + 1) - 1)) +
            (2 * ((k + 1 : ℕ) : ℝ) + 1) * a (k + 1) * (r * r ^ (2 * (k + 1))) -
            a (k + 1) * r ^ (2 * (k + 1) + 1) := by ring
        _ = (4 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) * a (k + 1) *
              r ^ (2 * (k + 1) + 1) := by rw [hp1, hp2]; ring
  have hsum_eq : Summable (fun k : ℕ =>
      (4 * (k : ℝ) * ((k : ℝ) + 1)) * a k * r ^ (2 * k + 1)) := by
    rw [← hterm]
    exact ((hs2.mul_left (r ^ 2)).add (hs1.mul_left r)).sub hs0
  rw [hterm, hsum_eq.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
  congr 1
  funext k
  push_cast
  have : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
  rw [this]
  ring

private lemma oddSeries_tail_bound {a : ℕ → ℝ} {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (ha : ∀ k, |a k| ≤ M * K ^ k / (k.factorial : ℝ)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      |oddSeries a r - ∑ k ∈ Finset.range m, a k * r ^ (2 * k + 1)| ≤ C * r ^ (2 * m + 1) := by
  have habs_sum : Summable (fun k : ℕ => |a (k + m)|) := by
    have h0 : Summable (fun j : ℕ => |a j|) :=
      Summable.of_nonneg_of_le (fun j => abs_nonneg _) ha
        (((Real.summable_pow_div_factorial K).mul_left M).congr fun j => by ring)
    exact (summable_nat_add_iff m).mpr h0
  refine ⟨∑' k : ℕ, |a (k + m)|, tsum_nonneg fun k => abs_nonneg _, fun r hr0 hr1 => ?_⟩
  have hs := summable_oddSeries_of_bound hM hK ha r
  have hsplit := hs.sum_add_tsum_nat_add m
  have hsub : oddSeries a r - ∑ k ∈ Finset.range m, a k * r ^ (2 * k + 1) =
      ∑' k : ℕ, a (k + m) * r ^ (2 * (k + m) + 1) := by
    rw [oddSeries, ← hsplit]; ring
  rw [hsub]
  have htail_sum : Summable (fun k : ℕ => a (k + m) * r ^ (2 * (k + m) + 1)) :=
    (summable_nat_add_iff m).mpr hs
  have hbound_sum : Summable (fun k : ℕ => |a (k + m)| * r ^ (2 * m + 1)) :=
    habs_sum.mul_right (r ^ (2 * m + 1))
  calc |∑' k : ℕ, a (k + m) * r ^ (2 * (k + m) + 1)|
      ≤ ∑' k : ℕ, |a (k + m) * r ^ (2 * (k + m) + 1)| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm htail_sum.norm
    _ ≤ ∑' k : ℕ, |a (k + m)| * r ^ (2 * m + 1) := by
        refine htail_sum.norm.tsum_le_tsum (fun k => ?_) hbound_sum
        rw [abs_mul, abs_pow, abs_of_pos hr0]
        have hp : r ^ (2 * (k + m) + 1) ≤ r ^ (2 * m + 1) := by
          have : r ^ (2 * (k + m) + 1) = r ^ (2 * m + 1) * r ^ (2 * k) := by
            rw [← pow_add]; congr 1; omega
          rw [this]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr0.le hr1)
        exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    _ = (∑' k : ℕ, |a (k + m)|) * r ^ (2 * m + 1) := tsum_mul_right

/-! ## Section 3: Matrix bounds, harmonic coefficients, and Frobenius solutions -/

private def matBound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, |A i j|

private def vecBound {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, |u j|

private lemma matBound_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ matBound A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma vecBound_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ vecBound u :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma abs_pow_matrix_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (i j : Fin n) :
    |(A ^ k) i j| ≤ (matBound A) ^ k := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, pow_succ']
    calc |∑ l : Fin n, A i l * (A ^ k) l j|
        ≤ ∑ l : Fin n, |A i l * (A ^ k) l j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l : Fin n, |A i l| * |(A ^ k) l j| := by simp [abs_mul]
      _ ≤ ∑ l : Fin n, |A i l| * (matBound A) ^ k := by
          refine Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_left (ih l j) (abs_nonneg _)
      _ = (∑ l : Fin n, |A i l|) * (matBound A) ^ k := (Finset.sum_mul _ _ _).symm
      _ ≤ matBound A * (matBound A) ^ k := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (matBound_nonneg A) k)
          exact Finset.single_le_sum (f := fun r => ∑ l : Fin n, |A r l|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

private lemma abs_pow_mulVec_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ)
    (k : ℕ) (i : Fin n) :
    |((A ^ k).mulVec u) i| ≤ (matBound A) ^ k * vecBound u := by
  rw [Matrix.mulVec, dotProduct]
  calc |∑ j : Fin n, (A ^ k) i j * u j|
      ≤ ∑ j : Fin n, |(A ^ k) i j * u j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |(A ^ k) i j| * |u j| := by simp [abs_mul]
    _ ≤ ∑ j : Fin n, (matBound A) ^ k * |u j| :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (abs_pow_matrix_le A k i j)
          (abs_nonneg _)
    _ = (matBound A) ^ k * vecBound u := (Finset.mul_sum _ _ _).symm

private noncomputable def harmC : ℕ → ℝ
  | 0 => 0
  | k + 1 => harmC k + (2 * (k : ℝ) + 3) / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2))

private lemma harmC_nonneg (k : ℕ) : 0 ≤ harmC k := by
  induction k with
  | zero => simp [harmC]
  | succ k ih =>
    unfold harmC
    have h : 0 ≤ (2 * (k : ℝ) + 3) / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by positivity
    linarith

private lemma harmC_le_pow2 (k : ℕ) : harmC k ≤ (2 : ℝ) ^ k := by
  have hle : harmC k ≤ (k : ℝ) := by
    induction k with
    | zero => simp [harmC]
    | succ k ih =>
      unfold harmC
      have hstep : (2 * (k : ℝ) + 3) / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      push_cast; linarith
  have hk : ∀ m : ℕ, (m : ℝ) ≤ (2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      push_cast; rw [pow_succ]; linarith
  linarith [hk k]

private noncomputable def besselCoef (k : ℕ) : ℝ :=
  ((4 : ℝ) ^ k * (k.factorial : ℝ) * ((k + 1).factorial : ℝ))⁻¹

private lemma besselCoef_nonneg (k : ℕ) : 0 ≤ besselCoef k := by
  unfold besselCoef; positivity

private lemma besselCoef_le_inv_factorial (k : ℕ) : besselCoef k ≤ ((k.factorial : ℝ))⁻¹ := by
  unfold besselCoef
  have hfac : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hpos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hmul : (k.factorial : ℝ) ≤ (4 : ℝ) ^ k * (k.factorial : ℝ) * ((k + 1).factorial : ℝ) := by
    calc (k.factorial : ℝ) = 1 * (k.factorial : ℝ) * 1 := by ring
      _ ≤ (4 : ℝ) ^ k * (k.factorial : ℝ) * ((k + 1).factorial : ℝ) := by gcongr
  exact inv_anti₀ hpos hmul

private lemma besselCoef_succ (k : ℕ) :
    (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) * besselCoef (k + 1) = besselCoef k := by
  unfold besselCoef
  have h1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h2 : ((k + 1 + 1).factorial : ℝ) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hf1 : ((k + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (k + 1)).ne'
  have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
  rw [pow_succ, h2, h1]
  field_simp

private noncomputable def fCoef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (i : Fin n) (k : ℕ) : ℝ :=
  besselCoef k * ((A ^ k).mulVec v i)

private noncomputable def gLogCoef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ)
    (i : Fin n) (k : ℕ) : ℝ :=
  besselCoef k * ((A ^ (k + 1)).mulVec u i)

private noncomputable def gRemCoef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ)
    (i : Fin n) (k : ℕ) : ℝ :=
  harmC k * besselCoef k * ((A ^ (k + 1)).mulVec u i)

private lemma fCoef_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (i : Fin n)
    (k : ℕ) :
    |fCoef A v i k| ≤ vecBound v * (matBound A) ^ k / (k.factorial : ℝ) := by
  unfold fCoef
  rw [abs_mul, abs_of_nonneg (besselCoef_nonneg k)]
  calc besselCoef k * |((A ^ k).mulVec v) i|
      ≤ ((k.factorial : ℝ))⁻¹ * ((matBound A) ^ k * vecBound v) :=
        mul_le_mul (besselCoef_le_inv_factorial k) (abs_pow_mulVec_le A v k i)
          (abs_nonneg _) (by positivity)
    _ = vecBound v * (matBound A) ^ k / (k.factorial : ℝ) := by ring

private lemma gLogCoef_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) (i : Fin n)
    (k : ℕ) :
    |gLogCoef A u i k| ≤
      (matBound A * vecBound u) * (matBound A) ^ k / (k.factorial : ℝ) := by
  unfold gLogCoef
  rw [abs_mul, abs_of_nonneg (besselCoef_nonneg k)]
  calc besselCoef k * |((A ^ (k + 1)).mulVec u) i|
      ≤ ((k.factorial : ℝ))⁻¹ * ((matBound A) ^ (k + 1) * vecBound u) :=
        mul_le_mul (besselCoef_le_inv_factorial k) (abs_pow_mulVec_le A u (k + 1) i)
          (abs_nonneg _) (by positivity)
    _ = (matBound A * vecBound u) * (matBound A) ^ k / (k.factorial : ℝ) := by
        rw [pow_succ]; ring

private lemma gRemCoef_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) (i : Fin n)
    (k : ℕ) :
    |gRemCoef A u i k| ≤
      (matBound A * vecBound u) * (2 * matBound A) ^ k / (k.factorial : ℝ) := by
  unfold gRemCoef
  rw [abs_mul, abs_mul, abs_of_nonneg (harmC_nonneg k), abs_of_nonneg (besselCoef_nonneg k)]
  calc harmC k * besselCoef k * |((A ^ (k + 1)).mulVec u) i|
      ≤ (2 : ℝ) ^ k * ((k.factorial : ℝ))⁻¹ * ((matBound A) ^ (k + 1) * vecBound u) :=
        mul_le_mul
          (mul_le_mul (harmC_le_pow2 k) (besselCoef_le_inv_factorial k)
            (besselCoef_nonneg k) (by positivity))
          (abs_pow_mulVec_le A u (k + 1) i) (abs_nonneg _) (by positivity)
    _ = (matBound A * vecBound u) * (2 * matBound A) ^ k / (k.factorial : ℝ) := by
        rw [pow_succ, mul_pow]; ring

private noncomputable def solF {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (r : ℝ) (i : Fin n) : ℝ :=
  oddSeries (fCoef A v i) r

private noncomputable def solG {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ)
    (r : ℝ) (i : Fin n) : ℝ :=
  r⁻¹ * u i + (1 / 2) * Real.log r * oddSeries (gLogCoef A u i) r -
    oddSeries (gRemCoef A u i) r

private noncomputable def solFG {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ)
    (r : ℝ) (i : Fin n) : ℝ :=
  solG A u r i + solF A v r i

private lemma mulVec_oddSeries {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℕ → ℝ) (hsum : ∀ j, Summable (fun k => c j k * r ^ (2 * k + 1))) (i : Fin n) :
    A.mulVec (fun j => oddSeries (c j) r) i =
      ∑' k : ℕ, (A.mulVec (fun j => c j k) i) * r ^ (2 * k + 1) := by
  rw [Matrix.mulVec, dotProduct]
  have h1 : ∀ j : Fin n, A i j * oddSeries (c j) r =
      ∑' k : ℕ, A i j * (c j k * r ^ (2 * k + 1)) := fun j => (tsum_mul_left).symm
  simp_rw [h1]
  rw [← Summable.tsum_finsetSum (fun j _ => (hsum j).mul_left (A i j))]
  congr 1
  funext k
  rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma isSolution_solF {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    IsSolution A (solF A v) := by
  refine ⟨contDiffOn_pi.mpr fun i =>
      contDiffOn_two_oddSeries (vecBound_nonneg v) (matBound_nonneg A) (fCoef_bound A v i),
    fun r hr i => ?_⟩
  have hd1 : deriv (fun t => solF A v t i) = oddSeriesDeriv (fCoef A v i) :=
    funext fun t => (hasDerivAt_oddSeries (vecBound_nonneg v) (matBound_nonneg A)
      (fCoef_bound A v i) t).deriv
  have hd2 : deriv (deriv (fun t => solF A v t i)) r = oddSeriesDeriv2 (fCoef A v i) r := by
    rw [hd1]
    exact (hasDerivAt_oddSeriesDeriv (vecBound_nonneg v) (matBound_nonneg A)
      (fCoef_bound A v i) r).deriv
  rw [hd2, hd1]
  have heul := euler_oddSeries (vecBound_nonneg v) (matBound_nonneg A) (fCoef_bound A v i) hr
  have hmul : A.mulVec (solF A v r) i =
      ∑' k : ℕ, besselCoef k * ((A ^ (k + 1)).mulVec v i) * r ^ (2 * k + 1) := by
    change A.mulVec (fun j => oddSeries (fCoef A v j) r) i = _
    rw [mulVec_oddSeries A (fun j => fCoef A v j)
      (fun j => summable_oddSeries_of_bound (vecBound_nonneg v) (matBound_nonneg A)
        (fCoef_bound A v j) r)]
    congr 1; funext k
    have hmv : A.mulVec (fun j => fCoef A v j k) i =
        besselCoef k * ((A ^ (k + 1)).mulVec v i) := by
      have : (fun j => fCoef A v j k) = besselCoef k • ((A ^ k).mulVec v) := rfl
      rw [this, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec, ← pow_succ']
    rw [hmv]
  have hr2_mul : r ^ 2 * A.mulVec (solF A v r) i =
      ∑' k : ℕ, (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) * fCoef A v i (k + 1) * r ^ (2 * k + 3) := by
    rw [hmul, ← tsum_mul_left]
    congr 1; funext k
    unfold fCoef
    have hbc := besselCoef_succ k
    have hp : r ^ 2 * r ^ (2 * k + 1) = r ^ (2 * k + 3) := by rw [← pow_add]; congr 1; omega
    calc r ^ 2 * (besselCoef k * (A ^ (k + 1)).mulVec v i * r ^ (2 * k + 1))
        = besselCoef k * (A ^ (k + 1)).mulVec v i * (r ^ 2 * r ^ (2 * k + 1)) := by ring
      _ = ((4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) * besselCoef (k + 1)) *
            (A ^ (k + 1)).mulVec v i * r ^ (2 * k + 3) := by rw [hp, hbc]
      _ = 4 * ((k : ℝ) + 1) * ((k : ℝ) + 2) * (besselCoef (k + 1) * (A ^ (k + 1)).mulVec v i) *
            r ^ (2 * k + 3) := by ring
  have h0 : r ^ 2 * oddSeriesDeriv2 (fCoef A v i) r + r * oddSeriesDeriv (fCoef A v i) r -
      solF A v r i - r ^ 2 * A.mulVec (solF A v r) i = 0 := by
    change r ^ 2 * oddSeriesDeriv2 (fCoef A v i) r + r * oddSeriesDeriv (fCoef A v i) r -
      oddSeries (fCoef A v i) r - r ^ 2 * A.mulVec (solF A v r) i = 0
    rw [heul, hr2_mul, sub_self]
  have hrne : r ≠ 0 := hr.ne'
  have : r ^ 2 * (-oddSeriesDeriv2 (fCoef A v i) r - r⁻¹ * oddSeriesDeriv (fCoef A v i) r +
      (r ^ 2)⁻¹ * solF A v r i + A.mulVec (solF A v r) i) = 0 := by
    have hsimp : r ^ 2 * (-oddSeriesDeriv2 (fCoef A v i) r - r⁻¹ * oddSeriesDeriv (fCoef A v i) r +
        (r ^ 2)⁻¹ * solF A v r i + A.mulVec (solF A v r) i) =
        -(r ^ 2 * oddSeriesDeriv2 (fCoef A v i) r + r * oddSeriesDeriv (fCoef A v i) r -
          solF A v r i - r ^ 2 * A.mulVec (solF A v r) i) := by
      field_simp; ring
    rw [hsimp, h0, neg_zero]
  exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hrne)

private lemma isSolution_solG {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    IsSolution A (solG A u) := by
  have hM : 0 ≤ matBound A * vecBound u := mul_nonneg (matBound_nonneg A) (vecBound_nonneg u)
  have hK : 0 ≤ matBound A := matBound_nonneg A
  have h2K : 0 ≤ 2 * matBound A := by linarith
  have hcd : ContDiffOn ℝ 2 (solG A u) (Set.Ioi 0) := by
    refine contDiffOn_pi.mpr fun i => ?_
    have hinv : ContDiffOn ℝ 2 (fun t : ℝ => t⁻¹ * u i) (Set.Ioi 0) :=
      (contDiffOn_id.inv fun t ht => ne_of_gt ht).mul contDiffOn_const
    have hlog : ContDiffOn ℝ 2 (fun t : ℝ => (1 / 2 : ℝ) * Real.log t) (Set.Ioi 0) :=
      contDiffOn_const.mul (Real.contDiffOn_log.mono fun t ht => ne_of_gt ht)
    have hgl := contDiffOn_two_oddSeries hM hK (gLogCoef_bound A u i)
    have hgr := contDiffOn_two_oddSeries hM h2K (gRemCoef_bound A u i)
    exact (hinv.add (hlog.mul hgl)).sub hgr
  refine ⟨hcd, fun r hr i => ?_⟩
  set L : ℝ → ℝ := oddSeries (gLogCoef A u i)
  set L' : ℝ → ℝ := oddSeriesDeriv (gLogCoef A u i)
  set L'' : ℝ → ℝ := oddSeriesDeriv2 (gLogCoef A u i)
  set S : ℝ → ℝ := oddSeries (gRemCoef A u i)
  set S' : ℝ → ℝ := oddSeriesDeriv (gRemCoef A u i)
  set S'' : ℝ → ℝ := oddSeriesDeriv2 (gRemCoef A u i)
  have hL1 : ∀ t, HasDerivAt L (L' t) t := hasDerivAt_oddSeries hM hK (gLogCoef_bound A u i)
  have hL2 : ∀ t, HasDerivAt L' (L'' t) t :=
    hasDerivAt_oddSeriesDeriv hM hK (gLogCoef_bound A u i)
  have hS1 : ∀ t, HasDerivAt S (S' t) t := hasDerivAt_oddSeries hM h2K (gRemCoef_bound A u i)
  have hS2 : ∀ t, HasDerivAt S' (S'' t) t :=
    hasDerivAt_oddSeriesDeriv hM h2K (gRemCoef_bound A u i)
  let G1 : ℝ → ℝ := fun t =>
    -(t ^ 2)⁻¹ * u i + (1 / 2) * (t⁻¹ * L t + Real.log t * L' t) - S' t
  have hG1 : ∀ t : ℝ, 0 < t → HasDerivAt (fun s => solG A u s i) (G1 t) t := by
    intro t ht
    have h1 := ((hasDerivAt_inv ht.ne').mul_const (u i))
    have h2 := ((Real.hasDerivAt_log ht.ne').const_mul (1 / 2 : ℝ)).mul (hL1 t)
    have h3 := (h1.add h2).sub (hS1 t)
    exact (h3.congr_of_eventuallyEq
      (Eventually.of_forall fun s => by simp [solG, L, S])).congr_deriv
      (by dsimp only [G1]; ring)
  have hd1_eq : ∀ t : ℝ, 0 < t → deriv (fun s => solG A u s i) t = G1 t :=
    fun t ht => (hG1 t ht).deriv
  let G2 : ℝ → ℝ := fun t =>
    2 * (t ^ 3)⁻¹ * u i + (1 / 2) * (-(t ^ 2)⁻¹ * L t + 2 * t⁻¹ * L' t + Real.log t * L'' t) -
      S'' t
  have hG2 : HasDerivAt G1 (G2 r) r := by
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2)⁻¹ * u i) (2 * (r ^ 3)⁻¹ * u i) r := by
      have ha := ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr.ne')).neg.mul_const (u i)
      have hrne : r ≠ 0 := hr.ne'
      exact (ha.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp)).congr_deriv
        (by simp; field_simp)
    have h2a := (hasDerivAt_inv hr.ne').mul (hL1 r)
    have h2b := (Real.hasDerivAt_log hr.ne').mul (hL2 r)
    have h2 := (h2a.add h2b).const_mul (1 / 2 : ℝ)
    have h3 := (h1.add h2).sub (hS2 r)
    exact (h3.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [G1])).congr_deriv
      (by dsimp only [G2]; ring)
  have hd2_eq : deriv (deriv (fun s => solG A u s i)) r = G2 r := by
    have hev : deriv (fun s => solG A u s i) =ᶠ[𝓝 r] G1 := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
      exact hd1_eq t ht
    rw [hev.deriv_eq, hG2.deriv]
  rw [hd2_eq, hd1_eq r hr]
  have hrne : r ≠ 0 := hr.ne'
  have hEulL : r ^ 2 * L'' r + r * L' r - L r =
      ∑' k : ℕ, (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) * gLogCoef A u i (k + 1) * r ^ (2 * k + 3) :=
    euler_oddSeries hM hK (gLogCoef_bound A u i) hr
  have hEulS : r ^ 2 * S'' r + r * S' r - S r =
      ∑' k : ℕ, (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) * gRemCoef A u i (k + 1) * r ^ (2 * k + 3) :=
    euler_oddSeries hM h2K (gRemCoef_bound A u i) hr
  have hcomb : r ^ 2 * G2 r + r * G1 r - solG A u r i =
      r * L' r + (1 / 2) * Real.log r * (r ^ 2 * L'' r + r * L' r - L r) -
        (r ^ 2 * S'' r + r * S' r - S r) := by
    simp only [G2, G1, solG, L, S]
    field_simp; ring
  -- Expand r^2 * (A *ᵥ solG A u r) i
  have hmulG : A.mulVec (solG A u r) i =
      r⁻¹ * A.mulVec u i +
      (1 / 2) * Real.log r * A.mulVec (fun j => oddSeries (gLogCoef A u j) r) i -
      A.mulVec (fun j => oddSeries (gRemCoef A u j) r) i := by
    have : solG A u r =
        r⁻¹ • u + ((1 / 2) * Real.log r) • (fun j => oddSeries (gLogCoef A u j) r) -
        (fun j => oddSeries (gRemCoef A u j) r) := by
      funext j; simp [solG]
    rw [this, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
  have hAL : r ^ 2 * A.mulVec (fun j => oddSeries (gLogCoef A u j) r) i =
      r ^ 2 * L'' r + r * L' r - L r := by
    rw [hEulL, mulVec_oddSeries A (fun j => gLogCoef A u j)
      (fun j => summable_oddSeries_of_bound hM hK (gLogCoef_bound A u j) r), ← tsum_mul_left]
    congr 1; funext k
    have hmv : A.mulVec (fun j => gLogCoef A u j k) i =
        besselCoef k * ((A ^ (k + 2)).mulVec u i) := by
      have : (fun j => gLogCoef A u j k) = besselCoef k • ((A ^ (k + 1)).mulVec u) := rfl
      rw [this, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec, ← pow_succ']
    rw [hmv]; unfold gLogCoef
    have hbc := besselCoef_succ k
    have hp : r ^ 2 * r ^ (2 * k + 1) = r ^ (2 * k + 3) := by rw [← pow_add]; congr 1; omega
    calc r ^ 2 * (besselCoef k * (A ^ (k + 2)).mulVec u i * r ^ (2 * k + 1))
        = besselCoef k * (A ^ (k + 2)).mulVec u i * (r ^ 2 * r ^ (2 * k + 1)) := by ring
      _ = ((4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) * besselCoef (k + 1)) *
            (A ^ (k + 1 + 1)).mulVec u i * r ^ (2 * k + 3) := by rw [hp, hbc]
      _ = 4 * ((k : ℝ) + 1) * ((k : ℝ) + 2) *
            (besselCoef (k + 1) * (A ^ (k + 1 + 1)).mulVec u i) * r ^ (2 * k + 3) := by ring
  have hAS : r ^ 2 * A.mulVec (fun j => oddSeries (gRemCoef A u j) r) i =
      ∑' k : ℕ, harmC k * besselCoef k * ((A ^ (k + 2)).mulVec u i) * r ^ (2 * k + 3) := by
    rw [mulVec_oddSeries A (fun j => gRemCoef A u j)
      (fun j => summable_oddSeries_of_bound hM h2K (gRemCoef_bound A u j) r), ← tsum_mul_left]
    congr 1; funext k
    have hmv : A.mulVec (fun j => gRemCoef A u j k) i =
        (harmC k * besselCoef k) * ((A ^ (k + 2)).mulVec u i) := by
      have : (fun j => gRemCoef A u j k) = (harmC k * besselCoef k) • ((A ^ (k + 1)).mulVec u) :=
        rfl
      rw [this, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec, ← pow_succ']
    rw [hmv]
    have hp : r ^ 2 * r ^ (2 * k + 1) = r ^ (2 * k + 3) := by rw [← pow_add]; congr 1; omega
    calc r ^ 2 * (harmC k * besselCoef k * (A ^ (k + 2)).mulVec u i * r ^ (2 * k + 1))
        = harmC k * besselCoef k * (A ^ (k + 2)).mulVec u i * (r ^ 2 * r ^ (2 * k + 1)) := by ring
      _ = harmC k * besselCoef k * (A ^ (k + 2)).mulVec u i * r ^ (2 * k + 3) := by rw [hp]
  have hrL' : r * L' r = r * A.mulVec u i +
      ∑' k : ℕ, (2 * (k : ℝ) + 3) * besselCoef (k + 1) *
        ((A ^ (k + 2)).mulVec u i) * r ^ (2 * k + 3) := by
    have hs := (summable_oddSeriesDeriv_of_bound hM hK (gLogCoef_bound A u i) r).mul_left r
    rw [show L' r = oddSeriesDeriv (gLogCoef A u i) r from rfl, oddSeriesDeriv, ← tsum_mul_left,
      hs.tsum_eq_zero_add]
    congr 1
    · simp [gLogCoef, besselCoef, pow_one]
    · congr 1; funext k
      unfold gLogCoef
      have hp : r * r ^ (2 * (k + 1)) = r ^ (2 * k + 3) := by rw [pow_succ]; ring_nf
      calc r * ((2 * ((k + 1 : ℕ) : ℝ) + 1) * (besselCoef (k + 1) * (A ^ (k + 2)).mulVec u i) *
              r ^ (2 * (k + 1)))
          = (2 * ((k + 1 : ℕ) : ℝ) + 1) * besselCoef (k + 1) * (A ^ (k + 2)).mulVec u i *
              (r * r ^ (2 * (k + 1))) := by ring
        _ = (2 * (k : ℝ) + 3) * besselCoef (k + 1) * (A ^ (k + 2)).mulVec u i *
              r ^ (2 * k + 3) := by rw [hp]; push_cast; ring
  have hS_cancel : r ^ 2 * S'' r + r * S' r - S r =
      r ^ 2 * A.mulVec (fun j => oddSeries (gRemCoef A u j) r) i +
      ∑' k : ℕ, (2 * (k : ℝ) + 3) * besselCoef (k + 1) *
        ((A ^ (k + 2)).mulVec u i) * r ^ (2 * k + 3) := by
    have hsumA : Summable (fun k : ℕ =>
        harmC k * besselCoef k * ((A ^ (k + 2)).mulVec u i) * r ^ (2 * k + 3)) := by
      have hdom : Summable (fun k : ℕ =>
          (matBound A ^ 2 * vecBound u * |r| ^ 3) *
            ((2 * matBound A * r ^ 2) ^ k / (k.factorial : ℝ))) :=
        (Real.summable_pow_div_factorial (2 * matBound A * r ^ 2)).mul_left _
      refine Summable.of_norm_bounded hdom fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow,
        abs_of_nonneg (harmC_nonneg k), abs_of_nonneg (besselCoef_nonneg k)]
      have hp : |r| ^ (2 * k + 3) = |r| ^ 3 * (r ^ 2) ^ k := by
        rw [pow_add, pow_mul, sq_abs]; ring
      rw [hp]
      calc harmC k * besselCoef k * |(A ^ (k + 2)).mulVec u i| * (|r| ^ 3 * (r ^ 2) ^ k)
          ≤ (2 : ℝ) ^ k * ((k.factorial : ℝ))⁻¹ * ((matBound A) ^ (k + 2) * vecBound u) *
              (|r| ^ 3 * (r ^ 2) ^ k) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul
                (mul_le_mul (harmC_le_pow2 k) (besselCoef_le_inv_factorial k)
                  (besselCoef_nonneg k) (by positivity))
                (abs_pow_mulVec_le A u (k + 2) i) (abs_nonneg _) (by positivity))
              (by positivity)
        _ = (matBound A ^ 2 * vecBound u * |r| ^ 3) *
              ((2 * matBound A * r ^ 2) ^ k / (k.factorial : ℝ)) := by
            rw [pow_add, mul_pow, mul_pow]; ring
    have hsumB : Summable (fun k : ℕ =>
        (2 * (k : ℝ) + 3) * besselCoef (k + 1) *
          ((A ^ (k + 2)).mulVec u i) * r ^ (2 * k + 3)) := by
      have hs := (summable_oddSeriesDeriv_of_bound hM hK (gLogCoef_bound A u i) r).mul_left r
      have hs' := (summable_nat_add_iff 1).mpr hs
      refine hs'.congr fun k => ?_
      unfold gLogCoef
      have hp : r * r ^ (2 * (k + 1)) = r ^ (2 * k + 3) := by rw [pow_succ]; ring_nf
      calc r * ((2 * ((k + 1 : ℕ) : ℝ) + 1) * (besselCoef (k + 1) * (A ^ (k + 2)).mulVec u i) *
              r ^ (2 * (k + 1)))
          = (2 * ((k + 1 : ℕ) : ℝ) + 1) * besselCoef (k + 1) * (A ^ (k + 2)).mulVec u i *
              (r * r ^ (2 * (k + 1))) := by ring
        _ = (2 * (k : ℝ) + 3) * besselCoef (k + 1) * (A ^ (k + 2)).mulVec u i *
              r ^ (2 * k + 3) := by rw [hp]; push_cast; ring
    rw [hEulS, hAS, ← hsumA.tsum_add hsumB]
    congr 1; funext k
    unfold gRemCoef
    have hhc : harmC (k + 1) =
        harmC k + (2 * (k : ℝ) + 3) / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := rfl
    rw [hhc]
    have hbc := besselCoef_succ k
    have hk1 : (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) ≠ 0 := by positivity
    calc (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
            ((harmC k + (2 * (k : ℝ) + 3) / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2))) *
              besselCoef (k + 1) * (A ^ (k + 2)).mulVec u i) * r ^ (2 * k + 3)
        = (harmC k * ((4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) * besselCoef (k + 1)) +
            ((4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
              ((2 * (k : ℝ) + 3) / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)))) * besselCoef (k + 1)) *
            (A ^ (k + 2)).mulVec u i * r ^ (2 * k + 3) := by ring
      _ = (harmC k * besselCoef k + (2 * (k : ℝ) + 3) * besselCoef (k + 1)) *
            (A ^ (k + 2)).mulVec u i * r ^ (2 * k + 3) := by
          rw [hbc, mul_div_cancel₀ _ hk1]
      _ = harmC k * besselCoef k * (A ^ (k + 2)).mulVec u i * r ^ (2 * k + 3) +
          (2 * (k : ℝ) + 3) * besselCoef (k + 1) * (A ^ (k + 2)).mulVec u i * r ^ (2 * k + 3) := by
          ring
  have h0 : r ^ 2 * G2 r + r * G1 r - solG A u r i - r ^ 2 * A.mulVec (solG A u r) i = 0 := by
    have hr_inv : r ^ 2 * (r⁻¹ * A.mulVec u i) = r * A.mulVec u i := by field_simp
    have hmid : r ^ 2 * ((1 / 2) * Real.log r *
        A.mulVec (fun j => oddSeries (gLogCoef A u j) r) i) =
        (1 / 2) * Real.log r * (r ^ 2 * L'' r + r * L' r - L r) := by
      rw [← hAL]; ring
    have hr2G : r ^ 2 * A.mulVec (solG A u r) i =
        r * A.mulVec u i + (1 / 2) * Real.log r * (r ^ 2 * L'' r + r * L' r - L r) -
        r ^ 2 * A.mulVec (fun j => oddSeries (gRemCoef A u j) r) i := by
      rw [hmulG, mul_sub, mul_add, hr_inv, hmid]
    rw [hcomb, hr2G, hrL', hS_cancel]
    ring
  have hmul0 : r ^ 2 * (-G2 r - r⁻¹ * G1 r + (r ^ 2)⁻¹ * solG A u r i +
      A.mulVec (solG A u r) i) = 0 := by
    have hsimp : r ^ 2 * (-G2 r - r⁻¹ * G1 r + (r ^ 2)⁻¹ * solG A u r i +
        A.mulVec (solG A u r) i) =
        -(r ^ 2 * G2 r + r * G1 r - solG A u r i - r ^ 2 * A.mulVec (solG A u r) i) := by
      field_simp; ring
    rw [hsimp, h0, neg_zero]
  exact (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero 2 hrne)

private lemma isSolution_add {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {Y₁ Y₂ : ℝ → Fin n → ℝ}
    (h₁ : IsSolution A Y₁) (h₂ : IsSolution A Y₂) :
    IsSolution A (fun r i => Y₁ r i + Y₂ r i) := by
  refine ⟨h₁.1.add h₂.1, fun r hr i => ?_⟩
  have hc1 : ContDiffOn ℝ 2 (fun t => Y₁ t i) (Set.Ioi 0) :=
    (contDiffOn_pi.mp h₁.1) i
  have hc2 : ContDiffOn ℝ 2 (fun t => Y₂ t i) (Set.Ioi 0) :=
    (contDiffOn_pi.mp h₂.1) i
  have hd1 : ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (fun s => Y₁ s i) t :=
    fun t ht => (hc1.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds ht)
  have hd2 : ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (fun s => Y₂ s i) t :=
    fun t ht => (hc2.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds ht)
  have hsum_d1 : ∀ t ∈ Set.Ioi (0 : ℝ),
      deriv (fun s => Y₁ s i + Y₂ s i) t =
        deriv (fun s => Y₁ s i) t + deriv (fun s => Y₂ s i) t :=
    fun t ht => deriv_add (hd1 t ht) (hd2 t ht)
  have hc1' : DifferentiableAt ℝ (deriv (fun s => Y₁ s i)) r := by
    have h := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp
      (show ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) (fun s => Y₁ s i) (Set.Ioi 0) from hc1)
    exact (h.2.2.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hr)
  have hc2' : DifferentiableAt ℝ (deriv (fun s => Y₂ s i)) r := by
    have h := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp
      (show ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) (fun s => Y₂ s i) (Set.Ioi 0) from hc2)
    exact (h.2.2.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hr)
  have hsum_d2 : deriv (deriv (fun s => Y₁ s i + Y₂ s i)) r =
      deriv (deriv (fun s => Y₁ s i)) r + deriv (deriv (fun s => Y₂ s i)) r := by
    have hev : deriv (fun s => Y₁ s i + Y₂ s i) =ᶠ[𝓝 r]
        fun t => deriv (fun s => Y₁ s i) t + deriv (fun s => Y₂ s i) t := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
      exact hsum_d1 t ht
    rw [hev.deriv_eq]
    exact (hc1'.hasDerivAt.add hc2'.hasDerivAt).deriv
  rw [hsum_d2, hsum_d1 r hr]
  have hmv : A.mulVec (fun j => Y₁ r j + Y₂ r j) i = A.mulVec (Y₁ r) i + A.mulVec (Y₂ r) i := by
    change A.mulVec (Y₁ r + Y₂ r) i = _
    rw [Matrix.mulVec_add, Pi.add_apply]
  dsimp only
  rw [hmv]
  have e1 := h₁.2 r hr i
  have e2 := h₂.2 r hr i
  linarith

private lemma isSolution_sub {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {Y₁ Y₂ : ℝ → Fin n → ℝ}
    (h₁ : IsSolution A Y₁) (h₂ : IsSolution A Y₂) :
    IsSolution A (fun r i => Y₁ r i - Y₂ r i) := by
  have hneg : IsSolution A (fun r i => -Y₂ r i) := by
    refine ⟨h₂.1.neg, fun r hr i => ?_⟩
    have h1 : deriv (fun s => -Y₂ s i) = fun s => -deriv (fun t => Y₂ t i) s := by
      funext s; exact deriv.neg
    have h2 : deriv (deriv (fun s => -Y₂ s i)) r = -deriv (deriv (fun t => Y₂ t i)) r := by
      rw [h1]; exact deriv.neg
    rw [h2, h1]
    have hmv : A.mulVec (fun j => -Y₂ r j) i = -A.mulVec (Y₂ r) i := by
      change A.mulVec (-Y₂ r) i = -A.mulVec (Y₂ r) i
      rw [Matrix.mulVec_neg, Pi.neg_apply]
    rw [hmv]
    linarith [h₂.2 r hr i]
  simpa [sub_eq_add_neg] using isSolution_add h₁ hneg

private lemma isSolution_solFG {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    IsSolution A (solFG A u v) :=
  isSolution_add (isSolution_solG A u) (isSolution_solF A v)

private lemma solFG_asymp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    ∃ C : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ i : Fin n,
      |solFG A u v r i - r⁻¹ * u i - (1 / 2) * (r * Real.log r) * A.mulVec u i - r * v i| ≤
        C * r ^ 3 * (1 + |Real.log r|) := by
  have hM : 0 ≤ matBound A * vecBound u := mul_nonneg (matBound_nonneg A) (vecBound_nonneg u)
  have hK : 0 ≤ matBound A := matBound_nonneg A
  have h2K : 0 ≤ 2 * matBound A := by linarith
  have hF : ∀ i : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      |oddSeries (fCoef A v i) r - r * v i| ≤ C * r ^ 3 := by
    intro i
    obtain ⟨C, hC0, hC⟩ := oddSeries_tail_bound (vecBound_nonneg v) hK (fCoef_bound A v i) 1
    refine ⟨C, hC0, fun r hr0 hr1 => ?_⟩
    simpa [fCoef, besselCoef, mul_comm] using hC r hr0 hr1
  have hL : ∀ i : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      |oddSeries (gLogCoef A u i) r - r * A.mulVec u i| ≤ C * r ^ 3 := by
    intro i
    obtain ⟨C, hC0, hC⟩ := oddSeries_tail_bound hM hK (gLogCoef_bound A u i) 1
    refine ⟨C, hC0, fun r hr0 hr1 => ?_⟩
    simpa [gLogCoef, besselCoef, mul_comm] using hC r hr0 hr1
  have hR : ∀ i : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      |oddSeries (gRemCoef A u i) r| ≤ C * r ^ 3 := by
    intro i
    obtain ⟨C, hC0, hC⟩ := oddSeries_tail_bound hM h2K (gRemCoef_bound A u i) 1
    refine ⟨C, hC0, fun r hr0 hr1 => ?_⟩
    simpa [gRemCoef, harmC] using hC r hr0 hr1
  choose CF hCF0 hCF using hF
  choose CL hCL0 hCL using hL
  choose CR hCR0 hCR using hR
  refine ⟨∑ j : Fin n, (CF j + CL j + CR j), fun r hr i => ?_⟩
  have hr0 : 0 < r := hr.1
  have hr1 : r ≤ 1 := by linarith [hr.2]
  have hrewrite :
      solFG A u v r i - r⁻¹ * u i - (1 / 2) * (r * Real.log r) * A.mulVec u i - r * v i =
      (1 / 2) * Real.log r * (oddSeries (gLogCoef A u i) r - r * A.mulVec u i) -
      oddSeries (gRemCoef A u i) r + (oddSeries (fCoef A v i) r - r * v i) := by
    simp only [solFG, solG, solF]; ring
  rw [hrewrite]
  have hsum_le : CF i + CL i + CR i ≤ ∑ j : Fin n, (CF j + CL j + CR j) :=
    Finset.single_le_sum (f := fun j => CF j + CL j + CR j)
      (fun j _ => by linarith [hCF0 j, hCL0 j, hCR0 j]) (Finset.mem_univ i)
  have h1 := hCL i r hr0 hr1
  have h2 := hCR i r hr0 hr1
  have h3 := hCF i r hr0 hr1
  have habs :
      |(1 / 2) * Real.log r * (oddSeries (gLogCoef A u i) r - r * A.mulVec u i) -
        oddSeries (gRemCoef A u i) r + (oddSeries (fCoef A v i) r - r * v i)| ≤
      (1 / 2) * |Real.log r| * (CL i * r ^ 3) + CR i * r ^ 3 + CF i * r ^ 3 := by
    calc |(1 / 2) * Real.log r * (oddSeries (gLogCoef A u i) r - r * A.mulVec u i) -
            oddSeries (gRemCoef A u i) r + (oddSeries (fCoef A v i) r - r * v i)|
        ≤ |(1 / 2) * Real.log r * (oddSeries (gLogCoef A u i) r - r * A.mulVec u i) -
            oddSeries (gRemCoef A u i) r| + |oddSeries (fCoef A v i) r - r * v i| :=
          abs_add_le _ _
      _ ≤ |(1 / 2) * Real.log r * (oddSeries (gLogCoef A u i) r - r * A.mulVec u i)| +
            |oddSeries (gRemCoef A u i) r| + |oddSeries (fCoef A v i) r - r * v i| := by
          linarith [abs_sub ((1 / 2) * Real.log r *
            (oddSeries (gLogCoef A u i) r - r * A.mulVec u i)) (oddSeries (gRemCoef A u i) r)]
      _ = (1 / 2) * |Real.log r| * |oddSeries (gLogCoef A u i) r - r * A.mulVec u i| +
            |oddSeries (gRemCoef A u i) r| + |oddSeries (fCoef A v i) r - r * v i| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ (1 / 2) * |Real.log r| * (CL i * r ^ 3) + CR i * r ^ 3 + CF i * r ^ 3 := by
          have : (1 / 2) * |Real.log r| * |oddSeries (gLogCoef A u i) r - r * A.mulVec u i| ≤
              (1 / 2) * |Real.log r| * (CL i * r ^ 3) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          linarith
  have hr3 : 0 ≤ r ^ 3 := by positivity
  have hlog0 : 0 ≤ |Real.log r| := abs_nonneg _
  calc |(1 / 2) * Real.log r * (oddSeries (gLogCoef A u i) r - r * A.mulVec u i) -
          oddSeries (gRemCoef A u i) r + (oddSeries (fCoef A v i) r - r * v i)|
      ≤ (1 / 2) * |Real.log r| * (CL i * r ^ 3) + CR i * r ^ 3 + CF i * r ^ 3 := habs
    _ ≤ CL i * r ^ 3 * (1 + |Real.log r|) + CR i * r ^ 3 * (1 + |Real.log r|) +
          CF i * r ^ 3 * (1 + |Real.log r|) := by
        have hA : (1 / 2) * |Real.log r| * (CL i * r ^ 3) ≤
            CL i * r ^ 3 * (1 + |Real.log r|) := by
          have : (1 / 2) * |Real.log r| ≤ 1 + |Real.log r| := by linarith
          calc (1 / 2) * |Real.log r| * (CL i * r ^ 3)
              = (CL i * r ^ 3) * ((1 / 2) * |Real.log r|) := by ring
            _ ≤ (CL i * r ^ 3) * (1 + |Real.log r|) :=
                mul_le_mul_of_nonneg_left this (mul_nonneg (hCL0 i) hr3)
        have hB : CR i * r ^ 3 ≤ CR i * r ^ 3 * (1 + |Real.log r|) := by
          calc CR i * r ^ 3 = (CR i * r ^ 3) * 1 := by ring
            _ ≤ (CR i * r ^ 3) * (1 + |Real.log r|) :=
                mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (hCR0 i) hr3)
        have hC' : CF i * r ^ 3 ≤ CF i * r ^ 3 * (1 + |Real.log r|) := by
          calc CF i * r ^ 3 = (CF i * r ^ 3) * 1 := by ring
            _ ≤ (CF i * r ^ 3) * (1 + |Real.log r|) :=
                mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (hCF0 i) hr3)
        linarith
    _ = (CF i + CL i + CR i) * (r ^ 3 * (1 + |Real.log r|)) := by ring
    _ ≤ (∑ j : Fin n, (CF j + CL j + CR j)) * (r ^ 3 * (1 + |Real.log r|)) :=
        mul_le_mul_of_nonneg_right hsum_le (by positivity)
    _ = (∑ j : Fin n, (CF j + CL j + CR j)) * r ^ 3 * (1 + |Real.log r|) := by ring

/-! ## Section 4: Grönwall uniqueness and complete representation of the kernel -/

private lemma solution_eq_zero_of_init_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {Y : ℝ → Fin n → ℝ} (hY : IsSolution A Y)
    (h0 : Y 1 = 0) (h0' : ∀ i : Fin n, deriv (fun t => Y t i) 1 = 0) :
    ∀ r : ℝ, 0 < r → Y r = 0 := by
  let E : ℝ → ℝ := fun r => ∑ i : Fin n, ((Y r i) ^ 2 + (deriv (fun t => Y t i) r) ^ 2)
  have hE_nonneg : ∀ r, 0 ≤ E r := fun r =>
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hE1 : E 1 = 0 := by
    simp [E, h0, h0']
  have hE_deriv : ∀ r : ℝ, 0 < r →
      HasDerivAt E (∑ i : Fin n, (2 * Y r i * deriv (fun t => Y t i) r +
        2 * deriv (fun t => Y t i) r * deriv (deriv (fun t => Y t i)) r)) r := by
    intro r hr
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hci : ContDiffOn ℝ 2 (fun t => Y t i) (Set.Ioi 0) := (contDiffOn_pi.mp hY.1) i
    have hd1 : HasDerivAt (fun t => Y t i) (deriv (fun t => Y t i) r) r :=
      ((hci.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt
    have hd2 : HasDerivAt (deriv (fun t => Y t i)) (deriv (deriv (fun t => Y t i)) r) r := by
      have h := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp
        (show ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) (fun t => Y t i) (Set.Ioi 0) from hci)
      exact ((h.2.2.differentiableOn (by norm_num)).differentiableAt
        (isOpen_Ioi.mem_nhds hr)).hasDerivAt
    have hs1 := hd1.pow 2
    have hs2 := hd2.pow 2
    exact ((hs1.add hs2).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp)).congr_deriv
      (by simp)
  have hE_bound : ∀ a : ℝ, 0 < a → ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, a ≤ r →
      |deriv E r| ≤ M * E r := by
    intro a ha
    set M : ℝ := 1 + 2 * a⁻¹ + (a ^ 2)⁻¹ + 2 * matBound A + (matBound A) ^ 2 + 1
    have hMA : 0 ≤ matBound A := matBound_nonneg A
    refine ⟨M, by positivity, fun r hr => ?_⟩
    have hr0 : 0 < r := lt_of_lt_of_le ha hr
    rw [(hE_deriv r hr0).deriv]
    have hA_sq : ∑ i : Fin n, (A.mulVec (Y r) i) ^ 2 ≤ (matBound A) ^ 2 * E r := by
      -- Use |A.mulVec (Y r) i| ≤ ∑_j |A i j| |Y r j| and Cauchy-Schwarz
      have h1 : ∀ i : Fin n, (A.mulVec (Y r) i) ^ 2 ≤
          (∑ j : Fin n, |A i j|) * (∑ j : Fin n, |A i j| * (Y r j) ^ 2) := by
        intro i
        rw [Matrix.mulVec, dotProduct]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
          (fun j => Real.sqrt |A i j|) (fun j => Real.sqrt |A i j| * |Y r j|)
        have hlhs : |∑ j : Fin n, A i j * Y r j| ≤
            ∑ j : Fin n, Real.sqrt |A i j| * (Real.sqrt |A i j| * |Y r j|) := by
          calc |∑ j : Fin n, A i j * Y r j|
              ≤ ∑ j : Fin n, |A i j * Y r j| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin n, Real.sqrt |A i j| * (Real.sqrt |A i j| * |Y r j|) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [abs_mul, ← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
        have hsq : (∑ j : Fin n, A i j * Y r j) ^ 2 ≤
            (∑ j : Fin n, Real.sqrt |A i j| * (Real.sqrt |A i j| * |Y r j|)) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hlhs 2
        refine hsq.trans (hcs.trans ?_)
        have ha1 : ∑ j : Fin n, (Real.sqrt |A i j|) ^ 2 = ∑ j : Fin n, |A i j| :=
          Finset.sum_congr rfl fun j _ => Real.sq_sqrt (abs_nonneg _)
        have ha2 : ∑ j : Fin n, (Real.sqrt |A i j| * |Y r j|) ^ 2 =
            ∑ j : Fin n, |A i j| * (Y r j) ^ 2 :=
          Finset.sum_congr rfl fun j _ => by
            rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
        rw [ha1, ha2]
      calc ∑ i : Fin n, (A.mulVec (Y r) i) ^ 2
          ≤ ∑ i : Fin n, (∑ j : Fin n, |A i j|) * (∑ j : Fin n, |A i j| * (Y r j) ^ 2) :=
            Finset.sum_le_sum fun i _ => h1 i
        _ ≤ ∑ i : Fin n, matBound A * (∑ j : Fin n, |A i j| * (Y r j) ^ 2) := by
            refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_
              (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
            exact Finset.single_le_sum (f := fun r => ∑ j : Fin n, |A r j|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
        _ = matBound A * ∑ j : Fin n, (∑ i : Fin n, |A i j|) * (Y r j) ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
        _ ≤ matBound A * ∑ j : Fin n, matBound A * ((Y r j) ^ 2 +
              (deriv (fun t => Y t j) r) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (matBound_nonneg A)
            have hcol : ∑ i : Fin n, |A i j| ≤ matBound A :=
              Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun l => |A i l|)
                (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
            nlinarith [sq_nonneg (Y r j), sq_nonneg (deriv (fun t => Y t j) r), matBound_nonneg A]
        _ = (matBound A) ^ 2 * E r := by rw [← Finset.mul_sum]; ring
    have hinv1 : r⁻¹ ≤ a⁻¹ := inv_anti₀ ha hr
    have hinv2 : (r ^ 2)⁻¹ ≤ (a ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le hr 2)
    have hstep : |∑ i : Fin n, (2 * Y r i * deriv (fun t => Y t i) r +
        2 * deriv (fun t => Y t i) r * deriv (deriv (fun t => Y t i)) r)| ≤
        ∑ i : Fin n, ((1 + (a ^ 2)⁻¹) * (Y r i) ^ 2 +
          (1 + 2 * a⁻¹ + (a ^ 2)⁻¹ + 1) * (deriv (fun t => Y t i) r) ^ 2 +
          (A.mulVec (Y r) i) ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have hode : deriv (deriv (fun t => Y t i)) r =
          -r⁻¹ * deriv (fun t => Y t i) r + (r ^ 2)⁻¹ * Y r i + A.mulVec (Y r) i := by
        linarith [hY.2 r hr0 i]
      rw [hode]
      set y := Y r i
      set dy := deriv (fun t => Y t i) r
      set ay := A.mulVec (Y r) i
      have heq : 2 * y * dy + 2 * dy * (-r⁻¹ * dy + (r ^ 2)⁻¹ * y + ay) =
          2 * (1 + (r ^ 2)⁻¹) * (y * dy) - 2 * r⁻¹ * dy ^ 2 + 2 * dy * ay := by ring
      rw [heq]
      have h1 : |2 * (1 + (r ^ 2)⁻¹) * (y * dy)| ≤ (1 + (r ^ 2)⁻¹) * (y ^ 2 + dy ^ 2) := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1 + (r ^ 2)⁻¹)), abs_mul]
        have h2ydy : 2 * (|y| * |dy|) ≤ y ^ 2 + dy ^ 2 := by
          nlinarith [sq_nonneg (|y| - |dy|), sq_abs y, sq_abs dy]
        calc 2 * (1 + (r ^ 2)⁻¹) * (|y| * |dy|)
            = (1 + (r ^ 2)⁻¹) * (2 * (|y| * |dy|)) := by ring
          _ ≤ (1 + (r ^ 2)⁻¹) * (y ^ 2 + dy ^ 2) :=
              mul_le_mul_of_nonneg_left h2ydy (by positivity)
      have h2 : |2 * r⁻¹ * dy ^ 2| ≤ 2 * a⁻¹ * dy ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg dy)
      have h3 : |2 * dy * ay| ≤ dy ^ 2 + ay ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith [sq_nonneg (|dy| - |ay|), sq_abs dy, sq_abs ay]
      have habs : |2 * (1 + (r ^ 2)⁻¹) * (y * dy) - 2 * r⁻¹ * dy ^ 2 + 2 * dy * ay| ≤
          |2 * (1 + (r ^ 2)⁻¹) * (y * dy)| + |2 * r⁻¹ * dy ^ 2| + |2 * dy * ay| := by
        calc |2 * (1 + (r ^ 2)⁻¹) * (y * dy) - 2 * r⁻¹ * dy ^ 2 + 2 * dy * ay|
            ≤ |2 * (1 + (r ^ 2)⁻¹) * (y * dy) - 2 * r⁻¹ * dy ^ 2| + |2 * dy * ay| :=
              abs_add_le _ _
          _ ≤ |2 * (1 + (r ^ 2)⁻¹) * (y * dy)| + |2 * r⁻¹ * dy ^ 2| + |2 * dy * ay| := by
              linarith [abs_sub (2 * (1 + (r ^ 2)⁻¹) * (y * dy)) (2 * r⁻¹ * dy ^ 2)]
      nlinarith [sq_nonneg y, sq_nonneg dy]
    calc |∑ i : Fin n, (2 * Y r i * deriv (fun t => Y t i) r +
            2 * deriv (fun t => Y t i) r * deriv (deriv (fun t => Y t i)) r)|
        ≤ ∑ i : Fin n, ((1 + (a ^ 2)⁻¹) * (Y r i) ^ 2 +
            (1 + 2 * a⁻¹ + (a ^ 2)⁻¹ + 1) * (deriv (fun t => Y t i) r) ^ 2 +
            (A.mulVec (Y r) i) ^ 2) := hstep
      _ ≤ (1 + 2 * a⁻¹ + (a ^ 2)⁻¹ + 1) * E r + ∑ i : Fin n, (A.mulVec (Y r) i) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          gcongr with i
          nlinarith [sq_nonneg (Y r i), sq_nonneg (deriv (fun t => Y t i) r),
            inv_pos.mpr ha]
      _ ≤ (1 + 2 * a⁻¹ + (a ^ 2)⁻¹ + 1) * E r + (matBound A) ^ 2 * E r := by linarith
      _ ≤ M * E r := by
          have : 0 ≤ 2 * matBound A * E r :=
            mul_nonneg (by linarith [matBound_nonneg A]) (hE_nonneg r)
          simp only [M]; linarith
  -- Now apply antitone/monotone to exp(± M r) * E r
  intro r hr
  have hEr : E r = 0 := by
    by_cases hge : 1 ≤ r
    · obtain ⟨M, hM0, hM⟩ := hE_bound (1 / 2) (by norm_num)
      let g : ℝ → ℝ := fun t => Real.exp (-M * t) * E t
      have hg_deriv : ∀ t ∈ Set.Icc (1 : ℝ) r,
          HasDerivAt g (Real.exp (-M * t) * (deriv E t - M * E t)) t := by
        intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have h1 : HasDerivAt (fun s => Real.exp (-M * s)) (Real.exp (-M * t) * (-M)) t := by
          simpa using ((hasDerivAt_id t).const_mul (-M)).exp
        have h2 : HasDerivAt E (deriv E t) t := by
          rw [(hE_deriv t ht0).deriv]; exact hE_deriv t ht0
        exact ((h1.mul h2).congr_of_eventuallyEq (Eventually.of_forall fun s => rfl)).congr_deriv
          (by ring)
      have hanti : AntitoneOn g (Set.Icc 1 r) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 1 r)
          (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          (fun t ht => ?_)
        have ht' := interior_subset ht
        rw [(hg_deriv t ht').deriv]
        have hle := (abs_le.mp (hM t (by linarith [ht'.1]))).2
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
      have hle : g r ≤ g 1 := hanti ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge
      have hg1 : g 1 = 0 := by simp [g, hE1]
      have hgr : 0 ≤ g r := mul_nonneg (Real.exp_pos _).le (hE_nonneg r)
      have hgr0 : g r = 0 := le_antisymm (by linarith) hgr
      exact (mul_eq_zero.mp hgr0).resolve_left (Real.exp_pos _).ne'
    · push Not at hge
      obtain ⟨M, hM0, hM⟩ := hE_bound r hr
      let g : ℝ → ℝ := fun t => Real.exp (M * t) * E t
      have hg_deriv : ∀ t ∈ Set.Icc r 1,
          HasDerivAt g (Real.exp (M * t) * (deriv E t + M * E t)) t := by
        intro t ht
        have ht0 : 0 < t := lt_of_lt_of_le hr ht.1
        have h1 : HasDerivAt (fun s => Real.exp (M * s)) (Real.exp (M * t) * M) t := by
          simpa using ((hasDerivAt_id t).const_mul M).exp
        have h2 : HasDerivAt E (deriv E t) t := by
          rw [(hE_deriv t ht0).deriv]; exact hE_deriv t ht0
        exact ((h1.mul h2).congr_of_eventuallyEq (Eventually.of_forall fun s => rfl)).congr_deriv
          (by ring)
      have hmono : MonotoneOn g (Set.Icc r 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc r 1)
          (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          (fun t ht => ?_)
        have ht' := interior_subset ht
        rw [(hg_deriv t ht').deriv]
        have hge' := (abs_le.mp (hM t ht'.1)).1
        exact mul_nonneg (Real.exp_pos _).le (by linarith)
      have hle : g r ≤ g 1 := hmono ⟨le_rfl, hge.le⟩ ⟨hge.le, le_rfl⟩ hge.le
      have hg1 : g 1 = 0 := by simp [g, hE1]
      have hgr : 0 ≤ g r := mul_nonneg (Real.exp_pos _).le (hE_nonneg r)
      have hgr0 : g r = 0 := le_antisymm (by linarith) hgr
      exact (mul_eq_zero.mp hgr0).resolve_left (Real.exp_pos _).ne'
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    add_nonneg (sq_nonneg (Y r j)) (sq_nonneg (deriv (fun t => Y t j) r)))).mp hEr i
    (Finset.mem_univ i)
  have hsq : (Y r i) ^ 2 = 0 := by
    nlinarith [sq_nonneg (Y r i), sq_nonneg (deriv (fun t => Y t i) r)]
  exact sq_eq_zero_iff.mp hsq

private lemma tendsto_mul_r_of_asymp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (Y : ℝ → Fin n → ℝ)
    (u v : Fin n → ℝ) (C : ℝ)
    (hC : ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ i : Fin n,
      |Y r i - r⁻¹ * u i - (1 / 2) * (r * Real.log r) * A.mulVec u i - r * v i| ≤
        C * r ^ 3 * (1 + |Real.log r|))
    (i : Fin n) :
    Tendsto (fun r => r * Y r i) (𝓝[>] 0) (𝓝 (u i)) := by
  have hdiff : Tendsto (fun r : ℝ => r * Y r i - u i) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hlim : Tendsto (fun r : ℝ =>
        ((1 / 2) * |A.mulVec u i| + |v i| + |C|) * (r ^ 2 * (1 + |Real.log r|)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_sq_one_add_abs_log_zero.const_mul
        ((1 / 2) * |A.mulVec u i| + |v i| + |C|)
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards with r; exact norm_nonneg _
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
      have hr0 : 0 < r := hr.1
      have hrne : r ≠ 0 := hr0.ne'
      have hrew : r * Y r i - u i =
          r * (Y r i - r⁻¹ * u i - (1 / 2) * (r * Real.log r) * A.mulVec u i - r * v i) +
          (1 / 2) * (r ^ 2 * Real.log r) * A.mulVec u i + r ^ 2 * v i := by
        field_simp; ring
      rw [Real.norm_eq_abs, hrew]
      have hc := hC r hr i
      have hle1 : |r * (Y r i - r⁻¹ * u i - (1 / 2) * (r * Real.log r) * A.mulVec u i -
          r * v i)| ≤ |C| * (r ^ 2 * (1 + |Real.log r|)) := by
        rw [abs_mul, abs_of_pos hr0]
        have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
        have hC_le : C * r ^ 2 ≤ |C| := by
          have : C * r ^ 2 ≤ |C| * r ^ 2 :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg r)
          nlinarith [abs_nonneg C]
        calc r * |Y r i - r⁻¹ * u i - (1 / 2) * (r * Real.log r) * A.mulVec u i - r * v i|
            ≤ r * (C * r ^ 3 * (1 + |Real.log r|)) := mul_le_mul_of_nonneg_left hc hr0.le
          _ = (C * r ^ 2) * (r ^ 2 * (1 + |Real.log r|)) := by ring
          _ ≤ |C| * (r ^ 2 * (1 + |Real.log r|)) :=
              mul_le_mul_of_nonneg_right hC_le (by positivity)
      have hle2 : |(1 / 2) * (r ^ 2 * Real.log r) * A.mulVec u i| ≤
          (1 / 2) * |A.mulVec u i| * (r ^ 2 * (1 + |Real.log r|)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_pos (sq_pos_of_pos hr0)]
        have hlog_le : |Real.log r| ≤ 1 + |Real.log r| := by linarith
        calc (1 / 2) * (r ^ 2 * |Real.log r|) * |A.mulVec u i|
            = ((1 / 2) * |A.mulVec u i| * r ^ 2) * |Real.log r| := by ring
          _ ≤ ((1 / 2) * |A.mulVec u i| * r ^ 2) * (1 + |Real.log r|) :=
              mul_le_mul_of_nonneg_left hlog_le (by positivity)
          _ = (1 / 2) * |A.mulVec u i| * (r ^ 2 * (1 + |Real.log r|)) := by ring
      have hle3 : |r ^ 2 * v i| ≤ |v i| * (r ^ 2 * (1 + |Real.log r|)) := by
        rw [abs_mul, abs_of_pos (sq_pos_of_pos hr0)]
        have h1_le : (1 : ℝ) ≤ 1 + |Real.log r| := by linarith [abs_nonneg (Real.log r)]
        calc r ^ 2 * |v i| = (|v i| * r ^ 2) * 1 := by ring
          _ ≤ (|v i| * r ^ 2) * (1 + |Real.log r|) :=
              mul_le_mul_of_nonneg_left h1_le (by positivity)
          _ = |v i| * (r ^ 2 * (1 + |Real.log r|)) := by ring
      have htri1 := abs_add_le
        (r * (Y r i - r⁻¹ * u i - (1 / 2) * (r * Real.log r) * A.mulVec u i - r * v i) +
          (1 / 2) * (r ^ 2 * Real.log r) * A.mulVec u i) (r ^ 2 * v i)
      have htri2 := abs_add_le
        (r * (Y r i - r⁻¹ * u i - (1 / 2) * (r * Real.log r) * A.mulVec u i - r * v i))
        ((1 / 2) * (r ^ 2 * Real.log r) * A.mulVec u i)
      linarith
  simpa using hdiff.add_const (u i)

private lemma unique_uv_of_asymp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (Y : ℝ → Fin n → ℝ)
    {u₁ v₁ u₂ v₂ : Fin n → ℝ}
    (h₁ : ∃ C : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ i : Fin n,
      |Y r i - r⁻¹ * u₁ i - (1 / 2) * (r * Real.log r) * A.mulVec u₁ i - r * v₁ i| ≤
        C * r ^ 3 * (1 + |Real.log r|))
    (h₂ : ∃ C : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ i : Fin n,
      |Y r i - r⁻¹ * u₂ i - (1 / 2) * (r * Real.log r) * A.mulVec u₂ i - r * v₂ i| ≤
        C * r ^ 3 * (1 + |Real.log r|)) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  obtain ⟨C₁, hC₁⟩ := h₁
  obtain ⟨C₂, hC₂⟩ := h₂
  have hu : u₁ = u₂ := by
    funext i
    exact tendsto_nhds_unique (tendsto_mul_r_of_asymp A Y u₁ v₁ C₁ hC₁ i)
      (tendsto_mul_r_of_asymp A Y u₂ v₂ C₂ hC₂ i)
  subst hu
  have hv : v₁ = v₂ := by
    funext i
    have hsub : Tendsto (fun r : ℝ => v₁ i - v₂ i) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hlim : Tendsto (fun r : ℝ => (|C₁| + |C₂|) * (r ^ 2 * (1 + |Real.log r|)))
          (𝓝[>] 0) (𝓝 0) := by
        simpa using tendsto_sq_one_add_abs_log_zero.const_mul (|C₁| + |C₂|)
      refine squeeze_zero' ?_ ?_ hlim
      · filter_upwards with r; exact norm_nonneg _
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
        have hr0 : 0 < r := hr.1
        have hdiff : r * |v₁ i - v₂ i| ≤ (|C₁| + |C₂|) * r ^ 3 * (1 + |Real.log r|) := by
          have heq : r * (v₁ i - v₂ i) =
              (Y r i - r⁻¹ * u₁ i - (1 / 2) * (r * Real.log r) * A.mulVec u₁ i - r * v₂ i) -
              (Y r i - r⁻¹ * u₁ i - (1 / 2) * (r * Real.log r) * A.mulVec u₁ i - r * v₁ i) := by
            ring
          conv_lhs => rw [← abs_of_pos hr0, ← abs_mul, heq]
          have h1 := hC₁ r hr i
          have h2 := hC₂ r hr i
          have hle : |Y r i - r⁻¹ * u₁ i - (1 / 2) * (r * Real.log r) * A.mulVec u₁ i - r * v₂ i -
              (Y r i - r⁻¹ * u₁ i - (1 / 2) * (r * Real.log r) * A.mulVec u₁ i - r * v₁ i)| ≤
              (C₁ + C₂) * r ^ 3 * (1 + |Real.log r|) := by
            linarith [abs_sub
              (Y r i - r⁻¹ * u₁ i - (1 / 2) * (r * Real.log r) * A.mulVec u₁ i - r * v₂ i)
              (Y r i - r⁻¹ * u₁ i - (1 / 2) * (r * Real.log r) * A.mulVec u₁ i - r * v₁ i)]
          have h1l : 0 ≤ r ^ 3 * (1 + |Real.log r|) := by positivity
          calc |Y r i - r⁻¹ * u₁ i - (1 / 2) * (r * Real.log r) * A.mulVec u₁ i - r * v₂ i -
                (Y r i - r⁻¹ * u₁ i - (1 / 2) * (r * Real.log r) * A.mulVec u₁ i - r * v₁ i)|
              ≤ (C₁ + C₂) * r ^ 3 * (1 + |Real.log r|) := hle
            _ = (C₁ + C₂) * (r ^ 3 * (1 + |Real.log r|)) := by ring
            _ ≤ (|C₁| + |C₂|) * (r ^ 3 * (1 + |Real.log r|)) :=
                mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₁, le_abs_self C₂]) h1l
            _ = (|C₁| + |C₂|) * r ^ 3 * (1 + |Real.log r|) := by ring
        rw [Real.norm_eq_abs]
        have : r * |v₁ i - v₂ i| ≤ r * ((|C₁| + |C₂|) * (r ^ 2 * (1 + |Real.log r|))) := by
          linarith
        exact le_of_mul_le_mul_left this hr0
    have hconst : Tendsto (fun _ : ℝ => v₁ i - v₂ i) (𝓝[>] 0) (𝓝 (v₁ i - v₂ i)) :=
      tendsto_const_nhds
    exact sub_eq_zero.mp (tendsto_nhds_unique hconst hsub)
  exact ⟨rfl, hv⟩

private lemma solFG_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u₁ v₁ u₂ v₂ : Fin n → ℝ)
    (r : ℝ) (i : Fin n) :
    solFG A (u₁ + u₂) (v₁ + v₂) r i = solFG A u₁ v₁ r i + solFG A u₂ v₂ r i := by
  have hM1 : 0 ≤ matBound A * vecBound u₁ := mul_nonneg (matBound_nonneg A) (vecBound_nonneg u₁)
  have hM2 : 0 ≤ matBound A * vecBound u₂ := mul_nonneg (matBound_nonneg A) (vecBound_nonneg u₂)
  have hK : 0 ≤ matBound A := matBound_nonneg A
  have h2K : 0 ≤ 2 * matBound A := by linarith
  have hF : oddSeries (fCoef A (v₁ + v₂) i) r =
      oddSeries (fCoef A v₁ i) r + oddSeries (fCoef A v₂ i) r := by
    rw [oddSeries, oddSeries, oddSeries,
      ← (summable_oddSeries_of_bound (vecBound_nonneg v₁) hK (fCoef_bound A v₁ i) r).tsum_add
        (summable_oddSeries_of_bound (vecBound_nonneg v₂) hK (fCoef_bound A v₂ i) r)]
    congr 1; funext k
    simp [fCoef, Matrix.mulVec_add]; ring
  have hL : oddSeries (gLogCoef A (u₁ + u₂) i) r =
      oddSeries (gLogCoef A u₁ i) r + oddSeries (gLogCoef A u₂ i) r := by
    rw [oddSeries, oddSeries, oddSeries,
      ← (summable_oddSeries_of_bound hM1 hK (gLogCoef_bound A u₁ i) r).tsum_add
        (summable_oddSeries_of_bound hM2 hK (gLogCoef_bound A u₂ i) r)]
    congr 1; funext k
    simp [gLogCoef, Matrix.mulVec_add]; ring
  have hR : oddSeries (gRemCoef A (u₁ + u₂) i) r =
      oddSeries (gRemCoef A u₁ i) r + oddSeries (gRemCoef A u₂ i) r := by
    rw [oddSeries, oddSeries, oddSeries,
      ← (summable_oddSeries_of_bound hM1 h2K (gRemCoef_bound A u₁ i) r).tsum_add
        (summable_oddSeries_of_bound hM2 h2K (gRemCoef_bound A u₂ i) r)]
    congr 1; funext k
    simp [gRemCoef, Matrix.mulVec_add]; ring
  simp only [solFG, solG, solF, Pi.add_apply, hF, hL, hR]
  ring

private lemma solFG_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (u v : Fin n → ℝ)
    (r : ℝ) (i : Fin n) :
    solFG A (c • u) (c • v) r i = c * solFG A u v r i := by
  have hF : oddSeries (fCoef A (c • v) i) r = c * oddSeries (fCoef A v i) r := by
    rw [oddSeries, oddSeries, ← tsum_mul_left]
    congr 1; funext k
    simp [fCoef, Matrix.mulVec_smul]; ring
  have hL : oddSeries (gLogCoef A (c • u) i) r = c * oddSeries (gLogCoef A u i) r := by
    rw [oddSeries, oddSeries, ← tsum_mul_left]
    congr 1; funext k
    simp [gLogCoef, Matrix.mulVec_smul]; ring
  have hR : oddSeries (gRemCoef A (c • u) i) r = c * oddSeries (gRemCoef A u i) r := by
    rw [oddSeries, oddSeries, ← tsum_mul_left]
    congr 1; funext k
    simp [gRemCoef, Matrix.mulVec_smul]; ring
  simp only [solFG, solG, solF, Pi.smul_apply, smul_eq_mul, hF, hL, hR]
  ring

private lemma exists_eq_solFG {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (Y : ℝ → Fin n → ℝ)
    (hY : IsSolution A Y) :
    ∃ u v : Fin n → ℝ, ∀ r : ℝ, 0 < r → Y r = solFG A u v r := by
  let initMap : (Fin n → ℝ) × (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) × (Fin n → ℝ) :=
    { toFun := fun uv =>
        (solFG A uv.1 uv.2 1, fun i => deriv (fun t => solFG A uv.1 uv.2 t i) 1)
      map_add' := fun uv₁ uv₂ => by
        ext i
        · exact solFG_add A uv₁.1 uv₁.2 uv₂.1 uv₂.2 1 i
        · have h1 := ((contDiffOn_pi.mp (isSolution_solFG A uv₁.1 uv₁.2).1 i).differentiableOn
            (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1))
          have h2 := ((contDiffOn_pi.mp (isSolution_solFG A uv₂.1 uv₂.2).1 i).differentiableOn
            (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1))
          have heq : (fun t => solFG A (uv₁.1 + uv₂.1) (uv₁.2 + uv₂.2) t i) =
              fun t => solFG A uv₁.1 uv₁.2 t i + solFG A uv₂.1 uv₂.2 t i :=
            funext fun t => solFG_add A uv₁.1 uv₁.2 uv₂.1 uv₂.2 t i
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
          rw [heq]
          exact (h1.hasDerivAt.add h2.hasDerivAt).deriv
      map_smul' := fun c uv => by
        ext i
        · simpa using solFG_smul A c uv.1 uv.2 1 i
        · have heq : (fun t => solFG A (c • uv.1) (c • uv.2) t i) =
              fun t => c * solFG A uv.1 uv.2 t i :=
            funext fun t => solFG_smul A c uv.1 uv.2 t i
          simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
          rw [heq]
          have h1 := ((contDiffOn_pi.mp (isSolution_solFG A uv.1 uv.2).1 i).differentiableOn
            (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1))
          exact (h1.hasDerivAt.const_mul c).deriv }
  have hinj : Function.Injective initMap := by
    rw [injective_iff_map_eq_zero]
    intro uv huv
    have h0 : solFG A uv.1 uv.2 1 = 0 := congrArg Prod.fst huv
    have h0' : ∀ i, deriv (fun t => solFG A uv.1 uv.2 t i) 1 = 0 :=
      fun i => congrFun (congrArg Prod.snd huv) i
    have hzero : ∀ r : ℝ, 0 < r → solFG A uv.1 uv.2 r = 0 :=
      solution_eq_zero_of_init_zero (isSolution_solFG A uv.1 uv.2) h0 h0'
    have hasymp0 : ∃ C : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ i : Fin n,
        |solFG A uv.1 uv.2 r i - r⁻¹ * (0 : Fin n → ℝ) i -
          (1 / 2) * (r * Real.log r) * A.mulVec 0 i - r * (0 : Fin n → ℝ) i| ≤
          C * r ^ 3 * (1 + |Real.log r|) := by
      refine ⟨0, fun r hr i => ?_⟩
      simp [hzero r hr.1]
    have ⟨hu, hv⟩ := unique_uv_of_asymp A (solFG A uv.1 uv.2) (solFG_asymp A uv.1 uv.2) hasymp0
    exact Prod.ext hu hv
  have hsurj : Function.Surjective initMap :=
    LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨⟨u, v⟩, huv⟩ := hsurj (Y 1, fun i => deriv (fun t => Y t i) 1)
  refine ⟨u, v, fun r hr => ?_⟩
  have hdiff := isSolution_sub hY (isSolution_solFG A u v)
  have hd0 : (fun i => Y 1 i - solFG A u v 1 i) = 0 := by
    funext i
    have := congrFun (congrArg Prod.fst huv) i
    dsimp [initMap] at this
    simp only [Pi.zero_apply]
    linarith
  have hd0' : ∀ i, deriv (fun t => Y t i - solFG A u v t i) 1 = 0 := by
    intro i
    have h1 := ((contDiffOn_pi.mp hY.1 i).differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1))
    have h2 := ((contDiffOn_pi.mp (isSolution_solFG A u v).1 i).differentiableOn
      (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ) < 1))
    have hd : deriv (fun t => Y t i - solFG A u v t i) 1 =
        deriv (fun x => Y x i) 1 - deriv (fun x => solFG A u v x i) 1 :=
      (h1.hasDerivAt.sub h2.hasDerivAt).deriv
    rw [hd]
    have := congrFun (congrArg Prod.snd huv) i
    dsimp [initMap] at this
    linarith
  have hz := solution_eq_zero_of_init_zero hdiff hd0 hd0' r hr
  funext i
  have := congrFun hz i
  dsimp at this
  linarith

/-! ## Section 5: Proof of the five parts of `OMA.S_mo_359966.main` -/

private lemma solFG_tendsto_mul_r {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ)
    (i : Fin n) :
    Tendsto (fun r => r * solFG A u v r i) (𝓝[>] 0) (𝓝 (u i)) := by
  obtain ⟨C, hC⟩ := solFG_asymp A u v
  exact tendsto_mul_r_of_asymp A (solFG A u v) u v C hC i

private lemma solFG_tendsto_div_r {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ)
    (i : Fin n) (hui : u i = 0) (hAui : A.mulVec u i = 0) :
    Tendsto (fun r => r⁻¹ * solFG A u v r i) (𝓝[>] 0) (𝓝 (v i)) := by
  obtain ⟨C, hC⟩ := solFG_asymp A u v
  have hdiff : Tendsto (fun r : ℝ => r⁻¹ * solFG A u v r i - v i) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hlim : Tendsto (fun r : ℝ => |C| * (r ^ 2 * (1 + |Real.log r|))) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_sq_one_add_abs_log_zero.const_mul |C|
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards with r; exact norm_nonneg _
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
      have hr0 : 0 < r := hr.1
      have hrne : r ≠ 0 := hr0.ne'
      have hc := hC r hr i
      simp only [hui, hAui, mul_zero, sub_zero] at hc
      have hrew : r⁻¹ * solFG A u v r i - v i = r⁻¹ * (solFG A u v r i - r * v i) := by
        field_simp
      rw [Real.norm_eq_abs, hrew, abs_mul, abs_of_pos (inv_pos.mpr hr0)]
      calc r⁻¹ * |solFG A u v r i - r * v i|
          ≤ r⁻¹ * (C * r ^ 3 * (1 + |Real.log r|)) :=
            mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hr0.le)
        _ = C * (r ^ 2 * (1 + |Real.log r|)) := by field_simp
        _ ≤ |C| * (r ^ 2 * (1 + |Real.log r|)) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  simpa using hdiff.add_const (v i)

private lemma diag_pow_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i j : Fin n, i ≠ j → A i j = 0) (w : Fin n → ℝ) (k : ℕ) (i : Fin n) :
    (A ^ k).mulVec w i = (A i i) ^ k * w i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single i]
    · rw [ih, pow_succ']; ring
    · intro j _ hji; rw [hdiag i j hji.symm, zero_mul]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma part4_diagonal_iff (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (∀ (Y : ℝ → Fin n → ℝ), IsSolution A Y → ∀ i : Fin n, HasPowerMainOrder (fun r => Y r i)) ↔
      ∀ i j : Fin n, i ≠ j → A i j = 0 := by
  constructor
  · intro h i j hij
    by_contra hAij
    let u : Fin n → ℝ := Pi.single j 1
    let Y := solFG A u 0
    have hY := h Y (isSolution_solFG A u 0) i
    have hui : u i = 0 := Pi.single_eq_of_ne hij 1
    have hAui : A.mulVec u i = A i j := by
      simp [u, Matrix.mulVec, dotProduct, Pi.single_apply]
    obtain ⟨C, hC⟩ := solFG_asymp A u 0
    -- Show Y r i / (r * log r) → (1/2) * A i j
    have hlog_lim : Tendsto (fun r : ℝ => Y r i / (r * Real.log r)) (𝓝[>] 0)
        (𝓝 ((1 / 2) * A i j)) := by
      have hdiff : Tendsto (fun r : ℝ => Y r i / (r * Real.log r) - (1 / 2) * A i j)
          (𝓝[>] 0) (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have hlim : Tendsto (fun r : ℝ => |C| * (2 * r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
          simpa using (((continuous_pow 2).tendsto (0 : ℝ)).mono_left
            nhdsWithin_le_nhds).const_mul (2 * |C|) |>.congr fun r => by ring
        refine squeeze_zero' ?_ ?_ hlim
        · filter_upwards with r; exact norm_nonneg _
        · have hlog_le : ∀ᶠ r in 𝓝[>] (0 : ℝ), Real.log r ≤ -1 :=
            Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1))
          filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2), hlog_le] with r hr hlr
          have hr0 : 0 < r := hr.1
          have hlog_abs : 1 ≤ |Real.log r| := by
            rw [abs_of_nonpos (by linarith)]; linarith
          have hlog_ne : Real.log r ≠ 0 := by linarith
          have hrlog_ne : r * Real.log r ≠ 0 := mul_ne_zero hr0.ne' hlog_ne
          have hc := hC r hr i
          simp only [hui, hAui, Pi.zero_apply, mul_zero, sub_zero] at hc
          have hrew : Y r i / (r * Real.log r) - (1 / 2) * A i j =
              (Y r i - (1 / 2) * (r * Real.log r) * A i j) / (r * Real.log r) := by
            field_simp
          rw [Real.norm_eq_abs, hrew, abs_div, abs_mul, abs_of_pos hr0]
          calc |Y r i - (1 / 2) * (r * Real.log r) * A i j| / (r * |Real.log r|)
              ≤ (C * r ^ 3 * (1 + |Real.log r|)) / (r * |Real.log r|) :=
                div_le_div_of_nonneg_right hc (by positivity)
            _ ≤ (|C| * r ^ 3 * (2 * |Real.log r|)) / (r * |Real.log r|) := by
                refine div_le_div_of_nonneg_right ?_ (by positivity)
                have h1 : C * r ^ 3 ≤ |C| * r ^ 3 :=
                  mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
                have h2 : 1 + |Real.log r| ≤ 2 * |Real.log r| := by linarith
                calc C * r ^ 3 * (1 + |Real.log r|)
                    ≤ |C| * r ^ 3 * (1 + |Real.log r|) :=
                      mul_le_mul_of_nonneg_right h1 (by positivity)
                  _ ≤ |C| * r ^ 3 * (2 * |Real.log r|) :=
                      mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = |C| * (2 * r ^ 2) := by
                have hne : |Real.log r| ≠ 0 := by linarith
                field_simp
      simpa using hdiff.add_const ((1 / 2) * A i j)
    rcases hY with hzero | ⟨c, hc0, hcmul⟩ | ⟨c, hc0, hcdiv⟩
    · have h0lim : Tendsto (fun r : ℝ => Y r i / (r * Real.log r)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with r hr
          simp [hzero r hr])
      have := tendsto_nhds_unique hlog_lim h0lim
      exact hAij (by linarith)
    · have h0lim : Tendsto (fun r : ℝ => r * Y r i) (𝓝[>] 0) (𝓝 0) := by
        simpa [hui] using solFG_tendsto_mul_r A u 0 i
      exact hc0 (tendsto_nhds_unique hcmul h0lim)
    · -- r⁻¹ * Y r i = Real.log r * (Y r i / (r * Real.log r)), whose abs tends to +∞
      have habs_lim : Tendsto (fun r : ℝ => |r⁻¹ * Y r i|) (𝓝[>] 0) atTop := by
        have hmul : Tendsto (fun r : ℝ => |Real.log r| * |Y r i / (r * Real.log r)|)
            (𝓝[>] 0) atTop :=
          Filter.Tendsto.atTop_mul_pos (by positivity : 0 < |(1 / 2) * A i j|)
            tendsto_abs_log_atTop hlog_lim.abs
        refine hmul.congr' ?_
        have hlog_le : ∀ᶠ r in 𝓝[>] (0 : ℝ), Real.log r ≤ -1 :=
          Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1))
        filter_upwards [self_mem_nhdsWithin, hlog_le] with r hr hlr
        have hlog_ne : Real.log r ≠ 0 := by linarith
        have hr_ne : r ≠ 0 := hr.ne'
        rw [← abs_mul]
        congr 1
        field_simp
      have hfin : Tendsto (fun r : ℝ => |r⁻¹ * Y r i|) (𝓝[>] 0) (𝓝 |c|) := hcdiv.abs
      exact not_tendsto_atTop_of_tendsto_nhds hfin habs_lim
  · intro hdiag Y hY i
    obtain ⟨u, v, hYeq⟩ := exists_eq_solFG A Y hY
    by_cases hui : u i ≠ 0
    · right; left
      refine ⟨u i, hui, (solFG_tendsto_mul_r A u v i).congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [hYeq r hr]
    · push Not at hui
      have hAui : A.mulVec u i = 0 := by
        have := diag_pow_mulVec A hdiag u 1 i
        simpa [hui] using this
      by_cases hvi : v i ≠ 0
      · right; right
        refine ⟨v i, hvi, (solFG_tendsto_div_r A u v i hui hAui).congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with r hr
        rw [hYeq r hr]
      · push Not at hvi
        left
        intro r hr
        dsimp only
        rw [hYeq r hr]
        have hf0 : fCoef A v i = 0 := by
          funext k; simp [fCoef, diag_pow_mulVec A hdiag v k i, hvi]
        have hl0 : gLogCoef A u i = 0 := by
          funext k; simp [gLogCoef, diag_pow_mulVec A hdiag u (k + 1) i, hui]
        have hr0 : gRemCoef A u i = 0 := by
          funext k; simp [gRemCoef, diag_pow_mulVec A hdiag u (k + 1) i, hui]
        simp [solFG, solG, solF, oddSeries, hf0, hl0, hr0, hui]

private lemma part5_no_r_cubed_ratio (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA01 : A ⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩ ⟨1, lt_of_lt_of_le Nat.one_lt_two hn⟩ = 1)
    (hA0j : ∀ j : Fin n, j ≠ ⟨1, lt_of_lt_of_le Nat.one_lt_two hn⟩ →
      A ⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩ j = 0)
    (Y : ℝ → Fin n → ℝ) (hY : IsSolution A Y)
    (hY0 : ∃ r : ℝ, 0 < r ∧ Y r ⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩ ≠ 0) :
    Tendsto (fun r => r ^ 3 * Y r ⟨1, lt_of_lt_of_le Nat.one_lt_two hn⟩ /
      Y r ⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩) (𝓝[>] 0) (𝓝 0) := by
  let i0 : Fin n := ⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩
  let i1 : Fin n := ⟨1, lt_of_lt_of_le Nat.one_lt_two hn⟩
  obtain ⟨u, v, hYeq⟩ := exists_eq_solFG A Y hY
  have hshift : ∀ (w : Fin n → ℝ), A.mulVec w i0 = w i1 := by
    intro w
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i1]
    · rw [hA01, one_mul]
    · intro j _ hji1; rw [hA0j j hji1, zero_mul]
    · intro hi1; exact (hi1 (Finset.mem_univ i1)).elim
  have hpow_shift : ∀ (w : Fin n → ℝ) (k : ℕ), (A ^ (k + 1)).mulVec w i0 = (A ^ k).mulVec w i1 := by
    intro w k
    rw [pow_succ', ← Matrix.mulVec_mulVec, hshift]
  -- Reduce to solFG A u v
  suffices h : Tendsto (fun r => r ^ 3 * solFG A u v r i1 / solFG A u v r i0) (𝓝[>] 0) (𝓝 0) by
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [hYeq r hr]
  have hM : 0 ≤ matBound A * vecBound u := mul_nonneg (matBound_nonneg A) (vecBound_nonneg u)
  have hK : 0 ≤ matBound A := matBound_nonneg A
  have h2K : 0 ≤ 2 * matBound A := by linarith
  -- Case 0: u i0 ≠ 0
  by_cases hu0 : u i0 ≠ 0
  · have hlim0 := solFG_tendsto_mul_r A u v i0
    have hlim1 := solFG_tendsto_mul_r A u v i1
    have hpow3 : Tendsto (fun r : ℝ => r ^ 3) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_pow 3).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hq := hpow3.mul (hlim1.div hlim0 hu0)
    rw [zero_mul] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hrne : r ≠ 0 := hr.ne'
    dsimp only [Pi.mul_apply, Pi.div_apply]
    field_simp
  push Not at hu0
  -- Case 1: u i1 ≠ 0
  by_cases hu1 : u i1 ≠ 0
  · have hAu0 : A.mulVec u i0 = u i1 := hshift u
    obtain ⟨C, hC⟩ := solFG_asymp A u v
    have hlim0 : Tendsto (fun r : ℝ => solFG A u v r i0 / (r * Real.log r)) (𝓝[>] 0)
        (𝓝 ((1 / 2) * u i1)) := by
      have hdiff : Tendsto (fun r : ℝ => solFG A u v r i0 / (r * Real.log r) - (1 / 2) * u i1)
          (𝓝[>] 0) (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have hlim : Tendsto (fun r : ℝ =>
            |v i0| * |Real.log r|⁻¹ + |C| * (2 * r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
          have ha : Tendsto (fun r : ℝ => |v i0| * |Real.log r|⁻¹) (𝓝[>] 0) (𝓝 0) := by
            simpa using (tendsto_inv_atTop_zero.comp tendsto_abs_log_atTop).const_mul |v i0|
          have hb : Tendsto (fun r : ℝ => |C| * (2 * r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
            simpa using (((continuous_pow 2).tendsto (0 : ℝ)).mono_left
              nhdsWithin_le_nhds).const_mul (2 * |C|) |>.congr fun r => by ring
          simpa using ha.add hb
        refine squeeze_zero' ?_ ?_ hlim
        · filter_upwards with r; exact norm_nonneg _
        · have hlog_le : ∀ᶠ r in 𝓝[>] (0 : ℝ), Real.log r ≤ -1 :=
            Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1))
          filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2), hlog_le] with r hr hlr
          have hr0 : 0 < r := hr.1
          have hlog_abs : 1 ≤ |Real.log r| := by rw [abs_of_nonpos (by linarith)]; linarith
          have hlog_ne : Real.log r ≠ 0 := by linarith
          have hrew : solFG A u v r i0 / (r * Real.log r) - (1 / 2) * u i1 =
              (solFG A u v r i0 - (1 / 2) * (r * Real.log r) * u i1 - r * v i0) /
                (r * Real.log r) + v i0 / Real.log r := by
            have := hr0.ne'; field_simp; ring
          have hc := hC r hr i0
          simp only [hu0, hAu0, mul_zero, sub_zero] at hc
          rw [Real.norm_eq_abs, hrew]
          refine (abs_add_le _ _).trans ?_
          have ht1 : |(solFG A u v r i0 - (1 / 2) * (r * Real.log r) * u i1 - r * v i0) /
              (r * Real.log r)| ≤ |C| * (2 * r ^ 2) := by
            rw [abs_div, abs_mul, abs_of_pos hr0]
            calc |solFG A u v r i0 - (1 / 2) * (r * Real.log r) * u i1 - r * v i0| /
                    (r * |Real.log r|)
                ≤ (C * r ^ 3 * (1 + |Real.log r|)) / (r * |Real.log r|) :=
                  div_le_div_of_nonneg_right hc (by positivity)
              _ ≤ (|C| * r ^ 3 * (2 * |Real.log r|)) / (r * |Real.log r|) := by
                  refine div_le_div_of_nonneg_right ?_ (by positivity)
                  have h1 : C * r ^ 3 ≤ |C| * r ^ 3 :=
                    mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
                  have h2 : 1 + |Real.log r| ≤ 2 * |Real.log r| := by linarith
                  calc C * r ^ 3 * (1 + |Real.log r|)
                      ≤ |C| * r ^ 3 * (1 + |Real.log r|) :=
                        mul_le_mul_of_nonneg_right h1 (by positivity)
                    _ ≤ |C| * r ^ 3 * (2 * |Real.log r|) :=
                        mul_le_mul_of_nonneg_left h2 (by positivity)
              _ = |C| * (2 * r ^ 2) := by
                  have hne : |Real.log r| ≠ 0 := by linarith
                  field_simp
          have ht2 : |v i0 / Real.log r| = |v i0| * |Real.log r|⁻¹ := by
            rw [abs_div, div_eq_mul_inv]
          linarith
      simpa using hdiff.add_const ((1 / 2) * u i1)
    have hlim1 := solFG_tendsto_mul_r A u v i1
    have hq := tendsto_div_log_zero.mul (hlim1.div hlim0 (mul_ne_zero (by norm_num) hu1))
    rw [zero_mul] at hq
    refine hq.congr' ?_
    have hlog_le : ∀ᶠ r in 𝓝[>] (0 : ℝ), Real.log r ≤ -1 :=
      Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1))
    filter_upwards [self_mem_nhdsWithin, hlog_le] with r hr hlr
    have hrne : r ≠ 0 := hr.ne'
    have hlogne : Real.log r ≠ 0 := by linarith
    dsimp only [Pi.mul_apply, Pi.div_apply]
    field_simp
  push Not at hu1
  -- Case 2: v i0 ≠ 0
  by_cases hv0 : v i0 ≠ 0
  · have hAu0 : A.mulVec u i0 = 0 := by rw [hshift, hu1]
    have hlim0 := solFG_tendsto_div_r A u v i0 hu0 hAu0
    have hlim1 : Tendsto (fun r : ℝ => r * solFG A u v r i1) (𝓝[>] 0) (𝓝 0) := by
      simpa [hu1] using solFG_tendsto_mul_r A u v i1
    have hr1 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hq := hr1.mul (hlim1.div hlim0 hv0)
    rw [zero_mul] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hrne : r ≠ 0 := hr.ne'
    dsimp only [Pi.mul_apply, Pi.div_apply]
    field_simp
  push Not at hv0
  -- Case 3: u i0 = u i1 = v i0 = 0. Find least k ≥ 1 with (A^k u) i1 ≠ 0 or (A^(k-1) v) i1 ≠ 0
  have hex : ∃ k : ℕ, 1 ≤ k ∧ ((A ^ k).mulVec u i1 ≠ 0 ∨ (A ^ (k - 1)).mulVec v i1 ≠ 0) := by
    by_contra hall
    push Not at hall
    obtain ⟨r₀, hr₀, hne⟩ := hY0
    apply hne
    rw [hYeq r₀ hr₀]
    have hf0 : ∀ k, fCoef A v i0 k = 0 := by
      intro k
      cases k with
      | zero => simp [fCoef, hv0]
      | succ k =>
        have h := (hall (k + 1) (by omega)).2
        simp only [Nat.add_sub_cancel] at h
        rw [fCoef, hpow_shift, h, mul_zero]
    have hl0 : ∀ k, gLogCoef A u i0 k = 0 := by
      intro k
      cases k with
      | zero => rw [gLogCoef, pow_one, hshift, hu1, mul_zero]
      | succ k =>
        have h := (hall (k + 1) (by omega)).1
        rw [gLogCoef, hpow_shift, h, mul_zero]
    have hr0' : ∀ k, gRemCoef A u i0 k = 0 := by
      intro k
      cases k with
      | zero => simp [gRemCoef, harmC]
      | succ k =>
        have h := (hall (k + 1) (by omega)).1
        rw [gRemCoef, hpow_shift, h, mul_zero]
    change solFG A u v r₀ i0 = 0
    simp [solFG, solG, solF, oddSeries, hf0, hl0, hr0', hu0]
  classical
  let k0 : ℕ := Nat.find hex
  have hk0_spec := Nat.find_spec hex
  have hk0_ge1 : 1 ≤ k0 := hk0_spec.1
  have hk0_min : ∀ k : ℕ, 1 ≤ k → k < k0 →
      (A ^ k).mulVec u i1 = 0 ∧ (A ^ (k - 1)).mulVec v i1 = 0 := by
    intro k hk1 hlt
    have := Nat.find_min hex hlt
    push Not at this
    exact this hk1
  -- All lower terms in solFG A u v r i0 (for k < k0) vanish
  have hf_vanish0 : ∀ k < k0, fCoef A v i0 k = 0 := by
    intro k hk
    cases k with
    | zero => simp [fCoef, hv0]
    | succ k =>
      have h := (hk0_min (k + 1) (by omega) hk).2
      simp only [Nat.add_sub_cancel] at h
      rw [fCoef, hpow_shift, h, mul_zero]
  have hl_vanish0 : ∀ k < k0, gLogCoef A u i0 k = 0 := by
    intro k hk
    cases k with
    | zero => rw [gLogCoef, pow_one, hshift, hu1, mul_zero]
    | succ k =>
      have h := (hk0_min (k + 1) (by omega) hk).1
      rw [gLogCoef, hpow_shift, h, mul_zero]
  have hr_vanish0 : ∀ k < k0, gRemCoef A u i0 k = 0 := by
    intro k hk
    cases k with
    | zero => simp [gRemCoef, harmC]
    | succ k =>
      have h := (hk0_min (k + 1) (by omega) hk).1
      rw [gRemCoef, hpow_shift, h, mul_zero]
  -- All lower terms in solFG A u v r i1 (for m < k0 - 1) vanish
  have hf_vanish1 : ∀ m < k0 - 1, fCoef A v i1 m = 0 := by
    intro m hm
    have h := (hk0_min (m + 1) (by omega) (by omega)).2
    simp only [Nat.add_sub_cancel] at h
    rw [fCoef, h, mul_zero]
  have hl_vanish1 : ∀ m < k0 - 1, gLogCoef A u i1 m = 0 := by
    intro m hm
    have h := (hk0_min (m + 1) (by omega) (by omega)).1
    rw [gLogCoef, h, mul_zero]
  have hr_vanish1 : ∀ m < k0 - 1, gRemCoef A u i1 m = 0 := by
    intro m hm
    have h := (hk0_min (m + 1) (by omega) (by omega)).1
    rw [gRemCoef, h, mul_zero]
  -- Subcase 3a: (A^k0 u) i1 ≠ 0
  by_cases hAu_k0 : (A ^ k0).mulVec u i1 ≠ 0
  · obtain ⟨CF0, hCF0_0, hCF0⟩ :=
      oddSeries_tail_bound (vecBound_nonneg v) hK (fCoef_bound A v i0) k0
    obtain ⟨CL0, hCL0_0, hCL0⟩ :=
      oddSeries_tail_bound hM hK (gLogCoef_bound A u i0) (k0 + 1)
    obtain ⟨CR0, hCR0_0, hCR0⟩ :=
      oddSeries_tail_bound hM h2K (gRemCoef_bound A u i0) k0
    obtain ⟨CF1, hCF1_0, hCF1⟩ :=
      oddSeries_tail_bound (vecBound_nonneg v) hK (fCoef_bound A v i1) (k0 - 1)
    obtain ⟨CL1, hCL1_0, hCL1⟩ :=
      oddSeries_tail_bound hM hK (gLogCoef_bound A u i1) (k0 - 1)
    obtain ⟨CR1, hCR1_0, hCR1⟩ :=
      oddSeries_tail_bound hM h2K (gRemCoef_bound A u i1) (k0 - 1)
    set lead0 : ℝ := (1 / 2) * besselCoef k0 * (A ^ k0).mulVec u i1
    have hlead0_ne : lead0 ≠ 0 := by
      have hbc : besselCoef k0 ≠ 0 := by unfold besselCoef; positivity
      exact mul_ne_zero (mul_ne_zero (by norm_num) hbc) hAu_k0
    -- Show solFG i0 / (r^(2*k0+1) * log r) → lead0
    have hlim0 : Tendsto (fun r : ℝ => solFG A u v r i0 / (r ^ (2 * k0 + 1) * Real.log r))
        (𝓝[>] 0) (𝓝 lead0) := by
      have hdiff : Tendsto (fun r : ℝ =>
          solFG A u v r i0 / (r ^ (2 * k0 + 1) * Real.log r) - lead0) (𝓝[>] 0) (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have hlim : Tendsto (fun r : ℝ =>
            (1 / 2) * CL0 * r ^ 2 + (CR0 + CF0) * |Real.log r|⁻¹) (𝓝[>] 0) (𝓝 0) := by
          have ha : Tendsto (fun r : ℝ => (1 / 2) * CL0 * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
            simpa using (((continuous_pow 2).tendsto (0 : ℝ)).mono_left
              nhdsWithin_le_nhds).const_mul ((1 / 2) * CL0)
          have hb : Tendsto (fun r : ℝ => (CR0 + CF0) * |Real.log r|⁻¹) (𝓝[>] 0) (𝓝 0) := by
            simpa using (tendsto_inv_atTop_zero.comp tendsto_abs_log_atTop).const_mul (CR0 + CF0)
          simpa using ha.add hb
        refine squeeze_zero' ?_ ?_ hlim
        · filter_upwards with r; exact norm_nonneg _
        · have hlog_le : ∀ᶠ r in 𝓝[>] (0 : ℝ), Real.log r ≤ -1 :=
            Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1))
          filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1), hlog_le] with r hr hlr
          have hr0 : 0 < r := hr.1
          have hr1 : r ≤ 1 := hr.2.le
          have hlog_ne : Real.log r ≠ 0 := by linarith
          have hlog_abs_pos : 0 < |Real.log r| := abs_pos.mpr hlog_ne
          have hsumL0 : ∑ k ∈ Finset.range (k0 + 1), gLogCoef A u i0 k * r ^ (2 * k + 1) =
              besselCoef k0 * (A ^ k0).mulVec u i1 * r ^ (2 * k0 + 1) := by
            rw [Finset.sum_eq_single k0]
            · simp [gLogCoef, hpow_shift]
            · intro k hk hne
              have hlt : k < k0 := by
                have := Finset.mem_range.mp hk; omega
              simp [hl_vanish0 k hlt]
            · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
          have hsumF0 : ∑ k ∈ Finset.range k0, fCoef A v i0 k * r ^ (2 * k + 1) = 0 :=
            Finset.sum_eq_zero fun k hk => by simp [hf_vanish0 k (Finset.mem_range.mp hk)]
          have hsumR0 : ∑ k ∈ Finset.range k0, gRemCoef A u i0 k * r ^ (2 * k + 1) = 0 :=
            Finset.sum_eq_zero fun k hk => by simp [hr_vanish0 k (Finset.mem_range.mp hk)]
          have hL0' := hCL0 r hr0 hr1; rw [hsumL0] at hL0'
          have hF0' := hCF0 r hr0 hr1; rw [hsumF0, sub_zero] at hF0'
          have hR0' := hCR0 r hr0 hr1; rw [hsumR0, sub_zero] at hR0'
          have hrew : solFG A u v r i0 / (r ^ (2 * k0 + 1) * Real.log r) - lead0 =
              (1 / 2) * (oddSeries (gLogCoef A u i0) r -
                besselCoef k0 * (A ^ k0).mulVec u i1 * r ^ (2 * k0 + 1)) / r ^ (2 * k0 + 1) +
              (-oddSeries (gRemCoef A u i0) r + oddSeries (fCoef A v i0) r) /
                (r ^ (2 * k0 + 1) * Real.log r) := by
            simp only [solFG, solG, solF, hu0, mul_zero, zero_add, lead0]
            have hpne : r ^ (2 * k0 + 1) ≠ 0 := pow_ne_zero _ hr0.ne'
            field_simp; ring
          rw [Real.norm_eq_abs, hrew]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
              abs_of_pos (pow_pos hr0 _)]
            have hp : r ^ (2 * (k0 + 1) + 1) = r ^ (2 * k0 + 1) * r ^ 2 := by
              rw [show 2 * (k0 + 1) + 1 = (2 * k0 + 1) + 2 by omega, pow_add]
            calc (1 / 2) * |oddSeries (gLogCoef A u i0) r -
                    besselCoef k0 * (A ^ k0).mulVec u i1 * r ^ (2 * k0 + 1)| / r ^ (2 * k0 + 1)
                ≤ (1 / 2) * (CL0 * r ^ (2 * (k0 + 1) + 1)) / r ^ (2 * k0 + 1) := by
                  gcongr
              _ = (1 / 2) * CL0 * r ^ 2 := by
                  rw [hp]; have := pow_ne_zero (2 * k0 + 1) hr0.ne'; field_simp
          · rw [abs_div, abs_mul, abs_of_pos (pow_pos hr0 _)]
            have hnum : |-oddSeries (gRemCoef A u i0) r + oddSeries (fCoef A v i0) r| ≤
                (CR0 + CF0) * r ^ (2 * k0 + 1) := by
              calc |-oddSeries (gRemCoef A u i0) r + oddSeries (fCoef A v i0) r|
                  ≤ |-oddSeries (gRemCoef A u i0) r| + |oddSeries (fCoef A v i0) r| :=
                    abs_add_le _ _
                _ = |oddSeries (gRemCoef A u i0) r| + |oddSeries (fCoef A v i0) r| := by
                    rw [abs_neg]
                _ ≤ CR0 * r ^ (2 * k0 + 1) + CF0 * r ^ (2 * k0 + 1) := by linarith
                _ = (CR0 + CF0) * r ^ (2 * k0 + 1) := by ring
            calc |-oddSeries (gRemCoef A u i0) r + oddSeries (fCoef A v i0) r| /
                    (r ^ (2 * k0 + 1) * |Real.log r|)
                ≤ (CR0 + CF0) * r ^ (2 * k0 + 1) / (r ^ (2 * k0 + 1) * |Real.log r|) :=
                  div_le_div_of_nonneg_right hnum (by positivity)
              _ = (CR0 + CF0) * |Real.log r|⁻¹ := by
                  have := pow_ne_zero (2 * k0 + 1) hr0.ne'; field_simp
      simpa using hdiff.add_const lead0
    -- Bound |solFG i1| ≤ B * r^(2*k0-1) * |log r| so r * solFG i1 / (r^(2*k0-1) * log r) → 0
    have hnum_lim : Tendsto
        (fun r : ℝ => r * solFG A u v r i1 / (r ^ (2 * (k0 - 1) + 1) * Real.log r))
        (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hlim : Tendsto (fun r : ℝ => ((1 / 2) * CL1 + CR1 + CF1) * r) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).const_mul
          ((1 / 2) * CL1 + CR1 + CF1)
      refine squeeze_zero' ?_ ?_ hlim
      · filter_upwards with r; exact norm_nonneg _
      · have hlog_le : ∀ᶠ r in 𝓝[>] (0 : ℝ), Real.log r ≤ -1 :=
          Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1))
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1), hlog_le] with r hr hlr
        have hr0 : 0 < r := hr.1
        have hr1 : r ≤ 1 := hr.2.le
        have hlog_abs : 1 ≤ |Real.log r| := by rw [abs_of_nonpos (by linarith)]; linarith
        have hsumL1 : ∑ k ∈ Finset.range (k0 - 1), gLogCoef A u i1 k * r ^ (2 * k + 1) = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [hl_vanish1 k (Finset.mem_range.mp hk)]
        have hsumF1 : ∑ k ∈ Finset.range (k0 - 1), fCoef A v i1 k * r ^ (2 * k + 1) = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [hf_vanish1 k (Finset.mem_range.mp hk)]
        have hsumR1 : ∑ k ∈ Finset.range (k0 - 1), gRemCoef A u i1 k * r ^ (2 * k + 1) = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [hr_vanish1 k (Finset.mem_range.mp hk)]
        have hL1' := hCL1 r hr0 hr1; rw [hsumL1, sub_zero] at hL1'
        have hF1' := hCF1 r hr0 hr1; rw [hsumF1, sub_zero] at hF1'
        have hR1' := hCR1 r hr0 hr1; rw [hsumR1, sub_zero] at hR1'
        have hsol1 : |solFG A u v r i1| ≤
            ((1 / 2) * CL1 + CR1 + CF1) * (r ^ (2 * (k0 - 1) + 1) * |Real.log r|) := by
          simp only [solFG, solG, solF, hu1, mul_zero, zero_add]
          calc |(1 / 2) * Real.log r * oddSeries (gLogCoef A u i1) r -
                  oddSeries (gRemCoef A u i1) r + oddSeries (fCoef A v i1) r|
              ≤ |(1 / 2) * Real.log r * oddSeries (gLogCoef A u i1) r -
                  oddSeries (gRemCoef A u i1) r| + |oddSeries (fCoef A v i1) r| := abs_add_le _ _
            _ ≤ |(1 / 2) * Real.log r * oddSeries (gLogCoef A u i1) r| +
                  |oddSeries (gRemCoef A u i1) r| + |oddSeries (fCoef A v i1) r| := by
                linarith [abs_sub ((1 / 2) * Real.log r * oddSeries (gLogCoef A u i1) r)
                  (oddSeries (gRemCoef A u i1) r)]
            _ = (1 / 2) * |Real.log r| * |oddSeries (gLogCoef A u i1) r| +
                  |oddSeries (gRemCoef A u i1) r| + |oddSeries (fCoef A v i1) r| := by
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            _ ≤ (1 / 2) * |Real.log r| * (CL1 * r ^ (2 * (k0 - 1) + 1)) +
                  CR1 * r ^ (2 * (k0 - 1) + 1) + CF1 * r ^ (2 * (k0 - 1) + 1) := by
                have := mul_le_mul_of_nonneg_left hL1'
                  (by positivity : (0 : ℝ) ≤ (1 / 2) * |Real.log r|)
                linarith
            _ ≤ ((1 / 2) * CL1 + CR1 + CF1) * (r ^ (2 * (k0 - 1) + 1) * |Real.log r|) := by
                have hCR : CR1 * r ^ (2 * (k0 - 1) + 1) ≤
                    CR1 * (r ^ (2 * (k0 - 1) + 1) * |Real.log r|) := by
                  calc CR1 * r ^ (2 * (k0 - 1) + 1)
                      = (CR1 * r ^ (2 * (k0 - 1) + 1)) * 1 := by ring
                    _ ≤ (CR1 * r ^ (2 * (k0 - 1) + 1)) * |Real.log r| :=
                        mul_le_mul_of_nonneg_left hlog_abs (by positivity)
                    _ = CR1 * (r ^ (2 * (k0 - 1) + 1) * |Real.log r|) := by ring
                have hCF : CF1 * r ^ (2 * (k0 - 1) + 1) ≤
                    CF1 * (r ^ (2 * (k0 - 1) + 1) * |Real.log r|) := by
                  calc CF1 * r ^ (2 * (k0 - 1) + 1)
                      = (CF1 * r ^ (2 * (k0 - 1) + 1)) * 1 := by ring
                    _ ≤ (CF1 * r ^ (2 * (k0 - 1) + 1)) * |Real.log r| :=
                        mul_le_mul_of_nonneg_left hlog_abs (by positivity)
                    _ = CF1 * (r ^ (2 * (k0 - 1) + 1) * |Real.log r|) := by ring
                linarith
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos hr0,
          abs_of_pos (pow_pos hr0 _)]
        calc r * |solFG A u v r i1| / (r ^ (2 * (k0 - 1) + 1) * |Real.log r|)
            ≤ r * (((1 / 2) * CL1 + CR1 + CF1) * (r ^ (2 * (k0 - 1) + 1) * |Real.log r|)) /
                (r ^ (2 * (k0 - 1) + 1) * |Real.log r|) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsol1 hr0.le) (by positivity)
          _ = ((1 / 2) * CL1 + CR1 + CF1) * r := by
              have hne1 : r ^ (2 * (k0 - 1) + 1) ≠ 0 := pow_ne_zero _ hr0.ne'
              have hne2 : |Real.log r| ≠ 0 := by linarith
              field_simp
    have hq := hnum_lim.div hlim0 hlead0_ne
    rw [zero_div] at hq
    refine hq.congr' ?_
    have hlog_le : ∀ᶠ r in 𝓝[>] (0 : ℝ), Real.log r ≤ -1 :=
      Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1))
    filter_upwards [self_mem_nhdsWithin, hlog_le] with r hr hlr
    have hrne : r ≠ 0 := hr.ne'
    have hlogne : Real.log r ≠ 0 := by linarith
    have hp : r ^ (2 * k0 + 1) = r ^ (2 * (k0 - 1) + 1) * r ^ 2 := by
      rw [← pow_add]; congr 1; omega
    dsimp only [Pi.div_apply]
    rw [hp]
    have hne1 : r ^ (2 * (k0 - 1) + 1) ≠ 0 := pow_ne_zero _ hrne
    field_simp
  -- Subcase 3b: (A^k0 u) i1 = 0 and (A^(k0 - 1) v) i1 ≠ 0
  push Not at hAu_k0
  have hAv_k0 : (A ^ (k0 - 1)).mulVec v i1 ≠ 0 :=
    hk0_spec.2.resolve_left (not_not.mpr hAu_k0)
  have hl_vanish0' : ∀ k < k0 + 1, gLogCoef A u i0 k = 0 := by
    intro k hk
    by_cases hlt : k < k0
    · exact hl_vanish0 k hlt
    · have heq : k = k0 := by omega
      subst heq; simp [gLogCoef, hpow_shift, hAu_k0]
  have hr_vanish0' : ∀ k < k0 + 1, gRemCoef A u i0 k = 0 := by
    intro k hk
    by_cases hlt : k < k0
    · exact hr_vanish0 k hlt
    · have heq : k = k0 := by omega
      subst heq; simp [gRemCoef, hpow_shift, hAu_k0]
  have hl_vanish1' : ∀ m < k0, gLogCoef A u i1 m = 0 := by
    intro m hm
    by_cases hlt : m < k0 - 1
    · exact hl_vanish1 m hlt
    · have heq : m + 1 = k0 := by omega
      simp [gLogCoef, heq, hAu_k0]
  have hr_vanish1' : ∀ m < k0, gRemCoef A u i1 m = 0 := by
    intro m hm
    by_cases hlt : m < k0 - 1
    · exact hr_vanish1 m hlt
    · have heq : m + 1 = k0 := by omega
      simp [gRemCoef, heq, hAu_k0]
  obtain ⟨CF0, hCF0_0, hCF0⟩ :=
    oddSeries_tail_bound (vecBound_nonneg v) hK (fCoef_bound A v i0) (k0 + 1)
  obtain ⟨CL0, hCL0_0, hCL0⟩ :=
    oddSeries_tail_bound hM hK (gLogCoef_bound A u i0) (k0 + 1)
  obtain ⟨CR0, hCR0_0, hCR0⟩ :=
    oddSeries_tail_bound hM h2K (gRemCoef_bound A u i0) (k0 + 1)
  obtain ⟨CF1, hCF1_0, hCF1⟩ :=
    oddSeries_tail_bound (vecBound_nonneg v) hK (fCoef_bound A v i1) (k0 - 1)
  obtain ⟨CL1, hCL1_0, hCL1⟩ :=
    oddSeries_tail_bound hM hK (gLogCoef_bound A u i1) k0
  obtain ⟨CR1, hCR1_0, hCR1⟩ :=
    oddSeries_tail_bound hM h2K (gRemCoef_bound A u i1) k0
  set lead0 : ℝ := besselCoef k0 * (A ^ (k0 - 1)).mulVec v i1
  have hlead0_ne : lead0 ≠ 0 := by
    have hbc : besselCoef k0 ≠ 0 := by unfold besselCoef; positivity
    exact mul_ne_zero hbc hAv_k0
  -- Show solFG i0 / r^(2*k0+1) → lead0
  have hlim0 : Tendsto (fun r : ℝ => solFG A u v r i0 / r ^ (2 * k0 + 1)) (𝓝[>] 0) (𝓝 lead0) := by
    have hdiff : Tendsto (fun r : ℝ => solFG A u v r i0 / r ^ (2 * k0 + 1) - lead0)
        (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hlim : Tendsto (fun r : ℝ =>
          ((1 / 2) * CL0 + CR0 + CF0) * (r ^ 2 * (1 + |Real.log r|))) (𝓝[>] 0) (𝓝 0) := by
        simpa using tendsto_sq_one_add_abs_log_zero.const_mul ((1 / 2) * CL0 + CR0 + CF0)
      refine squeeze_zero' ?_ ?_ hlim
      · filter_upwards with r; exact norm_nonneg _
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with r hr
        have hr0 : 0 < r := hr.1
        have hr1 : r ≤ 1 := hr.2.le
        have hsumF0 : ∑ k ∈ Finset.range (k0 + 1), fCoef A v i0 k * r ^ (2 * k + 1) =
            lead0 * r ^ (2 * k0 + 1) := by
          rw [Finset.sum_eq_single k0]
          · have heq : k0 = (k0 - 1) + 1 := by omega
            simp only [fCoef, lead0]
            conv_lhs => rw [heq]
            rw [hpow_shift, ← heq]
          · intro k hk hne
            have hlt : k < k0 := by have := Finset.mem_range.mp hk; omega
            simp [hf_vanish0 k hlt]
          · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
        have hsumL0 : ∑ k ∈ Finset.range (k0 + 1), gLogCoef A u i0 k * r ^ (2 * k + 1) = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [hl_vanish0' k (Finset.mem_range.mp hk)]
        have hsumR0 : ∑ k ∈ Finset.range (k0 + 1), gRemCoef A u i0 k * r ^ (2 * k + 1) = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [hr_vanish0' k (Finset.mem_range.mp hk)]
        have hF0' := hCF0 r hr0 hr1; rw [hsumF0] at hF0'
        have hL0' := hCL0 r hr0 hr1; rw [hsumL0, sub_zero] at hL0'
        have hR0' := hCR0 r hr0 hr1; rw [hsumR0, sub_zero] at hR0'
        have hp : r ^ (2 * (k0 + 1) + 1) = r ^ (2 * k0 + 1) * r ^ 2 := by
          rw [show 2 * (k0 + 1) + 1 = (2 * k0 + 1) + 2 by omega, pow_add]
        have hrew : solFG A u v r i0 / r ^ (2 * k0 + 1) - lead0 =
            ((1 / 2) * Real.log r * oddSeries (gLogCoef A u i0) r -
              oddSeries (gRemCoef A u i0) r +
              (oddSeries (fCoef A v i0) r - lead0 * r ^ (2 * k0 + 1))) / r ^ (2 * k0 + 1) := by
          simp only [solFG, solG, solF, hu0, mul_zero, zero_add]
          have := pow_ne_zero (2 * k0 + 1) hr0.ne'
          field_simp; ring
        rw [Real.norm_eq_abs, hrew, abs_div, abs_of_pos (pow_pos hr0 _)]
        have hnum : |(1 / 2) * Real.log r * oddSeries (gLogCoef A u i0) r -
            oddSeries (gRemCoef A u i0) r +
            (oddSeries (fCoef A v i0) r - lead0 * r ^ (2 * k0 + 1))| ≤
            ((1 / 2) * CL0 + CR0 + CF0) * (r ^ (2 * k0 + 1) * (r ^ 2 * (1 + |Real.log r|))) := by
          calc |(1 / 2) * Real.log r * oddSeries (gLogCoef A u i0) r -
                  oddSeries (gRemCoef A u i0) r +
                  (oddSeries (fCoef A v i0) r - lead0 * r ^ (2 * k0 + 1))|
              ≤ |(1 / 2) * Real.log r * oddSeries (gLogCoef A u i0) r -
                  oddSeries (gRemCoef A u i0) r| +
                  |oddSeries (fCoef A v i0) r - lead0 * r ^ (2 * k0 + 1)| := abs_add_le _ _
            _ ≤ (1 / 2) * |Real.log r| * |oddSeries (gLogCoef A u i0) r| +
                  |oddSeries (gRemCoef A u i0) r| +
                  |oddSeries (fCoef A v i0) r - lead0 * r ^ (2 * k0 + 1)| := by
                have := abs_sub ((1 / 2) * Real.log r * oddSeries (gLogCoef A u i0) r)
                  (oddSeries (gRemCoef A u i0) r)
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
                linarith
            _ ≤ (1 / 2) * |Real.log r| * (CL0 * r ^ (2 * (k0 + 1) + 1)) +
                  CR0 * r ^ (2 * (k0 + 1) + 1) + CF0 * r ^ (2 * (k0 + 1) + 1) := by
                have := mul_le_mul_of_nonneg_left hL0'
                  (by positivity : (0 : ℝ) ≤ (1 / 2) * |Real.log r|)
                linarith
            _ ≤ ((1 / 2) * CL0 + CR0 + CF0) *
                  (r ^ (2 * k0 + 1) * (r ^ 2 * (1 + |Real.log r|))) := by
                rw [hp]
                set P : ℝ := r ^ (2 * k0 + 1) * r ^ 2
                have hP : 0 ≤ P := by positivity
                have h1 : (1 / 2) * |Real.log r| * (CL0 * P) ≤
                    (1 / 2) * CL0 * (P * (1 + |Real.log r|)) := by
                  have hlog : |Real.log r| ≤ 1 + |Real.log r| := by linarith
                  calc (1 / 2) * |Real.log r| * (CL0 * P)
                      = ((1 / 2) * CL0 * P) * |Real.log r| := by ring
                    _ ≤ ((1 / 2) * CL0 * P) * (1 + |Real.log r|) :=
                        mul_le_mul_of_nonneg_left hlog (by positivity)
                    _ = (1 / 2) * CL0 * (P * (1 + |Real.log r|)) := by ring
                have h2 : CR0 * P ≤ CR0 * (P * (1 + |Real.log r|)) := by
                  have h1l : (1 : ℝ) ≤ 1 + |Real.log r| := by linarith [abs_nonneg (Real.log r)]
                  calc CR0 * P = (CR0 * P) * 1 := by ring
                    _ ≤ (CR0 * P) * (1 + |Real.log r|) :=
                        mul_le_mul_of_nonneg_left h1l (by positivity)
                    _ = CR0 * (P * (1 + |Real.log r|)) := by ring
                have h3 : CF0 * P ≤ CF0 * (P * (1 + |Real.log r|)) := by
                  have h1l : (1 : ℝ) ≤ 1 + |Real.log r| := by linarith [abs_nonneg (Real.log r)]
                  calc CF0 * P = (CF0 * P) * 1 := by ring
                    _ ≤ (CF0 * P) * (1 + |Real.log r|) :=
                        mul_le_mul_of_nonneg_left h1l (by positivity)
                    _ = CF0 * (P * (1 + |Real.log r|)) := by ring
                have hrhs : ((1 / 2) * CL0 + CR0 + CF0) *
                    (r ^ (2 * k0 + 1) * (r ^ 2 * (1 + |Real.log r|))) =
                    (1 / 2) * CL0 * (P * (1 + |Real.log r|)) +
                    CR0 * (P * (1 + |Real.log r|)) + CF0 * (P * (1 + |Real.log r|)) := by
                  simp only [P]; ring
                linarith
        calc _ ≤ ((1 / 2) * CL0 + CR0 + CF0) *
              (r ^ (2 * k0 + 1) * (r ^ 2 * (1 + |Real.log r|))) / r ^ (2 * k0 + 1) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = ((1 / 2) * CL0 + CR0 + CF0) * (r ^ 2 * (1 + |Real.log r|)) := by
              have := pow_ne_zero (2 * k0 + 1) hr0.ne'; field_simp
    simpa using hdiff.add_const lead0
  -- Show r * solFG i1 / r^(2*(k0-1)+1) → 0
  have hnum_lim : Tendsto (fun r : ℝ => r * solFG A u v r i1 / r ^ (2 * (k0 - 1) + 1))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hlim : Tendsto (fun r : ℝ =>
        ((1 / 2) * CL1 + CR1) * (r ^ 2 * (1 + |Real.log r|)) + CF1 * r) (𝓝[>] 0) (𝓝 0) := by
      have ha := tendsto_sq_one_add_abs_log_zero.const_mul ((1 / 2) * CL1 + CR1)
      have hb : Tendsto (fun r : ℝ => CF1 * r) (𝓝[>] 0) (𝓝 (CF1 * 0)) :=
        ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).const_mul CF1
      simpa using ha.add hb
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards with r; exact norm_nonneg _
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with r hr
      have hr0 : 0 < r := hr.1
      have hr1 : r ≤ 1 := hr.2.le
      have hsumL1 : ∑ k ∈ Finset.range k0, gLogCoef A u i1 k * r ^ (2 * k + 1) = 0 :=
        Finset.sum_eq_zero fun k hk => by simp [hl_vanish1' k (Finset.mem_range.mp hk)]
      have hsumR1 : ∑ k ∈ Finset.range k0, gRemCoef A u i1 k * r ^ (2 * k + 1) = 0 :=
        Finset.sum_eq_zero fun k hk => by simp [hr_vanish1' k (Finset.mem_range.mp hk)]
      have hsumF1 : ∑ k ∈ Finset.range (k0 - 1), fCoef A v i1 k * r ^ (2 * k + 1) = 0 :=
        Finset.sum_eq_zero fun k hk => by simp [hf_vanish1 k (Finset.mem_range.mp hk)]
      have hL1' := hCL1 r hr0 hr1; rw [hsumL1, sub_zero] at hL1'
      have hR1' := hCR1 r hr0 hr1; rw [hsumR1, sub_zero] at hR1'
      have hF1' := hCF1 r hr0 hr1; rw [hsumF1, sub_zero] at hF1'
      have hp : r ^ (2 * k0 + 1) = r ^ (2 * (k0 - 1) + 1) * r ^ 2 := by
        rw [← pow_add]; congr 1; omega
      have hsol1 : r * |solFG A u v r i1| ≤
          r ^ (2 * (k0 - 1) + 1) *
            (((1 / 2) * CL1 + CR1) * (r ^ 2 * (1 + |Real.log r|)) + CF1 * r) := by
        simp only [solFG, solG, solF, hu1, mul_zero, zero_add]
        have h1 : |(1 / 2) * Real.log r * oddSeries (gLogCoef A u i1) r -
            oddSeries (gRemCoef A u i1) r + oddSeries (fCoef A v i1) r| ≤
            (1 / 2) * |Real.log r| * (CL1 * r ^ (2 * k0 + 1)) + CR1 * r ^ (2 * k0 + 1) +
            CF1 * r ^ (2 * (k0 - 1) + 1) := by
          calc _ ≤ |(1 / 2) * Real.log r * oddSeries (gLogCoef A u i1) r -
                oddSeries (gRemCoef A u i1) r| + |oddSeries (fCoef A v i1) r| := abs_add_le _ _
            _ ≤ (1 / 2) * |Real.log r| * |oddSeries (gLogCoef A u i1) r| +
                |oddSeries (gRemCoef A u i1) r| + |oddSeries (fCoef A v i1) r| := by
                have := abs_sub ((1 / 2) * Real.log r * oddSeries (gLogCoef A u i1) r)
                  (oddSeries (gRemCoef A u i1) r)
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
                linarith
            _ ≤ _ := by
                have := mul_le_mul_of_nonneg_left hL1'
                  (by positivity : (0 : ℝ) ≤ (1 / 2) * |Real.log r|)
                linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hr0.le
        rw [hp] at h2
        set Q : ℝ := r ^ (2 * (k0 - 1) + 1)
        have hQ : 0 ≤ Q := by positivity
        have hr3 : r * r ^ 2 ≤ r ^ 2 := by nlinarith
        have ht1 : r * ((1 / 2) * |Real.log r| * (CL1 * (Q * r ^ 2))) ≤
            Q * ((1 / 2) * CL1 * (r ^ 2 * (1 + |Real.log r|))) := by
          have hlog : |Real.log r| ≤ 1 + |Real.log r| := by linarith
          calc r * ((1 / 2) * |Real.log r| * (CL1 * (Q * r ^ 2)))
              = ((1 / 2) * CL1 * Q) * (r * r ^ 2) * |Real.log r| := by ring
            _ ≤ ((1 / 2) * CL1 * Q) * r ^ 2 * (1 + |Real.log r|) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hr3 (by positivity))
                  hlog (abs_nonneg _) (by positivity)
            _ = Q * ((1 / 2) * CL1 * (r ^ 2 * (1 + |Real.log r|))) := by ring
        have ht2 : r * (CR1 * (Q * r ^ 2)) ≤ Q * (CR1 * (r ^ 2 * (1 + |Real.log r|))) := by
          have h1l : (1 : ℝ) ≤ 1 + |Real.log r| := by linarith [abs_nonneg (Real.log r)]
          calc r * (CR1 * (Q * r ^ 2))
              = (CR1 * Q) * (r * r ^ 2) * 1 := by ring
            _ ≤ (CR1 * Q) * r ^ 2 * (1 + |Real.log r|) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hr3 (by positivity))
                  h1l (by norm_num) (by positivity)
            _ = Q * (CR1 * (r ^ 2 * (1 + |Real.log r|))) := by ring
        have hrhs : Q * (((1 / 2) * CL1 + CR1) * (r ^ 2 * (1 + |Real.log r|)) + CF1 * r) =
            Q * ((1 / 2) * CL1 * (r ^ 2 * (1 + |Real.log r|))) +
            Q * (CR1 * (r ^ 2 * (1 + |Real.log r|))) + r * (CF1 * Q) := by ring
        linarith
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hr0, abs_of_pos (pow_pos hr0 _)]
      calc r * |solFG A u v r i1| / r ^ (2 * (k0 - 1) + 1)
          ≤ r ^ (2 * (k0 - 1) + 1) *
              (((1 / 2) * CL1 + CR1) * (r ^ 2 * (1 + |Real.log r|)) + CF1 * r) /
              r ^ (2 * (k0 - 1) + 1) :=
            div_le_div_of_nonneg_right hsol1 (by positivity)
        _ = ((1 / 2) * CL1 + CR1) * (r ^ 2 * (1 + |Real.log r|)) + CF1 * r := by
            have := pow_ne_zero (2 * (k0 - 1) + 1) hr0.ne'; field_simp
  have hq := hnum_lim.div hlim0 hlead0_ne
  rw [zero_div] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hrne : r ≠ 0 := hr.ne'
  have hp : r ^ (2 * k0 + 1) = r ^ (2 * (k0 - 1) + 1) * r ^ 2 := by
    rw [← pow_add]; congr 1; omega
  dsimp only [Pi.div_apply]
  rw [hp]
  have hne1 : r ^ (2 * (k0 - 1) + 1) ≠ 0 := pow_ne_zero _ hrne
  field_simp

end Mo359966Proof

open Filter Topology OMA.S_mo_359966 Mo359966Proof

theorem OMA.solution : type_of% @OMA.S_mo_359966.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n A Y hY
    obtain ⟨u, v, hYeq⟩ := exists_eq_solFG A Y hY
    refine ⟨(u, v), ?_, ?_⟩
    · obtain ⟨C, hC⟩ := solFG_asymp A u v
      exact ⟨C, fun r hr i => by rw [hYeq r hr.1]; exact hC r hr i⟩
    · intro uv huv
      obtain ⟨C, hC⟩ := solFG_asymp A u v
      have h1 : ∃ C : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ i : Fin n,
          |Y r i - r⁻¹ * u i - (1 / 2) * (r * Real.log r) * A.mulVec u i - r * v i| ≤
            C * r ^ 3 * (1 + |Real.log r|) :=
        ⟨C, fun r hr i => by rw [hYeq r hr.1]; exact hC r hr i⟩
      have ⟨hu, hv⟩ := unique_uv_of_asymp A Y huv h1
      exact Prod.ext hu hv
  · intro n A u v
    exact ⟨solFG A u v, isSolution_solFG A u v, solFG_asymp A u v⟩
  · intro n A Y hY ⟨r₀, hr₀, hYne⟩
    obtain ⟨u, v, hYeq⟩ := exists_eq_solFG A Y hY
    by_cases hu : u ≠ 0
    · left
      refine ⟨u, hu, tendsto_pi_nhds.mpr fun i => ?_⟩
      refine (solFG_tendsto_mul_r A u v i).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp [hYeq r hr]
    · push Not at hu
      by_cases hv : v ≠ 0
      · right
        refine ⟨v, hv, tendsto_pi_nhds.mpr fun i => ?_⟩
        refine (solFG_tendsto_div_r A u v i (by simp [hu]) (by simp [hu])).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        simp [hYeq r hr]
      · push Not at hv
        exfalso
        apply hYne
        rw [hYeq r₀ hr₀]
        funext i
        simp [solFG, solG, solF, oddSeries, fCoef, gLogCoef, gRemCoef, hu, hv]
  · exact part4_diagonal_iff
  · intro n hn A _ _ hA01 hA0j Y hY hY0
    exact part5_no_r_cubed_ratio n hn A hA01 hA0j Y hY hY0
