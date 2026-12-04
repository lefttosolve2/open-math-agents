import OMAStatements.S_mo_218785
open OMA.S_mo_218785
open Set Filter
open scoped Topology

namespace OMA.Mo218785

noncomputable def p (s : ℝ) : ℝ := s ^ (-(1 : ℝ) / 2)
noncomputable def q (s : ℝ) : ℝ := s ^ (-(3 : ℝ) / 2)
noncomputable def r (s : ℝ) : ℝ := s ^ (-(5 : ℝ) / 2)

lemma pq {s : ℝ} (hs : 0 < s) : q s * s = p s := by
  unfold p q
  conv_lhs => arg 2; rw [← Real.rpow_one s]
  rw [← Real.rpow_add hs]
  congr 1
  norm_num

lemma qr {s : ℝ} (hs : 0 < s) : r s * s = q s := by
  unfold q r
  conv_lhs => arg 2; rw [← Real.rpow_one s]
  rw [← Real.rpow_add hs]
  congr 1
  norm_num

lemma dp {s : ℝ} (hs : 0 < s) : HasDerivAt p (-(1 / 2 : ℝ) * q s) s := by
  have h := Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl hs.ne')
  refine h.congr_deriv ?_
  unfold q
  congr 2 <;> norm_num

lemma dq {s : ℝ} (hs : 0 < s) : HasDerivAt q (-(3 / 2 : ℝ) * r s) s := by
  have h := Real.hasDerivAt_rpow_const (p := -(3 : ℝ) / 2) (Or.inl hs.ne')
  refine h.congr_deriv ?_
  unfold r
  congr 2 <;> norm_num

lemma invpow {s : ℝ} (hs : 0 < s) : (s ^ 2) ^ ((5 : ℝ) / 4) = (r s)⁻¹ := by
  unfold r
  rw [show -(5 : ℝ) / 2 = -((5 : ℝ) / 2) by ring, Real.rpow_neg hs.le, inv_inv]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
  norm_num

lemma dsq (s : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
  have h : HasDerivAt (fun x : ℝ => x * x) (1 * s + s * 1) s :=
    (hasDerivAt_id s).mul (hasDerivAt_id s)
  simpa only [pow_two] using h.congr_deriv (show 1 * s + s * 1 = 2 * s by ring)

lemma transform {a b : ℝ} {y y' y'' : ℝ → ℝ}
    (hy : ∀ t : ℝ, 1 < t →
      HasDerivAt y (y' t) t ∧ HasDerivAt y' (y'' t) t ∧
        y'' t + coeff a b t * y t = 0) :
    let u := fun s : ℝ => p s * y (s ^ 2)
    let w := fun s : ℝ => 2 * (s * p s) * y' (s ^ 2) - q s / 2 * y (s ^ 2)
    ∀ s : ℝ, 1 < s →
      HasDerivAt u (w s) s ∧
      HasDerivAt w ((-4 * a + 4 * b * p s * Real.cos (2 * s ^ 2)) * u s) s := by
  dsimp
  intro s hs
  have hpos : 0 < s := by linarith
  have hs2 : 1 < s ^ 2 := by nlinarith
  obtain ⟨hy₁, hy₂, he⟩ := hy (s ^ 2) hs2
  have hsq := dsq s
  have h1 := hy₁.comp s (h := fun x : ℝ => x ^ 2) hsq
  have h2 := hy₂.comp s (h := fun x : ℝ => x ^ 2) hsq
  constructor
  · exact ((dp hpos).mul h1).congr_deriv (by simp only [Function.comp_apply]; ring)
  · have hh := ((((hasDerivAt_id s).mul (dp hpos)).const_mul 2).mul h2).sub
        (((dq hpos).div_const 2).mul h1)
    have hcalc : 4 * s ^ 2 * p s * coeff a b (s ^ 2) =
        3 / 4 * r s + (4 * a - 4 * b * p s * Real.cos (2 * s ^ 2)) * p s := by
      unfold coeff
      rw [invpow hpos, div_inv_eq_mul]
      have hp : p s = r s * s ^ 2 := by rw [pow_two, ← mul_assoc, qr hpos, pq hpos]
      calc
        _ = 3 / 4 * (p s / s ^ 2) + 4 * a * p s -
            4 * b * (s ^ 2 * r s) * p s * Real.cos (2 * s ^ 2) := by
              field_simp [hpos.ne']; ring
        _ = _ := by
          have hr : p s / s ^ 2 = r s := (div_eq_iff (pow_ne_zero _ hpos.ne')).2 hp
          rw [hr, mul_comm (s ^ 2) (r s), ← hp]
          ring
    refine hh.congr_deriv ?_
    symm
    simp only [Function.comp_apply, Pi.mul_apply, id_eq]
    have hy'' : y'' (s ^ 2) = -coeff a b (s ^ 2) * y (s ^ 2) := by linarith
    rw [hy'']
    calc
      _ = (3 / 4 * r s - 4 * s ^ 2 * p s * coeff a b (s ^ 2)) * y (s ^ 2) := by rw [hcalc]; ring
      _ = _ := by
        have h := pq hpos
        linear_combination 2 * y' (s ^ 2) * h

noncomputable def corr (b s : ℝ) : ℝ := b * q s * Real.sin (2 * s ^ 2)
noncomputable def err (b s : ℝ) : ℝ := 3 / 2 * b * r s * Real.sin (2 * s ^ 2) - corr b s ^ 2

lemma dcorr (b : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (corr b)
      (4 * b * p s * Real.cos (2 * s ^ 2) - 3 / 2 * b * r s * Real.sin (2 * s ^ 2)) s := by
  have hh := (Real.hasDerivAt_sin (2 * s ^ 2)).comp s
    (h := fun x : ℝ => 2 * x ^ 2) ((dsq s).const_mul 2)
  refine (((dq hs).const_mul b).mul hh).congr_deriv ?_
  simp only [Function.comp_apply]
  linear_combination (4 * b * Real.cos (2 * s ^ 2)) * pq hs

lemma corr_bound {b s : ℝ} (hb : 0 < b) (hs : 1 < s) :
    |corr b s| ≤ b * q s := by
  have hq : 0 ≤ q s := Real.rpow_nonneg (by linarith) _
  unfold corr
  rw [abs_mul, abs_of_nonneg (mul_nonneg hb.le hq)]
  simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (2 * s ^ 2))
    (mul_nonneg hb.le hq)

lemma q_le_one {s : ℝ} (hs : 1 < s) : q s ≤ 1 := by
  unfold q
  rw [← Real.rpow_zero s]
  exact Real.rpow_le_rpow_of_exponent_le hs.le (by norm_num)

lemma err_bound {b s : ℝ} (hb : 0 < b) (hs : 1 < s) :
    |err b s| ≤ (3 / 2 * b + b ^ 2) * q s := by
  have hq : 0 ≤ q s := Real.rpow_nonneg (by linarith) _
  have hr : 0 ≤ r s := Real.rpow_nonneg (by linarith) _
  have hrq : r s ≤ q s := Real.rpow_le_rpow_of_exponent_le hs.le (by norm_num)
  have hc : 0 ≤ 3 / 2 * b := by positivity
  have h₁ : |3 / 2 * b * r s * Real.sin (2 * s ^ 2)| ≤ 3 / 2 * b * q s := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hc hr)]
    calc
      _ ≤ (3 / 2 * b * r s) * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (mul_nonneg hc hr)
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hrq hc
  have h₂ : |corr b s ^ 2| ≤ b ^ 2 * q s := by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    calc
      _ ≤ (b * q s) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (corr_bound hb hs) 2
      _ = b ^ 2 * (q s * q s) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa using mul_le_mul_of_nonneg_left (q_le_one hs) hq) (sq_nonneg b)
  exact (abs_sub _ _).trans (by linarith)

lemma energy {k b : ℝ} (hk : 0 < k) (hb : 0 < b) {u v : ℝ → ℝ}
    (hu : ∀ s : ℝ, 1 < s → HasDerivAt u (v s + corr b s * u s) s)
    (hv : ∀ s : ℝ, 1 < s →
      HasDerivAt v (-k * u s + err b s * u s - corr b s * v s) s) :
    let E := fun s : ℝ => k * u s ^ 2 + v s ^ 2
    let C := (3 / 2 * b + b ^ 2) * (1 + 1 / k) + 2 * b
    MonotoneOn (fun s => Real.exp (-2 * C * p s) * E s) (Ioi 1) := by
  intro E C
  have hD (s : ℝ) (hs : 1 < s) :
      HasDerivAt E
        (2 * err b s * (u s * v s) + 2 * corr b s * (k * u s ^ 2 - v s ^ 2)) s := by
    have hu₂ : HasDerivAt (fun x => u x ^ 2) (2 * u s * (v s + corr b s * u s)) s := by
      rw [show (fun x => u x ^ 2) = u * u by funext x; exact pow_two _]
      exact ((hu s hs).mul (hu s hs)).congr_deriv (by ring)
    have hv₂ : HasDerivAt (fun x => v x ^ 2)
        (2 * v s * (-k * u s + err b s * u s - corr b s * v s)) s := by
      rw [show (fun x => v x ^ 2) = v * v by funext x; exact pow_two _]
      exact ((hv s hs).mul (hv s hs)).congr_deriv (by ring)
    exact ((hu₂.const_mul k).add hv₂).congr_deriv (by ring)
  have hG (s : ℝ) (hs : 1 < s) :
      ∃ D : ℝ, 0 ≤ D ∧ HasDerivAt (fun x => Real.exp (-2 * C * p x) * E x) D s := by
    let A := 3 / 2 * b + b ^ 2
    let d := 2 * err b s * (u s * v s) + 2 * corr b s * (k * u s ^ 2 - v s ^ 2)
    have hq : 0 ≤ q s := Real.rpow_nonneg (by linarith) _
    have hE : 0 ≤ E s := by dsimp [E]; positivity
    have hsum : u s ^ 2 + v s ^ 2 ≤ (1 + 1 / k) * E s := by
      have hh : (1 + 1 / k) * E s =
          u s ^ 2 + v s ^ 2 + (k * u s ^ 2 + v s ^ 2 / k) := by
        dsimp [E]
        field_simp [hk.ne']; ring
      rw [hh]
      exact le_add_of_nonneg_right (by positivity)
    have huv : 2 * |u s * v s| ≤ u s ^ 2 + v s ^ 2 := by
      rw [← abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), ← abs_mul, abs_le]
      constructor <;> nlinarith [sq_nonneg (u s + v s), sq_nonneg (u s - v s)]
    have hd : |d| ≤ C * q s * E s := by
      calc
        _ ≤ |2 * err b s * (u s * v s)| + |2 * corr b s * (k * u s ^ 2 - v s ^ 2)| :=
          abs_add_le _ _
        _ = |err b s| * (2 * |u s * v s|) + (2 * |corr b s|) * |k * u s ^ 2 - v s ^ 2| := by
          simp only [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
          ring
        _ ≤ (A * q s) * ((1 + 1 / k) * E s) + (2 * (b * q s)) * E s := by
          apply add_le_add
          · exact mul_le_mul (err_bound hb hs) (huv.trans hsum) (by positivity) (by dsimp [A]; positivity)
          · apply mul_le_mul
            · exact mul_le_mul_of_nonneg_left (corr_bound hb hs) (by norm_num)
            · exact (abs_sub _ _).trans_eq (by
                rw [abs_of_nonneg (mul_nonneg hk.le (sq_nonneg _)), abs_of_nonneg (sq_nonneg _)])
            · exact abs_nonneg _
            · positivity
        _ = _ := by dsimp [A, C]; ring
    have hnon : 0 ≤ C * q s * E s + d := by linarith [neg_le_of_abs_le hd]
    have he := ((dp (by linarith : 0 < s)).const_mul (-2 * C)).exp
    refine ⟨Real.exp (-2 * C * p s) * (C * q s * E s + d),
      mul_nonneg (Real.exp_pos _).le hnon, ?_⟩
    exact (he.mul (hD s hs)).congr_deriv (by dsimp [d]; ring)
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 1)
  · intro s hs
    exact ((hG s hs).choose_spec.2.continuousAt).continuousWithinAt
  · rw [interior_Ioi]
    intro s hs
    exact ((hG s hs).choose_spec.2.differentiableAt).differentiableWithinAt
  · rw [interior_Ioi]
    intro s hs
    obtain ⟨D, hD₁, hD₂⟩ := hG s hs
    rwa [hD₂.deriv]

lemma p_limit : Tendsto p atTop (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => √(s⁻¹)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0)).sqrt
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [Real.sqrt_eq_rpow, Real.inv_rpow hs.le, p,
    show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hs.le]

lemma slope {f g : ℝ → ℝ} (h : ∀ s : ℝ, 1 < s → HasDerivAt f (g s) s)
    {x z : ℝ} (hx : 1 < x) (hxz : x < z) :
    ∃ c ∈ Ioo x z, g c = (f z - f x) / (z - x) := by
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope f hxz
    (fun s hs => (h s (hx.trans_le hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => (h s (hx.trans hs.1)).differentiableAt.differentiableWithinAt)
  exact ⟨c, hc, by rwa [(h c (hx.trans hc.1)).deriv] at he⟩

lemma derivative_limit {u w g : ℝ → ℝ}
    (hu : ∀ s : ℝ, 1 < s → HasDerivAt u (w s) s)
    (hw : ∀ s : ℝ, 1 < s → HasDerivAt w (g s) s)
    (h₁ : Tendsto u atTop (𝓝 0)) (h₂ : Tendsto g atTop (𝓝 0)) :
    Tendsto w atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at h₁ h₂ ⊢
  intro ε hε
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨A, hA⟩ := eventually_atTop.mp (h₁ (ε / 3) hε')
  obtain ⟨B, hB⟩ := eventually_atTop.mp (h₂ (ε / 3) hε')
  filter_upwards [eventually_gt_atTop (max 1 (max A B))] with s hs
  have hs₁ : 1 < s := (le_max_left _ _).trans_lt hs
  have hsA : A ≤ s := (le_max_left A B).trans ((le_max_right 1 _).trans hs.le)
  have hsB : B ≤ s := (le_max_right A B).trans ((le_max_right 1 _).trans hs.le)
  obtain ⟨c, hc, hcs⟩ := slope hu hs₁ (show s < s + 1 by linarith)
  obtain ⟨j, hj, hjs⟩ := slope hw hs₁ hc.1
  have h1 := hA s hsA
  have h2 := hA (s + 1) (by linarith)
  have h3 := hB j (hsB.trans hj.1.le)
  simp only [Real.dist_eq, sub_zero] at h1 h2 h3 ⊢
  have hc' : |w c| < 2 * (ε / 3) := by
    rw [hcs, show s + 1 - s = 1 by ring, div_one]
    exact (abs_sub _ _).trans_lt (by linarith)
  have hsc : |w c - w s| < ε / 3 := by
    have hh := (eq_div_iff (sub_ne_zero.mpr hc.1.ne')).mp hjs
    rw [← hh, abs_mul, abs_of_nonneg (sub_nonneg.mpr hc.1.le)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith [hc.2])).trans_lt h3
  calc
    |w s| = |w c - (w c - w s)| := by congr 1; ring
    _ ≤ |w c| + |w c - w s| := abs_sub _ _
    _ < ε := by linarith

end OMA.Mo218785

open OMA.Mo218785

theorem OMA.solution : type_of% @OMA.S_mo_218785.main := by
  intro a b ha hb y hy hne hbound
  obtain ⟨y', y'', hy⟩ := hy
  obtain ⟨t₀, ht₀, hyt₀⟩ := hne
  obtain ⟨M, hM⟩ := hbound
  let k := 4 * a
  have hk : 0 < k := by dsimp [k]; positivity
  let u := fun s : ℝ => p s * y (s ^ 2)
  let w := fun s : ℝ => 2 * (s * p s) * y' (s ^ 2) - q s / 2 * y (s ^ 2)
  let g := fun s : ℝ => (-k + 4 * b * p s * Real.cos (2 * s ^ 2)) * u s
  let v := fun s : ℝ => w s - corr b s * u s
  have hu (s : ℝ) (hs : 1 < s) : HasDerivAt u (w s) s := (transform hy s hs).1
  have hw (s : ℝ) (hs : 1 < s) : HasDerivAt w (g s) s :=
    ((transform hy s hs).2).congr_deriv (by dsimp [g, k]; ring)
  have hu' (s : ℝ) (hs : 1 < s) : HasDerivAt u (v s + corr b s * u s) s :=
    (hu s hs).congr_deriv (by dsimp [v]; ring)
  have hv (s : ℝ) (hs : 1 < s) :
      HasDerivAt v (-k * u s + err b s * u s - corr b s * v s) s := by
    exact ((hw s hs).sub ((dcorr b (by linarith : 0 < s)).mul (hu s hs))).congr_deriv
      (by dsimp [g, err, v]; ring)
  have hulim : Tendsto u atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero (l := atTop) u).mpr
    apply squeeze_zero' (g := fun s => M * p s)
    · exact Eventually.of_forall (fun s => abs_nonneg _)
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
      have hp : 0 ≤ p s := Real.rpow_nonneg (by linarith) _
      have hsq : 1 < s ^ 2 := by nlinarith
      dsimp [u]
      rw [abs_mul, abs_of_nonneg hp, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM _ hsq) hp
    · simpa only [mul_zero] using p_limit.const_mul M
  have habsu := (tendsto_zero_iff_abs_tendsto_zero (l := atTop) u).mp hulim
  have hglim : Tendsto g atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero (l := atTop) g).mpr
    apply squeeze_zero' (g := fun s => (k + 4 * b) * |u s|)
    · exact Eventually.of_forall (fun s => abs_nonneg _)
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
      dsimp [g]
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      have hp : 0 ≤ p s := Real.rpow_nonneg (by linarith) _
      have hp' : p s ≤ 1 := by
        unfold p
        rw [← Real.rpow_zero s]
        exact Real.rpow_le_rpow_of_exponent_le hs.le (by norm_num)
      calc
        _ ≤ |-k| + |4 * b * p s * Real.cos (2 * s ^ 2)| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_neg, abs_of_nonneg hk.le, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * b * p s)]
          apply add_le_add (le_refl _)
          calc
            _ ≤ (4 * b * p s) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
            _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hp' (by positivity : 0 ≤ 4 * b)
    · simpa only [Function.comp_apply, mul_zero] using habsu.const_mul (k + 4 * b)
  have hwlim := derivative_limit hu hw hulim hglim
  have hculim : Tendsto (fun s => corr b s * u s) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero (l := atTop) (fun s => corr b s * u s)).mpr
    apply squeeze_zero' (g := fun s => b * |u s|)
    · exact Eventually.of_forall (fun s => abs_nonneg _)
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
      dsimp only [Function.comp_apply]
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact (corr_bound hb hs).trans (by simpa using mul_le_mul_of_nonneg_left (q_le_one hs) hb.le)
    · simpa only [Function.comp_apply, mul_zero] using habsu.const_mul b
  have hvlim : Tendsto v atTop (𝓝 0) := by
    simpa only [sub_zero] using hwlim.sub hculim
  let E := fun s : ℝ => k * u s ^ 2 + v s ^ 2
  let C := (3 / 2 * b + b ^ 2) * (1 + 1 / k) + 2 * b
  have hElim : Tendsto E atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, add_zero] using
      (((hulim.pow 2).const_mul k).add (hvlim.pow 2))
  have hmon : MonotoneOn (fun s => Real.exp (-2 * C * p s) * E s) (Ioi 1) :=
    energy hk hb hu' hv
  let s₀ := √t₀
  have hs₀ : 1 < s₀ := (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr (by simpa using ht₀)
  have hp₀ : 0 < p s₀ := Real.rpow_pos_of_pos (by linarith) _
  have hu₀ : u s₀ ≠ 0 := by
    dsimp [u, s₀]
    rw [Real.sq_sqrt (by linarith : 0 ≤ t₀)]
    exact mul_ne_zero hp₀.ne' hyt₀
  have hE₀ : 0 < E s₀ :=
    add_pos_of_pos_of_nonneg (mul_pos hk (sq_pos_of_ne_zero hu₀)) (sq_nonneg _)
  have hpos : 0 < Real.exp (-2 * C * p s₀) * E s₀ := mul_pos (Real.exp_pos _) hE₀
  have hlower : ∀ᶠ s in atTop, Real.exp (-2 * C * p s₀) * E s₀ ≤ E s := by
    filter_upwards [eventually_gt_atTop s₀] with s hs
    have hs₁ := hs₀.trans hs
    have hp : 0 ≤ p s := Real.rpow_nonneg (by linarith) _
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have he : Real.exp (-2 * C * p s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hC hp])
    exact (hmon hs₀ hs₁ hs.le).trans (by
      have hE : 0 ≤ E s := by dsimp [E]; positivity
      simpa only [one_mul] using mul_le_mul_of_nonneg_right he hE)
  exact hpos.not_ge (ge_of_tendsto hElim hlower)
