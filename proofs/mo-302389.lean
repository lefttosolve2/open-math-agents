import OMAStatements.S_mo_302389
import Mathlib

open MeasureTheory OMA.S_mo_302389

private lemma sqrt_sub_sq_concave {r z₁ z₂ a b : ℝ} (hr : 0 < r)
    (hz₁ : z₁ ^ 2 ≤ r ^ 2) (hz₂ : z₂ ^ 2 ≤ r ^ 2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.sqrt (r ^ 2 - z₁ ^ 2) + b * Real.sqrt (r ^ 2 - z₂ ^ 2) ≤
      Real.sqrt (r ^ 2 - (a * z₁ + b * z₂) ^ 2) := by
  have h1 : 0 ≤ r ^ 2 - z₁ ^ 2 := sub_nonneg.mpr hz₁
  have h2 : 0 ≤ r ^ 2 - z₂ ^ 2 := sub_nonneg.mpr hz₂
  have h12 : 0 ≤ r ^ 2 - z₁ * z₂ := by nlinarith [sq_nonneg (z₁ - z₂), sq_nonneg (z₁ + z₂)]
  have hprod : Real.sqrt (r ^ 2 - z₁ ^ 2) * Real.sqrt (r ^ 2 - z₂ ^ 2) ≤ r ^ 2 - z₁ * z₂ := by
    rw [← Real.sqrt_mul h1]
    exact Real.sqrt_le_iff.mpr ⟨h12, by nlinarith [sq_nonneg (r * (z₁ - z₂))]⟩
  have hrhs : r ^ 2 - (a * z₁ + b * z₂) ^ 2 =
      a ^ 2 * (r ^ 2 - z₁ ^ 2) + b ^ 2 * (r ^ 2 - z₂ ^ 2) +
      2 * a * b * (r ^ 2 - z₁ * z₂) := by
    calc r ^ 2 - (a * z₁ + b * z₂) ^ 2
        = (a + b) ^ 2 * r ^ 2 - (a * z₁ + b * z₂) ^ 2 := by rw [hab]; ring
      _ = a ^ 2 * (r ^ 2 - z₁ ^ 2) + b ^ 2 * (r ^ 2 - z₂ ^ 2) +
          2 * a * b * (r ^ 2 - z₁ * z₂) := by ring
  have hrhs_nn : 0 ≤ r ^ 2 - (a * z₁ + b * z₂) ^ 2 := by
    rw [hrhs]; positivity
  have hlhs : 0 ≤ a * Real.sqrt (r ^ 2 - z₁ ^ 2) + b * Real.sqrt (r ^ 2 - z₂ ^ 2) := by positivity
  rw [Real.le_sqrt hlhs hrhs_nn]
  have hs1 : Real.sqrt (r ^ 2 - z₁ ^ 2) ^ 2 = r ^ 2 - z₁ ^ 2 := Real.sq_sqrt h1
  have hs2 : Real.sqrt (r ^ 2 - z₂ ^ 2) ^ 2 = r ^ 2 - z₂ ^ 2 := Real.sq_sqrt h2
  have hkey : (a * Real.sqrt (r ^ 2 - z₁ ^ 2) + b * Real.sqrt (r ^ 2 - z₂ ^ 2)) ^ 2 =
      a ^ 2 * (r ^ 2 - z₁ ^ 2) + b ^ 2 * (r ^ 2 - z₂ ^ 2) +
      2 * a * b * (Real.sqrt (r ^ 2 - z₁ ^ 2) * Real.sqrt (r ^ 2 - z₂ ^ 2)) := by
    calc (a * Real.sqrt (r ^ 2 - z₁ ^ 2) + b * Real.sqrt (r ^ 2 - z₂ ^ 2)) ^ 2
        = a ^ 2 * Real.sqrt (r ^ 2 - z₁ ^ 2) ^ 2 + b ^ 2 * Real.sqrt (r ^ 2 - z₂ ^ 2) ^ 2 +
          2 * a * b * (Real.sqrt (r ^ 2 - z₁ ^ 2) * Real.sqrt (r ^ 2 - z₂ ^ 2)) := by ring
      _ = a ^ 2 * (r ^ 2 - z₁ ^ 2) + b ^ 2 * (r ^ 2 - z₂ ^ 2) +
          2 * a * b * (Real.sqrt (r ^ 2 - z₁ ^ 2) * Real.sqrt (r ^ 2 - z₂ ^ 2)) := by
            rw [hs1, hs2]
  rw [hkey, hrhs]
  have hab2 : 0 ≤ 2 * a * b := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hprod hab2]

private lemma body_isCompact {R r : ℝ} (hr : 0 < r) (hrR : r < R) :
    IsCompact (body R r) := by
  have hclosed_torus : IsClosed (torus R r) :=
    isClosed_le (by fun_prop) continuous_const
  have hclosed_cyl : IsClosed {p : ℝ × ℂ | (p.2.re - R) ^ 2 + p.1 ^ 2 ≤ r ^ 2} :=
    isClosed_le (by fun_prop) continuous_const
  have hclosed : IsClosed (body R r) := hclosed_torus.inter hclosed_cyl
  have hsub : body R r ⊆ Metric.closedBall (0 : ℝ × ℂ) (R + 2 * r) := by
    intro p hp
    have htp : (‖p.2‖ - R) ^ 2 + p.1 ^ 2 ≤ r ^ 2 := hp.1
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    apply max_le
    · rw [Real.norm_eq_abs]
      have : p.1 ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (‖p.2‖ - R)]
      have habs : |p.1| ≤ r := by nlinarith [abs_nonneg p.1, sq_abs p.1]
      linarith
    · have : (‖p.2‖ - R) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg p.1]
      nlinarith [norm_nonneg p.2]
  exact (isCompact_closedBall (0 : ℝ × ℂ) (R + 2 * r)).of_isClosed_subset hclosed hsub

private lemma body_convex {R r : ℝ} (hr : 0 < r) (hrR : r < R) :
    Convex ℝ (body R r) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  have hc₁ : (p₁.2.re - R) ^ 2 + p₁.1 ^ 2 ≤ r ^ 2 := hp₁.2
  have hc₂ : (p₂.2.re - R) ^ 2 + p₂.1 ^ 2 ≤ r ^ 2 := hp₂.2
  have ht₁ : (‖p₁.2‖ - R) ^ 2 + p₁.1 ^ 2 ≤ r ^ 2 := hp₁.1
  have ht₂ : (‖p₂.2‖ - R) ^ 2 + p₂.1 ^ 2 ≤ r ^ 2 := hp₂.1
  set z := a * p₁.1 + b * p₂.1
  set w : ℂ := a • p₁.2 + b • p₂.2
  have hz_eq : (a • p₁ + b • p₂).1 = z := rfl
  have hw_eq : (a • p₁ + b • p₂).2 = w := rfl
  have hre : w.re = a * p₁.2.re + b * p₂.2.re := by simp [w]
  have hsq_conv : ∀ u v : ℝ, (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
    intro u v
    have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
      calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
          = (a + b) * (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (u - v) ^ 2 := by ring
    have hnn : 0 ≤ a * b * (u - v) ^ 2 := by positivity
    linarith
  have hcyl : (w.re - R) ^ 2 + z ^ 2 ≤ r ^ 2 := by
    have hdiff : w.re - R = a * (p₁.2.re - R) + b * (p₂.2.re - R) := by
      rw [hre]; linear_combination R * hab
    rw [hdiff]
    have hsq1 := hsq_conv (p₁.2.re - R) (p₂.2.re - R)
    have hsq2 : z ^ 2 ≤ a * p₁.1 ^ 2 + b * p₂.1 ^ 2 := hsq_conv p₁.1 p₂.1
    have hcomb : a * ((p₁.2.re - R) ^ 2 + p₁.1 ^ 2) + b * ((p₂.2.re - R) ^ 2 + p₂.1 ^ 2) ≤ r ^ 2 := by
      have ha1 := mul_le_mul_of_nonneg_left hc₁ ha
      have hb1 := mul_le_mul_of_nonneg_left hc₂ hb
      have hr1 : a * r ^ 2 + b * r ^ 2 = r ^ 2 := by linear_combination r ^ 2 * hab
      linarith
    linarith
  refine ⟨?_, ?_⟩
  · change (‖w‖ - R) ^ 2 + z ^ 2 ≤ r ^ 2
    have hz1 : p₁.1 ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (‖p₁.2‖ - R)]
    have hz2 : p₂.1 ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (‖p₂.2‖ - R)]
    have hz_le : z ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (w.re - R)]
    have h1 : ‖p₁.2‖ - R ≤ Real.sqrt (r ^ 2 - p₁.1 ^ 2) := by
      have : (‖p₁.2‖ - R) ^ 2 ≤ r ^ 2 - p₁.1 ^ 2 := by linarith
      exact le_trans (le_abs_self _) (by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt this)
    have h2 : ‖p₂.2‖ - R ≤ Real.sqrt (r ^ 2 - p₂.1 ^ 2) := by
      have : (‖p₂.2‖ - R) ^ 2 ≤ r ^ 2 - p₂.1 ^ 2 := by linarith
      exact le_trans (le_abs_self _) (by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt this)
    have hupper : ‖w‖ - R ≤ Real.sqrt (r ^ 2 - z ^ 2) := by
      have htri : ‖w‖ ≤ a * ‖p₁.2‖ + b * ‖p₂.2‖ := by
        calc ‖a • p₁.2 + b • p₂.2‖ ≤ ‖a • p₁.2‖ + ‖b • p₂.2‖ := norm_add_le _ _
          _ = a * ‖p₁.2‖ + b * ‖p₂.2‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      have hconc := sqrt_sub_sq_concave hr hz1 hz2 ha hb hab
      have ha1 := mul_le_mul_of_nonneg_left h1 ha
      have hb1 := mul_le_mul_of_nonneg_left h2 hb
      have hR1 : a * R + b * R = R := by linear_combination R * hab
      linarith
    have hlower : -Real.sqrt (r ^ 2 - z ^ 2) ≤ ‖w‖ - R := by
      have hre_le : w.re ≤ ‖w‖ := Complex.re_le_norm w
      have hre_lb : -Real.sqrt (r ^ 2 - z ^ 2) ≤ w.re - R := by
        have hsq : (w.re - R) ^ 2 ≤ r ^ 2 - z ^ 2 := by linarith
        have habs : |w.re - R| ≤ Real.sqrt (r ^ 2 - z ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
        linarith [neg_abs_le (w.re - R)]
      linarith
    have habs_w : |‖w‖ - R| ≤ Real.sqrt (r ^ 2 - z ^ 2) := abs_le.mpr ⟨hlower, hupper⟩
    have hsq_w : (‖w‖ - R) ^ 2 ≤ r ^ 2 - z ^ 2 := by
      calc (‖w‖ - R) ^ 2 = |‖w‖ - R| ^ 2 := (sq_abs _).symm
        _ ≤ Real.sqrt (r ^ 2 - z ^ 2) ^ 2 := by nlinarith [abs_nonneg (‖w‖ - R)]
        _ = r ^ 2 - z ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hz_le)
    linarith
  · exact hcyl

private lemma body_interior_nonempty {R r : ℝ} (hr : 0 < r) (hrR : r < R) :
    (interior (body R r)).Nonempty := by
  refine ⟨((0 : ℝ), (R : ℂ)), ?_⟩
  rw [mem_interior]
  refine ⟨Metric.ball ((0 : ℝ), (R : ℂ)) (r / 2), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by linarith)⟩
  intro p hp
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
  have hp1 : |p.1| < r / 2 := by simpa [Real.dist_eq] using hp.1
  have hp2 : ‖p.2 - (R : ℂ)‖ < r / 2 := by simpa [dist_eq_norm] using hp.2
  have h1sq : p.1 ^ 2 < r ^ 2 / 4 := by
    have : |p.1| ^ 2 < (r / 2) ^ 2 := by nlinarith [abs_nonneg p.1]
    rw [sq_abs] at this; linarith
  have hre : |p.2.re - R| < r / 2 := by
    have hle : |p.2.re - R| ≤ ‖p.2 - (R : ℂ)‖ := by
      have : (p.2 - (R : ℂ)).re = p.2.re - R := by simp
      rw [← this]; exact Complex.abs_re_le_norm _
    linarith
  have hresq : (p.2.re - R) ^ 2 < r ^ 2 / 4 := by
    have : |p.2.re - R| ^ 2 < (r / 2) ^ 2 := by nlinarith [abs_nonneg (p.2.re - R)]
    rw [sq_abs] at this; linarith
  have hnorm : |‖p.2‖ - R| < r / 2 := by
    have hR : ‖(R : ℂ)‖ = R := by simp [Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ R)]
    have hle : |‖p.2‖ - R| ≤ ‖p.2 - (R : ℂ)‖ :=
      calc |‖p.2‖ - R| = |‖p.2‖ - ‖(R : ℂ)‖| := by rw [hR]
        _ ≤ ‖p.2 - (R : ℂ)‖ := abs_norm_sub_norm_le p.2 (R : ℂ)
    linarith
  have hnsq : (‖p.2‖ - R) ^ 2 < r ^ 2 / 4 := by
    have : |‖p.2‖ - R| ^ 2 < (r / 2) ^ 2 := by nlinarith [abs_nonneg (‖p.2‖ - R)]
    rw [sq_abs] at this; linarith
  exact ⟨show (‖p.2‖ - R) ^ 2 + p.1 ^ 2 ≤ r ^ 2 by nlinarith,
    show (p.2.re - R) ^ 2 + p.1 ^ 2 ≤ r ^ 2 by nlinarith⟩

private lemma slice_volume_le {R r z : ℝ} (hr : 0 < r) (hrR : r < R)
    {B : Set (ℝ × ℂ)} (hBc : IsCompact B) (hBconv : Convex ℝ B) (hBsub : B ⊆ torus R r) :
    volume {w : ℂ | (z, w) ∈ B} ≤ volume {w : ℂ | (z, w) ∈ body R r} := by
  set K : Set ℂ := {w : ℂ | (z, w) ∈ B}
  set S : Set ℂ := {w : ℂ | (z, w) ∈ body R r}
  by_cases hK : K.Nonempty
  · have hKc : IsCompact K := by
      have hcl : IsClosed K := hBc.isClosed.preimage (continuous_const.prodMk continuous_id)
      have hbd : K ⊆ Metric.closedBall (0 : ℂ) (R + r) := by
        intro w hw
        have htw : (‖w‖ - R) ^ 2 + z ^ 2 ≤ r ^ 2 := hBsub hw
        rw [Metric.mem_closedBall, dist_zero_right]
        nlinarith [sq_nonneg z, norm_nonneg w]
      exact (isCompact_closedBall (0 : ℂ) (R + r)).of_isClosed_subset hcl hbd
    have hKconv : Convex ℝ K := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      have hmem := hBconv hw₁ hw₂ ha hb hab
      change (a * z + b * z, a • w₁ + b • w₂) ∈ B at hmem
      have hz : a * z + b * z = z := by linear_combination z * hab
      rwa [hz] at hmem
    obtain ⟨w₀, hw₀K, hw₀min⟩ := hKc.exists_isMinOn hK continuous_norm.continuousOn
    have hz_le : z ^ 2 ≤ r ^ 2 := by
      have htw : (‖w₀‖ - R) ^ 2 + z ^ 2 ≤ r ^ 2 := hBsub hw₀K
      nlinarith [sq_nonneg (‖w₀‖ - R)]
    set ρ : ℝ := Real.sqrt (r ^ 2 - z ^ 2)
    have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
    have hρ_le : ρ ≤ r := by
      have : r ^ 2 - z ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg z]
      exact le_trans (Real.sqrt_le_sqrt this) (by rw [Real.sqrt_sq (le_of_lt hr)])
    have hρ_sq : ρ ^ 2 = r ^ 2 - z ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hz_le)
    have hw₀_lb : R - ρ ≤ ‖w₀‖ := by
      have htw : (‖w₀‖ - R) ^ 2 ≤ ρ ^ 2 := by
        have := hBsub hw₀K
        change (‖w₀‖ - R) ^ 2 + z ^ 2 ≤ r ^ 2 at this
        linarith
      nlinarith [hρ_nn]
    have hw₀_pos : 0 < ‖w₀‖ := by linarith
    have hinner : ∀ w ∈ K, ‖w₀‖ ^ 2 ≤ w₀.re * w.re + w₀.im * w.im := by
      intro w hw
      by_contra hlt
      push_neg at hlt
      set d : ℂ := w - w₀
      set s : ℝ := w₀.re * d.re + w₀.im * d.im
      have hs : s < 0 := by
        have hnsq : ‖w₀‖ ^ 2 = w₀.re ^ 2 + w₀.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have : s = (w₀.re * w.re + w₀.im * w.im) - (w₀.re ^ 2 + w₀.im ^ 2) := by
          simp [s, d]; ring
        linarith
      set t : ℝ := min (1 / 2) (-s / (‖d‖ ^ 2 + 1))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      have ht_le1 : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
      have ht_le2 : t ≤ -s / (‖d‖ ^ 2 + 1) := min_le_right _ _
      have hmem : (1 - t) • w₀ + t • w ∈ K :=
        hKconv hw₀K hw (by linarith) (le_of_lt ht_pos) (by ring)
      have hmin : ‖w₀‖ ≤ ‖(1 - t) • w₀ + t • w‖ := hw₀min hmem
      have hrew : (1 - t) • w₀ + t • w = w₀ + t • d := by
        simp [d, sub_smul, smul_sub]; abel
      rw [hrew] at hmin
      have hnorm_sq : ‖w₀ + t • d‖ ^ 2 = ‖w₀‖ ^ 2 + 2 * t * s + t ^ 2 * ‖d‖ ^ 2 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, add_zero, s]
        ring
      have ht_bound : t * ‖d‖ ^ 2 ≤ -s := by
        have hpos : (0 : ℝ) < ‖d‖ ^ 2 + 1 := by positivity
        have h1 : t * (‖d‖ ^ 2 + 1) ≤ -s := (le_div_iff₀ hpos).mp ht_le2
        nlinarith [ht_pos]
      have hlt_sq : ‖w₀ + t • d‖ ^ 2 < ‖w₀‖ ^ 2 := by nlinarith [ht_pos, hs, ht_bound]
      nlinarith [norm_nonneg w₀, norm_nonneg (w₀ + t • d)]
    set u : ℂ := ((‖w₀‖⁻¹ : ℝ) : ℂ) * star w₀
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hw₀_pos)),
        inv_mul_cancel₀ (ne_of_gt hw₀_pos)]
    let rot : ℂ ≃ₗᵢ[ℝ] ℂ :=
      { toFun := fun w => u * w
        map_add' := fun x y => mul_add u x y
        map_smul' := fun c x => by simp [Complex.real_smul]; ring
        invFun := fun w => star u * w
        left_inv := fun w => by
          have hsu : star u * u = 1 := by
            rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, hu_norm]
            simp
          dsimp only
          rw [← mul_assoc, hsu, one_mul]
        right_inv := fun w => by
          have hus : u * star u = 1 := by
            rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm,
              hu_norm]
            simp
          dsimp only
          rw [← mul_assoc, hus, one_mul]
        norm_map' := fun w => by simp [hu_norm] }
    have hsub : rot '' K ⊆ S := by
      rintro _ ⟨w, hwK, rfl⟩
      have htw : (‖w‖ - R) ^ 2 + z ^ 2 ≤ r ^ 2 := hBsub hwK
      have hw_ub : ‖w‖ ≤ R + ρ := by
        have : (‖w‖ - R) ^ 2 ≤ ρ ^ 2 := by linarith
        nlinarith [hρ_nn]
      have hrot_norm : ‖rot w‖ = ‖w‖ := rot.norm_map w
      have hrot_re_lb : R - ρ ≤ (rot w).re := by
        have hre_eq : (rot w).re = (w₀.re * w.re + w₀.im * w.im) / ‖w₀‖ := by
          change (((‖w₀‖⁻¹ : ℝ) : ℂ) * star w₀ * w).re = _
          simp [Complex.star_def, Complex.mul_re, Complex.mul_im]
          ring
        rw [hre_eq, le_div_iff₀ hw₀_pos]
        have hi := hinner w hwK
        nlinarith [hw₀_lb, hw₀_pos]
      have hrot_re_ub : (rot w).re ≤ R + ρ :=
        le_trans (Complex.re_le_norm (rot w)) (by rw [hrot_norm]; exact hw_ub)
      have hcyl_w : ((rot w).re - R) ^ 2 + z ^ 2 ≤ r ^ 2 := by
        have : ((rot w).re - R) ^ 2 ≤ ρ ^ 2 := by nlinarith [hrot_re_lb, hrot_re_ub]
        linarith
      refine ⟨?_, hcyl_w⟩
      change (‖rot w‖ - R) ^ 2 + z ^ 2 ≤ r ^ 2
      rw [hrot_norm]
      exact htw
    have hmp : MeasurePreserving rot volume volume := rot.measurePreserving
    have hvol_eq : volume (rot '' K) = volume K := by
      rw [← hmp.measure_preimage_emb rot.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
      congr 1
      ext w
      simp [rot.injective.eq_iff]
    calc volume K = volume (rot '' K) := hvol_eq.symm
      _ ≤ volume S := measure_mono hsub
  · rw [Set.not_nonempty_iff_eq_empty.mp hK, measure_empty]
    exact bot_le

theorem OMA.solution : type_of% @OMA.S_mo_302389.main := by
  intro R r hr hrR
  refine ⟨body_isCompact hr hrR, body_convex hr hrR, body_interior_nonempty hr hrR, ?_⟩
  intro B hBc hBconv _ hBsub
  have hBm : MeasurableSet B := hBc.measurableSet
  have hbody_m : MeasurableSet (body R r) := (body_isCompact hr hrR).measurableSet
  change (volume.prod volume) B ≤ (volume.prod volume) (body R r)
  rw [Measure.prod_apply hBm, Measure.prod_apply hbody_m]
  exact lintegral_mono fun z => slice_volume_le hr hrR hBc hBconv hBsub
