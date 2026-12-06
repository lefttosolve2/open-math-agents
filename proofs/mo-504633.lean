import OMAStatements.S_mo_504633

namespace OMA.X_mo_504633

open MeasureTheory Metric
open scoped Pointwise ENNReal

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

lemma lower_inclusion {n : ℕ} {K : Set (E n)} {d : E n} {r R : ℝ}
    (hr : 0 ≤ r) (hR : 0 < R) (hout : K ⊆ closedBall d R) :
    AffineMap.homothety d (1 + r / R) '' K ⊆ K + closedBall 0 r := by
  rintro _ ⟨x, hx, rfl⟩
  have hnorm : ‖x - d‖ ≤ R := by
    simpa [mem_closedBall, dist_eq_norm] using hout hx
  have hscale : 0 ≤ r / R := div_nonneg hr hR.le
  apply Set.mem_add.mpr
  refine ⟨x, hx, (r / R) • (x - d), ?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hscale]
    calc
      r / R * ‖x - d‖ ≤ r / R * R := mul_le_mul_of_nonneg_left hnorm hscale
      _ = r := div_mul_cancel₀ _ hR.ne'
  · change x + (r / R) • (x - d) = (1 + r / R) • (x - d) + d
    module

lemma upper_inclusion {n : ℕ} {K : Set (E n)} {c : E n} {r ρ : ℝ}
    (hK : Convex ℝ K) (hr : 0 < r) (hρ : 0 < ρ) (hin : closedBall c ρ ⊆ K) :
    K + closedBall 0 r ⊆ AffineMap.homothety c (1 + r / ρ) '' K := by
  intro z hz
  obtain ⟨x, hx, w, hw, rfl⟩ := Set.mem_add.mp hz
  let y := c + (ρ / r) • w
  have hwy : ‖w‖ ≤ r := by simpa [mem_closedBall] using hw
  have hq : 0 ≤ ρ / r := div_nonneg hρ.le hr.le
  have hy : y ∈ K := hin (by
    change dist y c ≤ ρ
    rw [dist_eq_norm, show y - c = (ρ / r) • w by simp [y], norm_smul,
      Real.norm_of_nonneg hq]
    calc
      ρ / r * ‖w‖ ≤ ρ / r * r := mul_le_mul_of_nonneg_left hwy hq
      _ = ρ := div_mul_cancel₀ _ hr.ne')
  let a := ρ / (ρ + r)
  let b := r / (ρ + r)
  have hp : 0 < ρ + r := add_pos hρ hr
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, div_self hp.ne']
  have ha : (1 + r / ρ) * a = 1 := by
    dsimp [a]
    field_simp
  have hb : (1 + r / ρ) * b = r / ρ := by
    dsimp [b]
    field_simp
  have hcancel : r / ρ * (ρ / r) = 1 := by
    field_simp
  refine ⟨a • x + b • y, hK hx hy (div_nonneg hρ.le hp.le)
    (div_nonneg hr.le hp.le) hab, ?_⟩
  calc
    AffineMap.homothety c (1 + r / ρ) (a • x + b • y) =
        ((1 + r / ρ) * a) • x + ((1 + r / ρ) * b) • y + (1 - (1 + r / ρ)) • c := by
      change (1 + r / ρ) • (a • x + b • y - c) + c = _
      module
    _ = x + w := by
      rw [ha, hb]
      dsimp [y]
      rw [smul_add, smul_smul, hcancel]
      module

lemma volume_dilation {n : ℕ} (K : Set (E n)) (c : E n) (t : ℝ) (ht : 0 ≤ t) :
    (volume (AffineMap.homothety c t '' K)).toReal = t ^ n * (volume K).toReal := by
  rw [Measure.addHaar_image_homothety, finrank_euclideanSpace_fin,
    abs_of_nonneg (pow_nonneg ht _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg ht _)]

end OMA.X_mo_504633

open MeasureTheory Metric
open scoped Pointwise ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_504633.main := by
  intro n K hcompact hconv c d r ρ R hr hρ hR hin hout
  change ((1 + r / R)^n - 1) * (volume K).toReal ≤
      (volume (K + closedBall 0 r)).toReal - (volume K).toReal ∧
    (volume (K + closedBall 0 r)).toReal - (volume K).toReal ≤
      ((1 + r / ρ)^n - 1) * (volume K).toReal
  rcases hr.eq_or_lt with rfl | hr
  · simp
  have hρscale : 0 ≤ 1 + r / ρ := by positivity
  have hRscale : 0 ≤ 1 + r / R := by positivity
  have hlo := OMA.X_mo_504633.lower_inclusion hr.le hR hout
  have hup := OMA.X_mo_504633.upper_inclusion hconv hr hρ hin
  have htop : volume (AffineMap.homothety c (1 + r / ρ) '' K) ≠ ∞ := by
    rw [Measure.addHaar_image_homothety]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hcompact.measure_ne_top
  have hWtop : volume (K + closedBall 0 r) ≠ ∞ :=
    ne_top_of_le_ne_top htop (measure_mono hup)
  have hlow := ENNReal.toReal_mono hWtop (measure_mono (μ := volume) hlo)
  have hupp := ENNReal.toReal_mono htop (measure_mono (μ := volume) hup)
  rw [OMA.X_mo_504633.volume_dilation K d _ hRscale] at hlow
  rw [OMA.X_mo_504633.volume_dilation K c _ hρscale] at hupp
  constructor <;> rw [sub_mul, one_mul, sub_le_sub_iff_right] <;> assumption
