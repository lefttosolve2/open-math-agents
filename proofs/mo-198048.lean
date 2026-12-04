import OMAStatements.S_mo_198048
import Mathlib

-- Credit: @Oceanswave
/-! We refute the existence of a volume-difference lower bound for quermassintegrals at `n = 2`,
`i = 1`. For concentric Euclidean closed balls `K = B(0, R) ⊆ L = B(0, √(R² + 1))` in `ℝ²`,
Minkowski addition satisfies `B(0, R) + t • B(0, 1) = B(0, R + t)` for `t ≥ 0`, giving the unique
Steiner polynomial `c₀(R + t)² = c₀ R² + (2 c₀ R) t + c₀ t²` where `c₀ = vol(B(0, 1)) > 0`.
Hence `vol(L) - vol(K) = c₀` is fixed while `W₁(L) - W₁(K) = c₀(√(R² + 1) - R) < c₀ / (2R)`,
which can be made smaller than any positive value `f(c₀)` by choosing `R` large enough. -/

namespace OMA.RefutB44_mo_198048

open MeasureTheory
open scoped Pointwise

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def c0 : ℝ :=
  OMA.S_mo_198048.vol (Metric.closedBall (0 : E2) 1)

private lemma c0_pos : 0 < c0 := by
  unfold c0 OMA.S_mo_198048.vol
  exact ENNReal.toReal_pos
    (Metric.measure_closedBall_pos (volume : Measure E2) (0 : E2) zero_lt_one).ne'
    MeasureTheory.measure_closedBall_lt_top.ne

private lemma vol_closedBall {r : ℝ} (hr : 0 ≤ r) :
    OMA.S_mo_198048.vol (Metric.closedBall (0 : E2) r) = r ^ 2 * c0 := by
  have h := MeasureTheory.Measure.addHaar_real_closedBall' (volume : Measure E2) (0 : E2) hr
  rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
    finrank_euclideanSpace_fin] at h
  exact h

private lemma isConvexBody_closedBall {R : ℝ} (hR : 0 < R) :
    OMA.S_mo_198048.IsConvexBody (Metric.closedBall (0 : E2) R) := by
  refine ⟨isCompact_closedBall (0 : E2) R, convex_closedBall (0 : E2) R, ?_⟩
  refine ⟨0, mem_interior.mpr ⟨Metric.ball (0 : E2) R, Metric.ball_subset_closedBall,
    Metric.isOpen_ball, Metric.mem_ball_self hR⟩⟩

private lemma closedBall_add_smul {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) :
    Metric.closedBall (0 : E2) R + t • Metric.closedBall (0 : E2) 1 =
      Metric.closedBall (0 : E2) (R + t) := by
  ext z
  constructor
  · intro hz
    rcases Set.mem_add.mp hz with ⟨x, hx, w, hw, rfl⟩
    rcases Set.mem_smul_set.mp hw with ⟨y, hy, rfl⟩
    rw [mem_closedBall_zero_iff] at hx hy ⊢
    calc
      ‖x + t • y‖ ≤ ‖x‖ + ‖t • y‖ := norm_add_le x (t • y)
      _ = ‖x‖ + |t| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖x‖ + t * ‖y‖ := by rw [abs_of_nonneg ht]
      _ ≤ R + t * 1 := by nlinarith
      _ = R + t := by ring
  · intro hz
    rw [mem_closedBall_zero_iff] at hz
    have hRt : 0 < R + t := by linarith
    refine Set.mem_add.mpr ⟨(R / (R + t)) • z, ?_, t • ((1 / (R + t)) • z), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (le_of_lt hR) (le_of_lt hRt))]
      have hmul : R / (R + t) * ‖z‖ ≤ R / (R + t) * (R + t) :=
        mul_le_mul_of_nonneg_left hz (div_nonneg (le_of_lt hR) (le_of_lt hRt))
      rw [div_mul_cancel₀ R (ne_of_gt hRt)] at hmul
      exact hmul
    · refine Set.mem_smul_set.mpr ⟨(1 / (R + t)) • z, ?_, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg zero_le_one (le_of_lt hRt))]
      have hmul : 1 / (R + t) * ‖z‖ ≤ 1 / (R + t) * (R + t) :=
        mul_le_mul_of_nonneg_left hz (div_nonneg zero_le_one (le_of_lt hRt))
      rw [div_mul_cancel₀ (1 : ℝ) (ne_of_gt hRt)] at hmul
      exact hmul
    · rw [smul_smul, ← add_smul]
      have hcoeff : R / (R + t) + t * (1 / (R + t)) = 1 := by
        field_simp [ne_of_gt hRt]
      rw [hcoeff, one_smul]

private noncomputable def steinerPoly (R : ℝ) : Polynomial ℝ :=
  Polynomial.C (c0 * R ^ 2) + Polynomial.C (2 * c0 * R) * Polynomial.X +
    Polynomial.C c0 * Polynomial.X ^ 2

private lemma isSteinerPoly_closedBall {R : ℝ} (hR : 0 < R) :
    OMA.S_mo_198048.IsSteinerPolynomial (Metric.closedBall (0 : E2) R) (steinerPoly R) := by
  intro t ht
  rw [closedBall_add_smul hR ht, vol_closedBall (by linarith)]
  simp only [steinerPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  ring

private lemma steinerPoly_coeff_one (R : ℝ) : (steinerPoly R).coeff 1 = 2 * c0 * R := by
  rw [steinerPoly, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow,
    if_neg (by decide), if_pos rfl, if_neg (by decide)]
  ring

private lemma W_one_closedBall {R : ℝ} (hR : 0 < R) :
    OMA.S_mo_198048.W 1 (Metric.closedBall (0 : E2) R) = c0 * R := by
  have hex : ∃ p : Polynomial ℝ,
      OMA.S_mo_198048.IsSteinerPolynomial (Metric.closedBall (0 : E2) R) p :=
    ⟨steinerPoly R, isSteinerPoly_closedBall hR⟩
  unfold OMA.S_mo_198048.W
  rw [dif_pos hex]
  have hp_eq : Classical.choose hex = steinerPoly R := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ici_infinite (0 : ℝ)).mono ?_
    intro t ht
    have h1 := Classical.choose_spec hex t ht
    have h2 := isSteinerPoly_closedBall hR t ht
    exact h1.symm.trans h2
  rw [hp_eq, steinerPoly_coeff_one]
  have hch : ((2 : ℕ).choose 1 : ℝ) = 2 := by norm_num
  rw [hch]
  ring

private lemma refutation :
    ¬ (∀ n i : ℕ, i < n → ∃ f : ℝ → ℝ, (∀ δ : ℝ, 0 < δ → 0 < f δ) ∧
        ∀ K L : Set (EuclideanSpace ℝ (Fin n)),
          OMA.S_mo_198048.IsConvexBody K → OMA.S_mo_198048.IsConvexBody L → K ⊆ L →
          OMA.S_mo_198048.vol K < OMA.S_mo_198048.vol L →
          f (OMA.S_mo_198048.vol L - OMA.S_mo_198048.vol K) ≤
            OMA.S_mo_198048.W i L - OMA.S_mo_198048.W i K) := by
  intro H
  obtain ⟨f, hf_pos, hf_bound⟩ := H 2 1 (by decide)
  have hc0 : 0 < c0 := c0_pos
  have hf_c0 : 0 < f c0 := hf_pos c0 hc0
  set R : ℝ := max 1 (c0 / f c0)
  have hR1 : 1 ≤ R := le_max_left 1 (c0 / f c0)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hR_ge : c0 / f c0 ≤ R := le_max_right 1 (c0 / f c0)
  have hRf : c0 ≤ R * f c0 := (div_le_iff₀ hf_c0).mp hR_ge
  set R' : ℝ := Real.sqrt (R ^ 2 + 1)
  have hR'_sq : R' ^ 2 = R ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hRR' : R < R' := by
    rw [← Real.sqrt_sq (le_of_lt hR_pos)]
    exact Real.sqrt_lt_sqrt (sq_nonneg R) (by linarith)
  have hR'_pos : 0 < R' := lt_trans hR_pos hRR'
  have hvol_diff : OMA.S_mo_198048.vol (Metric.closedBall (0 : E2) R') -
      OMA.S_mo_198048.vol (Metric.closedBall (0 : E2) R) = c0 := by
    rw [vol_closedBall (le_of_lt hR'_pos), vol_closedBall (le_of_lt hR_pos), hR'_sq]
    ring
  have hvol_lt : OMA.S_mo_198048.vol (Metric.closedBall (0 : E2) R) <
      OMA.S_mo_198048.vol (Metric.closedBall (0 : E2) R') := by
    linarith
  have hbound := hf_bound (Metric.closedBall (0 : E2) R) (Metric.closedBall (0 : E2) R')
    (isConvexBody_closedBall hR_pos) (isConvexBody_closedBall hR'_pos)
    (Metric.closedBall_subset_closedBall (le_of_lt hRR')) hvol_lt
  rw [hvol_diff, W_one_closedBall hR'_pos, W_one_closedBall hR_pos] at hbound
  have hprod : (R' - R) * (R' + R) = 1 := by
    calc
      (R' - R) * (R' + R) = R' ^ 2 - R ^ 2 := by ring
      _ = (R ^ 2 + 1) - R ^ 2 := by rw [hR'_sq]
      _ = 1 := by ring
  have hsmall : (R' - R) * (2 * R) < 1 := by
    have hlt : 2 * R < R' + R := by linarith
    have hdiff_pos : 0 < R' - R := by linarith
    calc
      (R' - R) * (2 * R) < (R' - R) * (R' + R) := mul_lt_mul_of_pos_left hlt hdiff_pos
      _ = 1 := hprod
  have hsmall_c0 : c0 * ((R' - R) * (2 * R)) < c0 :=
    calc
      c0 * ((R' - R) * (2 * R)) < c0 * 1 := mul_lt_mul_of_pos_left hsmall hc0
      _ = c0 := mul_one c0
  have hbig : 2 * R * f c0 ≤ c0 * ((R' - R) * (2 * R)) := by
    have h1 := mul_le_mul_of_nonneg_left hbound (by linarith : (0 : ℝ) ≤ 2 * R)
    have h2 : 2 * R * (c0 * R' - c0 * R) = c0 * ((R' - R) * (2 * R)) := by ring
    linarith
  have hRf2 : 2 * c0 ≤ 2 * R * f c0 :=
    calc
      2 * c0 ≤ 2 * (R * f c0) := by linarith
      _ = 2 * R * f c0 := by ring
  linarith

end OMA.RefutB44_mo_198048

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_198048.main) :=
  OMA.RefutB44_mo_198048.refutation
