import OMAStatements.S_mo_371920
import Mathlib

open OMA.S_mo_371920

open MeasureTheory Filter Topology

namespace OMA.P371920

noncomputable def h (u : ℝ) : ℝ := Real.exp (-u ^ 4)

lemma h_cont : Continuous h := by unfold h; fun_prop

lemma h_pos (u : ℝ) : 0 < h u := Real.exp_pos _

lemma h_le (u : ℝ) : h u ≤ Real.exp (1 / 4) * Real.exp (-1 * u ^ 2) := by
  unfold h
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (u ^ 2 - 1 / 2)]

lemma h_int : Integrable h := by
  have := (integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul (Real.exp (1 / 4))
  refine this.mono' h_cont.aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_of_pos (h_pos u)]
  exact h_le u

noncomputable def Z : ℝ := ∫ u, h u

lemma Z_pos : 0 < Z := by
  unfold Z h
  exact integral_exp_pos (f := fun u : ℝ => -u ^ 4) h_int

noncomputable def c : ℝ := Z⁻¹

lemma c_pos : 0 < c := inv_pos.mpr Z_pos

noncomputable def F (k : ℕ) (x y : ℝ) : ℝ := c * ((k : ℝ) + 1) * h (((k : ℝ) + 1) * (y - x))

lemma scale (a : ℝ) (ha : 0 < a) (x : ℝ) (ψ : ℝ → ℝ) :
    ∫ y, a * ψ (a * (y - x)) = ∫ v, ψ v := by
  rw [integral_const_mul, integral_sub_right_eq_self (fun y => ψ (a * y)) x,
    Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr ha), smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ ha.ne', one_mul]

lemma ka_pos (k : ℕ) : (0 : ℝ) < (k : ℝ) + 1 := by positivity

lemma F_cd (k : ℕ) : ContDiff ℝ 2 (fun p : ℝ × ℝ => F k p.1 p.2) := by
  unfold F h; fun_prop

lemma F_pos (k : ℕ) (x y : ℝ) : 0 < F k x y := by
  unfold F
  have := c_pos; have := ka_pos k; have := h_pos (((k : ℝ) + 1) * (y - x))
  positivity

lemma F_int (k : ℕ) (x : ℝ) : Integrable (F k x) := by
  have h1 := ((h_int.comp_mul_left' (ka_pos k).ne').comp_sub_right x).const_mul (c * ((k : ℝ) + 1))
  exact h1

lemma F_one (k : ℕ) (x : ℝ) : ∫ y, F k x y = 1 := by
  have e : (fun y => F k x y) = fun y => ((k : ℝ) + 1) * (fun v => c * h v) (((k : ℝ) + 1) * (y - x)) := by
    funext y; unfold F; ring
  rw [show (∫ y, F k x y) = ∫ v, c * h v from by rw [e]; exact scale _ (ka_pos k) x (fun v => c * h v),
    integral_const_mul]
  unfold c
  exact inv_mul_cancel₀ Z_pos.ne'

lemma F_delta (x : ℝ) (φ : ℝ → ℝ) (hφ : ∀ n : ℕ, ContDiff ℝ n φ) (hs : HasCompactSupport φ) :
    Tendsto (fun k => ∫ y, F k x y * φ y) atTop (𝓝 (φ x)) := by
  have hc : Continuous φ := (hφ 0).continuous
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  have e : ∀ k : ℕ, ∫ y, F k x y * φ y = ∫ v, c * h v * φ (x + v / ((k : ℝ) + 1)) := by
    intro k
    have ha := ka_pos k
    have e2 : (fun y => F k x y * φ y) = fun y => ((k : ℝ) + 1) *
        (fun v => c * h v * φ (x + v / ((k : ℝ) + 1))) (((k : ℝ) + 1) * (y - x)) := by
      funext y
      have : x + ((k : ℝ) + 1) * (y - x) / ((k : ℝ) + 1) = y := by field_simp; ring
      simp only [this]
      unfold F; ring
    rw [e2]; exact scale _ ha x (fun v => c * h v * φ (x + v / ((k : ℝ) + 1)))
  simp_rw [e]
  have lim : ∫ v, c * h v * φ x = φ x := by
    rw [integral_mul_const, integral_const_mul]
    change c * Z * φ x = φ x
    unfold c; rw [inv_mul_cancel₀ Z_pos.ne', one_mul]
  rw [← lim]
  apply tendsto_integral_of_dominated_convergence (fun v => c * h v * C)
  · intro k
    exact ((continuous_const.mul h_cont).mul (hc.comp (by fun_prop))).aestronglyMeasurable
  · exact (h_int.const_mul c).mul_const C
  · intro k
    filter_upwards with v
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos c_pos,
      abs_of_pos (h_pos v)]
    have := hC (x + v / ((k : ℝ) + 1))
    have := c_pos; have := h_pos v
    gcongr
  · filter_upwards with v
    apply Tendsto.const_mul
    apply (hc.tendsto x).comp
    have t1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul v
    have t2 := t1.const_add x
    simp only [mul_zero, add_zero] at t2
    convert t2 using 2 with k
    ring

lemma F_mixed (k : ℕ) (x : ℝ) : mixedLogDeriv F k x = 0 := by
  unfold mixedLogDeriv
  set a : ℝ := (k : ℝ) + 1 with ha_def
  have ha := ka_pos k
  set A : ℝ := Real.log (c * a)
  have hlog : ∀ s t : ℝ, Real.log (F k s t) = A - (a * (t - s)) ^ 4 := by
    intro s t
    unfold F h
    rw [Real.log_mul (by have := c_pos; positivity) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have inner : ∀ t : ℝ, deriv (fun s => Real.log (F k s t)) x = 4 * a * (a * (t - x)) ^ 3 := by
    intro t
    simp_rw [hlog]
    have := ((((hasDerivAt_id x).const_sub t).const_mul a).pow 4).const_sub A
    refine HasDerivAt.deriv ?_
    convert this using 1
    all_goals (try simp only [id]); all_goals (try norm_num); all_goals (try ring)
  simp_rw [inner]
  have := ((((hasDerivAt_id x).sub_const x).const_mul a).pow 3).const_mul (4 * a)
  exact this.deriv.trans (by simp)

end OMA.P371920

open OMA.P371920 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371920.main) := by
  intro hmain
  have hI := hmain F F_cd F_pos (fun k x => ⟨F_int k x, F_one k x⟩) F_delta
  obtain ⟨k, K, -, hK, hae⟩ := hI.nonempty
  rw [MeasureTheory.ae_iff] at hae
  have : {a : ℝ | ¬(a ∈ K → mixedLogDeriv F k a ≠ 0)} = K := by
    ext a; simp [F_mixed]
  rw [this] at hae
  exact hK.ne' hae
