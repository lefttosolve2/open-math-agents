import OMAStatements.S_mo_500073

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace OMA.Aux

noncomputable def g (t : ℝ) : ℝ := 1 / (1 - t)

lemma g_convex : ConvexOn ℝ (Iio 1) g := by
  refine ⟨convex_Iio 1, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [mem_Iio] at hx hy
  simp only [g, smul_eq_mul]
  have hp : 0 < 1 - x := by linarith
  have hq : 0 < 1 - y := by linarith
  have e : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by
    linear_combination (-1 : ℝ) * hab
  rw [e]
  set p := 1 - x
  set q := 1 - y
  have hs : 0 < a * p + b * q := by
    rcases eq_or_lt_of_le ha with h | h
    · subst h; have : b = 1 := by linarith
      subst this; linarith
    · nlinarith [mul_nonneg hb hq.le]
  rw [div_le_iff₀ hs]
  have : (a * (1 / p) + b * (1 / q)) * (a * p + b * q)
      = a^2 + b^2 + a * b * (p / q + q / p) := by
    field_simp; ring
  rw [this]
  have h2 : 2 ≤ p / q + q / p := by
    rw [div_add_div _ _ hq.ne' hp.ne', le_div_iff₀ (mul_pos hq hp)]
    nlinarith [sq_nonneg (p - q)]
  nlinarith [mul_nonneg ha hb]

lemma g_mono : MonotoneOn g (Iio 1) := by
  intro x hx y hy hxy
  simp only [mem_Iio] at hx hy
  simp only [g]
  apply one_div_le_one_div_of_le <;> linarith

end OMA.Aux

open OMA.Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500073.main) := by
  intro h
  set Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => g ‖x‖
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => v x + 1
  have hvc : ConvexOn ℝ Ω v := by
    refine ⟨convex_ball 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hx' : ‖x‖ < 1 := by simpa [Ω] using hx
    have hy' : ‖y‖ < 1 := by simpa [Ω] using hy
    have hc : a * ‖x‖ + b * ‖y‖ < 1 := by
      rcases eq_or_lt_of_le ha with h0 | h0
      · subst h0; have : b = 1 := by linarith
        subst this; linarith
      · nlinarith [mul_lt_mul_of_pos_left hx' h0, mul_le_mul_of_nonneg_left hy'.le hb]
    have hn : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have h1 := g_mono (lt_of_le_of_lt hn hc) hc hn
    have h2 := g_convex.2 (show ‖x‖ ∈ Iio 1 from hx') (show ‖y‖ ∈ Iio 1 from hy') ha hb hab
    simp only [smul_eq_mul] at h2
    simp only [v, smul_eq_mul]
    exact h1.trans h2
  have huc : ConvexOn ℝ Ω u := hvc.add (convexOn_const 1 (convex_ball 0 1))
  have henv : ∀ x ∈ frontier Ω, S_mo_500073.lowerEnvelope Ω u x ≤ S_mo_500073.lowerEnvelope Ω v x := by
    intro x hx
    have hx1 : 1 ≤ ‖x‖ := by
      have : x ∉ interior Ω := hx.2
      rw [Metric.isOpen_ball.interior_eq] at this
      simpa [Ω] using this
    have htop : S_mo_500073.lowerEnvelope Ω v x = ⊤ := by
      rw [EReal.eq_top_iff_forall_lt]
      intro M
      have hδ : (0:ℝ) < 1 / (|M| + 2) := by positivity
      refine lt_of_lt_of_le (b := ((M + 1 : ℝ) : EReal)) (by exact_mod_cast (by linarith : M < M + 1)) ?_
      unfold S_mo_500073.lowerEnvelope
      apply Filter.le_liminf_of_le (by isBoundedDefault)
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds x hδ] with y hy hyΩ
      have hyΩ' : ‖y‖ < 1 := by simpa [Ω] using hyΩ
      have hd : dist y x < 1 / (|M| + 2) := hy
      have hn : ‖x‖ - ‖y‖ ≤ dist y x := by
        rw [dist_eq_norm]
        have := norm_sub_norm_le x y
        rw [norm_sub_rev] at this; linarith
      have hpos : 0 < 1 - ‖y‖ := by linarith
      have hsmall : 1 - ‖y‖ < 1 / (|M| + 2) := by linarith
      have hM : M + 1 ≤ v y := by
        show M + 1 ≤ 1 / (1 - ‖y‖)
        rw [le_div_iff₀ hpos]
        rw [lt_div_iff₀ (by positivity)] at hsmall
        have := le_abs_self M
        have := abs_nonneg M
        nlinarith
      exact_mod_cast hM
    rw [htop]; exact le_top
  have hmass : ∀ s : Set (EuclideanSpace ℝ (Fin 1)), MeasurableSet s → s ⊆ Ω →
      S_mo_500073.mongeAmpereMass Ω v s ≤ S_mo_500073.mongeAmpereMass Ω u s := by
    intro s _ _
    apply le_of_eq
    unfold S_mo_500073.mongeAmpereMass
    congr 1
    ext p
    refine exists_congr fun x => and_congr_right fun _ => forall₂_congr fun y _ => ?_
    simp only [u]
    constructor <;> intro h <;> linarith
  have := h 1 one_pos Ω u v Metric.isOpen_ball Metric.isBounded_ball huc hvc henv hmass 0
    (Metric.mem_ball_self one_pos)
  simp only [u] at this
  linarith
