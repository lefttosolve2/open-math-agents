import OMAStatements.S_mo_441273
import Mathlib

namespace OMA.P441273
open scoped ContDiff
open Real

noncomputable def S : ℝ → ℝ := Real.smoothTransition

lemma iter_zero_left (n : ℕ) (x : ℝ) (hx : x < 0) : iteratedDeriv n S x = 0 := by
  have h : S =ᶠ[nhds x] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
  rw [(h.iteratedDeriv n).eq_of_nhds]
  simp

lemma iter_one_right (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : 1 < x) : iteratedDeriv n S x = 0 := by
  have h : S =ᶠ[nhds x] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
  rw [(h.iteratedDeriv n).eq_of_nhds]
  rw [iteratedDeriv_const]
  simp [Nat.pos_iff_ne_zero.1 hn]

lemma bound (n : ℕ) (hn : 0 < n) : ∃ M : ℝ, ∀ x, ‖iteratedDeriv n S x‖ ≤ M := by
  have hc : Continuous (iteratedDeriv n S) :=
    (Real.smoothTransition.contDiff (n := (n : ℕ∞))).continuous_iteratedDeriv n le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max M 0, fun x => ?_⟩
  by_cases h0 : x < 0
  · rw [iter_zero_left n x h0]; simp
  by_cases h1 : 1 < x
  · rw [iter_one_right n hn x h1]; simp
  rw [not_lt] at h0 h1
  exact le_trans (hM x ⟨h0, h1⟩) (le_max_left _ _)

noncomputable def W (v t : ℝ) : ℝ := 1 - S (t - v)

lemma cutoff : OMA.S_mo_441273.Cutoff 1 W := by
  refine ⟨fun v => ?_, fun t => ?_, fun v t _ h2 => ?_, fun v t h => ?_, fun n => ?_⟩
  · exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  · exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  · simp only [W, S]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  · simp only [W, S]
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    simp
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      refine ⟨1, one_pos, fun v t => ?_⟩
      simp only [iteratedDeriv_zero, W, S, pow_zero, div_one]
      have a := Real.smoothTransition.nonneg (t - v)
      have b := Real.smoothTransition.le_one (t - v)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · obtain ⟨M, hM⟩ := bound n hn
      refine ⟨max M 1, by positivity, fun v t => ?_⟩
      have e : iteratedDeriv n (W v) t = -(iteratedDeriv n S (t - v)) := by
        have h1 : W v = fun z => 1 - (fun y => S (y - v)) z := rfl
        rw [h1, iteratedDeriv_const_sub hn, iteratedDeriv_neg, iteratedDeriv_comp_sub_const]
      rw [e, norm_neg, one_pow, div_one]
      exact le_trans (hM _) (le_max_left _ _)

end OMA.P441273

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441273.main) := by
  intro h
  obtain ⟨C, hC, hb⟩ := h 1 one_pos OMA.P441273.W OMA.P441273.cutoff
  set t : ℝ := C + 3 with ht
  have hcd : ContDiff ℝ 1 (fun x => OMA.P441273.W x t) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_slope (fun x => OMA.P441273.W x t)
    (show t - 1 < t by linarith) hcd.continuous.continuousOn
    (hcd.differentiable one_ne_zero).differentiableOn
  have e1 : OMA.P441273.W t t = 1 := by
    simp [OMA.P441273.W, OMA.P441273.S, Real.smoothTransition.zero]
  have e2 : OMA.P441273.W (t - 1) t = 0 := by
    simp [OMA.P441273.W, OMA.P441273.S, Real.smoothTransition.one]
  rw [e1, e2] at hdc
  norm_num at hdc
  have hc1 : 1 < c := by linarith [hc.1]
  have := hb c t hc1
  rw [hdc, norm_one] at this
  have hcpos : 0 < c := by linarith
  rw [le_div_iff₀ hcpos] at this
  linarith [hc.1]
