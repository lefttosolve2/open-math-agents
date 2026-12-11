import OMAStatements.S_mo_473113

open Filter Asymptotics
open scoped Topology

namespace OMA.S_mo_473113

private abbrev Point := Fin 3 → ℝ

private def denominator (x : Point) : ℝ :=
  x 0 ^ 8 + (x 1 - x 0 ^ 2) ^ 2 + (x 2 - x 0 ^ 3) ^ 2

private noncomputable def exampleFunction (x : Point) : ℝ := x 0 ^ 9 / denominator x

private theorem denominator_pos {x : Point} (hx : x ≠ 0) : 0 < denominator x := by
  by_cases h : x 0 = 0
  · have hrest : x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra! hn
      apply hx
      ext i
      fin_cases i
      · exact h
      · exact hn.1
      · exact hn.2
    simp only [denominator, h, zero_pow (by decide : 8 ≠ 0), zero_pow (by decide : 2 ≠ 0),
      zero_pow (by decide : 3 ≠ 0), sub_zero, zero_add]
    rcases hrest with h1 | h2
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)
  · unfold denominator
    have : 0 < x 0 ^ 8 := by simpa only [← pow_mul] using pow_pos (sq_pos_of_ne_zero h) 4
    positivity

private theorem example_zero : exampleFunction 0 = 0 := by
  simp [exampleFunction]

private theorem example_abs_le (x : Point) : |exampleFunction x| ≤ |x 0| := by
  by_cases h : x = 0
  · simp [h, example_zero]
  rw [exampleFunction, abs_div, abs_of_pos (denominator_pos h), abs_pow,
    div_le_iff₀ (denominator_pos h), pow_succ, mul_comm (|x 0| ^ 8)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← abs_pow, abs_of_nonneg (Even.pow_nonneg (by decide : Even 8) _)]
  unfold denominator
  linarith only [sq_nonneg (x 1 - x 0 ^ 2), sq_nonneg (x 2 - x 0 ^ 3)]

private theorem example_continuous : Continuous exampleFunction := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : x = 0
  · subst x
    change Tendsto exampleFunction (𝓝 0) (𝓝 (exampleFunction 0))
    rw [example_zero]
    have hc : Continuous (fun u : Point => |u 0|) := (continuous_apply (0 : Fin 3)).abs
    have ht : Tendsto (fun u : Point => |u 0|) (𝓝 0) (𝓝 (|(0 : Point) 0|)) :=
      hc.continuousAt.tendsto
    apply squeeze_zero_norm (a := fun u : Point => |u 0|)
    · intro u
      simpa only [Real.norm_eq_abs] using example_abs_le u
    · simpa using ht
  · have ht (i : Fin 3) : Continuous fun v : Point => v i := continuous_apply i
    exact ((ht 0).pow 9).continuousAt.div
      ((((ht 0).pow 8).add (((ht 1).sub ((ht 0).pow 2)).pow 2)).add
        (((ht 2).sub ((ht 0).pow 3)).pow 2)).continuousAt (denominator_pos h).ne'

private theorem leading_bound (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℝ in 𝓝 0, d * |t| ^ 3 ≤ |a * t + b * t ^ 2 + c * t ^ 3| := by
  have hx : ∀ᶠ t : ℝ in 𝓝 0, |t| < 1 :=
    continuous_abs.continuousAt.eventually_lt continuousAt_const (by simp)
  have aux (g : ℝ → ℝ) (hg : Continuous g) (hg0 : g 0 ≠ 0)
      (k : ℕ) (hk : k ≤ 3)
      (he : ∀ t, a * t + b * t ^ 2 + c * t ^ 3 = t ^ k * g t) :
      ∃ d : ℝ, 0 < d ∧ ∀ᶠ t : ℝ in 𝓝 0,
        d * |t| ^ 3 ≤ |a * t + b * t ^ 2 + c * t ^ 3| := by
    let d := |g 0| / 2
    have hd : 0 < d := half_pos (abs_pos.mpr hg0)
    have hg' : ∀ᶠ t in 𝓝 0, d < |g t| :=
      continuousAt_const.eventually_lt hg.continuousAt.abs (by dsimp [d]; linarith only [abs_pos.mpr hg0])
    refine ⟨d, hd, ?_⟩
    filter_upwards [hx, hg'] with t ht hgt
    rw [he, abs_mul, abs_pow, mul_comm d]
    exact mul_le_mul (pow_le_pow_of_le_one (abs_nonneg _) ht.le hk)
      hgt.le hd.le (pow_nonneg (abs_nonneg _) _)
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · refine aux (fun _ => c) continuous_const (by tauto) 3 (by decide) ?_
      intro t
      rw [ha, hb]
      ring
    · refine aux (fun t => b + c * t) (by fun_prop) (by simpa using hb) 2 (by decide) ?_
      intro t
      rw [ha]
      ring
  · refine aux (fun t => a + b * t + c * t ^ 2) (by fun_prop) (by simpa using ha) 1
      (by decide) ?_
    intro t
    ring

private theorem example_plane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E →L[ℝ] Point) (a b c : ℝ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (hg : ∀ u, a * g u 0 + b * g u 1 + c * g u 2 = 0) :
    HasFDerivAt (exampleFunction ∘ g) (0 : E →L[ℝ] ℝ) 0 := by
  obtain ⟨d, hd, hbound⟩ := leading_bound a b c hne
  have hcoord : Tendsto (fun u => g u 0) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun u => g u 0 := (continuous_apply _).comp g.continuous
    simpa using (hc.continuousAt (x := (0 : E))).tendsto
  let C := 2 * (b ^ 2 + c ^ 2 + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hbig : (exampleFunction ∘ g) =O[𝓝 0] (fun u => ‖u‖ ^ 3) := by
    apply IsBigO.of_bound (C / d ^ 2 * ‖g‖ ^ 3)
    filter_upwards [hcoord.eventually hbound] with u hu
    change d * |g u 0| ^ 3 ≤ |a * g u 0 + b * g u 0 ^ 2 + c * g u 0 ^ 3| at hu
    have hx : |g u 0| ≤ ‖g‖ * ‖u‖ :=
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (g u) (0 : Fin 3) :
        |g u 0| ≤ ‖g u‖).trans (g.le_opNorm u)
    have hpoint : |exampleFunction (g u)| ≤ C / d ^ 2 * |g u 0| ^ 3 := by
      by_cases hz : g u = 0
      · simp [hz, example_zero]
      have hdpos := denominator_pos hz
      let s := g u 1 - g u 0 ^ 2
      let t := g u 2 - g u 0 ^ 3
      have hrel : a * g u 0 + b * g u 0 ^ 2 + c * g u 0 ^ 3 = -(b * s + c * t) := by
        dsimp [s, t]
        linarith only [hg u]
      rw [hrel, abs_neg] at hu
      have hsquare := pow_le_pow_left₀ (mul_nonneg hd.le (pow_nonneg (abs_nonneg _) _)) hu 2
      have hleft : (d * |g u 0| ^ 3) ^ 2 = d ^ 2 * |g u 0| ^ 6 := by ring
      rw [hleft, sq_abs] at hsquare
      have hquad : (b * s + c * t) ^ 2 ≤ C * denominator (g u) := by
        have h₁ : (b * s + c * t) ^ 2 ≤ 2 * ((b * s) ^ 2 + (c * t) ^ 2) := by
          nlinarith only [sq_nonneg (b * s - c * t)]
        have h₂ : 2 * ((b * s) ^ 2 + (c * t) ^ 2) ≤ C * (s ^ 2 + t ^ 2) := by
          dsimp [C]
          nlinarith only [sq_nonneg (b * t), sq_nonneg (c * s), sq_nonneg s, sq_nonneg t]
        refine h₁.trans (h₂.trans (mul_le_mul_of_nonneg_left ?_ hC.le))
        change s ^ 2 + t ^ 2 ≤ g u 0 ^ 8 + s ^ 2 + t ^ 2
        linarith only [show 0 ≤ g u 0 ^ 8 by positivity]
      rw [exampleFunction, abs_div, abs_of_pos hdpos, abs_pow, div_le_iff₀ hdpos]
      have hd2 : 0 < d ^ 2 := pow_pos hd _
      apply (mul_le_mul_iff_right₀ hd2).mp
      calc
        d ^ 2 * |g u 0| ^ 9 = (d ^ 2 * |g u 0| ^ 6) * |g u 0| ^ 3 := by ring
        _ ≤ (C * denominator (g u)) * |g u 0| ^ 3 :=
          mul_le_mul_of_nonneg_right (hsquare.trans hquad) (pow_nonneg (abs_nonneg _) 3)
        _ = d ^ 2 * (C / d ^ 2 * |g u 0| ^ 3 * denominator (g u)) := by
          field_simp
    calc
      ‖(exampleFunction ∘ g) u‖ ≤ C / d ^ 2 * |g u 0| ^ 3 := hpoint
      _ ≤ C / d ^ 2 * (‖g‖ * ‖u‖) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx 3) (by positivity)
      _ = C / d ^ 2 * ‖g‖ ^ 3 * ‖‖u‖ ^ 3‖ := by
        rw [Real.norm_of_nonneg (by positivity), mul_pow, mul_assoc]
  rw [hasFDerivAt_iff_isLittleO]
  simp only [map_zero, Function.comp_apply, example_zero, zero_apply, sub_zero]
  exact hbig.trans_isLittleO (isLittleO_norm_pow_id (E' := E) (by decide : 1 < 3))

private theorem all_planes (φ : (Fin 2 → ℝ) →ₗ[ℝ] Point) :
    DifferentiableAt ℝ (exampleFunction ∘ φ) 0 := by
  have hrank : Module.finrank ℝ (LinearMap.range φ) ≤ 2 := by
    simpa using φ.finrank_range_le
  have hproper : LinearMap.range φ < ⊤ := by
    apply Submodule.lt_top_of_finrank_lt_finrank
    simpa using hrank.trans_lt (by decide : 2 < 3)
  obtain ⟨l, hl, hker⟩ := (LinearMap.range φ).exists_le_ker_of_lt_top hproper
  let v (i : Fin 3) := l (Pi.single i 1)
  have hrep (x : Point) : l x = v 0 * x 0 + v 1 * x 1 + v 2 * x 2 := by
    have he : l x = l (∑ i, Pi.single i (x i)) :=
      congrArg l (LinearMap.sum_single_apply (fun _ : Fin 3 => ℝ) x).symm
    rw [he, map_sum, Fin.sum_univ_three]
    have hs (i : Fin 3) : l (Pi.single i (x i)) = v i * x i := by
      have h : Pi.single i (x i) = x i • (Pi.single i (1 : ℝ)) := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [h, map_smul, smul_eq_mul, mul_comm]
    rw [hs, hs, hs]
  have hv : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra! hn
    apply hl
    ext x
    simp [hrep, hn.1, hn.2.1, hn.2.2]
  exact (example_plane φ.toContinuousLinearMap (v 0) (v 1) (v 2) hv
    fun u => by
      change v 0 * φ u 0 + v 1 * φ u 1 + v 2 * φ u 2 = 0
      rw [← hrep]
      exact hker (LinearMap.mem_range_self φ u)).differentiableAt

private def curve (t : ℝ) : Point := ![t, t ^ 2, t ^ 3]

private theorem curve_zero : curve 0 = 0 := by
  ext i
  fin_cases i <;> norm_num [curve]

private theorem not_differentiable : ¬ DifferentiableAt ℝ exampleFunction 0 := by
  intro hf
  let axis := (ContinuousLinearMap.id ℝ ℝ).smulRight (![1, 0, 0] : Point)
  have haxis_deriv : HasDerivAt axis ![1, 0, 0] 0 := by
    simpa [axis, ContinuousLinearMap.smulRight_apply] using axis.hasFDerivAt.hasDerivAt
  have haxis_zero : HasDerivAt (exampleFunction ∘ axis) 0 0 := by
    have h := example_plane axis 0 1 0 (by norm_num) (fun u => by
      simp [axis, ContinuousLinearMap.smulRight_apply])
    simpa using h.hasDerivAt
  have hcurve_deriv : HasDerivAt curve ![1, 0, 0] 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [curve] using (hasDerivAt_id' (x := (0 : ℝ)))
    · simpa [curve] using (hasDerivAt_pow 2 (0 : ℝ))
    · simpa [curve] using (hasDerivAt_pow 3 (0 : ℝ))
  have hh : exampleFunction ∘ curve = (fun t => t) := by
    funext t
    by_cases ht : t = 0
    · simp [ht, curve_zero, example_zero]
    · change t ^ 9 / (t ^ 8 + (t ^ 2 - t ^ 2) ^ 2 + (t ^ 3 - t ^ 3) ^ 2) = t
      simp only [sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]
      field_simp
  have hL := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 haxis_deriv (by simp)
  have hLa := hL.unique haxis_zero
  have hR := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve_deriv curve_zero.symm
  rw [hh, hLa] at hR
  exact zero_ne_one (hR.unique (hasDerivAt_id' (x := (0 : ℝ))))

end OMA.S_mo_473113

open OMA.S_mo_473113

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473113.main) := by
  intro h
  apply not_differentiable
  apply h exampleFunction example_continuous _ all_planes
  let X : Fin 3 → MvPolynomial (Fin 3) ℝ := MvPolynomial.X
  let q := X 0 ^ 8 + (X 1 - X 0 ^ 2) ^ 2 + (X 2 - X 0 ^ 3) ^ 2
  have hq (x : Point) : MvPolynomial.eval x q = denominator x := by
    simp [q, X, denominator]
  refine ⟨X 0 ^ 9, q, ?_, fun x _ => ?_⟩
  · intro hzero
    have e := hq (![1, 1, 1] : Point)
    rw [hzero, map_zero] at e
    change (0 : ℝ) = 1 ^ 8 + (1 - 1 ^ 2) ^ 2 + (1 - 1 ^ 3) ^ 2 at e
    norm_num at e
  · simp [X, exampleFunction, hq]
