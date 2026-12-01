import OMAStatements.S_mo_512628
import Mathlib

/-!
Newton interpolation along `z_k = 1/(k+2) → 0`.  With `p_n(z) = ∏_{m<n} (z - z_m)` put
`f(z) = ∑ p_n(z) a_n`, where the `a_n` are tiny in norm (`‖a_n‖ ≤ 4^{-n}`, so `f` is a
locally uniform limit of polynomials, hence holomorphic on the unit disc) but have prescribed
values of `T`, which is possible because `T` is unbounded.  Since `p_n(z_k) = 0` for `n > k`,
`f(z_k)` is a finite sum, and the `T a_n` are chosen recursively so that `T (f z_k) = k`.
This is unbounded as `z_k → 0`, so `T ∘ f` is not continuous at `0`.
-/

namespace OMA.S_mo_512628.Proof

universe u

variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- Generic course-of-values recursion. -/
noncomputable def recSeq (F : (k : ℕ) → (Fin k → B) → B) : ℕ → B
  | k => F k (fun n => recSeq F n.1)
  decreasing_by exact n.isLt

theorem recSeq_eq (F : (k : ℕ) → (Fin k → B) → B) (k : ℕ) :
    recSeq F k = F k (fun n => recSeq F n.1) := by
  rw [recSeq]

theorem small (T : B →ₗ[ℂ] ℂ) (hT : ¬ ∃ C : ℝ, ∀ x : B, ‖T x‖ ≤ C * ‖x‖)
    (ε : ℝ) (hε : 0 < ε) (c : ℂ) : ∃ y : B, ‖y‖ ≤ ε ∧ T y = c := by
  by_cases hc : c = 0
  · exact ⟨0, by simp [hε.le], by simp [hc]⟩
  push Not at hT
  obtain ⟨x, hx⟩ := hT (‖c‖ / ε)
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hTx : T x ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx
    have : 0 ≤ ‖c‖ / ε * ‖x‖ := by positivity
    linarith
  have hTxpos : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
  refine ⟨(c / T x) • x, ?_, ?_⟩
  · rw [norm_smul, norm_div]
    rw [div_mul_eq_mul_div, div_le_iff₀ hTxpos]
    have : ‖c‖ / ε * ‖x‖ * ε = ‖c‖ * ‖x‖ := by field_simp
    nlinarith
  · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hTx]

/-- The interpolation nodes. -/
noncomputable def z (m : ℕ) : ℂ := (((m : ℝ) + 2)⁻¹ : ℝ)

theorem norm_z (m : ℕ) : ‖z m‖ ≤ 1 / 2 := by
  unfold z
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [one_div]
  apply inv_anti₀ (by norm_num)
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

theorem z_inj {m k : ℕ} (h : z m = z k) : m = k := by
  unfold z at h
  have h' := Complex.ofReal_injective h
  have h'' := inv_injective h'
  have : (m : ℝ) = k := by linarith
  exact_mod_cast this

theorem tendsto_z : Filter.Tendsto z Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun m : ℕ => ((m : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) := by
    apply tendsto_inv_atTop_zero.comp
    exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have := (Complex.continuous_ofReal.tendsto 0).comp h
  exact this

/-- Newton basis polynomials. -/
noncomputable def p (n : ℕ) (w : ℂ) : ℂ := ∏ m ∈ Finset.range n, (w - z m)

theorem p_zero_of_lt {n k : ℕ} (h : k < n) : p n (z k) = 0 := by
  unfold p
  exact Finset.prod_eq_zero (Finset.mem_range.mpr h) (sub_self _)

theorem p_ne_zero (k : ℕ) : p k (z k) ≠ 0 := by
  unfold p
  rw [Finset.prod_ne_zero_iff]
  intro m hm h
  have := z_inj (sub_eq_zero.mp h)
  rw [Finset.mem_range] at hm
  omega

theorem norm_p_le (n : ℕ) (w : ℂ) (hw : ‖w‖ < 1) : ‖p n w‖ ≤ 2 ^ n := by
  unfold p
  rw [norm_prod]
  calc ∏ m ∈ Finset.range n, ‖w - z m‖ ≤ ∏ m ∈ Finset.range n, (2 : ℝ) := by
        apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        intro m _
        have := norm_sub_le w (z m)
        have := norm_z m
        linarith
    _ = 2 ^ n := by simp

theorem p_differentiable (n : ℕ) : Differentiable ℂ (p n) := by
  intro w
  unfold p
  have : (fun w => ∏ m ∈ Finset.range n, (w - z m)) =
      ∏ m ∈ Finset.range n, (fun w => w - z m) := by
    ext w; simp [Finset.prod_apply]
  rw [this]
  apply DifferentiableAt.finsetProd
  intro m _
  exact (differentiableAt_id.sub_const _)

end OMA.S_mo_512628.Proof

open OMA.S_mo_512628.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_512628.main := by
  intro B _ _ _ T hT
  have hs := small T hT
  -- the target value of `T a_k`, given the earlier terms
  let tgt : (k : ℕ) → (Fin k → B) → ℂ := fun k prev =>
    ((k : ℂ) - ∑ n : Fin k, p n.1 (z k) * T (prev n)) / p k (z k)
  let F : (k : ℕ) → (Fin k → B) → B := fun k prev =>
    Classical.choose (hs ((1 / 4 : ℝ) ^ k) (by positivity) (tgt k prev))
  let a : ℕ → B := recSeq F
  have ha_norm : ∀ k, ‖a k‖ ≤ (1 / 4 : ℝ) ^ k := by
    intro k
    show ‖recSeq F k‖ ≤ _
    rw [recSeq_eq]
    exact (Classical.choose_spec (hs ((1 / 4 : ℝ) ^ k) (by positivity) _)).1
  have ha_T : ∀ k, T (a k) = tgt k (fun n => a n.1) := by
    intro k
    show T (recSeq F k) = _
    rw [recSeq_eq]
    exact (Classical.choose_spec (hs ((1 / 4 : ℝ) ^ k) (by positivity) _)).2
  let U : Set ℂ := Metric.ball 0 1
  let f : ℂ → B := fun w => ∑' n, p n w • a n
  refine ⟨U, Metric.isOpen_ball, f, ?_, ?_⟩
  · apply Complex.differentiableOn_tsum_of_summable_norm (u := fun n => (1 / 2 : ℝ) ^ n)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    · intro n
      exact ((p_differentiable n).smul_const (a n)).differentiableOn
    · exact Metric.isOpen_ball
    · intro n w hw
      rw [norm_smul]
      have hw' : ‖w‖ < 1 := by simpa [U] using hw
      calc ‖p n w‖ * ‖a n‖ ≤ 2 ^ n * (1 / 4 : ℝ) ^ n :=
            mul_le_mul (norm_p_le n w hw') (ha_norm n) (norm_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  · intro hcont
    -- values at the nodes
    have hval : ∀ k, T (f (z k)) = k := by
      intro k
      have hf : f (z k) = ∑ n ∈ Finset.range (k + 1), p n (z k) • a n := by
        apply tsum_eq_sum
        intro n hn
        rw [Finset.mem_range, not_lt] at hn
        rw [p_zero_of_lt (by omega), zero_smul]
      rw [hf, map_sum, Finset.sum_range_succ]
      simp only [map_smul, smul_eq_mul]
      rw [ha_T k]
      have hpk := p_ne_zero k
      simp only [tgt]
      rw [mul_div_cancel₀ _ hpk]
      rw [Finset.sum_range (fun n => p n (z k) * T (a n))]
      ring
    have h0 : (0 : ℂ) ∈ U := by simp [U]
    have hca : ContinuousAt (fun w => T (f w)) 0 :=
      hcont.continuousAt (Metric.isOpen_ball.mem_nhds h0)
    have hlim := hca.tendsto.comp tendsto_z
    have hlim' : Filter.Tendsto (fun k : ℕ => (k : ℂ)) Filter.atTop (nhds (T (f 0))) := by
      refine hlim.congr ?_
      intro k
      exact hval k
    have hn := (continuous_norm.tendsto _).comp hlim'
    apply not_tendsto_nhds_of_tendsto_atTop (f := fun k : ℕ => ‖(k : ℂ)‖) _ _ hn
    simp only [Complex.norm_natCast]
    exact tendsto_natCast_atTop_atTop
