import OMAStatements.S_mo_412827
import Mathlib

/-!
If a polynomial `p` kills `(x, e^x)`, then for every real `t` the evaluation of `p` at
`(t, exp t)` vanishes. Take the monomial `t^a (exp t)^b` of `p` with `(b, a)` lexicographically
largest; dividing by it, every other monomial tends to `0` as `t → +∞`, so the leading
coefficient is the limit of the zero function, hence zero: contradiction.
-/

open scoped Manifold ContDiff in
open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_412827.main := by
  intro x e hx he
  have key : ∀ i j k l : ℕ, (j < l ∨ (j = l ∧ i < k)) →
      Tendsto (fun t : ℝ => t ^ i * Real.exp t ^ j / (t ^ k * Real.exp t ^ l)) atTop (𝓝 0) := by
    intro i j k l h
    rcases h with h | ⟨hjl, h⟩
    · have hb : ∀ᶠ t : ℝ in atTop,
          ‖t ^ i * Real.exp t ^ j / (t ^ k * Real.exp t ^ l)‖ ≤ t ^ i * Real.exp (-t) := by
        filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
        have ht0 : (0:ℝ) < t := by linarith
        have hE : 0 < Real.exp t := Real.exp_pos t
        have hl : Real.exp t ^ l = Real.exp t ^ j * Real.exp t ^ (l - j) := by
          rw [← pow_add, Nat.add_sub_cancel' h.le]
        have h1 : Real.exp t ≤ Real.exp t ^ (l - j) := by
          calc Real.exp t = Real.exp t ^ 1 := (pow_one _).symm
            _ ≤ Real.exp t ^ (l - j) := pow_le_pow_right₀ (Real.one_le_exp ht0.le) (by omega)
        have h2 : 1 ≤ t ^ k := one_le_pow₀ ht
        have h3 : 1 ≤ Real.exp t ^ (l - j) * (Real.exp t)⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div hE]
          exact h1
        have h4 : 1 ≤ Real.exp t ^ (l - j) * (Real.exp t)⁻¹ * t ^ k :=
          one_le_mul_of_one_le_of_one_le h3 h2
        have hA : 0 ≤ t ^ i * Real.exp t ^ j :=
          mul_nonneg (pow_nonneg ht0.le i) (pow_nonneg hE.le j)
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hA
          (mul_nonneg (pow_nonneg ht0.le k) (pow_nonneg hE.le l))),
          div_le_iff₀ (mul_pos (pow_pos ht0 k) (pow_pos hE l)), hl, Real.exp_neg]
        calc t ^ i * Real.exp t ^ j = t ^ i * Real.exp t ^ j * 1 := (mul_one _).symm
          _ ≤ t ^ i * Real.exp t ^ j * (Real.exp t ^ (l - j) * (Real.exp t)⁻¹ * t ^ k) :=
            mul_le_mul_of_nonneg_left h4 hA
          _ = t ^ i * (Real.exp t)⁻¹ * (t ^ k * (Real.exp t ^ j * Real.exp t ^ (l - j))) := by
            ring
      exact squeeze_zero_norm' hb (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i)
    · have hlim : Tendsto (fun t : ℝ => t⁻¹ ^ (k - i)) atTop (𝓝 0) := by
        have := (tendsto_inv_atTop_zero :
          Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).pow (k - i)
        rwa [zero_pow (by omega)] at this
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      have hE : 0 < Real.exp t := Real.exp_pos t
      have hk : t ^ k = t ^ i * t ^ (k - i) := by rw [← pow_add, Nat.add_sub_cancel' h.le]
      have ha : t ^ (k - i) ≠ 0 := (pow_pos ht _).ne'
      rw [hjl, hk, inv_pow, eq_div_iff
        (mul_pos (mul_pos (pow_pos ht _) (pow_pos ht _)) (pow_pos hE _)).ne']
      linear_combination (t ^ i * Real.exp t ^ l) * (inv_mul_cancel₀ ha)
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro p hp
  have hev : ∀ t : ℝ, MvPolynomial.eval ![t, Real.exp t] p = 0 := by
    intro t
    let ev := (Pi.evalAlgHom ℝ (fun _ : ℝ => ℝ) t).comp
      (ContMDiffMap.coeFnAlgHom : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ →ₐ[ℝ] ℝ → ℝ)
    have h1 : ev (MvPolynomial.aeval ![x, e] p) = 0 := by rw [hp, map_zero]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval] at h1
    have h2 : (fun i => ev (![x, e] i)) = ![t, Real.exp t] := by
      funext i
      fin_cases i
      · simp [ev, hx]
      · simp [ev, he]
    rw [h2] at h1
    exact h1
  have hsum : ∀ t : ℝ, ∑ d ∈ p.support, p.coeff d * (t ^ d 0 * Real.exp t ^ d 1) = 0 := by
    intro t
    have := hev t
    rw [MvPolynomial.eval_eq'] at this
    simpa [Fin.prod_univ_two] using this
  by_contra hp0
  have hne : p.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
    exact hp0
  obtain ⟨d0, hd0, hmax⟩ :=
    p.support.exists_max_image (fun d : Fin 2 →₀ ℕ => toLex (d 1, d 0)) hne
  have hc : p.coeff d0 ≠ 0 := MvPolynomial.mem_support_iff.mp hd0
  have hterm : ∀ d ∈ p.support, d ≠ d0 → Tendsto (fun t : ℝ => p.coeff d *
      (t ^ d 0 * Real.exp t ^ d 1 / (t ^ d0 0 * Real.exp t ^ d0 1))) atTop (𝓝 0) := by
    intro d hd hne'
    have hlt : toLex (d 1, d 0) < toLex (d0 1, d0 0) := by
      refine lt_of_le_of_ne (hmax d hd) ?_
      intro heq
      apply hne'
      have h' : (d 1, d 0) = (d0 1, d0 0) := toLex.injective heq
      simp only [Prod.mk.injEq] at h'
      ext i
      fin_cases i
      · exact h'.2
      · exact h'.1
    rw [Prod.Lex.toLex_lt_toLex] at hlt
    have := (key (d 0) (d 1) (d0 0) (d0 1) hlt).const_mul (p.coeff d)
    rwa [mul_zero] at this
  have hS : Tendsto (fun t : ℝ => ∑ d ∈ p.support, p.coeff d *
      (t ^ d 0 * Real.exp t ^ d 1 / (t ^ d0 0 * Real.exp t ^ d0 1))) atTop
      (𝓝 (p.coeff d0)) := by
    have h0 : Tendsto (fun t : ℝ => p.coeff d0 *
        (t ^ d0 0 * Real.exp t ^ d0 1 / (t ^ d0 0 * Real.exp t ^ d0 1))) atTop
        (𝓝 (p.coeff d0)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      rw [div_self (mul_pos (pow_pos ht _) (pow_pos (Real.exp_pos t) _)).ne', mul_one]
    have h1 := tendsto_finsetSum (p.support.erase d0)
      (fun d hd => hterm d (Finset.mem_of_mem_erase hd) (Finset.ne_of_mem_erase hd))
    rw [Finset.sum_const_zero] at h1
    have h2 := h0.add h1
    rw [add_zero] at h2
    exact h2.congr (fun t => Finset.add_sum_erase _ _ hd0)
  have hZ : ∀ t : ℝ, (∑ d ∈ p.support, p.coeff d *
      (t ^ d 0 * Real.exp t ^ d 1 / (t ^ d0 0 * Real.exp t ^ d0 1))) = 0 := by
    intro t
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, hsum t, zero_div]
  have hS' : Tendsto (fun _ : ℝ => (0:ℝ)) atTop (𝓝 (p.coeff d0)) := hS.congr hZ
  exact hc (tendsto_nhds_unique hS' tendsto_const_nhds)
