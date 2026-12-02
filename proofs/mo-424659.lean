import OMAStatements.S_mo_424659
import Mathlib

/-!
Here `a = S/2 > 1` and `F = a (q - 2) / (a - 1)` is the fixed point of `x ↦ a (x + 2 - q)`, so
`r k = F + a ^ k * D` with `D = S - F`, and `D > 0` is equivalent to `q < S`. The geometric sum is the usual
formula. Dividing numerators and denominators by `a ^ k → ∞` gives the two limits.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_424659.main := by
  intro N hN S a γ p q hγ _ _ _ hγq hq r hr0 hrec F D
  have hN' : (2 : ℝ) < N := by exact_mod_cast hN
  have hS : S = 2 * (N : ℝ) / ((N : ℝ) - 2) := rfl
  have ha : a = S / 2 := rfl
  have hF : F = a * (q - 2) / (a - 1) := rfl
  have hD : D = S - F := rfl
  clear_value S a F D
  have hS2 : S - 2 = 4 / ((N : ℝ) - 2) := by
    have hN0 : (N : ℝ) - 2 ≠ 0 := by linarith
    rw [hS]
    field_simp
    ring
  have hSgt : 2 < S := by
    have h4 : 0 < 4 / ((N : ℝ) - 2) := div_pos (by norm_num) (by linarith)
    linarith
  have ha1 : 1 < a := by rw [ha]; linarith
  have hne : a - 1 ≠ 0 := (sub_pos.2 ha1).ne'
  have hqS : q < S := lt_of_lt_of_le hq (min_le_right _ _)
  have hFmul : F * (a - 1) = a * (q - 2) := by rw [hF]; field_simp
  have hDpos : 0 < D := by
    rw [hD, sub_pos, hF, div_lt_iff₀ (sub_pos.2 ha1), ha]
    nlinarith [mul_pos (show (0 : ℝ) < S by linarith) (sub_pos.2 hqS)]
  have hFpos : 0 < F := by
    rw [hF]
    exact div_pos (mul_pos (by linarith) (by linarith)) (sub_pos.2 ha1)
  have geom : ∀ k : ℕ, (∑ i ∈ Finset.range k, a ^ (i + 1)) = a * (a ^ k - 1) / (a - 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      field_simp
      ring
  have closed : ∀ k : ℕ, r k = F + a ^ k * D := by
    intro k
    induction k with
    | zero => rw [hr0, hD]; ring
    | succ k ih =>
      rw [hrec, ih, pow_succ]
      linear_combination hFmul
  have hpow : Tendsto (fun k : ℕ => a ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt ha1
  have hinv : Tendsto (fun k : ℕ => (a ^ k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hpow
  have hden : Tendsto (fun k : ℕ => F * (a ^ k)⁻¹ + D) atTop (𝓝 (F * 0 + D)) :=
    (hinv.const_mul F).add_const D
  have hD0 : F * 0 + D ≠ 0 := by rw [mul_zero, zero_add]; exact hDpos.ne'
  have hak : ∀ k : ℕ, 0 < a ^ k := fun k => pow_pos (by linarith) k
  have h1 : ∀ k : ℕ, F + a ^ k * D ≠ 0 := fun k =>
    ne_of_gt (by have := mul_pos (hak k) hDpos; linarith)
  have h2 : ∀ k : ℕ, F * (a ^ k)⁻¹ + D ≠ 0 := fun k =>
    ne_of_gt (by have := mul_pos hFpos (inv_pos.2 (hak k)); linarith)
  refine ⟨hDpos, geom, ?_, ?_⟩
  · have hnum : Tendsto (fun k : ℕ => a * (1 - (a ^ k)⁻¹) / (a - 1)) atTop
        (𝓝 (a * (1 - 0) / (a - 1))) := ((hinv.const_sub 1).const_mul a).div_const _
    have hlim : a * (1 - 0) / (a - 1) / (F * 0 + D) = a / ((a - 1) * D) := by
      rw [sub_zero, mul_one, mul_zero, zero_add, div_div]
    rw [← hlim]
    refine (hnum.div hden hD0).congr fun k => ?_
    have h3 : a ^ k ≠ 0 := (hak k).ne'
    have h4 := h1 k
    have h5 := h2 k
    have hAB : a ^ k * (a ^ k)⁻¹ = 1 := mul_inv_cancel₀ h3
    show a * (1 - (a ^ k)⁻¹) / (a - 1) / (F * (a ^ k)⁻¹ + D) =
      (∑ i ∈ Finset.range k, a ^ (i + 1)) / r k
    rw [geom k, closed k, div_eq_div_iff h5 h4, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_left_inj' hne]
    linear_combination (-(a * (F + D))) * hAB
  · have hlim : S / (F * 0 + D) = S / D := by rw [mul_zero, zero_add]
    rw [← hlim]
    refine (tendsto_const_nhds.div hden hD0).congr fun k => ?_
    have h3 : a ^ k ≠ 0 := (hak k).ne'
    have h4 := h1 k
    have h5 := h2 k
    have hAB : a ^ k * (a ^ k)⁻¹ = 1 := mul_inv_cancel₀ h3
    show S / (F * (a ^ k)⁻¹ + D) = a ^ k * r 0 / r k
    rw [hr0, closed k, div_eq_div_iff h5 h4]
    linear_combination (-(S * F)) * hAB
