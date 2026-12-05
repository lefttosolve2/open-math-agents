import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1

/-!
Bridge: the integer-ratio bounds `k * N ≤ (k + 1) * Nd` (eventually, for every `k ≥ 1`) imply
the little-o form `(1 - o T) * N ≤ Nd`. We take `o T = 1 - min 1 (Nd / N)` (and `0` when `N = 0`);
the bound holds pointwise, and the ratio bounds give `0 ≤ o T ≤ 1 / (k + 1)` eventually, so
`o → 0`.
-/

namespace OMABridgeZetaDistinct

open ZetaZeros Filter

/-- The error term: `1 - min 1 (Nd / N)`, or `0` when there are no zeros. -/
noncomputable def err (T : ℝ) : ℝ :=
  if N riemannZeta T (2 * T) = 0 then 0
  else 1 - min 1 ((Nd riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ))

lemma err_bound (T : ℝ) :
    (1 - err T) * N riemannZeta T (2 * T) ≤ Nd riemannZeta T (2 * T) := by
  unfold err
  split_ifs with h
  · simp [h]
  · have hN : (0 : ℝ) < N riemannZeta T (2 * T) := by exact_mod_cast Nat.pos_of_ne_zero h
    have h1 : (1 - (1 - min 1 ((Nd riemannZeta T (2 * T) : ℝ) /
        (N riemannZeta T (2 * T) : ℝ)))) * N riemannZeta T (2 * T)
        ≤ ((Nd riemannZeta T (2 * T) : ℝ) / (N riemannZeta T (2 * T) : ℝ))
          * N riemannZeta T (2 * T) := by
      apply mul_le_mul_of_nonneg_right _ hN.le
      linarith [min_le_right (1 : ℝ) ((Nd riemannZeta T (2 * T) : ℝ) /
        (N riemannZeta T (2 * T) : ℝ))]
    rwa [div_mul_cancel₀ _ hN.ne'] at h1

lemma err_small (k : ℕ) (T : ℝ)
    (hk : k * N riemannZeta T (2 * T) ≤ (k + 1) * Nd riemannZeta T (2 * T)) :
    |err T| ≤ 1 / ((k : ℝ) + 1) := by
  unfold err
  split_ifs with h
  · simp only [abs_zero]; positivity
  · have hN : (0 : ℝ) < N riemannZeta T (2 * T) := by exact_mod_cast Nat.pos_of_ne_zero h
    have hk' : (k : ℝ) * N riemannZeta T (2 * T) ≤ ((k : ℝ) + 1) * Nd riemannZeta T (2 * T) := by
      exact_mod_cast hk
    set a : ℝ := ((N riemannZeta T (2 * T) : ℕ) : ℝ) with ha
    set b : ℝ := ((Nd riemannZeta T (2 * T) : ℕ) : ℝ) with hb
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hratio : (k : ℝ) / ((k : ℝ) + 1) ≤ b / a := by
      rw [div_le_div_iff₀ hk1 hN]; linarith
    have hm0 : min 1 (b / a) ≤ 1 := min_le_left _ _
    have hm1 : (k : ℝ) / ((k : ℝ) + 1) ≤ min 1 (b / a) := by
      apply le_min _ hratio
      rw [div_le_one hk1]; linarith
    have heq : 1 - (k : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by
      field_simp; ring
    rw [abs_of_nonneg (by linarith)]
    linarith

end OMABridgeZetaDistinct

open OMABridgeZetaDistinct in
theorem OMA.solution : OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1.H1 := by
  intro h
  refine ⟨err, ?_, fun T _ => err_bound T⟩
  rw [show (1 : ℝ → ℝ) = fun _ => (1 : ℝ) from rfl, Asymptotics.isLittleO_one_iff,
    Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨T₀, hT₀⟩ := h (n + 1) (by omega)
  refine ⟨T₀, fun T hT => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have := err_small (n + 1) T (hT₀ T hT)
  have h2 : 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity); push_cast; linarith
  linarith
