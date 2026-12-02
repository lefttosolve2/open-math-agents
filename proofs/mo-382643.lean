import OMAStatements.S_mo_382643
import Mathlib

-- Problem: sum of zeta(n) - 1 over n >= 2 equals 1 (MathOverflow 382643)
-- zeta(n+2) - 1 = sum over k >= 0 of 1/(k+2)^(n+2) (real terms). Summing first over n gives the
-- geometric series 1/((k+1)(k+2)), which telescopes to 1; the double series has nonnegative terms,
-- so the two orders of summation agree.

namespace OMA.P382643

noncomputable def g (k n : ℕ) : ℝ := 1 / ((k : ℝ) + 2) ^ (n + 2)

theorem g_nonneg (k n : ℕ) : 0 ≤ g k n := by
  unfold g; positivity

theorem hgeom (k : ℕ) : HasSum (fun n => g k n) (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
  have hr0 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) := by positivity
  have hr1 : 1 / ((k : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left ((1 / ((k : ℝ) + 2)) ^ 2)
  have hf : (fun n => g k n) = fun i => (1 / ((k : ℝ) + 2)) ^ 2 * (1 / ((k : ℝ) + 2)) ^ i := by
    funext n; unfold g; rw [← pow_add, one_div_pow, add_comm 2 n]
  have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  have h3 : (1 - 1 / ((k : ℝ) + 2)) = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
    field_simp; ring
  have hv : 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
      (1 / ((k : ℝ) + 2)) ^ 2 * (1 - 1 / ((k : ℝ) + 2))⁻¹ := by
    rw [h3]; field_simp
  rw [hf, hv]; exact h

theorem partialSum (N : ℕ) :
    ∑ k ∈ Finset.range N, 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) = 1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : ((N : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((N : ℝ) + 2) ≠ 0 := by positivity
    have h3 : ((N : ℝ) + 1 + 1) = (N : ℝ) + 2 := by ring
    rw [h3]
    field_simp
    ring

theorem htel : HasSum (fun k : ℕ => 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  simp_rw [partialSum]
  have : Filter.Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this

theorem hsum : Summable (Function.uncurry g) := by
  refine (summable_prod_of_nonneg (f := Function.uncurry g) (fun p => g_nonneg p.1 p.2)).2 ⟨fun k => (hgeom k).summable, ?_⟩
  have : (fun k => ∑' n, Function.uncurry g (k, n)) =
      fun k : ℕ => 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    funext k; exact (hgeom k).tsum_eq
  rw [this]; exact htel.summable

theorem hswap : HasSum (fun n => ∑' k, g k n) 1 := by
  have hs : Summable (fun n => ∑' k, g k n) := by
    have := hsum.prod_symm.prod
    simpa using this
  have h2 : ∀ n, Summable fun k => g k n := by
    intro n
    have := hsum.prod_symm.prod_factor n
    simpa using this
  have hc : ∑' (n) (k), g k n = ∑' (k) (n), g k n :=
    hsum.tsum_comm' (fun k => (hgeom k).summable) h2
  have h1 : ∑' (k) (n), g k n = 1 := by
    have : (fun k => ∑' n, g k n) = fun k : ℕ => 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      funext k; exact (hgeom k).tsum_eq
    rw [this]; exact htel.tsum_eq
  rw [← h1, ← hc]
  exact hs.hasSum

theorem hzeta (n : ℕ) : riemannZeta ((n : ℂ) + 2) - 1 = ((∑' k, g k n : ℝ) : ℂ) := by
  have hk : 1 < n + 2 := by omega
  have hc : ((n : ℂ) + 2) = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
  rw [hc, zeta_nat_eq_tsum_of_gt_one hk]
  have hre : (∑' m : ℕ, 1 / (m : ℂ) ^ (n + 2)) = ((∑' m : ℕ, 1 / (m : ℝ) ^ (n + 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; push_cast; rfl
  rw [hre]
  have hsm : Summable (fun m : ℕ => 1 / (m : ℝ) ^ (n + 2)) :=
    Real.summable_one_div_nat_pow.2 hk
  rw [hsm.tsum_eq_zero_add, ((summable_nat_add_iff 1).2 hsm).tsum_eq_zero_add]
  have : (fun m : ℕ => 1 / ((m + 1 + 1 : ℕ) : ℝ) ^ (n + 2)) = fun m => g m n := by
    funext m; unfold g; push_cast; ring
  simp only [this]
  push_cast
  simp

end OMA.P382643

theorem OMA.solution : type_of% @OMA.S_mo_382643.main := by
  have h := Complex.hasSum_ofReal.2 OMA.P382643.hswap
  simp only [← OMA.P382643.hzeta] at h
  simpa using h
