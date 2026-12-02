import OMAReductions.R_RiemannZetaValues_irrational_odd_R2
import Mathlib

/-!
# Step RiemannZetaValues.irrational_odd.R2.H1: the tail of zeta(2n+1)

The tail from M on is positive, and each term 1/(k+M+1)^(2n+1) is at most
(M+1)^(1-2n) (1/(k+M) - 1/(k+M+1)), which telescopes to (M+1)^(1-2n)/M.
-/

open Filter Topology

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_odd_R2.H1 := by
  intro n M hn hM f
  have hfpos : ∀ k, 0 < f k := fun k => by simp only [f]; positivity
  have hsum : Summable f := by
    have h := (Real.summable_one_div_nat_pow (p := 2*n+1)).mpr (by omega)
    have := (summable_nat_add_iff 1).mpr h
    simpa [f, Nat.cast_add, Nat.cast_one] using this
  rw [← hsum.sum_add_tsum_nat_add M, add_sub_cancel_left]
  have hsum' : Summable (fun k => f (k + M)) := (summable_nat_add_iff M).mpr hsum
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set c : ℝ := 1 / ((M : ℝ) + 1) ^ (2*n-1) with hc
  set a : ℕ → ℝ := fun k => 1 / ((k : ℝ) + M) with ha
  have hanti : ∀ k, a (k + 1) ≤ a k := fun k => by
    simp only [a]; push_cast
    apply one_div_le_one_div_of_le (by positivity); linarith
  have key : ∀ k, f (k + M) ≤ c * (a k - a (k + 1)) := by
    intro k
    simp only [f, c, a]; push_cast
    have hk : (0 : ℝ) < (k : ℝ) + M := by positivity
    have e1 : 1 / ((k : ℝ) + M) - 1 / ((k : ℝ) + 1 + M) = 1 / (((k : ℝ) + M) * ((k : ℝ) + M + 1)) := by
      field_simp; ring
    rw [e1]
    have hpow : ((M : ℝ) + 1) ^ (2*n-1) ≤ ((k : ℝ) + M + 1) ^ (2*n-1) :=
      pow_le_pow_left₀ (by positivity) (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) _
    have e2 : ((k : ℝ) + M + 1) ^ (2*n+1) = ((k : ℝ) + M + 1) ^ (2*n-1) * ((k : ℝ) + M + 1) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    rw [show (k : ℝ) + M + 1 = (k : ℝ) + M + 1 from rfl, e2, div_mul_div_comm, one_mul]
    apply one_div_le_one_div_of_le (by positivity)
    apply mul_le_mul hpow _ (by positivity) (by positivity)
    nlinarith
  have hg : HasSum (fun k => a k - a (k + 1)) (a 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => sub_nonneg.mpr (hanti k))]
    simp_rw [Finset.sum_range_sub']
    have ht : Tendsto a atTop (𝓝 0) := by
      simp only [a]
      have : Tendsto (fun k : ℕ => (k : ℝ) + M) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      refine this.inv_tendsto_atTop.congr (fun k => ?_)
      simp [one_div]
    simpa using (tendsto_const_nhds (x := a 0)).sub ht
  have hg' := hg.mul_left c
  refine ⟨hsum'.tsum_pos (fun k => (hfpos _).le) 0 (hfpos _), ?_⟩
  calc ∑' k, f (k + M) ≤ ∑' k, c * (a k - a (k + 1)) := hsum'.tsum_le_tsum key hg'.summable
    _ = c * a 0 := hg'.tsum_eq
    _ = 1 / ((M : ℝ) * ((M : ℝ) + 1) ^ (2*n-1)) := by
      simp only [c, a]; push_cast; rw [zero_add]; field_simp
