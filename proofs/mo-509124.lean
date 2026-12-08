import OMAStatements.S_mo_509124
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Disproof of mo-509124

The statement asserts `|√(2/π^4) * ζ(3/2) - 2.028| < 0.001`, the value printed in the source
question.  The true value is about `0.374`, and the statement file's own header says so; this file
proves the negation.

Bound: `√(2/π^4) < 0.16` (from `π > 3`) and `ζ(3/2) = ∑ 1/(k+1)^(3/2) ≤ 3` (telescoping with
`u k = 1/√(k+1)` via the comparison `1/((k+2)√(k+2)) ≤ 2(u k - u (k+1))`).  Hence the product is
below `0.48`, so its distance from `2.028` exceeds `1.5`.

Credit: @dashu-code
-/
open Real Filter Topology

noncomputable def f (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)^(3/2:ℝ)

lemma f_summable : Summable f := by
  have hp : (1:ℝ) < 3/2 := by norm_num
  have h : Summable (fun n : ℕ => ((n:ℝ) ^ (3/2:ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv (p := (3/2:ℝ))).mpr hp
  have h2 := (summable_nat_add_iff (f := fun n : ℕ => ((n:ℝ) ^ (3/2:ℝ))⁻¹) 1).mpr h
  have h3 : f = fun n : ℕ => (((n+1 : ℕ) : ℝ) ^ (3/2:ℝ))⁻¹ := by
    funext k
    simp only [f, one_div, Nat.cast_add, Nat.cast_one]
  rw [h3]
  exact h2

lemma key_ineq (j : ℝ) (hj : 2 ≤ j) :
    1 / (j * Real.sqrt (j - 1)) ≤ 2 * (1 / Real.sqrt (j - 1) - 1 / Real.sqrt j) := by
  have h1 : (0:ℝ) < j - 1 := by linarith
  have h2 : (0:ℝ) < j := by linarith
  have hs1 : (0:ℝ) < Real.sqrt (j - 1) := Real.sqrt_pos.mpr h1
  have hs2 : (0:ℝ) < Real.sqrt j := Real.sqrt_pos.mpr h2
  have e1 : Real.sqrt (j - 1) ^ 2 = j - 1 := Real.sq_sqrt h1.le
  have e2 : Real.sqrt j ^ 2 = j := Real.sq_sqrt h2.le
  have hkey2 : 4*j^2*(j-1) ≤ j*(2*j-1)^2 := by nlinarith
  have L : (2*j*Real.sqrt (j-1))^2 = 4*j^2*(j-1) := by rw [mul_pow, mul_pow, e1]; ring
  have R : (Real.sqrt j*(2*j-1))^2 = j*(2*j-1)^2 := by rw [mul_pow, e2]
  have key : (2*j*Real.sqrt (j-1))^2 ≤ (Real.sqrt j*(2*j-1))^2 := by rw [L, R]; exact hkey2
  have hA : (0:ℝ) ≤ 2*j*Real.sqrt (j-1) := by positivity
  have hB : (0:ℝ) ≤ Real.sqrt j*(2*j-1) := by nlinarith [hs2, hj]
  have hle : 2*j*Real.sqrt (j-1) ≤ Real.sqrt j*(2*j-1) := by
    nlinarith [key, hA, hB, sq_nonneg (Real.sqrt j*(2*j-1) - 2*j*Real.sqrt (j-1))]
  rw [div_sub_div _ _ hs1.ne' hs2.ne']
  field_simp
  nlinarith [hle, hs1, hs2]

lemma term_ineq (k : ℕ) :
    1 / (((k:ℝ)+2) * Real.sqrt ((k:ℝ)+2)) ≤
      2 * ((Real.sqrt ((k:ℝ)+1))⁻¹ - (Real.sqrt ((k:ℝ)+2))⁻¹) := by
  have hx1 : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have hx2 : (0:ℝ) < (k:ℝ) + 2 := by positivity
  have hk0 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
  have hj : (2:ℝ) ≤ (k:ℝ)+2 := by linarith
  have hkey := key_ineq ((k:ℝ)+2) hj
  rw [show ((k:ℝ)+2) - 1 = ((k:ℝ)+1) by ring] at hkey
  have hmono : Real.sqrt ((k:ℝ)+1) ≤ Real.sqrt ((k:ℝ)+2) := Real.sqrt_le_sqrt (by linarith)
  have hstep : 1 / (((k:ℝ)+2) * Real.sqrt ((k:ℝ)+2)) ≤
      1 / (((k:ℝ)+2) * Real.sqrt ((k:ℝ)+1)) := by
    have hpos : (0:ℝ) < ((k:ℝ)+2) * Real.sqrt ((k:ℝ)+1) := by positivity
    have hle : ((k:ℝ)+2) * Real.sqrt ((k:ℝ)+1) ≤ ((k:ℝ)+2) * Real.sqrt ((k:ℝ)+2) := by
      nlinarith [hmono, hx2]
    exact one_div_le_one_div_of_le hpos hle
  refine le_trans hstep ?_
  simpa [one_div] using hkey

lemma f_step (k : ℕ) :
    f (k+1) ≤ 2 * ((Real.sqrt ((k:ℝ)+1))⁻¹ - (Real.sqrt ((k:ℝ)+2))⁻¹) := by
  have hx2 : (0:ℝ) < (k:ℝ) + 2 := by positivity
  have hcast : (((k+1 : ℕ) : ℝ) + 1) = (k:ℝ) + 2 := by push_cast; ring
  have hrw : (((k+1 : ℕ) : ℝ) + 1)^(3/2:ℝ) = ((k:ℝ)+2) * Real.sqrt ((k:ℝ)+2) := by
    rw [hcast, show (3/2:ℝ) = 1/2 + 1 by norm_num, Real.rpow_add hx2, Real.rpow_one, ← Real.sqrt_eq_rpow]
    ring
  simp only [f, hrw]
  exact term_ineq k

lemma tel (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 0)) (hnonneg : ∀ k, 0 ≤ u k - u (k + 1)) :
    HasSum (fun k => u k - u (k + 1)) (u 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg (u 0)]
  have hpart : ∀ N, ∑ k ∈ Finset.range N, (u k - u (k + 1)) = u 0 - u N := by
    intro N
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have h : (fun N => ∑ k ∈ Finset.range N, (u k - u (k + 1))) = fun N => u 0 - u N := by
    funext N; exact hpart N
  rw [h]
  have h2 : Tendsto (fun N => u 0 - u N) atTop (𝓝 (u 0 - 0)) := Tendsto.const_sub _ hu
  simpa using h2

lemma u_tendsto :
    Tendsto (fun k : ℕ => (Real.sqrt ((k:ℝ) + 1))⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => ((k:ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun k : ℕ => Real.sqrt ((k:ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp h
  exact h2.inv_tendsto_atTop

lemma B_bound : (∑' k : ℕ, f k) ≤ 3 := by
  have h0 : f 0 = 1 := by norm_num [f]
  have hsplit : (∑' k : ℕ, f k) = f 0 + ∑' n : ℕ, f (n+1) := f_summable.tsum_eq_zero_add
  rw [hsplit, h0]
  have hgoal : (∑' n : ℕ, f (n+1)) ≤ 2 := by
    set u : ℕ → ℝ := fun k => (Real.sqrt ((k:ℝ)+1))⁻¹ with hu
    have hut : Tendsto u atTop (𝓝 0) := by simpa [hu] using u_tendsto
    have hnn : ∀ k, 0 ≤ u k - u (k+1) := by
      intro k
      have h1 : (0:ℝ) < Real.sqrt ((k:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
      have hm : Real.sqrt ((k:ℝ)+1) ≤ Real.sqrt ((k:ℝ)+2) := Real.sqrt_le_sqrt (by linarith)
      have hstep : 1 / (Real.sqrt ((k:ℝ)+2)) ≤ 1 / (Real.sqrt ((k:ℝ)+1)) :=
        one_div_le_one_div_of_le h1 (by simpa using hm)
      have hle : ((Real.sqrt ((k:ℝ)+2))⁻¹) ≤ ((Real.sqrt ((k:ℝ)+1))⁻¹) := by
        simpa [one_div] using hstep
      have hcast : (((k+1 : ℕ) : ℝ) + 1) = (k:ℝ) + 2 := by push_cast; ring
      simp only [hu, hcast]
      linarith [hle]
    have htel := tel u hut hnn
    have hg : Summable (fun k => 2*(u k - u (k+1))) := (htel.summable).mul_left 2
    have hf2 : Summable (fun n => f (n+1)) := (summable_nat_add_iff (f := f) 1).mpr f_summable
    have hcmp : ∀ n, f (n+1) ≤ 2*(u n - u (n+1)) := by
      intro n
      have hs := f_step n
      have hcast2 : ((((n+1 : ℕ) : ℝ)) + 1) = (n:ℝ) + 2 := by push_cast; ring
      simp only [hu, hcast2]
      exact hs
    calc (∑' n, f (n+1)) ≤ ∑' n, 2*(u n - u (n+1)) := Summable.tsum_le_tsum hcmp hf2 hg
      _ = 2 * (∑' n, (u n - u (n+1))) := by rw [tsum_mul_left]
      _ = 2 * u 0 := by rw [htel.tsum_eq]
      _ = 2 := by simp [hu]
  linarith

-- Step 1 from t509124d
lemma A_bound : Real.sqrt (2 / Real.pi ^ 4) < 0.16 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : (81 : ℝ) < Real.pi ^ 4 := by
    have h2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    nlinarith [sq_nonneg (Real.pi ^ 2 - 9)]
  have h81 : (2 : ℝ) / Real.pi ^ 4 < 2 / 81 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi4
  have h256 : (2 : ℝ) / 81 < (0.16 : ℝ) ^ 2 := by norm_num
  exact (Real.sqrt_lt (by positivity) (by norm_num)).mpr (lt_trans h81 h256)

-- the final disproof
theorem disproof :
    ¬ (|Real.sqrt (2 / Real.pi ^ 4) * (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ (3 / 2 : ℝ)) - 2.028| < 0.001) := by
  intro h
  have hA := A_bound
  have hA0 : (0:ℝ) ≤ Real.sqrt (2 / Real.pi ^ 4) := Real.sqrt_nonneg _
  have hB0 : (0:ℝ) ≤ (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
    apply tsum_nonneg
    intro k
    positivity
  have hB : (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ (3 / 2 : ℝ)) ≤ 3 := B_bound
  have hAB : Real.sqrt (2 / Real.pi ^ 4) * (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ (3 / 2 : ℝ)) < 0.48 := by
    nlinarith [hA, hB, hA0, hB0]
  have hneg : |Real.sqrt (2 / Real.pi ^ 4) * (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ (3 / 2 : ℝ)) - 2.028|
      = 2.028 - Real.sqrt (2 / Real.pi ^ 4) * (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
    have hX : Real.sqrt (2 / Real.pi ^ 4) * (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ (3 / 2 : ℝ)) - 2.028 < 0 := by
      linarith
    rw [abs_of_neg hX]
    ring
  rw [hneg] at h
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509124.main) := by
  simpa using disproof
