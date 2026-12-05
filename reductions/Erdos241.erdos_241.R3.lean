import FormalConjectures.ErdosProblems.«241»
import Mathlib

/-!
# Cube-scale linear reduction for Erdős Problem 241 (`f(N, 3) ~ N^(1/3)`)

By monotonicity of `Erdos241.f N 3` in `N` and the integer cube-root sandwich
`m ^ 3 ≤ N < (m + 1) ^ 3` (`m = ⌊N^(1/3)⌋`), the real asymptotic equivalence
`f(N, 3) ~ N^(1/3)` reduces losslessly to pure linear natural-number inequalities on exact
cubes `m ^ 3`, eliminating `Real.rpow`, cube roots, and non-cube scales:

* `H1`: Linear lower bound on cubes (`∀ k > 0, ∀ᶠ m, k * m ≤ (k + 1) * f (m ^ 3) 3`),
  corresponding to Bose–Chowla's theorem on cubes.
* `H2`: Open linear upper bound on cubes (`∀ k > 0, ∀ᶠ m, k * f (m ^ 3) 3 ≤ (k + 1) * m`).
-/

namespace OMA.R_Erdos241_erdos_241_R3

open Filter Finset Asymptotics

/-- Linear integer lower bound on exact cubes `m ^ 3` (Bose–Chowla on cubes). -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ᶠ m : ℕ in atTop, k * m ≤ (k + 1) * Erdos241.f (m ^ 3) 3

/-- Open linear integer upper bound on exact cubes `m ^ 3`. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∀ᶠ m : ℕ in atTop, k * Erdos241.f (m ^ 3) 3 ≤ (k + 1) * m

lemma f_mono {N₁ N₂ r : ℕ} (h : N₁ ≤ N₂) : Erdos241.f N₁ r ≤ Erdos241.f N₂ r := by
  classical
  unfold Erdos241.f
  apply Finset.sup_mono
  apply Finset.filter_subset_filter
  exact Finset.powerset_mono.mpr (Finset.Icc_subset_Icc_right h)

lemma rpow_one_third_cube {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

theorem main : H1 → H2 → type_of% @Erdos241.erdos_241 := by
  intro h1 h2
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / c)
  let K : ℕ := max k 2
  have hK_pos : 0 < K := by omega
  have hK_gt : 2 / c < (K : ℝ) := lt_of_lt_of_le hk (by exact_mod_cast le_max_left k 2)
  have hKc : 2 < c * (K : ℝ) := by
    have := (div_lt_iff₀ hc).mp hK_gt
    linarith
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (h1 K hK_pos)
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp (h2 K hK_pos)
  let M : ℕ := max (max M₁ M₂) (K + 1)
  refine Filter.eventually_atTop.mpr ⟨M ^ 3, fun N hN => ?_⟩
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  set r : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3)
  have hr_nn : 0 ≤ r := Real.rpow_nonneg hN_nn _
  have hr_cube : r ^ 3 = (N : ℝ) := rpow_one_third_cube hN_nn
  let m : ℕ := Nat.floor r
  have hm_le : (m : ℝ) ≤ r := Nat.floor_le hr_nn
  have hr_lt : r < (m : ℝ) + 1 := Nat.lt_floor_add_one r
  have hM_le_r : (M : ℝ) ≤ r := by
    have hM3_le : ((M : ℝ)) ^ 3 ≤ r ^ 3 := by
      rw [hr_cube]
      have : (M ^ 3 : ℕ) ≤ N := hN
      exact_mod_cast this
    by_contra hlt
    push_neg at hlt
    have hpow : r ^ 3 < ((M : ℝ)) ^ 3 := pow_lt_pow_left₀ hlt hr_nn (by norm_num)
    linarith
  have hM_le_m : M ≤ m := Nat.le_floor hM_le_r
  have hm_ge_M1 : M₁ ≤ m := ((le_max_left M₁ M₂).trans (le_max_left _ _)).trans hM_le_m
  have hm_ge_M2 : M₂ ≤ m + 1 := (((le_max_right M₁ M₂).trans (le_max_left _ _)).trans hM_le_m).trans (Nat.le_succ m)
  have hm_ge_K : K + 1 ≤ m := (le_max_right _ _).trans hM_le_m
  have hm3_le_N : m ^ 3 ≤ N := by
    have hpow : ((m : ℝ)) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 3
    rw [hr_cube] at hpow
    exact_mod_cast hpow
  have hN_le_m13 : N ≤ (m + 1) ^ 3 := by
    have hpow : r ^ 3 ≤ ((m : ℝ) + 1) ^ 3 := pow_le_pow_left₀ hr_nn hr_lt.le 3
    rw [hr_cube] at hpow
    have hcast : ((N : ℝ)) ≤ (((m + 1) ^ 3 : ℕ) : ℝ) := by simpa [Nat.cast_pow, Nat.cast_add] using hpow
    exact_mod_cast hcast
  have hf_lo_nat : K * m ≤ (K + 1) * Erdos241.f N 3 :=
    (hM₁ m hm_ge_M1).trans (Nat.mul_le_mul_left (K + 1) (f_mono hm3_le_N))
  have hf_hi_nat : K * Erdos241.f N 3 ≤ (K + 1) * (m + 1) :=
    (Nat.mul_le_mul_left K (f_mono hN_le_m13)).trans (hM₂ (m + 1) hm_ge_M2)
  have hf_lo : (K : ℝ) * (m : ℝ) ≤ ((K : ℝ) + 1) * (Erdos241.f N 3 : ℝ) := by exact_mod_cast hf_lo_nat
  have hf_hi : (K : ℝ) * (Erdos241.f N 3 : ℝ) ≤ ((K : ℝ) + 1) * ((m : ℝ) + 1) := by exact_mod_cast hf_hi_nat
  have hK_pos_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right k 2
  have hm_ge_Kr : (K : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_ge_K
  have hr_ge_K : (K : ℝ) + 1 ≤ r := hm_ge_Kr.trans hm_le
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg hr_nn, abs_le]
  constructor
  · -- `-(c * r) ≤ f N 3 - r`, i.e., `r - f N 3 ≤ c * r`
    -- Since `(K + 1) * (r - f N 3) ≤ (K + 1) * r - K * m ≤ (K + 1) * r - K * (r - 1) = r + K`
    -- and `r + K ≤ 2 * r`, while `c * (K + 1) * r > 2 * r`!
    have h1 : ((K : ℝ) + 1) * (r - (Erdos241.f N 3 : ℝ)) ≤ r + (K : ℝ) := by nlinarith
    have h2 : r + (K : ℝ) ≤ 2 * r := by linarith
    have h3 : 2 * r ≤ c * ((K : ℝ) + 1) * r := by
      have : 2 ≤ c * ((K : ℝ) + 1) := by nlinarith
      exact mul_le_mul_of_nonneg_right this hr_nn
    have h4 : ((K : ℝ) + 1) * (r - (Erdos241.f N 3 : ℝ)) ≤ ((K : ℝ) + 1) * (c * r) := by linarith
    have h5 : r - (Erdos241.f N 3 : ℝ) ≤ c * r := le_of_mul_le_mul_left h4 (by linarith)
    linarith
  · -- `f N 3 - r ≤ c * r`
    -- Since `K * (f N 3 - r) ≤ (K + 1) * (r + 1) - K * r = r + K + 1 ≤ 2 * r`
    -- and `2 * r ≤ c * K * r`!
    have h1 : (K : ℝ) * ((Erdos241.f N 3 : ℝ) - r) ≤ r + (K : ℝ) + 1 := by nlinarith
    have h2 : r + (K : ℝ) + 1 ≤ 2 * r := by linarith
    have h3 : 2 * r ≤ (K : ℝ) * (c * r) := by
      have : 2 * r ≤ c * (K : ℝ) * r := mul_le_mul_of_nonneg_right hKc.le hr_nn
      linarith
    have h4 : (K : ℝ) * ((Erdos241.f N 3 : ℝ) - r) ≤ (K : ℝ) * (c * r) := by linarith
    exact le_of_mul_le_mul_left h4 hK_pos_r

end OMA.R_Erdos241_erdos_241_R3
