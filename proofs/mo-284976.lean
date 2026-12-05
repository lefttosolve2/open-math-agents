import OMAStatements.S_mo_284976
import Mathlib

open Filter
open scoped BigOperators Topology

namespace OMA.Aux284976

lemma prod_id (s : ℝ) (n : ℕ) :
    (1 - s) * ∏ k ∈ Finset.range n, (1 + s ^ (2 ^ k)) = 1 - s ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, pow_succ 2 n, pow_mul]
    ring

lemma prod_sqrt (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    ∏ k ∈ Finset.range n, (Real.sqrt (1 + s ^ (2 ^ k)))⁻¹
      = (Real.sqrt (∏ k ∈ Finset.range n, (1 + s ^ (2 ^ k))))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ih,
      Real.sqrt_mul (Finset.prod_nonneg fun k _ => by positivity), mul_inv]

lemma prod_tendsto (x : ℝ) :
    Tendsto (fun n : ℕ => ∏ k ∈ Finset.range n, (Real.sqrt (1 + (Real.sin x ^ 2) ^ (2 ^ k)))⁻¹)
      atTop (𝓝 |Real.cos x|) := by
  have hcos : 1 - Real.sin x ^ 2 = Real.cos x ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq x]
  have hs0 : 0 ≤ Real.sin x ^ 2 := sq_nonneg _
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sin x ^ 2 := ⟨_, rfl⟩
  rw [← hs] at hcos hs0 ⊢
  by_cases hc : Real.cos x = 0
  · have hs_one : s = 1 := by
      rw [hc] at hcos
      nlinarith
    have hfun : (fun n : ℕ => ∏ k ∈ Finset.range n, (Real.sqrt (1 + s ^ (2 ^ k)))⁻¹)
        = fun n => ((Real.sqrt 2)⁻¹) ^ n := by
      funext n
      rw [hs_one]
      simp [Finset.prod_const, one_add_one_eq_two]
    rw [hfun, hc, abs_zero]
    apply tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    have h1 : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    exact inv_lt_one_of_one_lt₀ h1
  · have hpos : 0 < Real.cos x ^ 2 := by positivity
    have hs_lt : s < 1 := by linarith
    have h1s : 0 < 1 - s := by linarith
    have hne : 1 - s ≠ 0 := h1s.ne'
    have hpow : Tendsto (fun n : ℕ => s ^ (2 ^ n)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs_lt).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))
    have hP : Tendsto (fun n : ℕ => ∏ k ∈ Finset.range n, (1 + s ^ (2 ^ k))) atTop
        (𝓝 ((1 - s)⁻¹)) := by
      have hfun : (fun n : ℕ => ∏ k ∈ Finset.range n, (1 + s ^ (2 ^ k)))
          = fun n => (1 - s ^ (2 ^ n)) * (1 - s)⁻¹ := by
        funext n
        rw [← prod_id s n, mul_comm (1 - s), mul_assoc, mul_inv_cancel₀ hne, mul_one]
      rw [hfun]
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).mul_const ((1 - s)⁻¹)
      simpa using h
    have h2 := ((Real.continuous_sqrt.tendsto _).comp hP).inv₀
      (Real.sqrt_pos.mpr (inv_pos.mpr h1s)).ne'
    have h3 : (Real.sqrt ((1 - s)⁻¹))⁻¹ = |Real.cos x| := by
      rw [Real.sqrt_inv, inv_inv, hcos, Real.sqrt_sq_eq_abs]
    rw [h3] at h2
    refine h2.congr fun n => ?_
    exact (prod_sqrt s hs0 n).symm

lemma sign_id (x : ℝ) :
    (-1 : ℝ) ^ ⌊(x + Real.pi / 2) / Real.pi⌋ * |Real.cos x| = Real.cos x := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌊(x + Real.pi / 2) / Real.pi⌋ := ⟨_, rfl⟩
  rw [← hm]
  have hpi := Real.pi_pos
  have h1 : (m : ℝ) ≤ (x + Real.pi / 2) / Real.pi := by
    rw [hm]
    exact Int.floor_le _
  have h2 : (x + Real.pi / 2) / Real.pi < m + 1 := by
    rw [hm]
    exact Int.lt_floor_add_one _
  have h1' : (m : ℝ) * Real.pi ≤ x + Real.pi / 2 := by rwa [le_div_iff₀ hpi] at h1
  have h2' : x + Real.pi / 2 < (m + 1) * Real.pi := by rwa [div_lt_iff₀ hpi] at h2
  have hy : 0 ≤ Real.cos (x - m * Real.pi) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith
  have hx : Real.cos x = (-1) ^ m * Real.cos (x - m * Real.pi) := by
    have h := Real.cos_add_int_mul_pi (x - m * Real.pi) m
    rw [sub_add_cancel] at h
    exact h
  have habs : |Real.cos x| = Real.cos (x - m * Real.pi) := by
    rw [hx, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, abs_of_nonneg hy]
  rw [habs, ← hx]

end OMA.Aux284976

theorem OMA.solution : type_of% @OMA.S_mo_284976.main := by
  intro x
  have h := (OMA.Aux284976.prod_tendsto x).const_mul
    ((-1 : ℝ) ^ ⌊(x + Real.pi / 2) / Real.pi⌋)
  rw [OMA.Aux284976.sign_id x] at h
  exact h
