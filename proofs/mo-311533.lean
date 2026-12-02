import OMAStatements.S_mo_311533
import Mathlib

namespace W222S
open Real Filter Topology Stirling

lemma sum_up (r S : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hS : HasSum (fun k : ℕ => (1 : ℝ) / (2 * ↑(k + 1) + 1) * r ^ (k + 1)) S) :
    S < r / (3 * (1 - r)) := by
  have hg : HasSum (fun j : ℕ => r ^ (j+1) / 3) (r / (3 * (1 - r))) := by
    have := ((hasSum_geometric_of_lt_one hr0.le hr1).mul_right r).div_const 3
    have e1 : (fun j : ℕ => r ^ (j+1) / 3) = (fun i : ℕ => r ^ i * r / 3) := by
      funext j; ring
    have e2 : r / (3 * (1 - r)) = (1 - r)⁻¹ * r / 3 := by
      have : 1 - r ≠ 0 := by linarith
      field_simp
    rw [e1, e2]; exact this
  refine hasSum_lt (i := 1) ?_ ?_ hS hg
  · intro j
    have h3 : (3:ℝ) ≤ 2 * ↑(j + 1) + 1 := by push_cast; linarith [(j.cast_nonneg : (0:ℝ) ≤ j)]
    have hp : 0 < r ^ (j+1) := by positivity
    show (1 : ℝ) / (2 * ↑(j + 1) + 1) * r ^ (j + 1) ≤ r ^ (j+1) / 3
    rw [div_eq_mul_inv (r ^ (j+1)), mul_comm (r ^ (j+1))]
    apply mul_le_mul_of_nonneg_right _ hp.le
    rw [one_div]; exact inv_anti₀ (by norm_num) h3
  · show (1 : ℝ) / (2 * ((1 + 1 : ℕ) : ℝ) + 1) * r ^ (1 + 1) < r ^ (1+1) / 3
    have hp : 0 < r ^ (1+1) := by positivity
    norm_num; nlinarith

lemma sum_lo (r S : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hS : HasSum (fun k : ℕ => (1 : ℝ) / (2 * ↑(k + 1) + 1) * r ^ (k + 1)) S) :
    (r/3) / (1 - r/3) < S := by
  have hq1 : r / 3 < 1 := by linarith
  have hg : HasSum (fun j : ℕ => (r/3) ^ (j+1)) ((r/3) / (1 - r/3)) := by
    have := ((hasSum_geometric_of_lt_one (by positivity) hq1).mul_right (r/3))
    have e1 : (fun j : ℕ => (r/3) ^ (j+1)) = (fun i : ℕ => (r/3) ^ i * (r/3)) := by
      funext j; ring
    have e2 : (r/3) / (1 - r/3) = (1 - r/3)⁻¹ * (r/3) := by
      rw [div_eq_mul_inv, mul_comm]
    rw [e1, e2]; exact this
  refine hasSum_lt (i := 1) ?_ ?_ hg hS
  · intro j
    have h3 : (2 * ↑(j + 1) + 1 : ℝ) ≤ 3 ^ (j+1) := by
      have : (2 * j + 3 : ℕ) ≤ 3 ^ (j+1) := by
        induction j with
        | zero => norm_num
        | succ k ih => rw [pow_succ]; omega
      have : ((2 * j + 3 : ℕ) : ℝ) ≤ ((3 ^ (j+1) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this ⊢; linarith
    have hp : 0 < r ^ (j+1) := by positivity
    show (r/3) ^ (j+1) ≤ (1 : ℝ) / (2 * ↑(j + 1) + 1) * r ^ (j + 1)
    rw [div_pow, div_eq_mul_inv, mul_comm (r ^ (j+1))]
    apply mul_le_mul_of_nonneg_right _ hp.le
    rw [one_div]; exact inv_anti₀ (by positivity) h3
  · show (r/3) ^ (1+1) < (1 : ℝ) / (2 * ((1 + 1 : ℕ) : ℝ) + 1) * r ^ (1 + 1)
    have hp : 0 < r ^ (1+1) := by positivity
    norm_num; nlinarith

lemma up_step (m : ℕ) : log (stirlingSeq (m+1)) - log (stirlingSeq (m+2)) <
    1 / (12 * ((m:ℝ)+1)) - 1 / (12 * ((m:ℝ)+2)) := by
  have hm : (0:ℝ) ≤ m := m.cast_nonneg
  have hr0 : (0:ℝ) < ((1 : ℝ) / (2 * ↑(m + 1) + 1)) ^ 2 := by positivity
  have hr1 : ((1 : ℝ) / (2 * ↑(m + 1) + 1)) ^ 2 < 1 := by
    rw [div_pow, one_pow, div_lt_one (by positivity)]; push_cast; nlinarith
  have h := sum_up _ _ hr0 hr1 (log_stirlingSeq_sdiff_hasSum m)
  have e : ((1 : ℝ) / (2 * ↑(m + 1) + 1)) ^ 2 / (3 * (1 - ((1 : ℝ) / (2 * ↑(m + 1) + 1)) ^ 2))
      = 1 / (12 * ((m:ℝ)+1)) - 1 / (12 * ((m:ℝ)+2)) := by
    push_cast
    have : (2 * ((m:ℝ) + 1) + 1) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
    ring
  rw [e] at h; exact h

lemma lo_step (m : ℕ) : 1 / (12 * ((m:ℝ)+1) + 1) - 1 / (12 * ((m:ℝ)+2) + 1) <
    log (stirlingSeq (m+1)) - log (stirlingSeq (m+2)) := by
  have hm : (0:ℝ) ≤ m := m.cast_nonneg
  have hr0 : (0:ℝ) < ((1 : ℝ) / (2 * ↑(m + 1) + 1)) ^ 2 := by positivity
  have hr1 : ((1 : ℝ) / (2 * ↑(m + 1) + 1)) ^ 2 < 1 := by
    rw [div_pow, one_pow, div_lt_one (by positivity)]; push_cast; nlinarith
  have h := sum_lo _ _ hr0 hr1 (log_stirlingSeq_sdiff_hasSum m)
  refine lt_of_le_of_lt ?_ h
  push_cast
  rw [div_pow, one_pow]
  set t : ℝ := 2 * ((m:ℝ) + 1) + 1 with ht
  have ht1 : 3 ≤ t := by rw [ht]; linarith
  have e : 1 / t ^ 2 / 3 / (1 - 1 / t ^ 2 / 3) = 1 / (3 * t^2 - 1) := by
    have : 3 * t^2 - 1 ≠ 0 := by nlinarith
    have : t ≠ 0 := by linarith
    field_simp
  rw [e, div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by nlinarith)]
  rw [ht]; ring_nf; nlinarith

end W222S

namespace W222S
open Real Filter Topology Stirling

lemma ident (n : ℕ) (hn : 1 ≤ n) (c : ℝ) :
    √(2 * π) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * exp (-(n : ℝ) + c) =
      √π * exp c * (√(2 * (n:ℝ)) * ((n:ℝ) / exp 1) ^ n) := by
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  rw [rpow_add hpos, rpow_natCast, ← sqrt_eq_rpow, exp_add, exp_neg, div_pow, exp_one_pow,
    sqrt_mul (by norm_num : (0:ℝ) ≤ 2), sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have : exp (n:ℝ) ≠ 0 := (exp_pos _).ne'
  field_simp

lemma fact_eq (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℝ) = stirlingSeq n * (√(2 * (n:ℝ)) * ((n:ℝ) / exp 1) ^ n) := by
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have : (√(2 * (n:ℝ)) * ((n:ℝ) / exp 1) ^ n) ≠ 0 := by positivity
  unfold stirlingSeq
  rw [div_mul_cancel₀ _ this]

lemma hL : Tendsto (fun k : ℕ => log (stirlingSeq (k+1))) atTop (𝓝 (log √π)) := by
  have h1 := ((continuousAt_log (by positivity : √π ≠ 0)).tendsto.comp
    tendsto_stirlingSeq_sqrt_pi).comp (tendsto_add_atTop_nat 1)
  exact h1

lemma tend0 (a : ℝ) (ha : 0 ≤ a) : Tendsto (fun k : ℕ => 1 / (12 * ((k:ℝ) + 1) + a)) atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
  intro k; have : (0:ℝ) ≤ k := k.cast_nonneg; linarith

lemma upper (k : ℕ) : log (stirlingSeq (k+1)) - 1 / (12 * ((k:ℝ)+1)) < log √π := by
  let u : ℕ → ℝ := fun k => log (stirlingSeq (k+1)) - 1 / (12 * ((k:ℝ)+1) + 0)
  have hu : StrictMono u := by
    apply strictMono_nat_of_lt_succ
    intro j
    have := up_step j
    simp only [u, add_zero]
    have e : ((j + 1 : ℕ) : ℝ) + 1 = (j:ℝ) + 2 := by push_cast; ring
    rw [e]; linarith
  have ht : Tendsto u atTop (𝓝 (log √π)) := by
    have := hL.sub (tend0 0 le_rfl)
    rw [sub_zero] at this; exact this
  have := hu.monotone.ge_of_tendsto ht (k+1)
  have h2 := hu (Nat.lt_succ_self k)
  simp only [u, add_zero] at this h2
  linarith

lemma lower (k : ℕ) : log √π < log (stirlingSeq (k+1)) - 1 / (12 * ((k:ℝ)+1) + 1) := by
  let u : ℕ → ℝ := fun k => log (stirlingSeq (k+1)) - 1 / (12 * ((k:ℝ)+1) + 1)
  have hu : StrictAnti u := by
    apply strictAnti_nat_of_succ_lt
    intro j
    have := lo_step j
    simp only [u]
    have e : ((j + 1 : ℕ) : ℝ) + 1 = (j:ℝ) + 2 := by push_cast; ring
    rw [e]; linarith
  have ht : Tendsto u atTop (𝓝 (log √π)) := by
    have := hL.sub (tend0 1 zero_le_one)
    rw [sub_zero] at this; exact this
  have := hu.antitone.le_of_tendsto ht (k+1)
  have h2 := hu (Nat.lt_succ_self k)
  simp only [u] at this h2
  linarith

end W222S

open Real Stirling in
theorem OMA.solution : type_of% @OMA.S_mo_311533.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hS : 0 < stirlingSeq (k+1) := Stirling.stirlingSeq'_pos k
  have hP : 0 < √(2 * ((k+1:ℕ):ℝ)) * (((k+1:ℕ):ℝ) / exp 1) ^ (k+1) := by positivity
  rw [W222S.ident _ hn, W222S.ident _ hn, W222S.fact_eq _ hn]
  have hk : ((k+1:ℕ):ℝ) = (k:ℝ) + 1 := by push_cast; ring
  constructor
  · apply mul_lt_mul_of_pos_right _ hP
    have h := W222S.lower k
    have h2 : exp (log √π + 1 / (12 * ((k:ℝ)+1) + 1)) < stirlingSeq (k+1) := by
      rw [← exp_log hS, exp_lt_exp]; linarith
    rw [exp_add, exp_log (by positivity)] at h2
    rw [hk]; exact h2
  · apply mul_lt_mul_of_pos_right _ hP
    have h := W222S.upper k
    have h2 : stirlingSeq (k+1) < exp (log √π + 1 / (12 * ((k:ℝ)+1))) := by
      rw [← exp_log hS, exp_lt_exp]; linarith
    rw [exp_add, exp_log (by positivity)] at h2
    rw [hk]; exact h2
