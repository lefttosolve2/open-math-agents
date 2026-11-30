import OMAStatements.S_mo_327837
import Mathlib

namespace OMA.P327837

open Filter Finset

lemma choose_pos_real (n k : ℕ) (hk : k ∈ range (n + 1)) : (0 : ℝ) < (n.choose k : ℝ) := by
  have : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  exact_mod_cast Nat.choose_pos this

lemma sum_choose_real (n : ℕ) : (∑ k ∈ range (n + 1), (n.choose k : ℝ)) = 2 ^ n := by
  exact_mod_cast Nat.sum_range_choose n

lemma f_eq (n : ℕ) : OMA.S_mo_327837.f n =
    (∑ k ∈ range (n + 1), (n.choose k : ℝ) * Real.log (n.choose k)) / Real.log 2 / 2 ^ n := by
  unfold OMA.S_mo_327837.f
  congr 1
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [Real.logb, mul_div_assoc]

lemma upper (n : ℕ) : OMA.S_mo_327837.f n ≤ n := by
  unfold OMA.S_mo_327837.f
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_le_iff₀ h2]
  calc (∑ k ∈ range (n + 1), (n.choose k : ℝ) * Real.logb 2 (n.choose k))
      ≤ ∑ k ∈ range (n + 1), (n.choose k : ℝ) * n := by
        apply Finset.sum_le_sum
        intro k hk
        have hc := choose_pos_real n k hk
        apply mul_le_mul_of_nonneg_left _ hc.le
        have hle : (n.choose k : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n k
        calc Real.logb 2 (n.choose k) ≤ Real.logb 2 (2 ^ n) :=
              Real.logb_le_logb_of_le (by norm_num) hc hle
          _ = n := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    _ = n * 2 ^ n := by rw [← Finset.sum_mul, sum_choose_real, mul_comm]

lemma lower (n : ℕ) : (n : ℝ) - Real.logb 2 (n + 1) ≤ OMA.S_mo_327837.f n := by
  set c : ℕ → ℝ := fun k => (n.choose k : ℝ) with hc
  set A : ℝ := ∑ k ∈ range (n + 1), c k * Real.log (c k) with hA
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcpos : ∀ k ∈ range (n + 1), 0 < c k := fun k hk => choose_pos_real n k hk
  have hsum : ∑ k ∈ range (n + 1), c k = 2 ^ n := sum_choose_real n
  -- Jensen for the concave logarithm
  have hJ := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := range (n + 1))
    (w := fun k => c k / 2 ^ n) (p := fun k => 2 ^ n / c k)
    (fun k hk => (div_pos (hcpos k hk) h2).le)
    (by rw [← Finset.sum_div, hsum, div_self h2.ne'])
    (fun k hk => Set.mem_Ioi.mpr (div_pos h2 (hcpos k hk)))
  have hR : (∑ k ∈ range (n + 1), (c k / 2 ^ n) • (2 ^ n / c k)) = (n : ℝ) + 1 := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
    · simp
    · intro k hk
      have := (hcpos k hk).ne'
      rw [smul_eq_mul]
      field_simp
  have hL : (∑ k ∈ range (n + 1), (c k / 2 ^ n) • Real.log (2 ^ n / c k)) =
      n * Real.log 2 - A / 2 ^ n := by
    have e : ∀ k ∈ range (n + 1), (c k / 2 ^ n) • Real.log (2 ^ n / c k) =
        n * Real.log 2 * (c k / 2 ^ n) - c k * Real.log (c k) / 2 ^ n := by
      intro k hk
      have hck := (hcpos k hk).ne'
      rw [smul_eq_mul, Real.log_div h2.ne' hck, Real.log_pow]
      field_simp
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
      ← Finset.sum_div, hsum, div_self h2.ne', mul_one]
  rw [hR, hL] at hJ
  rw [f_eq, Real.logb]
  rw [show (∑ k ∈ range (n + 1), (n.choose k : ℝ) * Real.log (n.choose k)) = A from rfl]
  have key : (n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1) ≤ A / 2 ^ n := by linarith
  have e1 : (n : ℝ) - Real.log ((n : ℝ) + 1) / Real.log 2 =
      ((n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1)) / Real.log 2 := by
    field_simp
  have e2 : A / Real.log 2 / 2 ^ n = A / 2 ^ n / Real.log 2 := by ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_right key hl2.le

end OMA.P327837

open OMA.P327837 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_327837.main := by
  refine ⟨fun n => ⟨lower n, upper n⟩, ?_⟩
  have hT : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / n) atTop (nhds 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hT
    refine this.congr (fun n => ?_)
    simp
  have hlow : Tendsto (fun n : ℕ => 1 - Real.logb 2 ((n : ℝ) + 1) / n) atTop (nhds 1) := by
    have h := (hlog.div_const (Real.log 2)).const_sub 1
    simp only [sub_zero, zero_div] at h
    refine h.congr (fun n => ?_)
    rw [Real.logb, div_div, div_div, mul_comm]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne', one_mul]
    exact lower n
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_one hn']
    exact upper n
