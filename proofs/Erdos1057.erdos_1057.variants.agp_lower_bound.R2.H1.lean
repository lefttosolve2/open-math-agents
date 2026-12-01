import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R2.H1 := by
  rintro ⟨N, hN⟩
  rw [eventually_atTop]
  refine ⟨max (N : ℝ) 0, fun x hx => ?_⟩
  have hx0 : (0 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hNx : (N : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  set m : ℕ := ⌊x⌋₊ with hm
  have hNm : N ≤ m := Nat.le_floor hNx
  have hset : {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x} =
      {n : ℕ | IsCarmichael n ∧ n ≤ m} := by
    ext n
    simp only [Set.mem_setOf_eq, hm, Nat.le_floor_iff hx0]
  have hcount : Erdos1057.carmichaelCounting x =
      (({n : ℕ | IsCarmichael n ∧ n ≤ m}.ncard : ℕ) : ℝ) := by
    unfold Erdos1057.carmichaelCounting
    rw [hset]
  rw [hcount]
  set c : ℕ := {n : ℕ | IsCarmichael n ∧ n ≤ m}.ncard with hc
  have hcore : (m + 1) ^ 2 < c ^ 7 := hN m hNm
  have hxm : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have hpow : (x ^ (2 / 7 : ℝ)) ^ 7 = x ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
    norm_num
  have hx2 : x ^ 2 < ((m : ℝ) + 1) ^ 2 := by
    have := mul_self_lt_mul_self hx0 hxm
    nlinarith
  have hcore' : ((m : ℝ) + 1) ^ 2 < (c : ℝ) ^ 7 := by exact_mod_cast hcore
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  show (c : ℝ) > x ^ (2 / 7 : ℝ)
  by_contra hle
  push_neg at hle
  have h7 : (c : ℝ) ^ 7 ≤ (x ^ (2 / 7 : ℝ)) ^ 7 := pow_le_pow_left₀ hc0 hle 7
  rw [hpow] at h7
  linarith
