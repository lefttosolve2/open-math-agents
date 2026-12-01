import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2
import Mathlib

open Filter

theorem OMA.rpow_lt_of_pow_lt (x : ℝ) (hx0 : 0 ≤ x) (m c p q : ℕ) (hq : q ≠ 0)
    (hxm : x < (m : ℝ) + 1) (hcore : (m + 1) ^ p < c ^ q) :
    x ^ ((p : ℝ) / (q : ℝ)) < (c : ℝ) := by
  have hcore' : ((m : ℝ) + 1) ^ p < (c : ℝ) ^ q := by exact_mod_cast hcore
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hpow : (x ^ ((p : ℝ) / (q : ℝ))) ^ q = x ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0, div_mul_cancel₀ _ hqR, Real.rpow_natCast]
  by_contra hle
  push_neg at hle
  have h1 : (c : ℝ) ^ q ≤ (x ^ ((p : ℝ) / (q : ℝ))) ^ q := pow_le_pow_left₀ hc0 hle q
  rw [hpow] at h1
  have h2 : x ^ p ≤ ((m : ℝ) + 1) ^ p := pow_le_pow_left₀ hx0 hxm.le p
  linarith

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2.H1 := by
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
  have hxm : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have he : (0.3389 : ℝ) = ((3389 : ℕ) : ℝ) / ((10000 : ℕ) : ℝ) := by norm_num
  rw [gt_iff_lt, he]
  exact OMA.rpow_lt_of_pow_lt x hx0 m _ 3389 10000 (by norm_num) hxm (hN m hNm)
