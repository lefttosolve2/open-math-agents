import OMAReductions.R_Erdos852_erdos_852_parts_i_R1
import Mathlib

-- Step Erdos852.erdos_852.parts.i.R1.H1: hypothesis H1 of reduction Erdos852.erdos_852.parts.i.R1
-- Credit: @shenxicao
-- Take c = 1/k and X = floor x. The hypothesis gives n < X and H with log2 X < H^k and distinct gaps
-- on [n, n + H). Since X + 1 <= 2^(log2 X + 1) and log 2 < 1, log x < log (X + 1) <= log2 X + 1 <= H^k,
-- so (log x)^(1/k) < H. Injectivity of primeGap on [n, n + H) is the pairwise distinctness, reindexed.

open Filter

theorem OMA.solution : OMA.R_Erdos852_erdos_852_parts_i_R1.H1 := by
  rintro ⟨k, X₀, hk, hX⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨(k : ℝ)⁻¹, inv_pos.mpr hkpos, ?_⟩
  rw [eventually_atTop]
  refine ⟨(X₀ : ℝ) + 1, fun x hx => ?_⟩
  set X := ⌊x⌋₊ with hXdef
  have hx0 : 0 ≤ x := by have : (0:ℝ) ≤ X₀ := Nat.cast_nonneg _; linarith
  have hXX0 : X₀ ≤ X := by
    rw [hXdef]; exact Nat.le_floor (by linarith)
  obtain ⟨n, H, hnX, hlog, hdist⟩ := hX X hXX0
  refine ⟨n, ?_, H, ?_, ?_⟩
  · have : (n : ℝ) < X := by exact_mod_cast hnX
    have : (X : ℝ) ≤ x := Nat.floor_le hx0
    linarith
  · have hx1 : 1 ≤ x := by have : (0:ℝ) ≤ X₀ := Nat.cast_nonneg _; linarith
    have hlx : 0 ≤ Real.log x := Real.log_nonneg hx1
    -- log x < log (X + 1) <= (log2 X + 1) * log 2 <= log2 X + 1 <= H^k
    have h1 : x < (X : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : (X : ℝ) + 1 ≤ 2 ^ (Nat.log 2 X + 1) := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) X
      exact_mod_cast this
    have hxpos : 0 < x := by linarith
    have h3 : Real.log x < (Nat.log 2 X + 1 : ℕ) * Real.log 2 := by
      rw [← Real.log_pow]
      apply Real.log_lt_log hxpos
      linarith
    have hl2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h4 : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ ((H ^ k : ℕ) : ℝ) := by exact_mod_cast hlog
    have h5 : Real.log x < (H : ℝ) ^ k := by
      have hL : (0 : ℝ) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast at h4 h3 hL
      have h6 : ((Nat.log 2 X : ℝ) + 1) * Real.log 2 ≤ (Nat.log 2 X : ℝ) + 1 := by nlinarith
      linarith
    calc Real.log x ^ (k : ℝ)⁻¹ < ((H : ℝ) ^ k) ^ (k : ℝ)⁻¹ :=
          Real.rpow_lt_rpow hlx h5 (inv_pos.mpr hkpos)
      _ = H := Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)
  · intro a ha b hb hab
    simp only [Set.mem_Ico] at ha hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hdist (a - n) (b - n) (by omega) (by omega)
        (by rw [show n + (a - n) = a by omega, show n + (b - n) = b by omega]; exact hab)
    · exact hdist (b - n) (a - n) (by omega) (by omega)
        (by rw [show n + (a - n) = a by omega, show n + (b - n) = b by omega]; exact hab.symm)
