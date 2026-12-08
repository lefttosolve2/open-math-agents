import Research.SuffixFiveConcentration
import Research.PowerDigitDensity
import Research.UniformBlockDensity

/-! A lower bound for full-power digit counts on arbitrary translated intervals. -/

namespace PowerSuffix
open Finset DecimalDigitCounts

private theorem full_block_bound (k b : ℕ) {r : ℝ} (hr : r < 1/10) :
    let w : ℝ := k+4
    (((range (10^(k+4))).filter fun i =>
      ((Nat.digits 10 (3^(b+i))).count 5 : ℝ) < r*w).card : ℝ) / 10^(k+4) ≤
      9 / (100*(1/10-r)^2*w) := by
  classical
  let w : ℝ := k+4
  have hw : 0 < w := by dsimp [w]; positivity
  apply le_trans _ (suffix_chebyshev k b (sub_pos.mpr hr))
  unfold exceptionalFraction
  apply div_le_div_of_nonneg_right _ (by positivity)
  have sub : ((range (10^(k+4))).filter (fun i =>
      ((Nat.digits 10 (3^(b+i))).count 5 : ℝ) < r*w)) ⊆
      ((range (10^(k+4))).filter (fun i =>
        1/10-r ≤ |(fives (k+4) (3^(b+i)) : ℝ)/w-1/10|)) := by
    intro i hmem
    obtain ⟨hi₀,hi⟩ := mem_filter.mp hmem
    apply mem_filter.mpr
    refine ⟨hi₀,?_⟩
    have h : (fives (k+4) (3^(b+i)) : ℝ) ≤ (Nat.digits 10 (3^(b+i))).count 5 := by
      exact_mod_cast fives_le_digit_count (k+4) (3^(b+i))
    have hs : (fives (k+4) (3^(b+i)) : ℝ) / w < r := (div_lt_iff₀ hw).mpr (h.trans_lt hi)
    change (1:ℝ)/10-r ≤ |(fives (k+4) (3^(b+i)) : ℝ)/w-1/10|
    exact le_trans (by linarith) (neg_le_abs _)
  exact (Nat.cast_le (α := ℝ)).mpr (card_le_card sub)

/-- Throughout any interval of N≥10000 exponents, the proportion whose full
decimal expansion has fewer than r·floor(log₁₀ N) fives is O(1/log N) for
each r<1/10, with an explicit constant independent of the starting point. -/
theorem full_frequency (N b : ℕ) (hN : 10000 ≤ N) {r : ℝ} (hr : r < 1/10) :
    let w : ℝ := Nat.log 10 N
    (((range N).filter fun i => ((Nat.digits 10 (3^(b+i))).count 5 : ℝ) < r*w).card : ℝ) / N ≤
      18 / (100*(1/10-r)^2*w) := by
  classical
  let k := Nat.log 10 N-4
  let w : ℝ := k+4
  let L := 10^(k+4)
  let R := 9 / (100*(1/10-r)^2*w)
  let C := ⌊R*(L:ℝ)⌋₊
  let F : Set ℕ := {n | ((Nat.digits 10 (3^n)).count 5 : ℝ) < r*w}
  have hw4 : 4 ≤ Nat.log 10 N := by
    simpa only [show Nat.log 10 10000 = 4 by decide] using Nat.log_mono_right (b := 10) hN
  have hk : k+4 = Nat.log 10 N := Nat.sub_add_cancel hw4
  have hw : w = (Nat.log 10 N : ℝ) := by dsimp only [w]; exact_mod_cast hk
  have hL : 0 < L := by dsimp [L]; positivity
  have hscale : L ≤ N := by
    change 10^(k+4) ≤ N
    rw [hk]
    exact Nat.pow_log_le_self _ (by omega)
  have hLn : 0 < (L:ℝ) := by exact_mod_cast hL
  have hR : 0 ≤ R := by dsimp [R,w]; positivity
  have blocks (s : ℕ) : UniformBlockDensity.count F s L ≤ C := by
    apply Nat.le_floor
    apply (div_le_iff₀ hLn).mp
    simpa only [UniformBlockDensity.count,F,Set.mem_ofPred_eq,w,L,Nat.cast_pow,Nat.cast_ofNat,R]
      using full_block_bound k s hr
  have hf : (C:ℝ) / L ≤ R := (div_le_iff₀ hLn).mpr (Nat.floor_le (mul_nonneg hR hLn.le))
  have hraw := UniformBlockDensity.from_one_block hL blocks b N hscale
  have hpos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have res : (UniformBlockDensity.count F b N : ℝ)/N ≤ 2*R := by
    apply (div_le_iff₀ hpos).mpr
    exact hraw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by norm_num)) hpos.le)
  have e : 2*R = 18/(100*(1/10-r)^2*w) := by dsimp [R]; ring
  rw [e] at res
  simpa only [UniformBlockDensity.count,F,Set.mem_ofPred_eq,hw] using res

#print axioms full_frequency
end PowerSuffix
