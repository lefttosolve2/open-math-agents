import OMAReductions.R_oeis_a101349_R1

open OMA.S_oeis_a101349

private theorem adjacent_excludes {n q : ℕ} (hn : 1 ≤ n) (hq : q.Prime)
    (lo : prime n < q) (hi : q < prime (n+1)) : False := by
  change Nat.nth Nat.Prime (n-1) < q at lo
  change q < Nat.nth Nat.Prime (n+1-1) at hi
  rw [show n+1-1=(n-1)+1 by omega] at hi
  exact (not_le_of_gt lo) (Nat.le_nth_of_lt_nth_succ hi hq)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem small_cubes (k : ℕ) (hk : k < 41) (hz : 0 < k) :
    ∃ q : ℕ, q.Prime ∧ k^3 < q ∧ q < (k+1)^3 := by
  interval_cases k
  · exact ⟨2, by norm_num1, by decide, by decide⟩
  · exact ⟨11, by norm_num1, by decide, by decide⟩
  · exact ⟨29, by norm_num1, by decide, by decide⟩
  · exact ⟨67, by norm_num1, by decide, by decide⟩
  · exact ⟨127, by norm_num1, by decide, by decide⟩
  · exact ⟨223, by norm_num1, by decide, by decide⟩
  · exact ⟨347, by norm_num1, by decide, by decide⟩
  · exact ⟨521, by norm_num1, by decide, by decide⟩
  · exact ⟨733, by norm_num1, by decide, by decide⟩
  · exact ⟨1009, by norm_num1, by decide, by decide⟩
  · exact ⟨1361, by norm_num1, by decide, by decide⟩
  · exact ⟨1733, by norm_num1, by decide, by decide⟩
  · exact ⟨2203, by norm_num1, by decide, by decide⟩
  · exact ⟨2749, by norm_num1, by decide, by decide⟩
  · exact ⟨3389, by norm_num1, by decide, by decide⟩
  · exact ⟨4099, by norm_num1, by decide, by decide⟩
  · exact ⟨4919, by norm_num1, by decide, by decide⟩
  · exact ⟨5839, by norm_num1, by decide, by decide⟩
  · exact ⟨6863, by norm_num1, by decide, by decide⟩
  · exact ⟨8009, by norm_num1, by decide, by decide⟩
  · exact ⟨9277, by norm_num1, by decide, by decide⟩
  · exact ⟨10651, by norm_num1, by decide, by decide⟩
  · exact ⟨12197, by norm_num1, by decide, by decide⟩
  · exact ⟨13829, by norm_num1, by decide, by decide⟩
  · exact ⟨15629, by norm_num1, by decide, by decide⟩
  · exact ⟨17579, by norm_num1, by decide, by decide⟩
  · exact ⟨19687, by norm_num1, by decide, by decide⟩
  · exact ⟨21961, by norm_num1, by decide, by decide⟩
  · exact ⟨24391, by norm_num1, by decide, by decide⟩
  · exact ⟨27011, by norm_num1, by decide, by decide⟩
  · exact ⟨29803, by norm_num1, by decide, by decide⟩
  · exact ⟨32771, by norm_num1, by decide, by decide⟩
  · exact ⟨35951, by norm_num1, by decide, by decide⟩
  · exact ⟨39313, by norm_num1, by decide, by decide⟩
  · exact ⟨42899, by norm_num1, by decide, by decide⟩
  · exact ⟨46663, by norm_num1, by decide, by decide⟩
  · exact ⟨50671, by norm_num1, by decide, by decide⟩
  · exact ⟨54877, by norm_num1, by decide, by decide⟩
  · exact ⟨59333, by norm_num1, by decide, by decide⟩
  · exact ⟨64007, by norm_num1, by decide, by decide⟩

private theorem at_most_one {n : ℕ} (hn : 1 ≤ n) (bound : prime (n+1) ≤ 65537) : a n ≤ 1 := by
  let S := {k : ℕ | prime n < k^3 ∧ k^3 < prime (n+1)}
  have within {k : ℕ} (mem : k ∈ S) : k < 41 := by
    have hu := mem.2
    by_contra! h
    have hh := Nat.pow_le_pow_left h 3
    omega
  have fin : S.Finite := (Set.finite_lt_nat 41).subset fun _ h => within h
  change S.ncard ≤ 1
  apply (Set.ncard_le_one fin).mpr
  intro x hx y hy
  have impossible {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (xy : x < y) : False := by
    have xpos : 0 < x := by
      by_contra! hz
      have hpos := hx.1
      simp [show x=0 by omega] at hpos
    obtain ⟨p,hp,left,right⟩ := small_cubes x (within hx) xpos
    apply adjacent_excludes hn hp (lt_trans hx.1 left)
    exact (lt_of_lt_of_le right (Nat.pow_le_pow_left xy 3)).trans hy.2
  rcases lt_trichotomy x y with h | h | h
  · exact (impossible hx hy h).elim
  · exact h
  · exact (impossible hy hx h).elim

/-- The explicit Chebyshev bound at 2^16 avoids computing the first 3001 primes. -/
private theorem counting_lower_bound (C : ℕ)
    (ch : ((65536:ℝ) * Real.log 2 - Real.log (65536+1)) / Real.log 65536 ≤ C) :
    3000 < C := by
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l16 : Real.log 65536 = 16 * Real.log 2 := by
    rw [show (65536 : ℝ) = 2^16 by norm_num, Real.log_pow]; norm_num
  have l17 : Real.log (65536 + 1) ≤ 17 * Real.log 2 := by
    have le := Real.log_le_log (by norm_num : (0 : ℝ) < 65536+1)
      (by norm_num : (65536 : ℝ)+1 ≤ 2^17)
    rw [Real.log_pow] at le
    exact_mod_cast le
  have pos : 0 < Real.log 65536 := by rw [l16]; positivity
  have mul := (div_le_iff₀ pos).mp ch
  rw [l16] at mul
  by_contra! bad
  have small : (C : ℝ) ≤ 3000 := by exact_mod_cast bad
  nlinarith only [mul, l17, lp, mul_le_mul_of_nonneg_right small lp.le]

private theorem enough_primes : 3000 < Nat.count Nat.Prime 65537 := by
  change 3000 < Nat.primeCounting 65536
  apply counting_lower_bound
  exact Chebyshev.pi_ge 65536

theorem OMA.solution : OMA.R_oeis_a101349_R1.H1 := by
  intro n hn hcap
  apply at_most_one hn
  change Nat.nth Nat.Prime (n+1-1) ≤ 65537
  exact (Nat.nth_lt_of_lt_count (lt_of_le_of_lt (by omega) enough_primes)).le
