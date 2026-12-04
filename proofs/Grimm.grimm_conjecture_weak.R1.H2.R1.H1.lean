import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H2_R1

-- Step Grimm.grimm_conjecture_weak.R1.H2.R1.H1: hypothesis H1 of reduction Grimm.grimm_conjecture_weak.R1.H2.R1
-- Reduction credit: @Oceanswave.  The Lean proof below was written for this submission.

/-!
# `Grimm` step `H1`: the prime-gap bound implies the composite-run bound

**Branch status.** This is a bridge step of the merged reduction
`Grimm.grimm_conjecture_weak.R1.H2.R1`, which factors its target step `R1.H2` into this `H1` and the
sibling `H2` (the prime-gap bound itself); `R1.H1` of the parent reduction is open too, so this file
closes neither `R1.H2` nor `R1.H1`. The weak Grimm statement remains open.

**Content.** From `k ≥ 8` consecutive composites `n, …, n+k-1`, let `c = Nat.count Nat.Prime n`. Then
`c ≥ 1`, the previous prime `p_{c-1} < n` (`Nat.nth_lt_of_lt_count`), and the next prime `p_c ≥ n+k`:
it is `≥ n` (`Nat.le_nth_count`) and cannot lie in `[n, n+k-1]` because those numbers are composite
while `p_c` is prime (`Nat.nth_mem_of_infinite`). The gap is therefore `≥ k+1 ≥ 9`, so the hypothesis
applies and `k² ≤ (gap-1)² ≤ (log₂(p_{c-1}+1))⁵ ≤ (log₂ n)⁵` by monotonicity of `Nat.log`.

**Credit.** The reduction `Grimm.grimm_conjecture_weak.R1.H2.R1` is part of the merged upstream
formalisation; the hypothesis and conclusion are the merged reduction's `def`s; `Nat.nth`/`Nat.count`
API from Mathlib.
-/

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R1.H1 := by
  intro h n k hk hcomp
  have hn3 : 3 ≤ n := by
    have h0 := hcomp ⟨0, by omega⟩
    have h01 : 1 < n := by simpa using h0.1
    have hn2 : n ≠ 2 := by
      intro hh
      subst hh
      have h1 := hcomp ⟨1, by omega⟩
      have h13 : (2 + (↑(⟨1, by omega⟩ : Fin k) : ℕ)) = 3 := by simp
      rw [h13] at h1
      exact h1.2 (by norm_num)
    omega
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hc1 : 0 < Nat.count Nat.Prime n := by
    by_contra h
    have h0 : Nat.count Nat.Prime n = 0 := by omega
    have hnP : n ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime n) := Nat.le_nth_count hinf n
    rw [h0] at hnP
    rw [Nat.nth_prime_zero_eq_two] at hnP
    omega
  have hPj : Nat.nth Nat.Prime (Nat.count Nat.Prime n - 1) < n := by
    refine Nat.nth_lt_of_lt_count (p := Nat.Prime) ?_
    omega
  have hPc_mem : Nat.Prime (Nat.nth Nat.Prime (Nat.count Nat.Prime n)) :=
    Nat.nth_mem_of_infinite hinf _
  have hPc_ge : n ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime n) := Nat.le_nth_count hinf n
  have hPc : n + k ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime n) := by
    by_cases hle : n + k ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime n)
    · exact hle
    · exfalso
      have hlt : Nat.nth Nat.Prime (Nat.count Nat.Prime n) < n + k := by omega
      have hi : Nat.nth Nat.Prime (Nat.count Nat.Prime n) - n < k := by omega
      have hcomp' := hcomp ⟨Nat.nth Nat.Prime (Nat.count Nat.Prime n) - n, hi⟩
      have heq : n + (Nat.nth Nat.Prime (Nat.count Nat.Prime n) - n)
          = Nat.nth Nat.Prime (Nat.count Nat.Prime n) := by omega
      rw [heq] at hcomp'
      exact hcomp'.2 hPc_mem
  have hc : Nat.count Nat.Prime n - 1 + 1 = Nat.count Nat.Prime n := Nat.sub_add_cancel hc1
  have hgap : 9 ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime n - 1 + 1)
      - Nat.nth Nat.Prime (Nat.count Nat.Prime n - 1) := by
    rw [hc]
    omega
  have hbound := h (Nat.count Nat.Prime n - 1) hgap
  rw [hc] at hbound
  have hk1 : k ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime n)
      - Nat.nth Nat.Prime (Nat.count Nat.Prime n - 1) - 1 := by omega
  have hlog : Nat.log 2 (Nat.nth Nat.Prime (Nat.count Nat.Prime n - 1) + 1)
      ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
  calc
    k ^ 2 ≤ (Nat.nth Nat.Prime (Nat.count Nat.Prime n)
      - Nat.nth Nat.Prime (Nat.count Nat.Prime n - 1) - 1) ^ 2 := Nat.pow_le_pow_left hk1 2
    _ ≤ (Nat.log 2 (Nat.nth Nat.Prime (Nat.count Nat.Prime n - 1) + 1)) ^ 5 := hbound
    _ ≤ (Nat.log 2 n) ^ 5 := Nat.pow_le_pow_left hlog 5
