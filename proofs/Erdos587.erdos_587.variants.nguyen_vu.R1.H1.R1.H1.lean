import OMAReductions.R_Erdos587_erdos_587_variants_nguyen_vu_R1_H1_R1

/-!
# Erdos587 step `variants.nguyen_vu.R1.H1.R1.H1`: the integer third moment gives the real bound.

The hypothesis bounds `B.card ^ 3` by `C ^ 3 * N * (Nat.log 3 N) ^ (3 D)`. Since `log 3 > 1`, the
factor `(Nat.log 3 N) ^ (3 D)` is at most `(log N) ^ (3 D)`, so
`B.card ^ 3 <= (C * (N : ℝ) ^ (1/3) * (log N) ^ D) ^ 3`. Taking the cube root of both sides
(everything is nonnegative) gives `B.card <= C * Real.nthRoot 3 N * (log N) ^ D`.
-/

open Filter

private theorem e5_log3_le (N : ℕ) (hN : 1 ≤ N) : (Nat.log 3 N : ℝ) ≤ Real.log (N : ℝ) := by
  have h3pos : (0 : ℝ) < 3 := by norm_num
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    have key : Real.exp 1 < Real.exp (Real.log 3) := by
      rw [Real.exp_log h3pos]
      exact Real.exp_one_lt_three
    exact Real.exp_lt_exp.mp key
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp : 3 ^ Nat.log 3 N ≤ N := Nat.pow_log_le_self 3 (by omega)
  have hcast : (3 : ℝ) ^ (Nat.log 3 N) ≤ (N : ℝ) := by exact_mod_cast hp
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ Nat.log 3 N) hcast
  rw [Real.log_pow] at hlog
  have hL0 : (0 : ℝ) ≤ (Nat.log 3 N : ℝ) := by positivity
  have hlogN : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  nlinarith [hlog, hlog3, hL0, hlogN]

theorem OMA.solution : OMA.R_Erdos587_erdos_587_variants_nguyen_vu_R1_H1_R1.H1 := by
  rintro ⟨D, C, hD, hC, hforall⟩
  have hCreal : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  refine ⟨D, hD, C, hCreal, ?_⟩
  have hNev : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_atTop.mpr ⟨1, by omega⟩
  filter_upwards [hforall, hNev] with N hN hN1
  intro p hp B hB hc1 hc2 hc3
  have hmain := hN p hp B hB hc1 hc2 hc3
  have hB0 : (0 : ℝ) ≤ (B.card : ℝ) := by positivity
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hlogN : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  -- cast the integer cube bound to the reals
  have hcast : (B.card : ℝ) ^ 3
      ≤ (C : ℝ) ^ 3 * (N : ℝ) * ((Nat.log 3 N : ℝ)) ^ (3 * D) := by
    have h2 : ((B.card ^ 3 : ℕ) : ℝ)
        ≤ ((C ^ 3 * N * (Nat.log 3 N) ^ (3 * D) : ℕ) : ℝ) := by exact_mod_cast hmain
    push_cast at h2
    exact h2
  -- replace base 3 by base `e`
  have hpowle : ((Nat.log 3 N : ℝ)) ^ (3 * D) ≤ (Real.log (N : ℝ)) ^ (3 * D) :=
    pow_le_pow_left₀ (by positivity) (e5_log3_le N hN1) (3 * D)
  -- the target right-hand side, cubed
  have hnth : Real.nthRoot 3 (N : ℝ) ^ 3 = (N : ℝ) :=
    Real.pow_nthRoot (N : ℝ) (Or.inr (by decide : Odd 3))
  have hcube : (B.card : ℝ) ^ 3
      ≤ ((C : ℝ) * Real.nthRoot 3 (N : ℝ) * (N : ℝ).log ^ D) ^ 3 := by
    have hstep : (C : ℝ) ^ 3 * (N : ℝ) * ((Nat.log 3 N : ℝ)) ^ (3 * D)
        ≤ (C : ℝ) ^ 3 * (N : ℝ) * (Real.log (N : ℝ)) ^ (3 * D) := by
      apply mul_le_mul_of_nonneg_left hpowle
      positivity
    calc (B.card : ℝ) ^ 3
        ≤ (C : ℝ) ^ 3 * (N : ℝ) * ((Nat.log 3 N : ℝ)) ^ (3 * D) := hcast
      _ ≤ (C : ℝ) ^ 3 * (N : ℝ) * (Real.log (N : ℝ)) ^ (3 * D) := hstep
      _ = ((C : ℝ) * Real.nthRoot 3 (N : ℝ) * (N : ℝ).log ^ D) ^ 3 := by
          rw [mul_pow, mul_pow, hnth, ← pow_mul]
          ring
  have hrhs0 : (0 : ℝ) ≤ (C : ℝ) * Real.nthRoot 3 (N : ℝ) * (N : ℝ).log ^ D := by
    have h1 : (0 : ℝ) ≤ Real.nthRoot 3 (N : ℝ) := by
      rw [Real.nthRoot_of_nonneg hNnonneg]
      positivity
    have h2 : (0 : ℝ) ≤ (N : ℝ).log ^ D := pow_nonneg hlogN D
    positivity
  exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) hrhs0 hcube




