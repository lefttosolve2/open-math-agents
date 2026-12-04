import OMAReductions.R_OeisA34693_a_unbounded_R1
import Mathlib

/-!
Step OeisA34693.a_unbounded.R1.H1: hypothesis H1 of that reduction.

Binary logarithms versus natural ones.  Let `L = Nat.log 2 n` and `L' = Nat.log 2 (L + 1)`.  For
`n ≥ 16` one has `n < 2 ^ (L+1)` and `L + 1 < 2 ^ (L'+1)`, hence, taking natural logarithms,

  `log n < (L+1) log 2`,  and  `log (L+1) < (L'+1) log 2`.

Because `L + 1 > log n / log 2`, monotonicity of `log` gives
`log (L+1) > log (log n / log 2) = log log n - log log 2 ≥ log log n` (as `log 2 < 1`), so
`log log n < (L'+1) log 2` as well.  Multiplying, `log n · log log n < (L+1)(L'+1) (log 2)²`, and
since `(log 2)² < 1` we get `log n · log log n < (L+1)(L'+1)`.

The integer core supplies, for every `C`, an `n ≥ 16` with `a n > C (L+1)(L'+1) > C log n log log n`,
i.e. `a n / (log n · log log n) > C`; as `C` is arbitrary the quotient's range is unbounded.
(No sorry, no extra axioms.)
-/

open OMA.R_OeisA34693_a_unbounded_R1

namespace OeisA34693LogTransfer

/-- `n < 2 ^ (Nat.log 2 n + 1)` in real form: a lower bound for `n` in terms of the binary log. -/
theorem log_lt_natLog_succ {n : ℕ} (hn : 0 < n) :
    Real.log (n : ℝ) < ((Nat.log 2 n : ℝ) + 1) * Real.log 2 := by
  have hpow : (n : ℝ) < (2 : ℝ) ^ ((Nat.log 2 n : ℝ) + 1) := by
    have hnat : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hcast : (n : ℝ) < ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      show ((Nat.log 2 n + 1 : ℕ) : ℝ) = (Nat.log 2 n : ℝ) + 1 by push_cast; ring] at hcast
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc Real.log (n : ℝ) < Real.log ((2 : ℝ) ^ ((Nat.log 2 n : ℝ) + 1)) := Real.log_lt_log hnpos hpow
    _ = ((Nat.log 2 n : ℝ) + 1) * Real.log 2 := Real.log_rpow (by norm_num) _

/-- The natural logarithm of the binary logarithm, bounded below by `log log n`. -/
theorem log_natLog_ge {n : ℕ} (hn : 16 ≤ n) :
    Real.log (Real.log (n : ℝ)) ≤ Real.log (((Nat.log 2 n : ℝ) + 1)) := by
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (1 : ℝ) < (n : ℝ) := by linarith
  -- `log n / log 2 < Nat.log 2 n + 1`
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hbound : Real.log (n : ℝ) / Real.log 2 < (Nat.log 2 n : ℝ) + 1 := by
    rw [div_lt_iff₀ hlog2pos]
    have := log_lt_natLog_succ (by omega : 0 < n)
    linarith [this]
  have hlogn : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos hn1
  have hquot : (1 : ℝ) < Real.log (n : ℝ) / Real.log 2 := by
    rw [one_lt_div hlog2pos]
    have : Real.log 2 < Real.log (n : ℝ) := Real.log_lt_log (by norm_num) (by linarith)
    linarith
  have hmono : Real.log (Real.log (n : ℝ) / Real.log 2) ≤ Real.log (((Nat.log 2 n : ℝ) + 1)) :=
    Real.log_le_log (by linarith) hbound.le
  have hsplit : Real.log (Real.log (n : ℝ) / Real.log 2)
      = Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2) := Real.log_div hlogn.ne' hlog2pos.ne'
  -- `log (log 2) ≤ 0` because `log 2 < 1`
  have hloglog2 : Real.log (Real.log 2) ≤ 0 := by
    have : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith [Real.log_two_lt_d9]
    exact Real.log_nonpos (le_of_lt hlog2pos) this.le
  rw [hsplit] at hmono
  linarith

end OeisA34693LogTransfer

theorem OMA.solution : OMA.R_OeisA34693_a_unbounded_R1.H1 := by
  intro h hBdd
  obtain ⟨B, hB⟩ := hBdd
  -- choose an integer `C` above the putative bound `B`
  obtain ⟨C, hC⟩ := exists_nat_gt B
  obtain ⟨n, hn16, hcore⟩ := h C
  -- the denominator is positive
  have hn16' : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2lt1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlogn : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hloglogn : (0 : ℝ) < Real.log (Real.log (n : ℝ)) := by
    have : (1 : ℝ) < Real.log (n : ℝ) := by
      have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
        norm_num
      have : Real.log (16 : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn16'
      nlinarith [Real.log_two_gt_d9]
    exact Real.log_pos this
  -- the integer core, read over the reals
  set L : ℝ := ((Nat.log 2 n : ℕ) : ℝ) + 1 with hLdef
  set L' : ℝ := ((Nat.log 2 (Nat.log 2 n + 1) : ℕ) : ℝ) + 1 with hL'def
  have hcoreR : (C : ℝ) * (L * L') < (OeisA34693.a n : ℝ) := by
    have hcast : (C : ℝ) *
        (((Nat.log 2 n : ℝ) + 1) * ((Nat.log 2 (Nat.log 2 n + 1) : ℝ) + 1))
        < (OeisA34693.a n : ℝ) := by exact_mod_cast hcore
    simpa [hLdef, hL'def] using hcast
  -- `log n < L * log 2`
  have hLn : Real.log (n : ℝ) < L * Real.log 2 := by
    have h := OeisA34693LogTransfer.log_lt_natLog_succ (by omega : 0 < n)
    simpa [hLdef] using h
  -- `log log n < L' * log 2`
  have hLL : Real.log (Real.log (n : ℝ)) < L' * Real.log 2 := by
    have hmono := OeisA34693LogTransfer.log_natLog_ge (by omega : 16 ≤ n)
    have hpos : 0 < Nat.log 2 n + 1 := Nat.succ_pos _
    have hstep := OeisA34693LogTransfer.log_lt_natLog_succ (n := Nat.log 2 n + 1) hpos
    have hcast : ((((Nat.log 2 n + 1 : ℕ) : ℝ))) = (Nat.log 2 n : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hstep
    have h2 : Real.log ((Nat.log 2 n : ℝ) + 1) < L' * Real.log 2 := by simpa [hL'def] using hstep
    linarith
  -- multiply the two bounds
  have hmul : Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))
      < (L * Real.log 2) * (L' * Real.log 2) :=
    mul_lt_mul'' hLn hLL hlogn.le hloglogn.le
  have hprod : Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) < L * L' * (Real.log 2) ^ 2 := by
    have : (L * Real.log 2) * (L' * Real.log 2) = L * L' * (Real.log 2) ^ 2 := by ring
    linarith [hmul, this.symm ▸ hmul]
  -- `(log 2)^2 < 1` and the factors are at least `1`
  have hsq : (Real.log 2) ^ 2 ≤ Real.log 2 := by nlinarith [hlog2pos, hlog2lt1]
  have hsq1 : (Real.log 2) ^ 2 < 1 := by nlinarith [hlog2pos, hlog2lt1]
  have hLpos' : (0 : ℝ) < L := by
    have : (0:ℝ) < (Nat.log 2 n : ℝ) + 1 := by positivity
    simpa [hLdef] using this
  have hL'pos : (0 : ℝ) < L' := by
    have : (0:ℝ) < (Nat.log 2 (Nat.log 2 n + 1) : ℝ) + 1 := by positivity
    simpa [hL'def] using this
  have hLLpos : (0 : ℝ) < L * L' := mul_pos hLpos' hL'pos
  have hbig : Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) < L * L' := by
    have h2 : L * L' * (Real.log 2) ^ 2 < L * L' * 1 := by
      have := mul_lt_mul_of_pos_left hsq1 hLLpos
      linarith
    linarith [hprod]
  -- so the core dominates the denominator
  have hden : (0 : ℝ) < Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := mul_pos hlogn hloglogn
  have hcorepos : (0 : ℝ) < (OeisA34693.a n : ℝ) := by
    have : (0:ℝ) < L * L' := hLLpos
    nlinarith [hcoreR, hLLpos]
  have hratio : (C : ℝ) < (OeisA34693.a n : ℝ) /
      (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    rw [lt_div_iff₀ hden]
    nlinarith [hcoreR, hbig, hden, hLLpos]
  have hle : (OeisA34693.a n : ℝ) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤ B :=
    hB ⟨n, rfl⟩
  linarith [hC, hratio, hle]
