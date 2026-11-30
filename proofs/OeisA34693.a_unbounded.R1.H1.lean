import OMAReductions.R_OeisA34693_a_unbounded_R1

-- Step: OeisA34693.a_unbounded.R1.H1
-- Credit: @markgoho

/-!
# Proof of `OeisA34693.a_unbounded.R1.H1`

Bridges the binary-logarithm core `C * (log₂ n + 1) * (log₂ (log₂ n + 1) + 1) < a n`
for `n ≥ 16` to unboundedness of `a n / (Real.log n * Real.log (Real.log n))`.
-/

open OeisA34693

theorem OMA.solution : OMA.R_OeisA34693_a_unbounded_R1.H1 := by
  intro hcore hbdd
  obtain ⟨B, hB⟩ := hbdd
  let C : ℕ := Nat.floor (max B 0) + 1
  have hBC : B < (C : ℝ) := by
    have h1 : max B 0 < (C : ℝ) := by simpa [C] using Nat.lt_floor_add_one (max B 0)
    linarith [le_max_left B 0]
  obtain ⟨n, hn16, hgt⟩ := hcore C
  set L := Nat.log 2 n
  set L' := Nat.log 2 (L + 1)
  have hlog2_lt : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_gt1 : (1 : ℝ) < Real.log (n : ℝ) := by
    have h16 : ((2 : ℝ) ^ (4 : ℕ)) ≤ (n : ℝ) := by
      norm_num
      exact_mod_cast hn16
    have hlog16 : Real.log ((2 : ℝ) ^ (4 : ℕ)) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) h16
    rw [Real.log_pow] at hlog16
    push_cast at hlog16
    linarith
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have hloglogn_pos : (0 : ℝ) < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
  have hlogn_lt : Real.log (n : ℝ) < ((L + 1 : ℕ) : ℝ) := by
    have hlt : (n : ℝ) < (2 : ℝ) ^ (L + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
    have h1 : Real.log (n : ℝ) < Real.log ((2 : ℝ) ^ (L + 1)) :=
      Real.log_lt_log hn_pos hlt
    rw [Real.log_pow] at h1
    have hLpos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hloglogn_lt : Real.log (Real.log (n : ℝ)) < ((L' + 1 : ℕ) : ℝ) := by
    have hstep1 : Real.log (Real.log (n : ℝ)) < Real.log ((L + 1 : ℕ) : ℝ) :=
      Real.log_lt_log hlogn_pos hlogn_lt
    have hlt : ((L + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (L' + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) (L + 1)
    have hstep2 : Real.log ((L + 1 : ℕ) : ℝ) < Real.log ((2 : ℝ) ^ (L' + 1)) :=
      Real.log_lt_log (by positivity) hlt
    rw [Real.log_pow] at hstep2
    have hL'pos : (0 : ℝ) < ((L' + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hden_pos : (0 : ℝ) < Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) :=
    mul_pos hlogn_pos hloglogn_pos
  have hden_lt : Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) <
      ((L + 1 : ℕ) : ℝ) * ((L' + 1 : ℕ) : ℝ) :=
    mul_lt_mul'' hlogn_lt hloglogn_lt hlogn_pos.le hloglogn_pos.le
  have hgt_real : (C : ℝ) * (((L + 1 : ℕ) : ℝ) * ((L' + 1 : ℕ) : ℝ)) < (a n : ℝ) := by
    exact_mod_cast hgt
  have hC_pos : (0 : ℝ) < (C : ℝ) := by positivity
  have hratio_gt : (C : ℝ) < (a n : ℝ) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  have hratio_le : (a n : ℝ) / (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤ B :=
    hB ⟨n, rfl⟩
  linarith
