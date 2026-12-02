import OMAReductions.R_OeisA259667_conjecture_2_R2

/-! A finite certificate for the low ternary digits. -/

private def residue (j : ℕ) : ℕ := 4 ^ j % 3 ^ 22

private lemma residue_add (j i : ℕ) :
    residue (j + i) = (residue j * 4 ^ i) % 3 ^ 22 := by
  simp [residue, pow_add, Nat.mod_mul_mod]

private def hasTwo : ℕ → ℕ → Bool
  | 0, _ => false
  | count + 1, n => (n % 3 == 2) || hasTwo count (n / 3)

private lemma hasTwo_sound {count n : ℕ} (h : hasTwo count n = true) :
    2 ∈ Nat.digits 3 n := by
  induction count generalizing n with
  | zero => simp [hasTwo] at h
  | succ count ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · have zero_false (k : ℕ) : hasTwo k 0 = false := by
        induction k with
        | zero => rfl
        | succ k hk => simpa [hasTwo] using hk
      simp [zero_false] at h
    rw [Nat.digits_def' (by norm_num) hn, List.mem_cons]
    simp only [hasTwo, Bool.or_eq_true, beq_iff_eq] at h
    exact h.elim (fun hd => Or.inl hd.symm) (fun hd => Or.inr (ih hd))

-- The multiplier for advancing the exponent by a power of two.
private def jump : ℕ → ℕ
  | 0 => 4
  | depth + 1 => (jump depth * jump depth) % 3 ^ 22

private lemma jump_eq (depth : ℕ) : jump depth = 4 ^ (2 ^ depth) % 3 ^ 22 := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    rw [jump, ih, pow_succ 2 depth, pow_mul, pow_two]
    exact (Nat.mul_mod _ _ _).symm

-- The two halves of an interval share the same digit test.
private def checkRange : ℕ → ℕ → Bool
  | 0, r => hasTwo 22 r
  | depth + 1, r =>
    checkRange depth r &&
      checkRange depth ((r * jump depth) % 3 ^ 22)

private lemma checkRange_sound {depth start : ℕ}
    (h : checkRange depth (residue start) = true) {i : ℕ} (hi : i < 2 ^ depth) :
    2 ∈ Nat.digits 3 (residue (start + i)) := by
  induction depth generalizing start i with
  | zero =>
    have hz : i = 0 := by simpa using hi
    subst i
    simpa using (hasTwo_sound h)
  | succ depth ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hl : i < 2 ^ depth
    · exact ih h.1 hl
    · have hright :
          checkRange depth (residue (start + 2 ^ depth)) = true := by
        simpa [residue_add, jump_eq, Nat.mul_mod] using h.2
      have hir : i - 2 ^ depth < 2 ^ depth := by
        rw [pow_succ] at hi
        omega
      have eq : start + 2 ^ depth + (i - 2 ^ depth) = start + i := by omega
      simpa only [eq] using ih hright hir

private lemma verifiedRange : checkRange 13 (residue 5) = true := by
  rfl

-- Step H1 of reduction OeisA259667.conjecture_2.R2 (reductions/OeisA259667.conjecture_2.R2.lean)
-- Credit: @julianibarz

theorem OMA.solution : OMA.R_OeisA259667_conjecture_2_R2.H1 := by
  intro j hj h0 h1 h4
  change 2 ∈ Nat.digits 3 (residue j)
  by_cases h : j < 5
  · have small : j = 2 ∨ j = 3 := by omega
    rcases small with rfl | rfl
    · exact hasTwo_sound (count := 22) (by rfl)
    · exact hasTwo_sound (count := 22) (by rfl)
  have hi : j - 5 < 2 ^ 13 := by omega
  have eq : 5 + (j - 5) = j := by omega
  simpa only [eq] using checkRange_sound verifiedRange hi
