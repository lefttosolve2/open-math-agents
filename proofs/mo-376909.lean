import OMAStatements.S_mo_376909

set_option maxHeartbeats 500000 in
/-- Modify the mass at zero of a geometric law on the positive integers.
The mean is one and the variance is two thirds. -/
theorem OMA.solution : type_of% @OMA.S_mo_376909.main := by
  let r : ℝ := 1 / 4
  let c : ℝ := 9 / 16
  let p : ℕ → ℝ
    | 0 => 1 / 4
    | n + 1 => c * r^n
  have hr : ‖r‖ < 1 := by norm_num [r, Real.norm_eq_abs]
  have hgeom : ∀ k : ℕ, HasSum (fun n : ℕ => ((n + k).choose k : ℝ) * r^n)
      (1 / (1 - r)^(k + 1)) :=
    fun k => hasSum_choose_mul_geometric_of_norm_lt_one k hr
  have hmass : HasSum (fun n : ℕ => p (n + 1)) (3 / 4) := by
    have h := (hgeom 0).mul_left c
    norm_num [r, c] at h
    simpa [p, c, r] using h
  have hone : HasSum (fun n : ℕ => ((n : ℝ) + 1) * r^n) (16 / 9) := by
    convert hgeom 1 using 1 <;> norm_num [r]
  have htwo : HasSum (fun n : ℕ => (n + 2).choose 2 * r^n) (64 / 27) := by
    convert hgeom 2 using 1 <;> norm_num [r]
  have hbinom (n : ℕ) : (2 : ℝ) * (n + 2).choose 2 =
      ((n : ℝ) + 2) * ((n : ℝ) + 1) := by
    have h : (n + 2) * (n + 1) = (n + 2).choose 2 * 2 := by
      simpa [Nat.add_assoc] using Nat.add_one_mul_choose_eq (n + 1) 1
    have h' : ((n : ℝ) + 2) * ((n : ℝ) + 1) = ((n + 2).choose 2 : ℝ) * 2 := by
      exact_mod_cast h
    linarith
  have hfirst : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * p (n + 1)) 1 := by
    have heq : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * p (n + 1)) =
        (fun n : ℕ => c * (((n : ℝ) + 1) * r^n)) := by
      funext n
      simp only [Nat.cast_add, Nat.cast_one, p]
      ring
    rw [heq]
    have h := hone.mul_left c
    norm_num [c] at h
    exact h
  have hsecond : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ)^2 * p (n + 1)) (5 / 3) := by
    have heq : (fun n : ℕ => ((n + 1 : ℕ) : ℝ)^2 * p (n + 1)) =
        (fun n : ℕ => c * (2 * ((n + 2).choose 2 * r^n) - ((n : ℝ) + 1) * r^n)) := by
      funext n
      simp only [Nat.cast_add, Nat.cast_one, p]
      rw [← mul_assoc (2 : ℝ), hbinom]
      ring
    rw [heq]
    have h := ((htwo.mul_left (2 : ℝ)).sub hone).mul_left c
    norm_num [c] at h
    exact h
  refine ⟨p, 1, 5 / 3, ?_, ?_, ?_, ?_, by norm_num⟩
  · intro n
    cases n <;> simp only [p] <;> positivity
  · have h := HasSum.zero_add (f := p) hmass
    rw [show p 0 + (3 / 4 : ℝ) = 1 by norm_num [p]] at h
    exact h
  · have h := HasSum.zero_add (f := fun n : ℕ => (n : ℝ) * p n) hfirst
    rw [show (↑(0 : ℕ) : ℝ) * p 0 + 1 = 1 by ring] at h
    exact h
  · have h := HasSum.zero_add (f := fun n : ℕ => (n : ℝ)^2 * p n) hsecond
    rw [show (↑(0 : ℕ) : ℝ)^2 * p 0 + 5 / 3 = 5 / 3 by ring] at h
    exact h
