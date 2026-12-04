import OMAStatements.S_arxiv_2103_11947

open Complex OMA.S_arxiv_2103_11947

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_11947.main := by
  intro q θ hq
  let t : ℝ := 2 * Real.pi * θ
  let a := (q : ℂ) * exp ((t : ℂ) * I)
  let b := (q : ℂ) * exp (-((t : ℂ) * I))
  have ha : ‖a‖ < 1 := by simpa [a, norm_mul, norm_exp_ofReal_mul_I] using hq
  have hb : ‖b‖ < 1 := by simpa [b, ← neg_mul, ← ofReal_neg, norm_mul, norm_exp_ofReal_mul_I] using hq
  have pos (n : ℕ) : spectralTerm q θ n = a^n := by
    simp [spectralTerm, a, t, mul_pow, ← exp_nat_mul, mul_assoc]
  have neg (n : ℕ) : spectralTerm q θ (-(n+1 : ℤ)) = b^(n+1) := by
    have hn : (-(↑n + 1 : ℤ)).natAbs = n+1 := by
      change (-(↑(n+1 : ℕ) : ℤ)).natAbs = n+1
      rw [Int.natAbs_neg]
      rfl
    unfold spectralTerm
    rw [hn]
    simp only [b, t, mul_pow, ← exp_nat_mul, Int.cast_neg, Int.cast_add, Int.cast_natCast,
      Int.cast_one, Nat.cast_add, Nat.cast_one]
    push_cast
    congr 2 <;> ring
  have h₁ : HasSum (fun n : ℕ => spectralTerm q θ n) (1-a)⁻¹ := by
    simpa only [pos] using hasSum_geometric_of_norm_lt_one ha
  have h₂ : HasSum (fun n : ℕ => spectralTerm q θ (-(n+1 : ℤ))) ((1-b)⁻¹*b) := by
    simpa only [neg, pow_succ] using (hasSum_geometric_of_norm_lt_one hb).mul_right b
  rw [(h₁.of_nat_of_neg_add_one h₂).tsum_eq]
  have hab : a*b = (q : ℂ)^2 := by
    dsimp [a,b]
    rw [mul_mul_mul_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one, sq]
  have hsum : a+b = 2*(q : ℂ)*(Real.cos t : ℂ) := by
    dsimp [a,b]
    rw [← mul_add, Complex.ofReal_cos, Complex.cos]
    ring
  have hda : 1-a ≠ 0 := sub_ne_zero.mpr (by intro e; rw [← e, norm_one] at ha; exact ha.false)
  have hdb : 1-b ≠ 0 := sub_ne_zero.mpr (by intro e; rw [← e, norm_one] at hb; exact hb.false)
  change (1-a)⁻¹ + (1-b)⁻¹*b = (1-(q:ℂ)^2)/(1-2*(q:ℂ)*(Real.cos t:ℂ)+(q:ℂ)^2)
  rw [← hsum, ← hab, show 1-(a+b)+a*b = (1-a)*(1-b) by ring]
  field_simp
  ring
