import OMAReductions.R_mo_243771_R1

-- Reduction mo-243771.R1.H2.R1 of step mo-243771.R1.H2
-- Credit: @tylerdegroff

namespace OMA.R_mo_243771_R1_H2_R1

/-- Residual primes in classes 7 and 19 modulo 24. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p → p % 12 = 7 →
    (((p - 1) / 2).factorial : ZMod p) = 1 →
    ¬ ((p - 1) / 2).Prime → ¬ (p - 2).Prime → ¬ (((if p % 24 = 7 then 7 else 19) * p - 1) / 24).Prime →
    ∃ q k : ℕ, q.Prime ∧ q < p ∧ 2 ≤ k ∧ k < (p - 1) / 2 ∧
      ((2 < k ∧ q ≡ k.factorial [MOD p]) ∨
        (q : ZMod p) * (k.factorial : ZMod p) = (-1) ^ (k + 1))

/-- Residual primes in classes 11 and 23 modulo 24. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p → p % 12 = 11 →
    (((p - 1) / 2).factorial : ZMod p) = 1 →
    ¬ ((p - 1) / 2).Prime → ¬ (p - 2).Prime → ¬ (((if p % 24 = 11 then 11 else 23) * p - 1) / 24).Prime →
    ∃ q k : ℕ, q.Prime ∧ q < p ∧ 2 ≤ k ∧ k < (p - 1) / 2 ∧
      ((2 < k ∧ q ≡ k.factorial [MOD p]) ∨
        (q : ZMod p) * (k.factorial : ZMod p) = (-1) ^ (k + 1))

/-- Wilson at the odd midpoint, followed by one factorial recurrence. -/
lemma midpoint (p m : ℕ) (hp : p.Prime) (he : p = 2 * m + 1) (odd : p % 4 = 3) :
    ((m.factorial : ZMod p) = 1 ∨ (m.factorial : ZMod p) = -1) ∧
    ((m - 1).factorial : ZMod p) = -2 * (m.factorial : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have hm : 2 * (m : ZMod p) = -1 := by
    have h := congrArg (fun t : ℕ => (t : ZMod p)) he
    push_cast at h
    rw [ZMod.natCast_self] at h
    linear_combination -h
  constructor
  · have h := congrArg (fun t : ℕ => (t : ZMod p))
      (Nat.factorial_mul_descFactorial (show m ≤ p - 1 by omega))
    push_cast at h
    rw [ZMod.cast_descFactorial (show m ≤ p by omega), ZMod.wilsons_lemma,
      show p - 1 - m = m by omega] at h
    have sign : (-1 : ZMod p) ^ m = -1 := by
      rw [show m = 2 * (m / 2) + 1 by omega, pow_succ, pow_mul]
      simp
    rw [sign, neg_one_mul, mul_neg, neg_inj] at h
    exact sq_eq_one_iff.mp (by rw [pow_two]; exact h)
  · have h := congrArg (fun t : ℕ => (t : ZMod p))
      (Nat.mul_factorial_pred (show m ≠ 0 by omega))
    push_cast at h
    rw [← h, ← mul_assoc, neg_mul, hm, neg_neg, one_mul]

theorem main : H1 → H2 → OMA.R_mo_243771_R1.H2 := by
  intro seven eleven p hp big odd
  let m := (p - 1) / 2
  have he : p = 2 * m + 1 := by unfold m; omega
  have castp : (p : ZMod p) = 0 := ZMod.natCast_self p
  by_cases safe : m.Prime
  · refine ⟨m, 2, safe, by omega, le_rfl, by omega, Or.inr ?_⟩
    have h := congrArg (fun t : ℕ => (t : ZMod p)) he
    push_cast at h
    norm_num [Nat.factorial]
    rw [ZMod.natCast_self] at h
    linear_combination -h
  have large : 7 < p := by
    by_contra! h
    exact safe (by rw [show m = 3 by omega]; decide)
  obtain ⟨sign, prev⟩ := midpoint p m hp he odd
  rcases sign with pos | neg
  · by_cases twin : (p - 2).Prime
    · refine ⟨p - 2, m - 1, twin, by omega, by omega, by omega, Or.inl ⟨by omega, ?_⟩⟩
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      rw [Nat.cast_sub (by omega : 2 ≤ p), castp, prev, pos]
      norm_num
    have inv (a q : ℕ) (h : 24 * q + 1 = a * p) :
        (q : ZMod p) * (Nat.factorial 4 : ZMod p) = (-1) ^ (4 + 1) := by
      have e := congrArg (fun t : ℕ => (t : ZMod p)) h
      push_cast at e
      rw [castp, mul_zero] at e
      norm_num [Nat.factorial]
      linear_combination e
    have nd : ¬ 3 ∣ p := fun h => (hp.eq_one_or_self_of_dvd 3 h).elim (by decide) (by omega)
    by_cases r : p % 12 = 7
    · let a : ℕ := if p % 24 = 7 then 7 else 19
      let q := (a * p - 1) / 24
      by_cases iq : q.Prime
      · have eq : 24 * q + 1 = a * p := by unfold q a; split <;> omega
        have lt : q < p := by unfold q a; split <;> omega
        exact ⟨q, 4, iq, lt, by omega, by omega, Or.inr (inv a q eq)⟩
      exact seven p hp large r pos safe twin iq
    · have s : p % 12 = 11 := by omega
      let a : ℕ := if p % 24 = 11 then 11 else 23
      let q := (a * p - 1) / 24
      by_cases iq : q.Prime
      · have eq : 24 * q + 1 = a * p := by unfold q a; split <;> omega
        have lt : q < p := by unfold q a; split <;> omega
        exact ⟨q, 4, iq, lt, by omega, by omega, Or.inr (inv a q eq)⟩
      exact eleven p hp large s pos safe twin iq
  · refine ⟨2, m - 1, Nat.prime_two, by omega, by omega, by omega, Or.inl ⟨by omega, ?_⟩⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [prev, neg]
    norm_num

end OMA.R_mo_243771_R1_H2_R1
