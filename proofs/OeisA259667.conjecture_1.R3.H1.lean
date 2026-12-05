import OMAReductions.R_OeisA259667_conjecture_1_R3

-- Step OeisA259667.conjecture_1.R3.H1: hypothesis H1 of reduction OeisA259667.conjecture_1.R3
-- Credit: @LK46DPA
-- H1 := ∀ n : ℕ, n.centralBinom % 3 = if 2 ∈ Nat.digits 3 n then 0 else if n % 2 = 0 then 1 else 2

private lemma one_add_X_pow_three :
    ((1 + Polynomial.X : Polynomial (ZMod 3)) ^ 3) = 1 + Polynomial.X ^ 3 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [add_pow_char, one_pow]

private lemma coeff_one_add_X_pow (m k : ℕ) :
    ((1 + Polynomial.X : Polynomial (ZMod 3)) ^ m).coeff k = (m.choose k : ZMod 3) := by
  rw [add_comm (1 : Polynomial (ZMod 3)), add_pow, Polynomial.finsetSum_coeff]
  simp only [one_pow, mul_one]
  simp_rw [mul_comm (Polynomial.X ^ _), ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < m + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi; simp [hi.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [if_neg (by omega)]

private lemma lucas_three (a b c d : ℕ) (hb : b < 3) (hd : d < 3) :
    ((3 * a + b).choose (3 * c + d) : ZMod 3) =
      (a.choose c : ZMod 3) * (b.choose d : ZMod 3) := by
  have hL : ((1 + Polynomial.X : Polynomial (ZMod 3)) ^ (3 * a + b)).coeff (3 * c + d) =
      ((3 * a + b).choose (3 * c + d) : ZMod 3) :=
    coeff_one_add_X_pow (3 * a + b) (3 * c + d)
  have hpoly : (1 + Polynomial.X : Polynomial (ZMod 3)) ^ (3 * a + b) =
      (1 + Polynomial.X ^ 3) ^ a * (1 + Polynomial.X) ^ b := by
    rw [pow_add, pow_mul, one_add_X_pow_three]
  rw [hpoly] at hL
  rw [Polynomial.coeff_mul] at hL
  have hA : (1 + Polynomial.X ^ 3 : Polynomial (ZMod 3)) ^ a =
      ∑ i ∈ Finset.range (a + 1), Polynomial.C (a.choose i : ZMod 3) * Polynomial.X ^ (3 * i) := by
    rw [add_comm (1 : Polynomial (ZMod 3)), add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, ← pow_mul, mul_comm 3 i]
    simp
    ring
  have hc_coeff : ∀ k : ℕ, ((1 + Polynomial.X ^ 3 : Polynomial (ZMod 3)) ^ a).coeff k =
      if k % 3 = 0 then (a.choose (k / 3) : ZMod 3) else 0 := by
    intro k
    rw [hA, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k % 3 = 0
    · rw [if_pos hk]
      have hk3 : 3 * (k / 3) = k := by omega
      by_cases hle : k / 3 < a + 1
      · rw [Finset.sum_eq_single (k / 3)]
        · rw [if_pos hk3.symm]
        · intro i _ hi
          rw [if_neg (by omega)]
        · intro hnot
          exact absurd (Finset.mem_range.mpr hle) hnot
      · have hgt : a < k / 3 := by omega
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [if_neg (by omega)]
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg (by omega)]
  have hd_coeff : ∀ j : ℕ, ((1 + Polynomial.X : Polynomial (ZMod 3)) ^ b).coeff j =
      (b.choose j : ZMod 3) := fun j => coeff_one_add_X_pow b j
  rw [← hL]
  rw [Finset.sum_eq_single (3 * c, d)]
  · rw [hc_coeff, hd_coeff, if_pos (by omega), show (3 * c) / 3 = c by omega]
  · intro x hx hne
    simp at hx
    by_cases hx1 : x.1 % 3 = 0
    · by_cases hx2 : x.2 ≤ b
      · have : x.1 = 3 * c ∧ x.2 = d := by omega
        exact absurd (Prod.ext this.1 this.2) hne
      · rw [hd_coeff, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    · rw [hc_coeff, if_neg hx1, zero_mul]
  · intro hnot
    exfalso
    apply hnot
    simp

theorem OMA.solution : OMA.R_OeisA259667_conjecture_1_R3.H1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      decide
    have hq_lt : n / 3 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide)
    have ihq := ih (n / 3) hq_lt
    have hdig : Nat.digits 3 n = (n % 3) :: Nat.digits 3 (n / 3) :=
      Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hn0)
    have hcb : n.centralBinom = (2 * n).choose n := Nat.centralBinom_eq_two_mul_choose n
    have hr_lt : n % 3 < 3 := Nat.mod_lt n (by decide)
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hr | hr | hr
    · have hmod3 : (n.centralBinom : ZMod 3) = ((n / 3).centralBinom : ZMod 3) := by
        rw [hcb, Nat.centralBinom_eq_two_mul_choose]
        rw [show (2 * n).choose n = (3 * (2 * (n / 3)) + 0).choose (3 * (n / 3) + 0) by
          congr 1 <;> omega]
        rw [lucas_three (2 * (n / 3)) 0 (n / 3) 0 (by decide) (by decide)]
        simp
      have hmod_eq : n.centralBinom % 3 = (n / 3).centralBinom % 3 := by
        have := congrArg ZMod.val hmod3
        simpa [ZMod.val_natCast] using this
      rw [hmod_eq, ihq, hdig, hr]
      simp [show n % 2 = (n / 3) % 2 by omega]
    · have hmod3 : (n.centralBinom : ZMod 3) = ((2 * (n / 3).centralBinom : ℕ) : ZMod 3) := by
        rw [hcb, Nat.centralBinom_eq_two_mul_choose]
        rw [show (2 * n).choose n = (3 * (2 * (n / 3)) + 2).choose (3 * (n / 3) + 1) by
          congr 1 <;> omega]
        rw [lucas_three (2 * (n / 3)) 2 (n / 3) 1 (by decide) (by decide)]
        push_cast
        norm_num [mul_comm]
      have hmod_eq : n.centralBinom % 3 = (2 * (n / 3).centralBinom) % 3 := by
        have hval := congrArg ZMod.val hmod3
        rw [ZMod.val_natCast, ZMod.val_natCast] at hval
        exact hval
      rw [hmod_eq, Nat.mul_mod, ihq, hdig, hr]
      simp only [List.mem_cons]
      by_cases h2 : 2 ∈ Nat.digits 3 (n / 3)
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        by_cases he : (n / 3) % 2 = 0
        · have hn_odd : n % 2 ≠ 0 := by omega
          simp [he, hn_odd]
        · have hn_even : n % 2 = 0 := by omega
          simp [he, hn_even]
    · have hmod3 : (n.centralBinom : ZMod 3) = 0 := by
        rw [hcb]
        rw [show (2 * n).choose n = (3 * (2 * (n / 3) + 1) + 1).choose (3 * (n / 3) + 2) by
          congr 1 <;> omega]
        rw [lucas_three (2 * (n / 3) + 1) 1 (n / 3) 2 (by decide) (by decide)]
        norm_num
      have hmod_eq : n.centralBinom % 3 = 0 := by
        have := congrArg ZMod.val hmod3
        simpa [ZMod.val_natCast] using this
      rw [hmod_eq, hdig, hr]
      simp
