import OMAStatements.S_mo_368239

open Polynomial OMA.S_mo_368239

namespace OMA368239

variable {F : Type*} [Field F] [CharZero F]

noncomputable def Pf (F : Type*) [Field F] (p : ℕ) : F[X] := X ^ p + C (p : F) * X
noncomputable def Qf (F : Type*) [Field F] (p : ℕ) : F[X] := 1 + C (p : F) * X

lemma natDegree_CX (p : ℕ) (hp : 3 ≤ p) : (C (p : F) * X : F[X]).natDegree = 1 :=
  natDegree_C_mul_X _ (by exact_mod_cast (by omega : p ≠ 0))

lemma natDegree_Pf (p : ℕ) (hp : 3 ≤ p) : (Pf F p).natDegree = p := by
  unfold Pf
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · rw [natDegree_CX p hp]
    simp; omega

lemma natDegree_Qf (p : ℕ) (hp : 3 ≤ p) : (Qf F p).natDegree = 1 := by
  unfold Qf
  rw [add_comm, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_CX p hp
  · rw [natDegree_CX p hp]; simp

omit [CharZero F] in
lemma reflect_Pf (p : ℕ) (hp : 3 ≤ p) : reflect p (Pf F p) = 1 + C (p : F) * X ^ (p - 1) := by
  unfold Pf
  have h1 : (X : F[X]) ^ p = C 1 * X ^ p := by simp
  have h2 : (C (p : F) * X : F[X]) = C (p : F) * X ^ 1 := by simp
  rw [h1, h2, reflect_add, reflect_C_mul_X_pow, reflect_C_mul_X_pow,
    revAt_le (le_refl p), revAt_le (by omega : 1 ≤ p)]
  simp

omit [CharZero F] in
lemma reflect_Qf (p : ℕ) (hp : 3 ≤ p) :
    reflect p (Qf F p) = X ^ p + C (p : F) * X ^ (p - 1) := by
  unfold Qf
  have h1 : (1 : F[X]) = C 1 * X ^ 0 := by simp
  have h2 : (C (p : F) * X : F[X]) = C (p : F) * X ^ 1 := by simp
  rw [h1, h2, reflect_add, reflect_C_mul_X_pow, reflect_C_mul_X_pow,
    revAt_le (by omega : 0 ≤ p), revAt_le (by omega : 1 ≤ p)]
  simp

omit [CharZero F] in
lemma dPf (p : ℕ) : derivative (Pf F p) = C (p : F) * X ^ (p - 1) + C (p : F) := by
  unfold Pf
  rw [derivative_add, derivative_X_pow, derivative_C_mul_X]

omit [CharZero F] in
lemma ddPf (p : ℕ) :
    derivative (derivative (Pf F p)) = C ((p : F) * ((p - 1 : ℕ) : F)) * X ^ (p - 1 - 1) := by
  rw [dPf, derivative_add, derivative_C, derivative_C_mul_X_pow]
  simp

omit [CharZero F] in
lemma dQf (p : ℕ) : derivative (Qf F p) = C (p : F) := by
  unfold Qf
  rw [derivative_add, derivative_one, derivative_C_mul_X, zero_add]

omit [CharZero F] in
lemma coeff_Pf (p : ℕ) (hp : 3 ≤ p) : (Pf F p).coeff p = 1 := by
  unfold Pf
  rw [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X]
  have : (1 : ℕ) ≠ p := by omega
  simp [this]

omit [CharZero F] in
lemma coeff_Qf (p : ℕ) (hp : 3 ≤ p) : (Qf F p).coeff p = 0 := by
  unfold Qf
  rw [coeff_add, coeff_one, coeff_C_mul, coeff_X]
  have : (1 : ℕ) ≠ p := by omega
  simp [this]
  omega

lemma ram_finite (p : ℕ) (hp : 3 ≤ p) (x : F) (hx : (Qf F p).eval x ≠ 0) :
    1 ≤ (C ((Qf F p).eval x) * Pf F p - C ((Pf F p).eval x) * Qf F p).rootMultiplicity x ∧
    (C ((Qf F p).eval x) * Pf F p - C ((Pf F p).eval x) * Qf F p).rootMultiplicity x ≤ 2 := by
  set G := C ((Qf F p).eval x) * Pf F p - C ((Pf F p).eval x) * Qf F p with hG
  have hc : (p : F) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hG0 : G ≠ 0 := by
    intro h
    have := congrArg (fun q => q.coeff p) h
    simp only [hG, coeff_sub, coeff_C_mul, coeff_Pf p hp, coeff_Qf p hp, coeff_zero] at this
    simp [hx] at this
  have hroot : G.IsRoot x := by simp [hG]; ring
  constructor
  · exact (rootMultiplicity_pos hG0).2 hroot
  · by_contra hlt
    push Not at hlt
    have h2 := (lt_rootMultiplicity_iff_isRoot_iterate_derivative (n := 2) hG0).1 hlt
    have d1 : derivative G = C ((Qf F p).eval x) * (C (p : F) * X ^ (p - 1) + C (p : F))
        - C ((Pf F p).eval x) * C (p : F) := by
      rw [hG, derivative_sub, derivative_C_mul, derivative_C_mul, dPf, dQf]
    have d2 : derivative (derivative G) = C ((Qf F p).eval x)
        * (C ((p : F) * ((p - 1 : ℕ) : F)) * X ^ (p - 1 - 1)) := by
      rw [d1, derivative_sub, derivative_C_mul, derivative_add, derivative_C_mul_X_pow, derivative_C,
        derivative_C_mul, derivative_C]
      simp
    have e1 := h2 1 (by norm_num)
    have e2 := h2 2 (by norm_num)
    have i1 : (derivative^[1] G) = derivative G := rfl
    have i2 : (derivative^[2] G) = derivative (derivative G) := rfl
    rw [i1, d1] at e1
    rw [i2, d2] at e2
    simp only [IsRoot, eval_mul, eval_C, eval_sub, eval_add, eval_pow, eval_X] at e1 e2
    have hq : (Qf F p).eval x ≠ 0 := hx
    have hp1 : ((p - 1 : ℕ) : F) ≠ 0 := by exact_mod_cast (by omega : p - 1 ≠ 0)
    have hx0 : x = 0 := by
      have : x ^ (p - 1 - 1) = 0 := by
        rcases mul_eq_zero.mp e2 with h | h
        · exact absurd h hq
        · rcases mul_eq_zero.mp h with h | h
          · exact absurd h (mul_ne_zero hc hp1)
          · exact h
      exact pow_eq_zero_iff (by omega) |>.mp this
    subst hx0
    have hQ0 : (Qf F p).eval 0 = 1 := by simp [Qf]
    have hP0 : (Pf F p).eval 0 = 0 := by
      simp [Pf]
      omega
    rw [hQ0, hP0, zero_pow (by omega)] at e1
    simp at e1
    exact absurd e1 (by omega)

lemma ram_pole (p : ℕ) (hp : 3 ≤ p) (x : F) (hx : (Qf F p).eval x = 0) :
    (Qf F p).rootMultiplicity x = 1 := by
  have hc : (p : F) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hQ0 : Qf F p ≠ 0 := by
    intro h
    have := natDegree_Qf (F := F) p hp
    rw [h] at this
    simp at this
  have h1 : 1 ≤ (Qf F p).rootMultiplicity x :=
    (rootMultiplicity_pos hQ0).2 hx
  have h2 : ¬ 1 < (Qf F p).rootMultiplicity x := by
    rw [one_lt_rootMultiplicity_iff_isRoot hQ0]
    rintro ⟨_, h⟩
    rw [dQf] at h
    simp at h
    omega
  omega

lemma ram_inf (p : ℕ) (hp : 3 ≤ p) :
    ramIdx (reflect p (Pf F p)) (reflect p (Qf F p)) 0 = p - 1 := by
  have hc : (p : F) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  rw [reflect_Pf p hp, reflect_Qf p hp]
  unfold ramIdx
  have h0 : (X ^ p + C (p : F) * X ^ (p - 1) : F[X]).eval 0 = 0 := by
    rw [eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_pow, eval_X,
      zero_pow (by omega), zero_pow (by omega)]
    simp
  rw [if_neg (by simpa using h0)]
  have : (X ^ p + C (p : F) * X ^ (p - 1) : F[X]) = X ^ (p - 1) * (X + C (p : F)) := by
    obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel]
    ring
  have hXp : (X ^ (p - 1) : F[X]).rootMultiplicity 0 = p - 1 := by
    have := rootMultiplicity_X_sub_C_pow (0 : F) (p - 1)
    simpa using this
  rw [this, rootMultiplicity_mul, hXp]
  · have : (X + C (p : F) : F[X]).rootMultiplicity 0 = 0 := by
      apply rootMultiplicity_eq_zero
      simp [hc]
    omega
  · exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (by
      intro h
      have := congrArg (eval 0) h
      simp at this
      exact absurd this (by omega))

lemma coprime_PQ [IsAlgClosed F] (p : ℕ) (_hp : 3 ≤ p) (hodd : p % 2 = 1) :
    IsCoprime (Pf F p) (Qf F p) := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F F]
  intro a
  by_cases hq : aeval a (Qf F p) = 0
  · left
    simp only [Pf, Qf, aeval_X, map_add, map_one, map_mul, map_pow, aeval_C] at hq ⊢
    intro hP
    have h1 : (p : F) * a = -1 := by
      linear_combination hq
    have h2 : a ^ p = 1 := by
      linear_combination hP - h1 + 0 * hq
    have h3 : ((p : F) * a) ^ p = -1 := by
      rw [h1]; exact Odd.neg_one_pow (Nat.odd_iff.mpr hodd)
    rw [mul_pow, h2, mul_one] at h3
    have h4 : (((p ^ p + 1 : ℕ)) : F) = 0 := by
      push_cast; linear_combination h3
    have := (Nat.cast_eq_zero (R := F)).1 h4
    omega
  · right; exact hq

lemma toKbar_P (p : ℕ) [Fact p.Prime] :
    toKbar p (X ^ p + C (p : ℤ_[p]) * X) = Pf (AlgebraicClosure ℚ_[p]) p := by
  simp [toKbar, Pf]

lemma toKbar_Q (p : ℕ) [Fact p.Prime] :
    toKbar p (1 + C (p : ℤ_[p]) * X) = Qf (AlgebraicClosure ℚ_[p]) p := by
  simp [toKbar, Qf]

lemma red_P (p : ℕ) [Fact p.Prime] :
    (X ^ p + C (p : ℤ_[p]) * X).map PadicInt.toZMod = (X ^ p : (ZMod p)[X]) := by
  simp

lemma red_Q (p : ℕ) [Fact p.Prime] :
    (1 + C (p : ℤ_[p]) * X).map PadicInt.toZMod = (1 : (ZMod p)[X]) := by
  simp

lemma main_proof (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : ∃ P Q : ℤ_[p][X],
      IsCoprime (P.map PadicInt.toZMod) (Q.map PadicInt.toZMod) ∧
      0 < max (P.map PadicInt.toZMod).natDegree (Q.map PadicInt.toZMod).natDegree ∧
      IsCoprime (toKbar p P) (toKbar p Q) ∧
      derivative (toKbar p P) * toKbar p Q - toKbar p P * derivative (toKbar p Q) ≠ 0 ∧
      (∀ x : AlgebraicClosure ℚ_[p], ¬ p ∣ ramIdx (toKbar p P) (toKbar p Q) x) ∧
      ¬ p ∣ ramIdx (reflect (max (toKbar p P).natDegree (toKbar p Q).natDegree) (toKbar p P))
        (reflect (max (toKbar p P).natDegree (toKbar p Q).natDegree) (toKbar p Q)) 0 ∧
      derivative (P.map PadicInt.toZMod) * Q.map PadicInt.toZMod
        - P.map PadicInt.toZMod * derivative (Q.map PadicInt.toZMod) = 0 := by
  have hpp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hpp.two_le; omega
  have hodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  refine ⟨X ^ p + C (p : ℤ_[p]) * X, 1 + C (p : ℤ_[p]) * X, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [red_P, red_Q]; exact isCoprime_one_right
  · rw [red_P, red_Q]; simp; exact hpp.pos
  · rw [toKbar_P, toKbar_Q]; exact coprime_PQ p hp3 hodd
  · rw [toKbar_P, toKbar_Q]
    intro h
    rw [dPf, dQf] at h
    have := congrArg (eval (1 : AlgebraicClosure ℚ_[p])) h
    simp only [Pf, Qf, eval_sub, eval_mul, eval_add, eval_C, eval_pow, eval_X,
      eval_one, eval_zero] at this
    have hc : ((p : AlgebraicClosure ℚ_[p])) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    have : (p : AlgebraicClosure ℚ_[p]) * (1 + p) = 0 := by
      simp only [one_pow, mul_one] at this
      linear_combination this
    rcases mul_eq_zero.mp this with h | h
    · exact hc h
    · have : ((1 + p : ℕ) : AlgebraicClosure ℚ_[p]) = 0 := by push_cast; exact h
      have := (Nat.cast_eq_zero).1 this
      omega
  · intro x
    rw [toKbar_P, toKbar_Q]
    unfold ramIdx
    split_ifs with h
    · obtain ⟨h1, h2⟩ := ram_finite p hp3 x h
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    · push Not at h
      rw [ram_pole p hp3 x h]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
  · rw [toKbar_P, toKbar_Q, natDegree_Pf p hp3, natDegree_Qf p hp3, max_eq_left (by omega),
      ram_inf p hp3]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  · rw [red_P, red_Q]
    simp [derivative_X_pow]

end OMA368239

theorem OMA.solution : type_of% @OMA.S_mo_368239.main := by
  intro p hp hp2
  exact OMA368239.main_proof p hp2
