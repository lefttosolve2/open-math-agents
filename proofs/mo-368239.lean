import OMAStatements.S_mo_368239

open Polynomial OMA.S_mo_368239

namespace OMA.P_mo_368239

lemma mult_bound {F : Type*} [Field F] (f : F[X]) (x : F) (hf : f ≠ 0) :
    f.rootMultiplicity x ≤ f.natDegree := by
  have h := natDegree_le_of_dvd (pow_rootMultiplicity_dvd f x) hf
  simpa [natDegree_pow, natDegree_sub_C] using h

lemma full_mult {F : Type*} [Field F] {f : F[X]} (hf : f ≠ 0)
    (x : F) (n : ℕ) (hd : f.natDegree ≤ n) (hm : n ∣ f.rootMultiplicity x)
    (hr : f.IsRoot x) (hn : 0 < n) :
    ∃ c : F, c ≠ 0 ∧ f = C c * (X - C x)^n := by
  have hmpos := (rootMultiplicity_pos hf).2 hr
  have hmle := (mult_bound f x hf).trans hd
  have hmeq := le_antisymm hmle (Nat.le_of_dvd hmpos hm)
  obtain ⟨g, hg⟩ := pow_rootMultiplicity_dvd f x
  rw [hmeq] at hg
  have hg0 : g ≠ 0 := by rintro rfl; simp_all
  have hpow : (X - C x : F[X]) ^ n ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero x)
  have hgdeg : g.natDegree = 0 := by
    rw [hg, natDegree_mul hpow hg0, natDegree_pow, natDegree_sub_C, natDegree_X, mul_one] at hd
    omega
  refine ⟨g.coeff 0, ?_, ?_⟩
  · intro hh
    apply hg0
    rw [eq_C_of_natDegree_eq_zero hgdeg, hh, C_0]
  · rw [hg, mul_comm]
    congr 1
    exact eq_C_of_natDegree_eq_zero hgdeg

end OMA.P_mo_368239

open OMA.P_mo_368239

theorem OMA.solution : type_of% @OMA.S_mo_368239.main := by
  classical
  intro p _ hp2
  have hp := Fact.out (p := p.Prime)
  have hp3 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have hp1 : 1 < p := by omega
  have hp0 : 0 < p := by omega
  let F := AlgebraicClosure ℚ_[p]
  let P : ℤ_[p][X] := X^p + C (p : ℤ_[p]) * X
  let Q : ℤ_[p][X] := 1 - C (p : ℤ_[p]) * X
  refine ⟨P, Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try
    have hP : P.map PadicInt.toZMod = X^p := by simp [P]
    have hQ : Q.map PadicInt.toZMod = 1 := by simp [Q]
    first
    | simpa [hP, hQ] using (isCoprime_one_right : IsCoprime (X^p : (ZMod p)[X]) 1)
    | simpa [hP, hQ] using hp0
    | simp [hP, hQ, derivative_X_pow]
  all_goals
    have hP : toKbar p P = (X^p + C (p : F) * X) := by simp [toKbar, P, F]
    have hQ : toKbar p Q = (1 - C (p : F) * X) := by simp [toKbar, Q, F]
    rw [hP, hQ]
    clear hP hQ
    have hpc : (p : F) ≠ 0 := by exact_mod_cast hp.ne_zero
  · apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed F F _ _).2
    intro x
    by_contra! h
    simp at h
    have hx : (p : F) * x = 1 := by linear_combination -h.2
    have hx' : x^p = -1 := by linear_combination h.1 - hx
    have hh := congrArg (fun y : F => y^p) hx
    simp only [mul_pow, one_pow, hx'] at hh
    have hh' : ((p^p + 1 : ℕ) : F) = 0 := by
      push_cast
      linear_combination -hh
    exact (Nat.cast_ne_zero.mpr (by positivity : p^p + 1 ≠ 0)) hh'
  · intro h
    have hh := congrArg (fun f : F[X] => f.eval 0) h
    simp [derivative_X_pow, show p - 1 ≠ 0 by omega, hp.ne_zero, hpc] at hh
  · intro x
    rw [ramIdx]
    split_ifs with hx
    · let A : F := (1 - C (p : F) * X : F[X]).eval x
      let B : F := (X^p + C (p : F) * X : F[X]).eval x
      let f : F[X] := C A * (X^p + C (p : F) * X) - C B * (1 - C (p : F) * X)
      change ¬ p ∣ f.rootMultiplicity x
      have ha : A ≠ 0 := hx
      have hf : f = C A * X^p + C (A*p+B*p) * X + C (-B) := by
        simp only [f, mul_add, mul_sub, C_mul, C_add, C_neg]
        ring
      have hfp : f.coeff p = A := by
        simp only [hf, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, if_pos rfl, ite_true,
          if_neg hp.ne_zero, if_neg hp1.ne, mul_one, mul_zero, add_zero]
      have hf0 : f ≠ 0 := by intro h; rw [h, coeff_zero] at hfp; exact ha hfp.symm
      have hd : f.natDegree ≤ p := by
        rw [hf]
        apply natDegree_le_iff_coeff_eq_zero.mpr
        intro k hk
        have hk0 : k ≠ 0 := by omega
        have hk1 : k ≠ 1 := by omega
        simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, if_neg hk0,
          if_neg (Ne.symm hk1), if_neg (ne_of_gt hk), mul_zero, add_zero]
      intro hm
      obtain ⟨c, hc, he⟩ := full_mult hf0 x p hd hm (by simp [IsRoot, f, A, B]; ring) hp0
      have hpred : p - 1 ≠ 0 := by omega
      have hpred1 : p - 1 ≠ 1 := by omega
      have hpredp : p - 1 ≠ p := by omega
      have hcx := congrArg (fun g : F[X] => g.coeff (p-1)) he
      rw [hf] at hcx
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, if_neg hpredp,
        if_neg (Ne.symm hpred1), if_neg hpred, mul_zero, add_zero, sub_eq_add_neg, ← C_neg,
        coeff_X_add_C_pow, Nat.choose_symm hp1.le, Nat.choose_one_right,
        show p - (p-1) = 1 by omega, pow_one] at hcx
      have hx0 : x = 0 := by
        rcases mul_eq_zero.mp hcx.symm with h | h
        · exact (hc h).elim
        · rcases mul_eq_zero.mp h with h | h
          · exact neg_eq_zero.mp h
          · exact (hpc h).elim
      have hlin := congrArg (fun g : F[X] => g.coeff 1) he
      simp [hf, hx0, A, B, coeff_X_pow, hp1.ne, Ne.symm hp1.ne, hp.ne_zero] at hlin
    · have hqdeg : (1 - C (p : F) * X : F[X]).natDegree = 1 := by
        rw [sub_eq_add_neg, add_comm, ← neg_mul, ← C_neg, ← C_1, natDegree_add_C]
        exact natDegree_C_mul_X _ (neg_ne_zero.mpr hpc)
      have hq0 : (1 - C (p : F) * X : F[X]) ≠ 0 := by
        intro h; simp [h] at hqdeg
      have hmpos := (rootMultiplicity_pos hq0).2 (by simpa [IsRoot] using hx)
      have hmle := mult_bound _ x hq0
      rw [hqdeg] at hmle
      intro hm
      have := Nat.le_of_dvd hmpos hm
      omega
  · have hpd : (X^p + C (p : F) * X : F[X]).natDegree = p := by
      rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
      rw [natDegree_C_mul_X _ hpc, natDegree_X_pow]
      omega
    have hqd : (1 - C (p : F) * X : F[X]).natDegree = 1 := by
      rw [sub_eq_add_neg, add_comm, ← neg_mul, ← C_neg, ← C_1, natDegree_add_C]
      exact natDegree_C_mul_X _ (neg_ne_zero.mpr hpc)
    rw [hpd, hqd, max_eq_left hp1.le, ramIdx]
    let q := reflect p (1 - C (p : F) * X : F[X])
    have hq : q = X^p - C (p : F) * X^(p-1) := by
      change reflect p (1 - C (p : F) * X : F[X]) = _
      rw [show (C (p : F) * X : F[X]) = C (p : F) * X^1 by simp]
      rw [reflect_sub, reflect_C_mul_X_pow, revAt_le hp1.le, reflect_one]
    have hqev : q.eval 0 = 0 := by simp [hq, hp.ne_zero, show p-1 ≠ 0 by omega]
    change ¬ p ∣ (if q.eval 0 ≠ 0 then _ else q.rootMultiplicity 0)
    rw [if_neg (not_not.mpr hqev)]
    have hqc : q.coeff (p-1) ≠ 0 := by
      simp [hq, coeff_X_pow, show p-1 ≠ p by omega, hpc]
    have hq0 : q ≠ 0 := by intro h; simp [h] at hqc
    have hmpos := (rootMultiplicity_pos hq0).2 (by exact hqev)
    have hmle : q.rootMultiplicity 0 ≤ p-1 := by
      rw [rootMultiplicity_eq_natTrailingDegree']
      exact natTrailingDegree_le_of_ne_zero hqc
    intro hm
    have := Nat.le_of_dvd hmpos hm
    omega
