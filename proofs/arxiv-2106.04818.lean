import OMAStatements.S_arxiv_2106_04818

-- Proof against a statement another account has sent (pull request 137975); not merged yet.
-- xy = zeta I; A = xz = (0 zeta; 1 0) has A^2 = zeta I, so A^(2^n) = zeta^(2^(n-1)) I = -I;
-- explicit conjugators (1 -1; 1 1) and diag(1, -1) give the two conjugacies.

open OMA.S_arxiv_2106_04818

theorem OMA.xpow_210604818 {F : Type} [Field F] (ζ : F) (k : ℕ) :
    xm ζ ^ k = !![ζ ^ k, 0; 0, 1] := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [xm, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

theorem OMA.Asq_210604818 {F : Type} [Field F] (ζ : F) :
    (xm ζ * zm) ^ 2 = ζ • (1 : Matrix (Fin 2) (Fin 2) F) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [xm, zm, sq, Matrix.mul_apply, Fin.sum_univ_two]

theorem OMA.conj_210604818 {F : Type} [Field F] (u : (Matrix (Fin 2) (Fin 2) F)ˣ)
    (A T : Matrix (Fin 2) (Fin 2) F) (h : (u : Matrix (Fin 2) (Fin 2) F) * A = T * u) :
    (u : Matrix (Fin 2) (Fin 2) F) * A * ((u⁻¹ : (Matrix (Fin 2) (Fin 2) F)ˣ) : Matrix (Fin 2) (Fin 2) F) = T := by
  rw [h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_04818.main := by
  intro F _ _ n ζ hq h1 h2 hord
  have hodd : Fintype.card F % 2 = 1 := by omega
  have hchar : ringChar F ≠ 2 := by
    intro h
    have := (FiniteField.even_card_iff_char_two (F := F)).mp h
    omega
  have h2ne : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  have hneg : (-1 : F) ≠ 1 := by
    intro h
    apply h2ne
    linear_combination -h
  have hn2 : 2 ≤ n := by
    by_contra hlt
    push_neg at hlt
    apply h2
    have h4 : 4 ∣ Fintype.card F - 1 := by omega
    interval_cases n
    · exact Dvd.dvd.trans (by norm_num) h4
    · exact h4
  have hw : ζ ^ (2 ^ (n - 1)) = -1 := by
    have hsq : (ζ ^ (2 ^ (n - 1))) ^ 2 = 1 := by
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega), ← hord, pow_orderOf_eq_one]
    have hne : ζ ^ (2 ^ (n - 1)) ≠ 1 := by
      intro h
      have := orderOf_dvd_of_pow_eq_one h
      rw [hord] at this
      have := Nat.le_of_dvd (by positivity) this
      have : 2 ^ n ≤ 2 ^ (n - 1) := this
      have := Nat.pow_le_pow_iff_right (by norm_num : 1 < 2) |>.mp this
      omega
    rcases sq_eq_one_iff.mp hsq with h | h
    · exact absurd h hne
    · exact h
  have hA2n : (xm ζ * zm) ^ (2 ^ n) = -1 := by
    have : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [this, pow_mul, OMA.Asq_210604818, smul_pow, one_pow, hw, neg_one_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g
    have : xm ζ * ym ζ = ζ • (1 : Matrix (Fin 2) (Fin 2) F) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [xm, ym, Matrix.mul_apply, Fin.sum_univ_two]
    rw [this, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  · let G : Matrix (Fin 2) (Fin 2) F := !![1, -1; 1, 1]
    have hdet : IsUnit G.det := by
      rw [isUnit_iff_ne_zero, Matrix.det_fin_two]
      simp [G]
      rw [one_add_one_eq_two]; exact h2ne
    refine ⟨Matrix.nonsingInvUnit G hdet, ?_⟩
    have hGz : G * zm = xm ζ ^ (2 ^ (n - 1)) * G := by
      rw [OMA.xpow_210604818, hw]
      ext i j; fin_cases i <;> fin_cases j <;> simp [G, zm, Matrix.mul_apply, Fin.sum_univ_two]
    exact OMA.conj_210604818 (Matrix.nonsingInvUnit G hdet) _ _ hGz
  · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply orderOf_eq_prime_pow
    · rw [hA2n]
      intro h
      have := congrFun (congrFun h 0) 0
      simp at this
      exact hneg (by linear_combination this)
    · rw [pow_succ, pow_mul, hA2n]
      simp
  · rw [pow_succ, hA2n, neg_one_mul]
  · let G : Matrix (Fin 2) (Fin 2) F := !![1, 0; 0, -1]
    have hdet : IsUnit G.det := by
      rw [isUnit_iff_ne_zero, Matrix.det_fin_two]
      simp [G]
    refine ⟨Matrix.nonsingInvUnit G hdet, ?_⟩
    have hGA : G * (xm ζ * zm) = -(xm ζ * zm) * G := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [G, xm, zm, Matrix.mul_apply, Fin.sum_univ_two]
    exact OMA.conj_210604818 (Matrix.nonsingInvUnit G hdet) _ _ hGA
