import OMAStatements.S_oeis_a089677

namespace OMA.X_oeis_a089677
open Polynomial OMA.S_oeis_a089677 Finset

theorem fub_rec (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℚ) * fubini k = 2 * fubini n - (if n = 0 then 1 else 0) := by
  have hF : (2 - PowerSeries.exp ℚ) * fubiniSeries = 1 := by
    unfold fubiniSeries
    apply PowerSeries.mul_inv_cancel
    rw [map_sub, map_ofNat, PowerSeries.constantCoeff_exp]
    norm_num
  have h := congrArg (PowerSeries.coeff n) hF
  have h2 : (PowerSeries.coeff n) (2 * fubiniSeries) = 2 * PowerSeries.coeff n fubiniSeries := by
    rw [show (2 : PowerSeries ℚ) = PowerSeries.C (2 : ℚ) by rfl, PowerSeries.coeff_C_mul]
  rw [sub_mul, map_sub, h2, mul_comm (PowerSeries.exp ℚ), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [PowerSeries.coeff_exp, PowerSeries.coeff_one] at h
  unfold fubini
  have key : ∀ k ∈ range (n + 1), (n.choose k : ℚ) * (PowerSeries.coeff k fubiniSeries * k.factorial)
      = n.factorial * (PowerSeries.coeff k fubiniSeries * (algebraMap ℚ ℚ (1 / (n - k).factorial))) := by
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have e := Nat.choose_mul_factorial_mul_factorial hk'
    have e' : (n.choose k : ℚ) * k.factorial * (n - k).factorial = n.factorial := by exact_mod_cast e
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [← e']
    have : ((n - k).factorial : ℚ) ≠ 0 := by positivity
    field_simp
  rw [sum_congr rfl key, ← mul_sum]
  have hs : ∑ i ∈ range (n + 1), PowerSeries.coeff i fubiniSeries * (algebraMap ℚ ℚ) (1 / ((n - i).factorial : ℚ))
      = 2 * PowerSeries.coeff n fubiniSeries - (if n = 0 then 1 else 0) := by
    linarith
  rw [hs]
  split_ifs with hn
  · subst hn; simp
  · ring


theorem fub_pos (n : ℕ) : 1 ≤ fubini n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := fub_rec n
    rw [sum_range_succ] at h
    simp only [Nat.choose_self, Nat.cast_one, one_mul] at h
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp at h; linarith
    · have hne : n ≠ 0 := by omega
      simp only [hne, if_false, sub_zero] at h
      have hsum : 1 ≤ ∑ x ∈ range n, (n.choose x : ℚ) * fubini x := by
        have h0 : (n.choose 0 : ℚ) * fubini 0 ≤ ∑ x ∈ range n, (n.choose x : ℚ) * fubini x := by
          apply single_le_sum (f := fun x => (n.choose x : ℚ) * fubini x)
          · intro i hi
            have := ih i (mem_range.mp hi)
            positivity
          · exact mem_range.mpr hn
        have := ih 0 hn
        simp at h0
        linarith
      linarith

noncomputable def S (D : ℕ) (p : ℚ[X]) : ℚ := ∑ j ∈ range D, p.coeff j * fubini j

theorem inner (D n : ℕ) (hn : n < D) :
    ∑ j ∈ range D, (n.choose j : ℚ) * fubini j = 2 * fubini n - (if n = 0 then 1 else 0) := by
  rw [← fub_rec n]
  symm
  apply sum_subset
  · intro j hj; simp at hj ⊢; omega
  · intro j _ hj
    simp at hj
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem comp_coeff (D : ℕ) (p : ℚ[X]) (hp : p.natDegree < D) (j : ℕ) :
    (p.comp (X + 1)).coeff j = ∑ n ∈ range D, p.coeff n * (n.choose j : ℚ) := by
  rw [comp_eq_sum_left, sum_over_range' _ (by simp) D hp, finsetSum_coeff]
  apply sum_congr rfl
  intro n _
  rw [coeff_C_mul, coeff_X_add_one_pow]

theorem shift (D : ℕ) (p : ℚ[X]) (hp : p.natDegree < D) :
    S D (p.comp (X + 1)) = 2 * S D p - p.eval 0 := by
  unfold S
  simp_rw [comp_coeff D p hp, sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc, ← mul_sum]
  have : ∀ n ∈ range D, p.coeff n * ∑ i ∈ range D, (n.choose i : ℚ) * fubini i =
      2 * (p.coeff n * fubini n) - (if n = 0 then p.coeff 0 else 0) := by
    intro n hn
    rw [inner D n (mem_range.mp hn)]
    split_ifs with h0
    · subst h0; ring
    · ring
  rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, sum_ite_eq' (range D) 0 (fun _ => p.coeff 0)]
  have hD : 0 ∈ range D := mem_range.mpr (by omega)
  rw [if_pos hD, coeff_zero_eq_eval_zero]


noncomputable def v (j : ℕ) : ℚ := (fubini j - (-1) ^ j) / 2

theorem S_sub (D : ℕ) (p q : ℚ[X]) : S D (p - q) = S D p - S D q := by
  unfold S; simp [sub_mul, sum_sub_distrib]

theorem S_add (D : ℕ) (p q : ℚ[X]) : S D (p + q) = S D p + S D q := by
  unfold S; simp [add_mul, sum_add_distrib]

theorem v_sum (D : ℕ) (p : ℚ[X]) (hp : p.natDegree < D) :
    ∑ j ∈ range D, p.coeff j * v j = (S D p - p.eval (-1)) / 2 := by
  rw [eval_eq_sum_range' hp, S, ← sum_sub_distrib, sum_div]
  apply sum_congr rfl
  intro j _
  unfold v; ring

theorem natDegree_bernoulli_le (n : ℕ) : (Polynomial.bernoulli n).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_bernoulli, if_neg]
  exact not_le.mpr (by exact_mod_cast hi)

noncomputable def Q (m : ℕ) : ℚ[X] :=
  C ((m + 1 : ℚ)⁻¹) * ((Polynomial.bernoulli (m + 1)).comp (1 + X) - C ((Polynomial.bernoulli (m + 1)).eval 1))

theorem Q_natDegree (m : ℕ) : (Q m).natDegree ≤ m + 1 := by
  unfold Q
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_sub_le _ _).trans ?_
  rw [natDegree_C]
  refine max_le ?_ (Nat.zero_le _)
  refine natDegree_comp_le.trans ?_
  have h1 : (1 + X : ℚ[X]).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans ?_
    simp
  calc (Polynomial.bernoulli (m + 1)).natDegree * (1 + X : ℚ[X]).natDegree ≤ (m + 1) * 1 :=
        Nat.mul_le_mul (natDegree_bernoulli_le _) h1
    _ = m + 1 := by ring

theorem Q_eval (m : ℕ) (x : ℚ) :
    (Q m).eval x = (m + 1 : ℚ)⁻¹ * ((Polynomial.bernoulli (m + 1)).eval (1 + x) - (Polynomial.bernoulli (m + 1)).eval 1) := by
  simp [Q, eval_comp]

theorem Q_comp (m : ℕ) : (Q m).comp (X + 1) = Q m + (1 + X) ^ m := by
  apply Polynomial.funext
  intro x
  rw [eval_comp]
  simp only [eval_add, eval_X, eval_one, eval_pow]
  rw [Q_eval, Q_eval]
  have h := Polynomial.bernoulli_eval_one_add (m + 1) (1 + x)
  rw [show 1 + (x + 1) = 1 + (1 + x) by ring, h]
  have : (m + 1 : ℚ) ≠ 0 := by positivity
  push_cast
  try simp only [Nat.add_sub_cancel]
  field_simp
  ring

theorem diff_eq (m : ℕ) : difference m = Q m - (1 + X) ^ m := rfl

theorem L_diff (D m : ℕ) (hm : m + 1 < D) :
    ∑ j ∈ range D, (difference m).coeff j * v j = if m = 0 then 1 else 0 := by
  have hQ : (Q m).natDegree < D := lt_of_le_of_lt (Q_natDegree m) hm
  have hP : ((1 + X : ℚ[X]) ^ m).natDegree < D := by
    refine lt_of_le_of_lt natDegree_pow_le ?_
    have h1 : (1 + X : ℚ[X]).natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans ?_
      simp
    nlinarith
  have hd : (difference m).natDegree < D := by
    rw [diff_eq]; exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hQ hP)
  rw [v_sum D _ hd, diff_eq, S_sub]
  have hs := shift D (Q m) hQ
  rw [Q_comp, S_add] at hs
  have h0 : (Q m).eval 0 = 0 := by rw [Q_eval]; simp
  have hm1 : (Q m).eval (-1) = - (0 : ℚ) ^ m := by
    rw [Q_eval]
    have h := Polynomial.bernoulli_eval_one_add (m + 1) 0
    rw [add_zero] at h
    rw [show (1 : ℚ) + -1 = 0 by ring, h]
    have : (m + 1 : ℚ) ≠ 0 := by positivity
    push_cast
    try simp only [Nat.add_sub_cancel]
    field_simp
    ring
  rw [eval_sub, hm1, eval_pow]
  simp only [eval_add, eval_one, eval_X, show (1 : ℚ) + -1 = 0 by ring]
  rw [h0] at hs
  split_ifs with h
  · subst h; simp at hs ⊢; linarith
  · rw [zero_pow h]; linarith


theorem fub_zero : fubini 0 = 1 := by
  have h := fub_rec 0
  simp at h; linarith

theorem diff_natDegree (m : ℕ) : (difference m).natDegree ≤ m + 1 := by
  rw [diff_eq]
  refine (natDegree_sub_le _ _).trans (max_le (Q_natDegree m) ?_)
  refine natDegree_pow_le.trans ?_
  have h1 : (1 + X : ℚ[X]).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans ?_
    simp
  nlinarith

theorem row_natDegree (i : ℕ) : (row i).natDegree ≤ i := by
  cases i with
  | zero => simp [row]
  | succ m => exact diff_natDegree m

theorem diag (i : ℕ) : (row i).coeff i ≠ 0 := by
  cases i with
  | zero => simp [row]
  | succ m =>
    simp only [row, diff_eq, Q, coeff_sub, coeff_C_mul]
    rw [Polynomial.bernoulli_comp_one_add_X, coeff_add, coeff_bernoulli, coeff_C,
      add_comm (1 : ℚ[X]) X, coeff_X_add_one_pow, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
    rw [coeff_smul, coeff_X_pow]
    simp
    positivity

theorem solution_aux (N : ℕ) (i : Fin (N + 2)) :
    ((coefficientMatrix N)⁻¹) i 1 = v i.val := by
  set Mx := coefficientMatrix N with hMx
  have hrow : Matrix.mulVec Mx (fun j : Fin (N + 2) => v j.val) = Pi.single (1 : Fin (N + 2)) (1 : ℚ) := by
    funext k
    simp only [Matrix.mulVec, dotProduct, hMx, coefficientMatrix]
    rw [Fin.sum_univ_eq_sum_range (fun j => (row k.val).coeff j * v j) (N + 2)]
    rcases k with ⟨k, hk⟩
    cases k with
    | zero =>
      have h1 : (⟨0, hk⟩ : Fin (N + 2)) ≠ 1 := by
        intro h; have := congrArg Fin.val h; simp at this
      rw [Pi.single_eq_of_ne h1]
      simp only [row, coeff_one]
      rw [sum_eq_single 0]
      · simp [v, fub_zero]
      · intro b _ hb; simp [hb]
      · intro h; simp at h
    | succ m =>
      simp only [row]
      rw [L_diff (N + 2) m hk]
      by_cases hm : m = 0
      · subst hm
        have : (⟨0 + 1, hk⟩ : Fin (N + 2)) = 1 := by
          ext; simp [Fin.val_one]
        rw [this]; simp
      · have h1 : (⟨m + 1, hk⟩ : Fin (N + 2)) ≠ 1 := by
          intro h; have := congrArg Fin.val h; simp [Fin.val_one] at this; omega
        rw [Pi.single_eq_of_ne h1, if_neg hm]
  have hdet : IsUnit Mx.det := by
    rw [Matrix.det_of_isLowerTriangular]
    · apply IsUnit.mk0
      rw [prod_ne_zero_iff]
      intro j _
      exact diag j.val
    · intro a b hab
      simp only [hMx, coefficientMatrix]
      apply coeff_eq_zero_of_natDegree_lt
      have : a.val < b.val := hab
      exact lt_of_le_of_lt (row_natDegree a.val) this
  have := congrArg (fun w => Matrix.mulVec Mx⁻¹ w) hrow
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
    Matrix.mulVec_single_one] at this
  have := congrFun this i
  simpa [Matrix.col] using this.symm

end OMA.X_oeis_a089677

theorem OMA.solution : type_of% @OMA.S_oeis_a089677.main := by
  intro N i
  rw [OMA.X_oeis_a089677.solution_aux]
  have hv : 0 ≤ OMA.X_oeis_a089677.v i.val := by
    unfold OMA.X_oeis_a089677.v
    have h1 := OMA.X_oeis_a089677.fub_pos i.val
    rcases neg_one_pow_eq_or ℚ i.val with h | h <;> rw [h] <;> linarith
  rw [abs_of_nonneg hv]
  rfl
