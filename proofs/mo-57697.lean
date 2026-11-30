import OMAStatements.S_mo_57697

open PowerSeries OMA.S_mo_57697
open scoped BigOperators

private def agree {R : Type*} [Semiring R] (n : ℕ) (a b : PowerSeries R) : Prop :=
  ∀ j < n, coeff j a = coeff j b

private theorem agree_mul {R : Type*} [Semiring R] {n : ℕ} {a b c d : PowerSeries R}
    (hab : agree n a b) (hcd : agree n c d) : agree n (a * c) (b * d) := by
  intro j hj
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro q hq
  have hs : q.1 + q.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  rw [hab _ (by omega), hcd _ (by omega)]

private theorem agree_eval {R : Type*} [Semiring R] {n : ℕ} {a b : PowerSeries R}
    (h : agree n a b) (Q : Polynomial (PowerSeries R)) : agree n (Q.eval a) (Q.eval b) := by
  have hpow (k : ℕ) : agree n (a^k) (b^k) := by
    induction k with
    | zero => simp [agree]
    | succ k ih => simpa only [pow_succ] using agree_mul ih h
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    intro j hj
    simp only [Polynomial.eval_add, map_add, hp j hj, hq j hj]
  | monomial k c =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact agree_mul (fun _ _ => rfl) (hpow k)

private theorem agree_square {R : Type*} [Semiring R] {n : ℕ} {a b : PowerSeries R}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) (h : agree n a b) :
    agree (n+1) (a^2) (b^2) := by
  intro j hj
  simp only [pow_two, coeff_mul]
  apply Finset.sum_congr rfl
  intro q hq
  have hs : q.1 + q.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  by_cases h₁ : q.1 = 0
  · simp [h₁, coeff_zero_eq_constantCoeff, ha, hb]
  by_cases h₂ : q.2 = 0
  · simp [h₂, coeff_zero_eq_constantCoeff, ha, hb]
  rw [h _ (by omega), h _ (by omega)]

private theorem agrees_rhs {R : Type*} [Semiring R] (P : PowerSeries R)
    (Q S : Polynomial (PowerSeries R)) {n : ℕ} {a b : PowerSeries R}
    (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) (h : agree n a b) :
    agree (n+1) (rhs P Q S a) (rhs P Q S b) := by
  have hx : agree (n+1) (X * Q.eval a) (X * Q.eval b) := by
    intro j hj
    cases j with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ j => simpa only [coeff_succ_X_mul] using agree_eval h Q j (by omega)
  have hs : agree (n+1) (a^2 * S.eval a) (b^2 * S.eval b) := by
    intro j hj
    rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro q hq
    have hq' : q.1 + q.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    by_cases h₁ : q.1 = 0
    · simp [h₁, coeff_zero_eq_constantCoeff, ha, hb]
    rw [agree_square ha hb h _ (by omega), agree_eval h S _ (by omega)]
  intro j hj
  simp only [rhs, map_add, hx _ hj, hs _ hj]

theorem OMA.solution : type_of% @OMA.S_mo_57697.main := by
  intro R _ P Q S hP
  let F := rhs P Q S
  let u : ℕ → PowerSeries R := fun n => F^[n] 0
  have hu (n : ℕ) : u (n+1) = F (u n) := Function.iterate_succ_apply' _ _ _
  have hconst (n : ℕ) : constantCoeff (u n) = 0 := by
    induction n with
    | zero => simp [u]
    | succ n ih => rw [hu]; simp [F, rhs, hP, ih]
  have hadj (n : ℕ) : agree n (u n) (u (n+1)) := by
    induction n with
    | zero => simp [agree]
    | succ n ih => rw [hu n, hu (n+1)]; exact agrees_rhs P Q S (hconst n) (hconst (n+1)) ih
  have hstable (j n : ℕ) (hj : j < n) : coeff j (u (j+1)) = coeff j (u n) := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : j < n
      · exact (ih h).trans (hadj n j h)
      · have : j = n := by omega
        subst n
        rfl
  let Y : PowerSeries R := PowerSeries.mk fun j => coeff j (u (j+1))
  have hYcoeff (j : ℕ) : coeff j Y = coeff j (u (j+1)) := coeff_mk _ _
  have hY : constantCoeff Y = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hYcoeff,
      coeff_zero_eq_constantCoeff_apply, hconst]
  have hfix : Y = F Y := by
    ext j
    have ha : agree j Y (u j) := fun k hk => (hYcoeff k).trans (hstable k j hk)
    rw [hYcoeff]
    exact (congrArg (coeff j) (hu j)).trans
      (agrees_rhs P Q S hY (hconst j) ha j (Nat.lt_succ_self j)).symm
  refine ⟨Y, ⟨hY, hfix⟩, fun Z ⟨hZ, hzf⟩ => ?_⟩
  have h (n : ℕ) : agree n Z Y := by
    induction n with
    | zero => simp [agree]
    | succ n ih =>
      have hs := agrees_rhs P Q S hZ hY ih
      change agree (n+1) (F Z) (F Y) at hs
      change Z = F Z at hzf
      rwa [← hzf, ← hfix] at hs
  exact PowerSeries.ext fun j => h (j+1) j (Nat.lt_succ_self j)
