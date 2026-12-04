import OMAStatements.S_mo_202036

namespace OMA.X_mo_202036

open OMA.S_mo_202036 Polynomial

noncomputable def g : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => X
  | n + 2 => X * g (n + 1) - g n

theorem P_zero : P 0 = 1 := rfl

theorem P_one : P 1 = X + 2 := by
  show (1 + X) * 1 + 1 = X + 2
  ring

theorem w1 (n : ℕ) : (walks (n + 1)).1 = (1 + X) * (walks n).1 + (walks n).2 := rfl

theorem w2 (n : ℕ) : (walks (n + 1)).2 = X * (walks n).1 + (walks n).2 := rfl

theorem P_rec (n : ℕ) : P (n + 2) = (X + 2) * P (n + 1) - P n := by
  unfold P
  rw [w1 (n + 1), w2 n, w1 n]
  ring

theorem eval_P (n : ℕ) : (P n).eval 0 = n + 1 ∧ (P (n + 1)).eval 0 = n + 2 := by
  induction n with
  | zero => simp [P_zero, P_one]
  | succ k ih =>
    refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
    rw [P_rec, eval_sub, eval_mul, ih.1, ih.2]
    simp
    ring

theorem comp_P (n : ℕ) : P n = (g n).comp (P 1) ∧ P (n + 1) = (g (n + 1)).comp (P 1) := by
  induction n with
  | zero => simp [g, P_zero]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [P_rec, ih.1, ih.2]
    show _ = (X * g (k + 1) - g k).comp (P 1)
    rw [sub_comp, mul_comp, X_comp, P_one]

theorem cassini (n : ℕ) : P n * P (n + 2) = P (n + 1) ^ 2 - 1 := by
  induction n with
  | zero => rw [P_rec, P_zero, P_one]; ring
  | succ k ih =>
    have hc : P (k + 1 + 1) = (X + 2) * P (k + 1) - P k := P_rec k
    have ih' : P k * P (k + 1 + 1) = P (k + 1) ^ 2 - 1 := ih
    rw [P_rec (k + 1)]
    linear_combination ih' + (-(P (k + 1 + 1))) * hc

end OMA.X_mo_202036

open OMA.S_mo_202036 OMA.X_mo_202036 in
theorem OMA.solution : type_of% @OMA.S_mo_202036.main := by
  refine ⟨P_zero, P_one, fun n => ⟨?_, ⟨g n, (comp_P n).1⟩, cassini n⟩, ?_⟩
  · intro h
    have := (eval_P n).1
    rw [h, Polynomial.eval_zero] at this
    have h2 : ((n + 1 : ℕ) : ℤ) = 0 := by push_cast; linarith
    omega
  · rintro ⟨r, hr⟩
    have := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℤ))) hr
    simp at this
