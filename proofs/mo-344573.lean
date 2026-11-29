import OMAStatements.S_mo_344573

open OMA.S_mo_344573

private lemma sin_mul_sin_shift (x y : ℝ) :
    Real.sin x * Real.sin y =
      (1 / 2 : ℝ) * (Real.sin (x + y - Real.pi / 2) - Real.sin (x - y - Real.pi / 2)) := by
  have h1 : Real.sin (x + y - Real.pi / 2) = -Real.cos (x + y) := by
    rw [show x + y - Real.pi / 2 = -(Real.pi / 2 - (x + y)) by ring, Real.sin_neg,
      Real.sin_pi_div_two_sub]
  have h2 : Real.sin (x - y - Real.pi / 2) = -Real.cos (x - y) := by
    rw [show x - y - Real.pi / 2 = -(Real.pi / 2 - (x - y)) by ring, Real.sin_neg,
      Real.sin_pi_div_two_sub]
  rw [h1, h2, Real.cos_add, Real.cos_sub]
  ring

private def snocEquiv (n : ℕ) : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun σ := (Fin.init σ, σ (Fin.last n))
  left_inv p := by
    ext i
    · simp [Fin.init, Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  right_inv σ := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last]
    · intro j
      simp [Fin.init, Fin.snoc_castSucc]

theorem OMA.solution : type_of% @OMA.S_mo_344573.main := by
  intro n a
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    let f : (Fin (n + 1) → Bool) → ℝ := fun σ =>
      (∏ i : Fin (n + 1), (if σ i then (1 : ℝ) else -1)) *
        Real.sin (a 0 + ∑ i : Fin (n + 1), (if σ i then (1 : ℝ) else -1) * a (i.val + 1)
          + Real.pi * (1 - ((n + 1 + 1 : ℕ) : ℝ)) / 2)
    have hsum : ∑ σ : Fin (n + 1) → Bool, f σ =
        ∑ p : (Fin n → Bool) × Bool, f (Fin.snoc p.1 p.2) :=
      (Fintype.sum_equiv (snocEquiv n) (fun p => f (Fin.snoc p.1 p.2)) f (fun _ => rfl)).symm
    change (1 / 2 ^ n * ∑ σ : Fin n → Bool, _) * Real.sin (a (n + 1)) =
      1 / 2 ^ (n + 1) * ∑ σ : Fin (n + 1) → Bool, f σ
    rw [hsum, Fintype.sum_prod_type]
    have hstep : ∀ σ : Fin n → Bool,
        ((∏ i : Fin n, (if σ i then (1 : ℝ) else -1)) *
          Real.sin (a 0 + ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * a (i.val + 1)
            + Real.pi * (1 - ((n + 1 : ℕ) : ℝ)) / 2)) * Real.sin (a (n + 1)) =
        (1 / 2 : ℝ) * ∑ b : Bool, f (Fin.snoc σ b) := by
      intro σ
      rw [Fintype.sum_bool]
      dsimp only [f]
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last,
        Bool.false_eq_true, ite_true, ite_false, one_mul, neg_one_mul]
      set Θ : ℝ := a 0 + ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * a (i.val + 1) +
        Real.pi * (1 - ((n + 1 : ℕ) : ℝ)) / 2
      have harg1 : a 0 + ((∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * a (i.val + 1)) +
          a (n + 1)) + Real.pi * (1 - ((n + 1 + 1 : ℕ) : ℝ)) / 2 =
          Θ + a (n + 1) - Real.pi / 2 := by
        dsimp only [Θ]; push_cast; ring
      have harg2 : a 0 + ((∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * a (i.val + 1)) +
          -a (n + 1)) + Real.pi * (1 - ((n + 1 + 1 : ℕ) : ℝ)) / 2 =
          Θ - a (n + 1) - Real.pi / 2 := by
        dsimp only [Θ]; push_cast; ring
      rw [harg1, harg2, mul_assoc, sin_mul_sin_shift Θ (a (n + 1))]
      ring
    rw [mul_assoc, Finset.sum_mul]
    simp_rw [hstep, ← Finset.mul_sum]
    ring
