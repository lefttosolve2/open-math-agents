import OMAStatements.S_mo_306159

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306159.main) := by
  intro h
  let p : Fin 3 → ℝ := ![1, 0, 0]
  let X : Fin 3 → ℝ := fun i => i.val
  let Y : Fin 3 → ℝ := 0
  let H : Fin 3 → ℝ := ![0, 1, 0]
  have hp : ∀ i, 0 ≤ p i := by
    intro i
    fin_cases i <;> norm_num [p]
  have hX : Function.Injective X := by
    intro i j hij
    apply Fin.ext
    change (i.val : ℝ) = (j.val : ℝ) at hij
    exact_mod_cast hij
  obtain ⟨A, B, hab⟩ := h (Fin 3) p hp (by norm_num [p, Fin.sum_univ_succ])
    X Y H hX (by norm_num [p, X, Fin.sum_univ_succ])
    (by simp [Y]) (by norm_num [p, H, Fin.sum_univ_succ])
  have h1 := hab 1
  have h2 := hab 2
  change (1 : ℝ) = A * (↑(1 : ℕ) : ℝ) + B * 0 at h1
  change (0 : ℝ) = A * (↑(2 : ℕ) : ℝ) + B * 0 at h2
  norm_num only [Nat.cast_one, Nat.cast_ofNat, mul_zero, add_zero] at h1 h2
  linarith
