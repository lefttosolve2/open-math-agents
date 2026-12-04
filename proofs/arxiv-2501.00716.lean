import OMAStatements.S_arxiv_2501_00716

open Polynomial OMA.S_arxiv_2501_00716

theorem hxi_succ_eq (n : ℕ) :
    hxi (n + 1) = X ^ 3 * derivative (hxi n) - X ^ 2 * derivative (hxi n) := by
  show X ^ 2 * (X - 1) * derivative (hxi n) = _
  ring

theorem hrec (n m : ℕ) : (hxi (n + 1)).coeff (m + 2) =
    (m : ℤ) * (hxi n).coeff m - ((m : ℤ) + 1) * (hxi n).coeff (m + 1) := by
  rw [hxi_succ_eq, coeff_sub, coeff_X_pow_mul', coeff_X_pow_mul']
  rcases m with _ | m
  · simp [coeff_derivative]
  · rw [if_pos (by omega), if_pos (by omega), coeff_derivative, coeff_derivative,
      show m + 1 + 2 - 3 + 1 = m + 1 by omega, show m + 1 + 2 - 2 + 1 = m + 1 + 1 by omega,
      show m + 1 + 2 - 3 = m by omega, show m + 1 + 2 - 2 = m + 1 by omega]
    push_cast
    ring

theorem h01 (n : ℕ) : (hxi (n + 1)).coeff 0 = 0 ∧ (hxi (n + 1)).coeff 1 = 0 := by
  rw [hxi_succ_eq]
  constructor <;> simp [coeff_X_pow_mul']

theorem hS (n : ℕ) (hn : 1 ≤ n) :
    (∀ m, 2 * n + 1 < m → (hxi n).coeff m = 0) ∧
    (hxi n).coeff (2 * n + 1) = ((2 * n - 1).doubleFactorial : ℤ) ∧
    3 * (hxi n).coeff (2 * n) = -((2 * n + 1).doubleFactorial : ℤ) ∧
    (hxi n).coeff (n + 1) = (-1) ^ n * (n.factorial : ℤ) ∧
    (∀ k ≤ n, (hxi n).coeff k = 0) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : hxi 1 = X ^ 3 - X ^ 2 := by
      show X ^ 2 * (X - 1) * derivative (X - 1) = _
      simp
      ring
    rw [h1]
    refine ⟨fun m hm => ?_, ?_, ?_, ?_, fun k hk => ?_⟩
    · rw [coeff_sub, coeff_X_pow, coeff_X_pow, if_neg (by omega), if_neg (by omega)]
      simp
    · simp [coeff_X_pow]
    · simp [coeff_X_pow]
    · simp [coeff_X_pow]
    · rw [coeff_sub, coeff_X_pow, coeff_X_pow, if_neg (by omega), if_neg (by omega)]
      simp
  | succ n hn ih =>
    obtain ⟨hv, htop, hsec, hmid, hlow⟩ := ih
    refine ⟨fun m hm => ?_, ?_, ?_, ?_, fun k hk => ?_⟩
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      rw [hrec, hv m' (by omega), hv (m' + 1) (by omega)]
      ring
    · rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, hrec, htop,
        hv (2 * n + 1 + 1) (by omega), show 2 * (n + 1) - 1 = (2 * n - 1) + 2 by omega,
        Nat.doubleFactorial_add_two]
      push_cast
      have hc : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by omega
      rw [hc]
      ring
    · rw [show 2 * (n + 1) = 2 * n + 2 by ring, hrec, show 2 * n + 2 + 1 = (2 * n + 1) + 2 by ring,
        Nat.doubleFactorial_add_two]
      have hdf : (2 * n + 1).doubleFactorial = (2 * n + 1) * (2 * n - 1).doubleFactorial := by
        rw [show 2 * n + 1 = (2 * n - 1) + 2 by omega, Nat.doubleFactorial_add_two]
      rw [htop]
      have hd' : ((2 * n + 1).doubleFactorial : ℤ) = (2 * (n : ℤ) + 1) * ((2 * n - 1).doubleFactorial : ℤ) := by
        rw [hdf]
        push_cast
        ring
      push_cast
      rw [hd'] at hsec ⊢
      linear_combination (2 * (n : ℤ)) * hsec
    · rw [show n + 1 + 1 = n + 2 by ring, hrec, hlow n le_rfl, hmid, Nat.factorial_succ]
      push_cast
      ring
    · rcases k with _ | _ | k
      · exact (h01 n).1
      · exact (h01 n).2
      · rw [hrec, hlow k (by omega), hlow (k + 1) (by omega)]
        ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00716.main := by
  intro n hn
  obtain ⟨hv, htop, hsec, hmid, hlow⟩ := hS n hn
  refine ⟨?_, htop, hsec, hmid, hlow, ?_⟩
  · apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      exact hv m (by exact_mod_cast hm)
    · rw [htop]
      exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  · intro h2
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hmid' := (hS n' (by omega)).2.2.2.1
    rw [show n' + 1 + 2 = (n' + 1) + 2 by ring, hrec, hmid', Nat.add_sub_cancel,
      Nat.factorial_succ]
    rw [show n' + 1 + 1 = n' + 2 by ring]
    push_cast
    ring
