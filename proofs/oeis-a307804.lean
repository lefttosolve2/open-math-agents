import OMAStatements.S_oeis_a307804

-- Problem: A307804: Triangle T(n,k) read by rows: number of labeled 2-regular digraphs (multiple arcs and loops allowed) on n nodes with k components.
-- Upstream: formal-conjectures statements/oeis-a307804.lean:0 (declaration OMA.S_oeis_a307804.main)
-- Credit: @WillHWThompson (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a307804 PowerSeries Finset

variable (b : ℕ → ℚ)

theorem factorial_ne (n : ℕ) : (n.factorial : ℚ) ≠ 0 := by positivity

theorem ec_egf (a : ℕ → ℚ) (n : ℕ) : ec (egf a) n = a n := by
  simp only [ec, egf, coeff_mk]
  field_simp [factorial_ne]

theorem F_zero : constantCoeff (F b) = 0 := by
  simp [F, egf]

theorem ec_F (n : ℕ) : ec (F b) n = if n = 0 then 0 else b n := ec_egf _ _

theorem ec_ext {P Q : S} (h : ∀ n, ec P n = ec Q n) : P = Q :=
  PowerSeries.ext fun n => mul_left_cancel₀ (factorial_ne n) (h n)

theorem ec_deriv (P : S) (n : ℕ) : ec (derivative ℚ P) n = ec P (n+1) := by
  simp only [ec, coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

theorem ec_dF (n : ℕ) : ec (derivative ℚ (F b)) n = b (n+1) := by
  rw [ec_deriv, ec_F, if_neg (by omega)]

theorem ec_mul (P Q : S) (n : ℕ) :
    ec (P * Q) n = ∑ i ∈ range (n+1), (n.choose i : ℚ) * ec P i * ec Q (n-i) := by
  simp only [ec, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he : (n.choose i : ℚ) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [← he]
  ring

theorem ec_Xd (P : S) (n : ℕ) : ec (X * derivative ℚ P) n = n * ec P n := by
  cases n with
  | zero => simp [ec, coeff_zero_X_mul]
  | succ n =>
    simp only [ec, coeff_succ_X_mul, coeff_derivative, Nat.cast_succ]
    ring

theorem pow_vanish {n k : ℕ} (h : n < k) : coeff n (F b ^ k) = 0 := by
  obtain ⟨Q, hQ⟩ := X_dvd_iff.mpr (F_zero b)
  rw [hQ, mul_pow, coeff_X_pow_mul', if_neg (by omega)]

theorem ec_col_zero {n k : ℕ} (h : n < k) : ec (col b k) n = 0 := by
  simp [ec, col, coeff_C_mul, pow_vanish b h]

theorem fac_step (k : ℕ) :
    ((k.factorial : ℚ)⁻¹) = (((k+1).factorial : ℚ)⁻¹) * (k+1 : ℚ) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

theorem scale_step (k : ℕ) :
    C (R := ℚ) ((k.factorial : ℚ)⁻¹) =
      C (((k+1).factorial : ℚ)⁻¹) * ((k:S) + 1) := by
  rw [fac_step k, map_mul]
  simp

theorem dcol (k : ℕ) :
    derivative ℚ (col b (k+1)) = derivative ℚ (F b) * col b k := by
  simp only [col, Derivation.leibniz, derivative_C, smul_eq_mul, mul_zero, add_zero,
    derivative_pow, Nat.add_sub_cancel, Nat.cast_succ]
  rw [scale_step k]
  ring

theorem col_step (k : ℕ) :
    C ((k:ℚ)+1) * col b (k+1) = F b * col b k := by
  simp only [col, pow_succ, scale_step k, map_add, map_natCast, map_one]
  ring

theorem bridge (n k : ℕ) : ec (col b k) n = table b n k := by
  induction k generalizing n with
  | zero =>
    cases n with
    | zero => rw [table]; simp [ec, col]
    | succ n => rw [table]; simp [ec, col, coeff_one]
  | succ k ih =>
    cases n with
    | zero => rw [ec_col_zero b (by omega), table]; simp
    | succ n =>
      rw [← ec_deriv, dcol, ec_mul, table]
      simp only [ec_dF, ih]

theorem above {n k : ℕ} (h : n < k) : table b n k = 0 := by
  rw [← bridge, ec_col_zero b h]

theorem diag (hb : b 1 = 1) (n : ℕ) : table b n n = 1 := by
  induction n with
  | zero => rw [table]; simp
  | succ n ih =>
    rw [table, Finset.sum_eq_single 0]
    · simp [hb, ih]
    · intro i hi hne
      have hi' := mem_range.mp hi
      rw [above b (by omega)]
      ring
    · simp

theorem aux_zero : aux b 0 = 0 := by
  rw [aux]; simp

theorem aux_sum (hb : b 1 = 1) (n : ℕ) :
    (∑ j ∈ range (n+1), ((n+1).choose (j+1) : ℚ) * b (n-j+1) * aux b j) =
      (n:ℚ) * b (n+1) := by
  by_cases hn : n = 0
  · subst n; simp [aux_zero]
  let f (j : ℕ) := ((n+1).choose (j+1) : ℚ) * b (n-j+1) * aux b j
  have hs : ∑ j ∈ Icc 1 (n-1), f j = ∑ j ∈ range n, f j := by
    apply Finset.sum_subset
    · intro j hj
      have := mem_Icc.mp hj
      exact mem_range.mpr (by omega)
    · intro j hj hj'
      have h := mem_range.mp hj
      have : j = 0 := by
        by_contra hne
        exact hj' (mem_Icc.mpr ⟨by omega, by omega⟩)
      simp [this, f, aux_zero]
  have ha : aux b n = (n:ℚ) * b (n+1) - ∑ j ∈ Icc 1 (n-1), f j := by
    rw [aux, if_neg hn]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have := mem_Icc.mp hj
    simp [f, show j < n by omega]
  rw [hs] at ha
  change (∑ j ∈ range (n+1), f j) = _
  rw [Finset.sum_range_succ]
  have hf : f n = aux b n := by simp [f, hb]
  rw [hf]
  linarith

noncomputable def auxSeries : S := egf (fun i => aux b (i-1))

theorem ec_aux (i : ℕ) : ec (auxSeries b) i = aux b (i-1) := ec_egf _ _

theorem ec_sub (P Q : S) (n : ℕ) : ec (P-Q) n = ec P n - ec Q n := by
  simp [ec, mul_sub]

theorem ec_scalar (c : ℚ) (P : S) (n : ℕ) : ec (C c * P) n = c * ec P n := by
  simp only [ec, coeff_C_mul]
  ring

theorem aux_identity (hb : b 1 = 1) :
    auxSeries b * derivative ℚ (F b) = X * derivative ℚ (F b) - F b := by
  apply ec_ext
  intro m
  rw [ec_mul, ec_sub, ec_Xd, ec_F]
  simp only [ec_aux, ec_dF]
  cases m with
  | zero => simp [aux_zero]
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.zero_sub, aux_zero,
      mul_zero, zero_mul, add_zero, Nat.succ_ne_zero, if_false, Nat.cast_succ]
    calc
      _ = ∑ j ∈ range (n+1), ((n+1).choose (j+1) : ℚ) * b (n-j+1) * aux b j := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by rw [aux_sum b hb]; ring

theorem column_identity (hb : b 1 = 1) (k : ℕ) :
    X * derivative ℚ (col b (k+1)) - C ((k:ℚ)+1) * col b (k+1) =
      auxSeries b * derivative ℚ (col b (k+1)) := by
  rw [dcol, col_step, ← mul_assoc (auxSeries b), aux_identity b hb]
  ring

theorem column_recurrence (hb : b 1 = 1) (n k : ℕ) (hk : 0 < k) (hkn : k < n) :
    table b n k = (∑ j ∈ Icc 2 (n-k+1),
      aux b (j-1) * (n.choose j : ℚ) * table b (n-j+1) k) / ((n:ℚ)-k) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have he : ec _ n = ec _ n := congrArg (ec · n) (column_identity b hb k)
  rw [ec_sub, ec_Xd, ec_scalar, ec_mul] at he
  simp only [ec_aux, ec_deriv, bridge] at he
  rw [eq_div_iff (sub_ne_zero.2 (by norm_cast; omega))]
  simp only [mul_comm (aux b _)]
  convert he using 1
  · push_cast
    ring
  · apply sum_subset (fun j hj => by simp at hj ⊢; omega) fun j hj' hj => ?_
    simp at hj hj'
    rcases lt_or_ge j 2 with h | h
    · simp [show j - 1 = 0 by omega, aux_zero]
    · simp [above b (show n - j + 1 < k + 1 by omega)]

theorem graph_one : connectedCount 1 = 1 := by
  classical
  rw [connectedCount, if_neg one_ne_zero, Nat.cast_eq_one, card_eq_one]
  refine ⟨fun _ _ => 2, ?_⟩
  ext G
  have : Connected G := fun A h h' => (h' h.eq_univ).elim
  simp [Regular, this, funext_iff, Fin.forall_fin_one, Fin.ext_iff]

theorem graph_bridge (n k : ℕ) : graphEntry n k = table connectedCount n k := bridge _ _ _

theorem can_subst : HasSubst (F b) :=
  HasSubst.of_constantCoeff_zero' (F_zero b)

theorem rate_identity (hb : b 1 = 1) :
    subst (F b) (rate b hb) = derivative ℚ (F b) := by
  unfold rate
  rw [subst_comp_subst_apply (HasSubst.substInvOfIsUnit _ _) (can_subst b),
    subst_substInvOfIsUnit_left _ (F_zero b), X_subst]

theorem production_coeff (hb : b 1 = 1) (n k : ℕ) :
    coeff n (derivative ℚ (F b) * F b ^ k) = ∑ j ∈ Icc k n,
      coeff (j-k) (rate b hb) * coeff n (F b ^ j) := by
  classical
  let R := rate b hb
  have he : subst (F b) (R * (X : S)^k) = derivative ℚ (F b) * F b ^ k := by
    rw [subst_mul (can_subst b), subst_pow (can_subst b), subst_X (can_subst b)]
    rw [show subst (F b) R = _ from rate_identity b hb]
  let t (j : ℕ) := coeff j (R * (X : S)^k) * coeff n (F b ^ j)
  have hs : Function.support t ⊆ (Icc k n : Finset ℕ) := by
    intro j hj
    change t j ≠ 0 at hj
    by_cases h : k ≤ j
    · by_cases h' : j ≤ n
      · exact mem_Icc.mpr ⟨h, h'⟩
      · exact (hj (by simp [t, pow_vanish b (Nat.lt_of_not_ge h')])).elim
    · exact (hj (by simp [t, coeff_mul_X_pow', h])).elim
  rw [← he, coeff_subst' (can_subst b)]
  simp only [smul_eq_mul]
  change (∑ᶠ j, t j) = _
  rw [finsum_eq_sum_of_support_subset t hs]
  apply Finset.sum_congr rfl
  intro j hj
  simp [t, R, coeff_mul_X_pow', (mem_Icc.mp hj).1]

theorem production (hb : b 1 = 1) (n k : ℕ) :
    table b (n+1) (k+1) = ∑ j ∈ Icc k n,
      (j.choose k:ℚ) * inverseEuler b hb (j-k) * table b n j := by
  rw [← bridge b (n+1) (k+1), ← ec_deriv, dcol]
  change ec (derivative ℚ (F b) * (C _ * F b ^ k)) n = _
  rw [mul_left_comm, ec_scalar]
  simp only [ec, production_coeff b hb, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hkj := (mem_Icc.mp hj).1
  have hch : (j.choose k : ℚ) * k.factorial * (j-k).factorial = j.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkj
  have hr : (k.factorial:ℚ)⁻¹ = (j.choose k:ℚ) * ((j-k).factorial:ℚ) * (j.factorial:ℚ)⁻¹ := by
    field_simp [factorial_ne]
    linear_combination -hch
  rw [← bridge b n j]
  simp only [inverseEuler, ec, col, coeff_C_mul]
  rw [hr]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a307804.main := by
  refine ⟨fun b hb => ⟨diag b hb, column_recurrence b hb, production b hb⟩, graph_one, ?_⟩
  simp only [graph_bridge]
  exact ⟨diag _ graph_one, column_recurrence _ graph_one, production _ graph_one⟩
