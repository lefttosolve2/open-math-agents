import OMAStatements.S_mo_397906

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397906.main) := by
  intro hmain
  let mkX : (g : ℕ × ℕ → ℝ) → (C : ℝ) → (∀ p, ‖g p‖ ≤ C) → lp (fun _ : ℕ × ℕ => ℝ) ⊤ :=
    fun g C hC => ⟨g, memℓp_infty ⟨C, by rintro _ ⟨p, rfl⟩; exact hC p⟩⟩
  have mkX_apply : ∀ g C hC p, mkX g C hC p = g p := fun _ _ _ _ => rfl
  let Tf : lp (fun _ : ℕ × ℕ => ℝ) ⊤ → ℕ × ℕ → ℝ := fun x p =>
    match p.1 with
    | 0 => x (1, p.2) / ((p.2 : ℝ) + 1) ^ 2
    | k + 1 => x (k + 2, p.2)
  have hTf : ∀ x p, ‖Tf x p‖ ≤ ‖x‖ := by
    intro x ⟨i, j⟩
    cases i with
    | zero =>
      dsimp only [Tf]
      have h1 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((j : ℝ) + 1) ^ 2)]
      exact (div_le_self (abs_nonneg _) h1).trans
        (by simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero x (1, j))
    | succ k =>
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero x (k + 2, j)
  let Tlin : lp (fun _ : ℕ × ℕ => ℝ) ⊤ →ₗ[ℝ] lp (fun _ : ℕ × ℕ => ℝ) ⊤ :=
    { toFun := fun x => mkX (Tf x) ‖x‖ (hTf x)
      map_add' := fun x y => by
        apply lp.ext
        funext ⟨i, j⟩
        cases i with
        | zero => simp [mkX_apply, Tf, add_div]
        | succ _ => simp [mkX_apply, Tf]
      map_smul' := fun c x => by
        apply lp.ext
        funext ⟨i, j⟩
        cases i with
        | zero => simp [lp.coeFn_smul, mkX_apply, Tf, mul_div_assoc]
        | succ _ => simp [lp.coeFn_smul, mkX_apply, Tf] }
  let T : lp (fun _ : ℕ × ℕ => ℝ) ⊤ →L[ℝ] lp (fun _ : ℕ × ℕ => ℝ) ⊤ :=
    Tlin.mkContinuous 1 fun x => by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg x) (hTf x)
  have hrange : Set.range ⇑(T ^ 1) = Set.range ⇑(T ^ (1 + 1)) := by
    ext y
    simp only [pow_succ, ContinuousLinearMap.mul_def, Set.mem_range,
      ContinuousLinearMap.comp_apply]
    constructor
    · rintro ⟨x, rfl⟩
      let sx : lp (fun _ : ℕ × ℕ => ℝ) ⊤ :=
        mkX (fun p => match p.1 with | 0 => 0 | k + 1 => x (k, p.2)) ‖x‖ (by
          rintro ⟨i, j⟩
          cases i with
          | zero => simp
          | succ k => exact lp.norm_apply_le_norm ENNReal.top_ne_zero x (k, j))
      refine ⟨sx, ?_⟩
      apply lp.ext
      funext ⟨i, j⟩
      cases i <;> rfl
    · rintro ⟨x, rfl⟩
      exact ⟨T x, rfl⟩
  have hclosed : IsClosed (Set.range ⇑T) := by
    simpa only [pow_one] using hmain (lp (fun _ : ℕ × ℕ => ℝ) ⊤) T 1 le_rfl hrange
  let w : lp (fun _ : ℕ × ℕ => ℝ) ⊤ :=
    mkX (fun p => match p.1 with | 0 => 1 / ((p.2 : ℝ) + 1) | _ + 1 => 0) 1 (by
      rintro ⟨i, j⟩
      cases i with
      | zero =>
        have h1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact div_le_self zero_le_one h1
      | succ _ => simp)
  have hw_cl : w ∈ closure (Set.range ⇑T) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    let xN : lp (fun _ : ℕ × ℕ => ℝ) ⊤ :=
      mkX (fun p => if p.1 = 1 ∧ p.2 < N then (p.2 : ℝ) + 1 else 0) (N : ℝ) (by
        rintro ⟨_, j⟩
        split_ifs with h
        · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact_mod_cast Nat.succ_le_of_lt h.2
        · simp)
    refine ⟨T xN, ⟨xN, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hle : ‖w - T xN‖ ≤ 1 / ((N : ℝ) + 1) := by
      refine lp.norm_le_of_forall_le (by positivity) fun ⟨i, j⟩ => ?_
      rw [lp.coeFn_sub, Pi.sub_apply]
      cases i with
      | zero =>
        change ‖1 / ((j : ℝ) + 1) - (if (1 : ℕ) = 1 ∧ j < N then (j : ℝ) + 1 else 0) /
          ((j : ℝ) + 1) ^ 2‖ ≤ 1 / ((N : ℝ) + 1)
        by_cases hj : j < N
        · have hzero : 1 / ((j : ℝ) + 1) - ((j : ℝ) + 1) / ((j : ℝ) + 1) ^ 2 = 0 := by
            rw [sq, ← div_div, div_self (by positivity), sub_self]
          rw [if_pos ⟨rfl, hj⟩, hzero, norm_zero]
          positivity
        · have hge : (N : ℝ) + 1 ≤ (j : ℝ) + 1 := by
            exact_mod_cast Nat.add_le_add_right (Nat.le_of_not_lt hj) 1
          have hnot : ¬ ((1 : ℕ) = 1 ∧ j < N) := fun h => hj h.2
          rw [if_neg hnot, zero_div, sub_zero, Real.norm_eq_abs,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1))]
          exact one_div_le_one_div_of_le (by positivity) hge
      | succ k =>
        change ‖(0 : ℝ) - (if k + 2 = 1 ∧ j < N then (j : ℝ) + 1 else 0)‖ ≤ 1 / ((N : ℝ) + 1)
        have hne : ¬ (k + 2 = 1 ∧ j < N) := by omega
        rw [if_neg hne, sub_zero, norm_zero]
        positivity
    have hlt : 1 / ((N : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      nlinarith
    exact hle.trans_lt hlt
  rw [hclosed.closure_eq] at hw_cl
  obtain ⟨x, hx⟩ := hw_cl
  obtain ⟨j, hj⟩ := exists_nat_gt ‖x‖
  have hxj : x (1, j) / ((j : ℝ) + 1) ^ 2 = 1 / ((j : ℝ) + 1) :=
    congrArg (fun v : lp (fun _ : ℕ × ℕ => ℝ) ⊤ => v (0, j)) hx
  have hne : ((j : ℝ) + 1) ≠ 0 := by positivity
  have hval : x (1, j) = (j : ℝ) + 1 := by
    calc x (1, j)
        = x (1, j) / ((j : ℝ) + 1) ^ 2 * ((j : ℝ) + 1) ^ 2 :=
            (div_mul_cancel₀ _ (pow_ne_zero 2 hne)).symm
      _ = 1 / ((j : ℝ) + 1) * ((j : ℝ) + 1) ^ 2 := by rw [hxj]
      _ = 1 / ((j : ℝ) + 1) * ((j : ℝ) + 1) * ((j : ℝ) + 1) := by rw [sq, ← mul_assoc]
      _ = (j : ℝ) + 1 := by rw [one_div_mul_cancel hne, one_mul]
  have hle : ‖x (1, j)‖ ≤ ‖x‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero x (1, j)
  rw [hval, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hle
  linarith
