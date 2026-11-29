import OMAStatements.S_oeis_a195204

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a195204_Proof

open PowerSeries OMA.S_oeis_a195204

private noncomputable def F (x : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => P n x

private noncomputable def A : ℕ → ℚ → PowerSeries ℚ
  | 0, x => F x
  | k + 1, x => A k (x + 1) - A k x

private noncomputable def B (k : ℕ) (x : ℚ) : PowerSeries ℚ :=
  A k x + C (1 / 2 : ℚ) * A (k + 1) x

private def scale (k : ℕ) : ℚ := ((2 ^ k * k.factorial : ℕ) : ℚ)

private lemma scale_ne_zero (k : ℕ) : scale k ≠ 0 := by
  unfold scale
  positivity

private lemma scale_succ (k : ℕ) : scale (k + 1) = 2 * ((k + 1 : ℕ) : ℚ) * scale k := by
  unfold scale
  push_cast [pow_succ, Nat.factorial_succ]
  ring

private lemma B_diff (k : ℕ) (x : ℚ) : B k (x + 1) - B k x = B (k + 1) x := by
  simp only [B, A]
  ring

private lemma A_zero_eq (x : ℚ) :
    A 0 x = 1 + C (2 * x) * X * B 0 x := by
  ext n
  cases n with
  | zero =>
    simp [A, F, P, mul_assoc]
  | succ n =>
    simp only [A, B, F, map_add, map_mul, coeff_one, coeff_mk, coeff_succ_X_mul,
      coeff_C_mul, mul_assoc, P, Nat.succ_ne_zero, ↓reduceIte, zero_add, map_sub]
    ring

private lemma A_succ_eq (k : ℕ) (x : ℚ) :
    A (k + 1) x =
      C (2 * ((k + 1 : ℕ) : ℚ)) * X * B k x +
      C (2 * (x + ((k + 1 : ℕ) : ℚ))) * X * B (k + 1) x := by
  induction k generalizing x with
  | zero =>
    have h1 : A 1 x = A 0 (x + 1) - A 0 x := rfl
    rw [h1, A_zero_eq (x + 1), A_zero_eq x]
    have hB : B 0 (x + 1) = B 0 x + B 1 x := by
      have := B_diff 0 x
      linear_combination this
    rw [hB]
    have hC : C (2 * (x + 1)) = C (2 * x) + C 2 := by
      rw [← map_add]; congr 1; ring
    simp only [zero_add, Nat.cast_one, mul_one]
    rw [hC]
    ring
  | succ k ih =>
    have h1 : A (k + 2) x = A (k + 1) (x + 1) - A (k + 1) x := rfl
    rw [h1, ih (x + 1), ih x]
    have hBk : B k (x + 1) = B k x + B (k + 1) x := by
      have := B_diff k x
      linear_combination this
    have hBk1 : B (k + 1) (x + 1) = B (k + 1) x + B (k + 2) x := by
      have := B_diff (k + 1) x
      linear_combination this
    rw [hBk, hBk1]
    have hC1 : C (2 * (x + 1 + ((k + 1 : ℕ) : ℚ))) =
        C (2 * (x + ((k + 1 : ℕ) : ℚ))) + C 2 := by
      rw [← map_add]; congr 1; ring
    have hC2 : C (2 * ((k + 1 + 1 : ℕ) : ℚ)) =
        C (2 * ((k + 1 : ℕ) : ℚ)) + C 2 := by
      rw [← map_add]; congr 1; push_cast; ring
    have hC3 : C (2 * (x + ((k + 1 + 1 : ℕ) : ℚ))) =
        C (2 * (x + 1 + ((k + 1 : ℕ) : ℚ))) := by
      congr 1; push_cast; ring
    rw [hC3, hC2, hC1]
    ring

private lemma coeff_A_eq_zero_of_lt : ∀ n k x, n < k → coeff n (A k x) = 0 := by
  intro n
  induction n with
  | zero =>
    intro k x hk
    cases k with
    | zero => omega
    | succ k =>
      rw [A_succ_eq]
      simp [mul_assoc]
  | succ n ih =>
    intro k x hk
    cases k with
    | zero => omega
    | succ k =>
      rw [A_succ_eq]
      have hBk : coeff n (B k x) = 0 := by
        simp [B, ih k x (by omega), ih (k + 1) x (by omega)]
      have hBk1 : coeff n (B (k + 1) x) = 0 := by
        simp [B, ih (k + 1) x (by omega), ih (k + 2) x (by omega)]
      rw [map_add, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul,
        coeff_succ_X_mul, coeff_succ_X_mul, hBk, hBk1]
      ring

private lemma coeff_B_eq_zero_of_lt {n k : ℕ} {x : ℚ} (h : n < k) :
    coeff n (B k x) = 0 := by
  simp [B, coeff_A_eq_zero_of_lt n k x h, coeff_A_eq_zero_of_lt n (k + 1) x (by omega)]

private lemma coeff_B_self (k : ℕ) (x : ℚ) : coeff k (B k x) = coeff k (A k x) := by
  simp [B, coeff_A_eq_zero_of_lt k (k + 1) x (Nat.lt_succ_self k)]

private lemma coeff_A_self (k : ℕ) (x : ℚ) : coeff k (A k x) = scale k := by
  induction k generalizing x with
  | zero =>
    simp [A, F, P, scale]
  | succ k ih =>
    rw [A_succ_eq, map_add]
    have h1 : coeff (k + 1) (C (2 * ((k + 1 : ℕ) : ℚ)) * X * B k x) =
        2 * ((k + 1 : ℕ) : ℚ) * coeff k (B k x) := by
      rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul]
    have h2 : coeff (k + 1) (C (2 * (x + ((k + 1 : ℕ) : ℚ))) * X * B (k + 1) x) =
        2 * (x + ((k + 1 : ℕ) : ℚ)) * coeff k (B (k + 1) x) := by
      rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul]
    rw [h1, h2, coeff_B_eq_zero_of_lt (Nat.lt_succ_self k), mul_zero, add_zero,
      coeff_B_self, ih, scale_succ]

private noncomputable def As (k : ℕ) (x : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => coeff (n + k) (A k x) / scale k

private noncomputable def Bs (k : ℕ) (x : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => coeff (n + k) (B k x) / scale k

private lemma constantCoeff_As (k : ℕ) (x : ℚ) : constantCoeff (As k x) = 1 := by
  rw [As, constantCoeff_mk, zero_add, coeff_A_self,
    div_self (scale_ne_zero k)]

private lemma constantCoeff_Bs (k : ℕ) (x : ℚ) : constantCoeff (Bs k x) = 1 := by
  rw [Bs, constantCoeff_mk, zero_add, coeff_B_self, coeff_A_self,
    div_self (scale_ne_zero k)]

private lemma As_zero_eq_F (x : ℚ) : As 0 x = F x := by
  ext n
  simp [As, A, scale]

private lemma As_zero_rec (x : ℚ) :
    As 0 x = 1 + C (2 * x) * X * Bs 0 x := by
  have hB0 : Bs 0 x = B 0 x := by
    ext n; simp [Bs, scale]
  rw [As_zero_eq_F, hB0]
  exact A_zero_eq x

private lemma As_succ_rec (k : ℕ) (x : ℚ) :
    As (k + 1) x = Bs k x + C (2 * (x + ((k + 1 : ℕ) : ℚ))) * X * Bs (k + 1) x := by
  ext n
  have hL : coeff n (As (k + 1) x) = coeff (n + (k + 1)) (A (k + 1) x) / scale (k + 1) := by
    simp [As]
  rw [hL, A_succ_eq, map_add]
  have h1 : coeff (n + (k + 1)) (C (2 * ((k + 1 : ℕ) : ℚ)) * X * B k x) =
      2 * ((k + 1 : ℕ) : ℚ) * coeff (n + k) (B k x) := by
    rw [show n + (k + 1) = (n + k) + 1 by omega, mul_assoc, coeff_C_mul, coeff_succ_X_mul]
  have h2 : coeff (n + (k + 1)) (C (2 * (x + ((k + 1 : ℕ) : ℚ))) * X * B (k + 1) x) =
      2 * (x + ((k + 1 : ℕ) : ℚ)) * coeff (n + k) (B (k + 1) x) := by
    rw [show n + (k + 1) = (n + k) + 1 by omega, mul_assoc, coeff_C_mul, coeff_succ_X_mul]
  rw [h1, h2]
  have hs := scale_ne_zero k
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  cases n with
  | zero =>
    rw [zero_add, coeff_B_eq_zero_of_lt (Nat.lt_succ_self k), mul_zero, add_zero, scale_succ]
    simp only [map_add, Bs, coeff_mk, zero_add, mul_assoc, coeff_C_mul, coeff_zero_X_mul,
      mul_zero, add_zero]
    field_simp
  | succ n =>
    rw [show n + 1 + k = n + (k + 1) by omega]
    simp only [map_add, Bs, coeff_mk, mul_assoc, coeff_C_mul, coeff_succ_X_mul]
    rw [show n + (k + 1) = n + 1 + k by omega]
    rw [scale_succ]
    have hidx : n + 1 + k = n + (k + 1) := by omega
    rw [hidx]
    field_simp

private lemma Bs_rec (k : ℕ) (x : ℚ) :
    Bs k x = As k x + C (((k + 1 : ℕ) : ℚ)) * X * As (k + 1) x := by
  ext n
  have hL : coeff n (Bs k x) =
      (coeff (n + k) (A k x) + (1 / 2 : ℚ) * coeff (n + k) (A (k + 1) x)) / scale k := by
    simp [Bs, B]
  rw [hL]
  have hs := scale_ne_zero k
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  cases n with
  | zero =>
    rw [zero_add, coeff_A_eq_zero_of_lt k (k + 1) x (Nat.lt_succ_self k), mul_zero, add_zero]
    simp [As, mul_assoc]
  | succ n =>
    simp only [map_add, As, coeff_mk, mul_assoc, coeff_C_mul, coeff_succ_X_mul]
    rw [show n + 1 + k = n + (k + 1) by omega, scale_succ]
    field_simp

private lemma ps_mul_inv_cancel {f : PowerSeries ℚ} (hf : constantCoeff f = 1) :
    f * f⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel f (by rw [hf]; exact one_ne_zero)

private lemma ps_inv_mul_cancel {f : PowerSeries ℚ} (hf : constantCoeff f = 1) :
    f⁻¹ * f = 1 := by
  rw [mul_comm]
  exact ps_mul_inv_cancel hf

private lemma ps_inv_eq_of_mul_eq_one {u v : PowerSeries ℚ}
    (hu : constantCoeff u = 1) (huv : u * v = 1) : u⁻¹ = v := by
  calc u⁻¹ = u⁻¹ * (u * v) := by rw [huv, mul_one]
    _ = (u⁻¹ * u) * v := by rw [mul_assoc]
    _ = v := by rw [ps_inv_mul_cancel hu, one_mul]

private noncomputable def Q (x : ℚ) : ℕ → PowerSeries ℚ
  | 0 => 1
  | 1 => As 0 x
  | k + 2 =>
    if k % 2 = 0 then Bs (k / 2) x * (As (k / 2) x)⁻¹
    else As (k / 2 + 1) x * (Bs (k / 2) x)⁻¹

private lemma Q_even (x : ℚ) (j : ℕ) :
    Q x (2 * j + 2) = Bs j x * (As j x)⁻¹ := by
  simp [Q]

private lemma Q_odd_succ (x : ℚ) (j : ℕ) :
    Q x (2 * j + 3) = As (j + 1) x * (Bs j x)⁻¹ := by
  have hmod : (2 * j + 1) % 2 = 1 := by omega
  have hdiv : (2 * j + 1) / 2 = j := by omega
  simp [Q, hmod, hdiv]

private lemma Q_eq_inv (x : ℚ) (k : ℕ) (hk : 1 ≤ k) :
    Q x k = (1 - C (a x k) * X * Q x (k + 1))⁻¹ := by
  have hconst : constantCoeff (1 - C (a x k) * X * Q x (k + 1)) = 1 := by
    simp [mul_assoc]
  symm
  apply ps_inv_eq_of_mul_eq_one hconst
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · have ha1 : a x 1 = 2 * x := by simp [a]
    have hQ1 : Q x 1 = As 0 x := rfl
    have hQ2 : Q x 2 = Bs 0 x * (As 0 x)⁻¹ := Q_even x 0
    rw [ha1, hQ1, hQ2]
    have hinv := ps_inv_mul_cancel (constantCoeff_As 0 x)
    have hrec := As_zero_rec x
    calc (1 - C (2 * x) * X * (Bs 0 x * (As 0 x)⁻¹)) * As 0 x
        = As 0 x - C (2 * x) * X * Bs 0 x * ((As 0 x)⁻¹ * As 0 x) := by ring
      _ = As 0 x - C (2 * x) * X * Bs 0 x := by rw [hinv, mul_one]
      _ = 1 := by linear_combination hrec
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have h2j : j + j + 2 = 2 * j + 2 := by omega
      rw [h2j]
      have ha : a x (2 * j + 2) = ((j + 1 : ℕ) : ℚ) := by
        have hm : (2 * j + 2) % 2 = 0 := by omega
        have hd : (2 * j + 2) / 2 = j + 1 := by omega
        simp [a, hm, hd]
      rw [ha, Q_even, show 2 * j + 2 + 1 = 2 * j + 3 by omega, Q_odd_succ]
      have hinvB := ps_inv_mul_cancel (constantCoeff_Bs j x)
      have hinvA := ps_mul_inv_cancel (constantCoeff_As j x)
      have hrec := Bs_rec j x
      calc (1 - C (((j + 1 : ℕ) : ℚ)) * X * (As (j + 1) x * (Bs j x)⁻¹)) *
              (Bs j x * (As j x)⁻¹)
          = (Bs j x - C (((j + 1 : ℕ) : ℚ)) * X * As (j + 1) x * ((Bs j x)⁻¹ * Bs j x)) *
              (As j x)⁻¹ := by ring
        _ = (Bs j x - C (((j + 1 : ℕ) : ℚ)) * X * As (j + 1) x) * (As j x)⁻¹ := by
            rw [hinvB, mul_one]
        _ = As j x * (As j x)⁻¹ := by
            congr 1; linear_combination hrec
        _ = 1 := hinvA
    · have h2j : 2 * j + 1 + 2 = 2 * j + 3 := by omega
      rw [h2j]
      have ha : a x (2 * j + 3) = 2 * (x + ((j + 1 : ℕ) : ℚ)) := by
        have hm : (2 * j + 3) % 2 = 1 := by omega
        simp [a, hm]
      rw [ha, Q_odd_succ, show 2 * j + 3 + 1 = 2 * (j + 1) + 2 by omega, Q_even]
      have hinvA := ps_inv_mul_cancel (constantCoeff_As (j + 1) x)
      have hinvB := ps_mul_inv_cancel (constantCoeff_Bs j x)
      have hrec := As_succ_rec j x
      calc (1 - C (2 * (x + ((j + 1 : ℕ) : ℚ))) * X * (Bs (j + 1) x * (As (j + 1) x)⁻¹)) *
              (As (j + 1) x * (Bs j x)⁻¹)
          = (As (j + 1) x - C (2 * (x + ((j + 1 : ℕ) : ℚ))) * X * Bs (j + 1) x *
              ((As (j + 1) x)⁻¹ * As (j + 1) x)) * (Bs j x)⁻¹ := by ring
        _ = (As (j + 1) x - C (2 * (x + ((j + 1 : ℕ) : ℚ))) * X * Bs (j + 1) x) *
              (Bs j x)⁻¹ := by rw [hinvA, mul_one]
        _ = Bs j x * (Bs j x)⁻¹ := by
            congr 1; linear_combination hrec
        _ = 1 := hinvB

private lemma coeff_mul_eq_zero_of_lt {m : ℕ} {h d : PowerSeries ℚ}
    (hd : ∀ i < m, coeff i d = 0) :
    ∀ i < m, coeff i (h * d) = 0 := by
  intro i hi
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hp2 : p.2 < m := by
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    omega
  rw [hd p.2 hp2, mul_zero]

private lemma coeff_inv_eq_of_eq_lt {m : ℕ} {f g : PowerSeries ℚ}
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (hfg : ∀ i < m, coeff i f = coeff i g) :
    ∀ i < m, coeff i f⁻¹ = coeff i g⁻¹ := by
  have hdiff : f⁻¹ - g⁻¹ = (f⁻¹ * g⁻¹) * (g - f) := by
    calc f⁻¹ - g⁻¹ = f⁻¹ * (g * g⁻¹) - (f⁻¹ * f) * g⁻¹ := by
          rw [ps_mul_inv_cancel hg, ps_inv_mul_cancel hf, mul_one, one_mul]
      _ = (f⁻¹ * g⁻¹) * (g - f) := by ring
  have hzero : ∀ i < m, coeff i (f⁻¹ - g⁻¹) = 0 := by
    rw [hdiff]
    apply coeff_mul_eq_zero_of_lt
    intro i hi
    simp [hfg i hi]
  intro i hi
  have := hzero i hi
  rw [map_sub, sub_eq_zero] at this
  exact this

private lemma coeff_cf_eq_Q (x : ℚ) :
    ∀ m k, 1 ≤ k → ∀ i < m, coeff i (cf x m k) = coeff i (Q x k) := by
  intro m
  induction m with
  | zero =>
    intro k _ i hi
    omega
  | succ m ih =>
    intro k hk i hi
    rw [cf, Q_eq_inv x k hk]
    apply coeff_inv_eq_of_eq_lt (by simp [mul_assoc]) (by simp [mul_assoc]) _ i hi
    intro j hj
    cases j with
    | zero =>
      simp [mul_assoc]
    | succ j =>
      simp only [map_sub, coeff_one, Nat.succ_ne_zero, ↓reduceIte, mul_assoc,
        coeff_C_mul, coeff_succ_X_mul]
      rw [ih (k + 1) (by omega) j (by omega)]

end OMA.S_oeis_a195204_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a195204.main := by
  intro x n
  rw [OMA.S_oeis_a195204_Proof.coeff_cf_eq_Q x (n + 1) 1 (le_refl 1) n (Nat.lt_succ_self n)]
  change PowerSeries.coeff n (OMA.S_oeis_a195204_Proof.As 0 x) = OMA.S_oeis_a195204.P n x
  rw [OMA.S_oeis_a195204_Proof.As_zero_eq_F]
  simp [OMA.S_oeis_a195204_Proof.F]
