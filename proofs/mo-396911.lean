import OMAStatements.S_mo_396911

namespace OMA.X_mo_396911
open OMA.S_mo_396911

noncomputable def sg (c : Bool) : ℝ := if c then 1 else -1

theorem sg_sq (c : Bool) : sg c ^ 2 = 1 := by cases c <;> simp [sg]

noncomputable def yy (m : ℕ) (b : Bool) (s : Fin m → Bool) (i : Bool × Fin m) : ℝ :=
  if i.1 = b then sg (s i.2) else 0

theorem sum_y {m : ℕ} (v : Bool × Fin m → ℝ) (b : Bool) (s : Fin m → Bool) :
    ∑ i, v i * yy m b s i = ∑ j, v (b, j) * sg (s j) := by
  rw [Fintype.sum_prod_type]
  cases b <;> simp [yy, Fintype.sum_bool]

theorem sum_sign_exp {m : ℕ} (a : Fin m → ℝ) :
    ∑ s : Fin m → Bool, Real.exp (∑ j, a j * sg (s j)) = ∏ j, (Real.exp (a j) + Real.exp (-a j)) := by
  have : ∏ j, (Real.exp (a j) + Real.exp (-a j)) = ∏ j, ∑ c : Bool, Real.exp (a j * sg c) := by
    apply Finset.prod_congr rfl; intro j _
    simp [Fintype.sum_bool, sg, add_comm]
  rw [this, Fintype.prod_sum]
  apply Finset.sum_congr rfl; intro s _
  rw [Real.exp_sum]

theorem sum_sign {m : ℕ} (j : Fin m) : ∑ s : Fin m → Bool, sg (s j) = 0 := by
  classical
  have : ∀ s : Fin m → Bool, sg (s j) = ∏ k, (if k = j then sg (s k) else 1) := by
    intro s; rw [Finset.prod_ite_eq']; simp
  simp_rw [this]
  rw [← Fintype.prod_sum (fun k c => if k = j then sg c else 1)]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp [Fintype.sum_bool, sg]

theorem X_main : type_of% @OMA.S_mo_396911.main := by
  intro K hK
  set m : ℕ := ⌈4 * K ^ 2⌉₊ + 1 with hm
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have h2 : (2 : ℝ) ^ m > 0 := by positivity
  refine ⟨m, hm0, yy m, fun i => if i.1 = false then 1 / Real.sqrt m else 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs <;> positivity
  · rw [Fintype.sum_prod_type]
    simp [div_pow, Real.sq_sqrt hmR.le]
  · intro i
    unfold mean
    obtain ⟨b, j⟩ := i
    have e : ∀ b' : Bool, ∑ s : Fin m → Bool, yy m b' s (b, j) = if b = b' then 0 else 0 := by
      intro b'
      by_cases hb : b = b'
      · subst hb; simp [yy, sum_sign]
      · simp [yy, hb]
    rw [e, e]; simp
  · intro b s
    have : ∀ i, (yy m b s i) ^ 2 = if i.1 = b then 1 else 0 := by
      intro i; unfold yy; split_ifs <;> simp [sg_sq]
    simp_rw [this]
    rw [Fintype.sum_prod_type]
    cases b <;> simp [Fintype.sum_bool]
  · intro v t
    unfold mean
    have hb : ∀ b : Bool, ∑ s : Fin m → Bool, Real.exp (t * ∑ i, v i * yy m b s i) ≤
        2 ^ m * Real.exp (t ^ 2 * (∑ i, (v i) ^ 2) / 2) := by
      intro b
      have e1 : ∀ s : Fin m → Bool, t * ∑ i, v i * yy m b s i = ∑ j, (t * v (b, j)) * sg (s j) := by
        intro s; rw [sum_y, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      simp_rw [e1]
      rw [sum_sign_exp]
      have hc : ∀ j, Real.exp (t * v (b, j)) + Real.exp (-(t * v (b, j))) ≤
          2 * Real.exp ((t * v (b, j)) ^ 2 / 2) := by
        intro j
        have := Real.cosh_le_exp_half_sq (t * v (b, j))
        rw [Real.cosh_eq] at this
        linarith
      calc ∏ j, (Real.exp (t * v (b, j)) + Real.exp (-(t * v (b, j))))
          ≤ ∏ j, (2 * Real.exp ((t * v (b, j)) ^ 2 / 2)) :=
            Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => hc j)
        _ = 2 ^ m * Real.exp (t ^ 2 * (∑ j, (v (b, j)) ^ 2) / 2) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← Real.exp_sum]
            congr 2
            rw [Finset.mul_sum, Finset.sum_div]
            apply Finset.sum_congr rfl; intro j _; ring
        _ ≤ 2 ^ m * Real.exp (t ^ 2 * (∑ i, (v i) ^ 2) / 2) := by
            gcongr
            rw [Fintype.sum_prod_type, Fintype.sum_bool]
            cases b
            · have : 0 ≤ ∑ j, v (true, j) ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
              linarith
            · have : 0 ≤ ∑ j, v (false, j) ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
              linarith
    have := add_le_add (hb false) (hb true)
    rw [div_le_iff₀ (by positivity)]
    linarith
  · -- the centered weighted square is deterministic
    have hmean : ∀ i : Bool × Fin m, mean (fun b' s' => (yy m b' s' i) ^ 2) = 1 / 2 := by
      intro i
      unfold mean
      have e : ∀ b' : Bool, ∑ s : Fin m → Bool, (yy m b' s i) ^ 2 = if i.1 = b' then 2 ^ m else 0 := by
        intro b'
        by_cases hb : i.1 = b'
        · simp only [yy, hb, if_true, sg_sq]; simp
        · simp [yy, hb]
      rw [e, e]
      obtain ⟨b, j⟩ := i
      cases b <;> simp <;> field_simp
    have hval : ∀ b s, |∑ i, (if i.1 = false then 1 / Real.sqrt m else 0) *
        ((yy m b s i) ^ 2 - mean (fun b' s' => (yy m b' s' i) ^ 2))| = Real.sqrt m / 2 := by
      intro b s
      simp_rw [hmean]
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hs : Real.sqrt m ≠ 0 := (Real.sqrt_pos.2 hmR).ne'
      cases b
      · simp [yy, sg_sq]
        rw [abs_of_pos (Real.sqrt_pos.2 hmR)]
        have key : (m : ℝ) * (Real.sqrt m)⁻¹ = Real.sqrt m := by
          field_simp; exact (Real.sq_sqrt hmR.le).symm
        norm_num
        rw [← mul_assoc, key]; ring
      · simp [yy]
        rw [abs_of_pos (Real.sqrt_pos.2 hmR)]
        have key : (m : ℝ) * (Real.sqrt m)⁻¹ = Real.sqrt m := by
          field_simp; exact (Real.sq_sqrt hmR.le).symm
        norm_num
        rw [← mul_assoc, key]; ring
    simp_rw [hval]
    unfold mean
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    have hK2 : 2 * K < Real.sqrt m := by
      rw [Real.lt_sqrt (by positivity)]
      have := Nat.le_ceil (4 * K ^ 2)
      have : (m : ℝ) = ⌈4 * K ^ 2⌉₊ + 1 := by rw [hm]; push_cast; ring
      nlinarith
    have h1 : 1 < Real.sqrt m / 2 / K := by
      rw [lt_div_iff₀ hK]; linarith
    have h3 : 2 < Real.exp (Real.sqrt m / 2 / K) := by
      have := Real.exp_one_gt_d9
      have := Real.exp_lt_exp.2 h1
      linarith
    have e : ((2 : ℝ) ^ m * Real.exp (Real.sqrt m / 2 / K) + 2 ^ m * Real.exp (Real.sqrt m / 2 / K)) /
        (2 * 2 ^ m) = Real.exp (Real.sqrt m / 2 / K) := by
      field_simp; ring
    push_cast
    rw [e]; exact h3

end OMA.X_mo_396911

theorem OMA.solution : type_of% @OMA.S_mo_396911.main := OMA.X_mo_396911.X_main
