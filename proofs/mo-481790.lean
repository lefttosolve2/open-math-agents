import OMAStatements.S_mo_481790

namespace OMA.X_mo_481790

open OMA.S_mo_481790

open scoped Matrix

/-- adjacency indicator -/
noncomputable def adj (n : ℕ) (i j : Fin n) : ℝ :=
  if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

theorem adj_symm (n : ℕ) (i j : Fin n) : adj n i j = adj n j i := by
  unfold adj; congr 1; exact propext or_comm

theorem adj_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ adj n i j := by
  unfold adj; split_ifs <;> norm_num

theorem trans_eq (n : ℕ) (i j : Fin n) : transition n i j = adj n i j * (degree n i)⁻¹ := by
  unfold transition adj; split_ifs <;> simp

theorem deg_pos (n : ℕ) (i : Fin n) : 0 < degree n i := by
  unfold degree; split_ifs <;> norm_num

theorem deg_le (n : ℕ) (i : Fin n) : degree n i ≤ 2 := by
  unfold degree; split_ifs <;> norm_num

theorem sum_ind (n m : ℕ) : (∑ j : Fin n, if j.val = m then (1 : ℝ) else 0) =
    if m < n then 1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k = m then (1 : ℝ) else 0) n,
    Finset.sum_ite_eq' (Finset.range n) m (fun _ => (1 : ℝ))]
  simp [Finset.mem_range]

theorem nbr_sum (n : ℕ) (hn : 2 ≤ n) (i : Fin n) : ∑ j, adj n i j = degree n i := by
  have h : ∀ j : Fin n, adj n i j = (if j.val = i.val + 1 then (1 : ℝ) else 0) +
      (if j.val + 1 = i.val then (1 : ℝ) else 0) := by
    intro j
    unfold adj
    split_ifs <;> (try norm_num) <;> omega
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, sum_ind]
  have e : (∑ j : Fin n, if j.val + 1 = i.val then (1 : ℝ) else 0) =
      if 1 ≤ i.val then 1 else 0 := by
    by_cases hi : 1 ≤ i.val
    · have := sum_ind n (i.val - 1)
      rw [if_pos (by omega)] at this
      rw [if_pos hi, ← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      exact propext ⟨fun h => by omega, fun h => by omega⟩
    · rw [if_neg hi]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg (by omega)]
  rw [e]
  have hi := i.2
  unfold degree
  by_cases a : i.val = 0
  · rw [if_pos (show i.val = 0 ∨ i.val + 1 = n from Or.inl a),
      if_pos (show i.val + 1 < n by omega), if_neg (show ¬ 1 ≤ i.val by omega)]; norm_num
  · by_cases b : i.val + 1 = n
    · rw [if_pos (show i.val = 0 ∨ i.val + 1 = n from Or.inr b),
        if_neg (show ¬ i.val + 1 < n by omega), if_pos (show 1 ≤ i.val by omega)]; norm_num
    · rw [if_neg (show ¬ (i.val = 0 ∨ i.val + 1 = n) by omega),
        if_pos (show i.val + 1 < n by omega), if_pos (show 1 ≤ i.val by omega)]; norm_num

theorem row_sum (n : ℕ) (hn : 2 ≤ n) (i : Fin n) : ∑ j, transition n i j = 1 := by
  simp only [trans_eq]
  rw [← Finset.sum_mul, nbr_sum n hn]
  exact mul_inv_cancel₀ (deg_pos n i).ne'

theorem trans_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ transition n i j := by
  rw [trans_eq]; exact mul_nonneg (adj_nonneg n i j) (inv_nonneg.mpr (deg_pos n i).le)

theorem pow_nonneg' (n : ℕ) : ∀ (t : ℕ) (i j : Fin n), 0 ≤ (transition n ^ t) i j
  | 0, i, j => by
    rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | t + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg' n t i k) (trans_nonneg n k j)

theorem pow_row_sum (n : ℕ) (hn : 2 ≤ n) : ∀ (t : ℕ) (i : Fin n), ∑ j, (transition n ^ t) i j = 1
  | 0, i => by
    rw [pow_zero]; simp [Matrix.one_apply]
  | t + 1, i => by
    rw [pow_succ]
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, row_sum n hn, mul_one]
    exact pow_row_sum n hn t i

theorem support (n : ℕ) (i : Fin n) : ∀ (t : ℕ) (j : Fin n), (j.val + t) % 2 ≠ i.val % 2 →
    (transition n ^ t) i j = 0
  | 0, j, h => by
    rw [pow_zero, Matrix.one_apply_ne]
    intro e; subst e; omega
  | t + 1, j, h => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : (k.val + t) % 2 = i.val % 2
    · have : transition n k j = 0 := by
        rw [trans_eq]
        unfold adj
        rw [if_neg (by omega), zero_mul]
      rw [this, mul_zero]
    · rw [support n i t k hk, zero_mul]

theorem deg_sum (n : ℕ) (hn : 2 ≤ n) : ∑ j : Fin n, degree n j = 2 * (n - 1 : ℕ) := by
  have h : ∀ j : Fin n, degree n j = 2 - (if j.val = 0 then (1 : ℝ) else 0) -
      (if j.val = n - 1 then (1 : ℝ) else 0) := by
    intro j
    have := j.2
    unfold degree
    by_cases a : j.val = 0
    · rw [if_pos (Or.inl a), if_pos a, if_neg (by omega)]; norm_num
    · by_cases b : j.val + 1 = n
      · rw [if_pos (Or.inr b), if_neg a, if_pos (by omega)]; norm_num
      · rw [if_neg (by tauto), if_neg a, if_neg (by omega)]; norm_num
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    sum_ind, sum_ind, if_pos (by omega), if_pos (by omega)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem parity_sum (n : ℕ) (hn : 2 ≤ n) (c : ℕ) (hc : c < 2) :
    ∑ j : Fin n, (if j.val % 2 = c then degree n j else 0) = (n - 1 : ℕ) := by
  -- double counting over edges
  have key : ∀ j k : Fin n, adj n j k * ((if j.val % 2 = c then (1 : ℝ) else 0) +
      (if k.val % 2 = c then (1 : ℝ) else 0)) = adj n j k := by
    intro j k
    unfold adj
    by_cases h : j.val + 1 = k.val ∨ k.val + 1 = j.val
    · rw [if_pos h, one_mul]
      by_cases hj : j.val % 2 = c
      · have hk : ¬ k.val % 2 = c := by rcases h with h | h <;> omega
        rw [if_pos hj, if_neg hk]; norm_num
      · by_cases hk : k.val % 2 = c
        · rw [if_neg hj, if_pos hk]; norm_num
        · exfalso; rcases h with h | h <;> omega
    · rw [if_neg h, zero_mul]
  have A : ∑ j : Fin n, (if j.val % 2 = c then degree n j else 0) =
      ∑ j : Fin n, ∑ k : Fin n, adj n j k * (if j.val % 2 = c then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, nbr_sum n hn]
    split_ifs <;> simp
  have B : ∑ j : Fin n, ∑ k : Fin n, adj n j k * (if j.val % 2 = c then (1 : ℝ) else 0) =
      ∑ j : Fin n, ∑ k : Fin n, adj n j k * (if k.val % 2 = c then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [adj_symm]
  have C : ∑ j : Fin n, ∑ k : Fin n, adj n j k = 2 * (n - 1 : ℕ) := by
    rw [← deg_sum n hn]
    exact Finset.sum_congr rfl fun j _ => nbr_sum n hn j
  have D : (∑ j : Fin n, ∑ k : Fin n, adj n j k * (if j.val % 2 = c then (1 : ℝ) else 0)) +
      (∑ j : Fin n, ∑ k : Fin n, adj n j k * (if k.val % 2 = c then (1 : ℝ) else 0)) =
      2 * (n - 1 : ℕ) := by
    rw [← C, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_add, key]
  rw [A]
  rw [← B] at D
  linarith

theorem stat_eq (n : ℕ) (j : Fin n) :
    stationary n j = degree n j / (2 * ((n - 1 : ℕ) : ℝ)) := rfl

theorem D_pos (n : ℕ) (hn : 2 ≤ n) : (0 : ℝ) < 2 * ((n - 1 : ℕ) : ℝ) := by
  have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
  linarith

theorem stat_sum (n : ℕ) (hn : 2 ≤ n) : ∑ j : Fin n, stationary n j = 1 := by
  simp only [stat_eq]
  rw [← Finset.sum_div, deg_sum n hn]
  exact div_self (D_pos n hn).ne'

theorem stat_parity (n : ℕ) (hn : 2 ≤ n) (c : ℕ) (hc : c < 2) :
    ∑ j : Fin n, (if j.val % 2 = c then stationary n j else 0) = 1 / 2 := by
  have : ∑ j : Fin n, (if j.val % 2 = c then stationary n j else 0) =
      (∑ j : Fin n, (if j.val % 2 = c then degree n j else 0)) / (2 * ((n - 1 : ℕ) : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [stat_eq]
  rw [this, parity_sum n hn c hc]
  have h1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - 1 ≠ 0 by omega)
  rw [mul_comm, ← div_div, div_self h1]

theorem stat_nonneg (n : ℕ) (hn : 2 ≤ n) (j : Fin n) : 0 ≤ stationary n j :=
  div_nonneg (deg_pos n j).le (D_pos n hn).le

theorem part1 (n : ℕ) (hn : 2 ≤ n) (t : ℕ) :
    1 ≤ ∑ j, |((transition n)^t) ⟨0, by omega⟩ j - stationary n j| := by
  set i0 : Fin n := ⟨0, by omega⟩
  set c := (t + 1) % 2 with hc
  have pt : ∀ j : Fin n, ((transition n ^ t) i0 j - stationary n j) +
      2 * (if j.val % 2 = c then stationary n j else 0) ≤
      |(transition n ^ t) i0 j - stationary n j| := by
    intro j
    by_cases h : j.val % 2 = c
    · rw [if_pos h, support n i0 t j (by simp only [i0]; omega)]
      rw [zero_sub, abs_neg, abs_of_nonneg (stat_nonneg n hn j)]
      linarith
    · rw [if_neg h, mul_zero, add_zero]
      exact le_abs_self _
  calc (1 : ℝ) = (∑ j, (transition n ^ t) i0 j) - (∑ j, stationary n j) +
        2 * ∑ j : Fin n, (if j.val % 2 = c then stationary n j else 0) := by
        rw [pow_row_sum n hn, stat_sum n hn, stat_parity n hn c (by omega)]; norm_num
    _ = ∑ j, (((transition n ^ t) i0 j - stationary n j) +
        2 * (if j.val % 2 = c then stationary n j else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun j _ => pt j

theorem P_le (n : ℕ) (hn : 4 ≤ n) (k j : Fin n) :
    transition n k j ≤ 1 / 2 + ((if k = ⟨0, by omega⟩ then (1 : ℝ) else 0) +
      (if k = ⟨n - 1, by omega⟩ then (1 : ℝ) else 0)) / 2 := by
  have hk := k.2
  simp only [Fin.ext_iff]
  unfold transition degree
  split_ifs <;> (try norm_num)
  omega

theorem P_ends (n : ℕ) (hn : 4 ≤ n) (i : Fin n) :
    transition n i ⟨0, by omega⟩ + transition n i ⟨n - 1, by omega⟩ ≤ 1 / 2 := by
  have hi := i.2
  simp only [transition, degree]
  split_ifs <;> (try norm_num) <;> (try simp only [false_or] at *) <;> omega

theorem P2_le (n : ℕ) (hn : 4 ≤ n) (i j : Fin n) : ((transition n) ^ 2) i j ≤ 3 / 4 := by
  rw [pow_two, Matrix.mul_apply]
  calc ∑ k, transition n i k * transition n k j
      ≤ ∑ k, transition n i k * (1 / 2 + ((if k = ⟨0, by omega⟩ then (1 : ℝ) else 0) +
          (if k = ⟨n - 1, by omega⟩ then (1 : ℝ) else 0)) / 2) :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (P_le n hn k j) (trans_nonneg n i k)
    _ = 1 / 2 * (∑ k, transition n i k) +
        (transition n i ⟨0, by omega⟩ + transition n i ⟨n - 1, by omega⟩) / 2 := by
        simp only [mul_add, add_div, Finset.sum_add_distrib, mul_div_assoc', mul_ite, mul_one,
          mul_zero, ← Finset.sum_div, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        ring
    _ ≤ 3 / 4 := by
        rw [row_sum n (by omega)]
        linarith [P_ends n hn i]

theorem part2 (n : ℕ) (hn : 21 ≤ n) (μ : Fin n → ℝ) (hμ : probVec μ) :
    ∑ j, ((μ ᵥ* (transition n)^2) j - stationary n j)^2 < (9 / 10 : ℝ)^2 := by
  obtain ⟨hμ0, hμ1⟩ := hμ
  have hv : ∀ j, (μ ᵥ* (transition n)^2) j = ∑ i, μ i * ((transition n)^2) i j := by
    intro j; rfl
  have v0 : ∀ j, 0 ≤ (μ ᵥ* (transition n)^2) j := fun j => by
    rw [hv]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hμ0 i) (pow_nonneg' n 2 i j)
  have v34 : ∀ j, (μ ᵥ* (transition n)^2) j ≤ 3 / 4 := fun j => by
    rw [hv]
    calc ∑ i, μ i * ((transition n)^2) i j ≤ ∑ i, μ i * (3 / 4) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (P2_le n (by omega) i j) (hμ0 i)
      _ = 3 / 4 := by rw [← Finset.sum_mul, hμ1, one_mul]
  have v1 : ∑ j, (μ ᵥ* (transition n)^2) j = 1 := by
    simp only [hv]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, pow_row_sum n (by omega) 2, mul_one]
    exact hμ1
  have p20 : ∀ j, stationary n j ≤ 1 / 20 := fun j => by
    rw [stat_eq, div_le_iff₀ (D_pos n (by omega))]
    have : (20 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 20 ≤ n - 1)
    nlinarith [deg_le n j]
  have pt : ∀ j, ((μ ᵥ* (transition n)^2) j - stationary n j)^2 ≤
      3 / 4 * (μ ᵥ* (transition n)^2) j + 1 / 20 * stationary n j := fun j => by
    have a := v0 j
    have b := v34 j
    have c := stat_nonneg n (by omega) j
    have d := p20 j
    nlinarith
  calc ∑ j, ((μ ᵥ* (transition n)^2) j - stationary n j)^2
      ≤ ∑ j, (3 / 4 * (μ ᵥ* (transition n)^2) j + 1 / 20 * stationary n j) :=
        Finset.sum_le_sum fun j _ => pt j
    _ = 3 / 4 + 1 / 20 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, v1,
          stat_sum n (by omega)]
        ring
    _ < (9 / 10 : ℝ)^2 := by norm_num

theorem X_main :
    (∀ (n : ℕ) (hn : 2 ≤ n) (t : ℕ),
      1 ≤ ∑ j, |((transition n)^t) ⟨0, by omega⟩ j - stationary n j|) ∧
    ∀ (n : ℕ), 21 ≤ n → ∀ μ : Fin n → ℝ, probVec μ →
      ∑ j, ((μ ᵥ* (transition n)^2) j - stationary n j)^2 < (9 / 10 : ℝ)^2 :=
  ⟨part1, part2⟩

end OMA.X_mo_481790

theorem OMA.solution : type_of% @OMA.S_mo_481790.main := OMA.X_mo_481790.X_main
