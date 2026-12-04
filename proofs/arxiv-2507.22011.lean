import OMAStatements.S_arxiv_2507_22011
namespace OMA.X_arxiv_2507_22011
open OMA.S_arxiv_2507_22011

variable {q : ℝ}

theorem P_pos (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) : 0 < qPoch q k := by
  unfold qPoch
  apply Finset.prod_pos
  intro r _
  have : q ^ (r + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero r)
  linarith

theorem P_succ (k : ℕ) : qPoch q (k + 1) = qPoch q k * (1 - q ^ (k + 1)) := by
  unfold qPoch; rw [Finset.prod_range_succ]

noncomputable def U (q : ℝ) (N b : ℕ) : ℝ := qPoch q N / (qPoch q b * qPoch q (N - b))

theorem U_zero (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) : U q N 0 = 1 := by
  unfold U
  have : qPoch q 0 = 1 := by simp [qPoch]
  rw [this, Nat.sub_zero, one_mul, div_self (P_pos hq0 hq1 N).ne']

theorem U_self (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) : U q N N = 1 := by
  unfold U
  have : qPoch q 0 = 1 := by simp [qPoch]
  rw [Nat.sub_self, this, mul_one, div_self (P_pos hq0 hq1 N).ne']

theorem U_pascal (hq0 : 0 < q) (hq1 : q < 1) (N b : ℕ) (hb : b < N) :
    U q (N + 1) (b + 1) = U q N (b + 1) + q ^ (N - b) * U q N b := by
  unfold U
  obtain ⟨c, rfl⟩ : ∃ c, N = b + 1 + c := ⟨N - (b + 1), by omega⟩
  have e1 : b + 1 + c + 1 - (b + 1) = c + 1 := by omega
  have e2 : b + 1 + c - (b + 1) = c := by omega
  have e3 : b + 1 + c - b = c + 1 := by omega
  rw [e1, e2, e3]
  have hc := P_pos hq0 hq1 c
  have hb' := P_pos hq0 hq1 b
  rw [P_succ (b + 1 + c), P_succ c, P_succ b]
  have h1 : 0 < 1 - q ^ (c + 1) := by
    have := pow_lt_one₀ hq0.le hq1 (by omega : c + 1 ≠ 0); linarith
  have h2 : 0 < 1 - q ^ (b + 1) := by
    have := pow_lt_one₀ hq0.le hq1 (by omega : b + 1 ≠ 0); linarith
  field_simp
  have : q ^ (b + 1 + c + 1) = q ^ (c + 1) * q ^ (b + 1) := by rw [← pow_add]; ring_nf
  rw [this]
  ring

noncomputable def T (q : ℝ) (N : ℕ) (z : ℝ) : ℝ :=
  ∑ b ∈ Finset.range (N + 1), (-1) ^ b * q ^ (b.choose 2) * U q N b * z ^ b

theorem choose_succ_two (b : ℕ) : (b + 1).choose 2 = b.choose 2 + b := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]

theorem qbinom (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) (z : ℝ) :
    T q N z = ∏ k ∈ Finset.range N, (1 - z * q ^ k) := by
  induction N with
  | zero => simp [T, U_zero hq0 hq1]
  | succ N ih =>
    rw [Finset.prod_range_succ, ← ih]
    unfold T
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have hsplit : ∀ b ∈ Finset.range N,
        (-1) ^ (b + 1) * q ^ ((b + 1).choose 2) * U q (N + 1) (b + 1) * z ^ (b + 1) =
          (-1) ^ (b + 1) * q ^ ((b + 1).choose 2) * U q N (b + 1) * z ^ (b + 1) +
          (-(z * q ^ N)) * ((-1) ^ b * q ^ (b.choose 2) * U q N b * z ^ b) := by
      intro b hb
      rw [Finset.mem_range] at hb
      rw [U_pascal hq0 hq1 N b hb, choose_succ_two]
      have : q ^ (b.choose 2 + b) * q ^ (N - b) = q ^ (b.choose 2) * q ^ N := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [pow_succ, pow_succ]
      linear_combination (-1) ^ b * U q N b * z ^ b * z * (-1) * this
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    -- T N z expansion
    have hT : ∑ b ∈ Finset.range (N + 1), (-1) ^ b * q ^ (b.choose 2) * U q N b * z ^ b =
        ∑ b ∈ Finset.range N, (-1) ^ (b + 1) * q ^ ((b + 1).choose 2) * U q N (b + 1) * z ^ (b + 1)
          + 1 := by
      rw [Finset.sum_range_succ']
      simp [U_zero hq0 hq1]
    have hlast : (-1) ^ (N + 1) * q ^ ((N + 1).choose 2) * U q (N + 1) (N + 1) * z ^ (N + 1) =
        (-(z * q ^ N)) * ((-1) ^ N * q ^ (N.choose 2) * U q N N * z ^ N) := by
      rw [U_self hq0 hq1, U_self hq0 hq1, choose_succ_two, pow_add, pow_succ, pow_succ]
      ring
    have hB : ∑ b ∈ Finset.range N, (-(z * q ^ N)) * ((-1) ^ b * q ^ (b.choose 2) * U q N b * z ^ b)
        + (-(z * q ^ N)) * ((-1) ^ N * q ^ (N.choose 2) * U q N N * z ^ N) =
        (-(z * q ^ N)) * (∑ b ∈ Finset.range N, (-1) ^ (b + 1) * q ^ ((b + 1).choose 2) * U q N (b + 1) * z ^ (b + 1)
          + 1) := by
      rw [← Finset.mul_sum, ← mul_add,
        ← Finset.sum_range_succ (fun b => (-1) ^ b * q ^ (b.choose 2) * U q N b * z ^ b) N, hT]
    rw [hlast, hT]
    simp only [pow_zero, U_zero hq0 hq1, mul_one]
    have h0 : Nat.choose 0 2 = 0 := rfl
    rw [h0, pow_zero, mul_one]
    linear_combination hB

theorem two_choose (n : ℕ) : 2 * (n.choose 2 : ℤ) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [choose_succ_two]; push_cast; linear_combination ih

theorem exp_eq (a b : ℕ) :
    ((((a : ℤ) - b) ^ 2 + a + b) / 2) = ((a + 1).choose 2 : ℤ) + (b.choose 2 : ℤ) + b * (1 - a) := by
  have h1 := two_choose (a + 1)
  have h2 := two_choose b
  have : ((a : ℤ) - b) ^ 2 + a + b = 2 * (((a + 1).choose 2 : ℤ) + (b.choose 2 : ℤ) + b * (1 - a)) := by
    push_cast at h1 h2 ⊢; linear_combination -h1 - h2
  rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]

theorem term_eq (hq0 : 0 < q) (a b : ℕ) :
    q ^ ((((a : ℤ) - b) ^ 2 + a + b) / 2) =
      q ^ ((a + 1).choose 2) * (q ^ (b.choose 2) * (q ^ ((1 : ℤ) - a)) ^ b) := by
  rw [exp_eq, zpow_add₀ hq0.ne', zpow_add₀ hq0.ne', zpow_natCast, zpow_natCast, mul_comm (b : ℤ),
    zpow_mul, zpow_natCast, mul_assoc]

theorem inner_eq (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) (z : ℝ) :
    ∑ b ∈ Finset.range (N + 1), (-1) ^ b * (q ^ (b.choose 2) * z ^ b) / (qPoch q (N - b) * qPoch q b)
      = (1 / qPoch q N) * T q N z := by
  unfold T
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  unfold U
  have h1 := P_pos hq0 hq1 N
  have h2 := P_pos hq0 hq1 b
  have h3 := P_pos hq0 hq1 (N - b)
  field_simp

end OMA.X_arxiv_2507_22011

open OMA.X_arxiv_2507_22011 OMA.S_arxiv_2507_22011 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2507_22011.main := by
  intro N q hq0 hq1
  have hPN := P_pos hq0 hq1 N
  have hP0 : qPoch q 0 = 1 := by simp [qPoch]
  have hrow : ∀ a ∈ Finset.range (N + 1),
      ∑ b ∈ Finset.range (N + 1), (-1) ^ (a + b) * q ^ ((((a : ℤ) - b) ^ 2 + a + b) / 2) /
        (qPoch q (N - a) * qPoch q a * qPoch q (N - b) * qPoch q b) =
      ((-1) ^ a * q ^ ((a + 1).choose 2) / (qPoch q (N - a) * qPoch q a)) *
        ((1 / qPoch q N) * ∏ k ∈ Finset.range N, (1 - q ^ ((1 : ℤ) - a) * q ^ k)) := by
    intro a _
    rw [← qbinom hq0 hq1, ← inner_eq hq0 hq1, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [term_eq hq0, pow_add]
    have h1 := P_pos hq0 hq1 (N - a)
    have h2 := P_pos hq0 hq1 a
    have h3 := P_pos hq0 hq1 (N - b)
    have h4 := P_pos hq0 hq1 b
    field_simp
  rw [Finset.sum_congr rfl hrow, Finset.sum_range_succ']
  have hzero : ∀ a ∈ Finset.range N,
      ((-1) ^ (a + 1) * q ^ ((a + 1 + 1).choose 2) / (qPoch q (N - (a + 1)) * qPoch q (a + 1))) *
        ((1 / qPoch q N) * ∏ k ∈ Finset.range N, (1 - q ^ ((1 : ℤ) - ((a + 1 : ℕ) : ℤ)) * q ^ k)) = 0 := by
    intro a ha
    have hprod : ∏ k ∈ Finset.range N, (1 - q ^ ((1 : ℤ) - ((a + 1 : ℕ) : ℤ)) * q ^ k) = 0 := by
      apply Finset.prod_eq_zero ha
      have : q ^ ((1 : ℤ) - ((a + 1 : ℕ) : ℤ)) * q ^ a = 1 := by
        rw [← zpow_natCast q a, ← zpow_add₀ hq0.ne']
        push_cast
        ring_nf
        exact zpow_zero q
      rw [this, sub_self]
    rw [hprod, mul_zero, mul_zero]
  rw [Finset.sum_eq_zero hzero, zero_add]
  have hfirst : ∏ k ∈ Finset.range N, (1 - q ^ ((1 : ℤ) - ((0 : ℕ) : ℤ)) * q ^ k) = qPoch q N := by
    unfold qPoch
    refine Finset.prod_congr rfl (fun k _ => ?_)
    simp [pow_succ, mul_comm]
  rw [hfirst, Nat.sub_zero, hP0]
  simp
  field_simp
