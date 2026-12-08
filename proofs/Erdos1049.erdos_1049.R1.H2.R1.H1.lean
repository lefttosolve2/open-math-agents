import OMAReductions.R_Erdos1049_erdos_1049_R1_H2_R1

-- Step Erdos1049.erdos_1049.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1049.erdos_1049.R1.H2.R1
-- Credit: @lennyRug
-- H1 := ∀ r : ℝ, 0 < r → r < 1 → ∀ N : ℕ,     let f : ℕ → ℝ := fun n => ((n + 1).divisors.card : ℝ) * r ^ (n + 1)     let R := (∑' n, f n) - ∑ n ∈ Finset.range N, f n     0 ≤ R ∧ R ≤ (N + 1 : ℝ) * r ^ (N + 1) / (1 - r) ^ 2

theorem OMA.solution : OMA.R_Erdos1049_erdos_1049_R1_H2_R1.H1 := by
  intro r hr0 hr1 N f R
  have hfdef : ∀ n, f n = ((n + 1).divisors.card : ℝ) * r ^ (n + 1) := fun n => rfl
  have hfnn : ∀ n, 0 ≤ f n := fun n => by rw [hfdef]; positivity
  have hfle : ∀ n, f n ≤ ((n : ℝ) + 1) * r ^ (n + 1) := by
    intro n
    rw [hfdef]
    have h : ((n + 1).divisors.card : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast Nat.card_divisors_le_self (n + 1)
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have h1r : (1 - r) ≠ 0 := by linarith
  have hA : HasSum (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) (1 / (1 - r) ^ 2) := by
    have h1 : HasSum (fun n : ℕ => (n : ℝ) * r ^ n) (r / (1 - r) ^ 2) :=
      hasSum_coe_mul_geometric_of_norm_lt_one
        (by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1)
    have h2 : HasSum (fun n : ℕ => r ^ n) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0.le hr1
    have h3 := h1.add h2
    have e1 : (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) = fun n : ℕ => (n : ℝ) * r ^ n + r ^ n := by
      funext n; ring
    have e2 : 1 / (1 - r) ^ 2 = r / (1 - r) ^ 2 + (1 - r)⁻¹ := by
      field_simp; ring
    rw [e1, e2]
    exact h3
  have hB : HasSum (fun n : ℕ => ((N : ℝ) + 1) * r ^ (N + 1) * (((n : ℝ) + 1) * r ^ n))
      (((N : ℝ) + 1) * r ^ (N + 1) * (1 / (1 - r) ^ 2)) := hA.mul_left _
  have hle : ∀ n, f (n + N) ≤ ((N : ℝ) + 1) * r ^ (N + 1) * (((n : ℝ) + 1) * r ^ n) := by
    intro n
    have h1 := hfle (n + N)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h2 : (((n + N : ℕ) : ℝ)) + 1 ≤ ((N : ℝ) + 1) * ((n : ℝ) + 1) := by
      push_cast; nlinarith [mul_nonneg hN hn]
    have h3 : r ^ (n + N + 1) = r ^ (N + 1) * r ^ n := by ring
    calc f (n + N) ≤ (((n + N : ℕ) : ℝ) + 1) * r ^ (n + N + 1) := h1
      _ ≤ ((N : ℝ) + 1) * ((n : ℝ) + 1) * r ^ (n + N + 1) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ((N : ℝ) + 1) * r ^ (N + 1) * (((n : ℝ) + 1) * r ^ n) := by rw [h3]; ring
  have hshift : Summable (fun n => f (n + N)) :=
    Summable.of_nonneg_of_le (fun n => hfnn _) hle hB.summable
  have hsum : Summable f := (summable_nat_add_iff N).1 hshift
  have hR : R = ∑' n, f (n + N) := by
    have h := hsum.sum_add_tsum_nat_add N
    show (∑' n, f n) - ∑ n ∈ Finset.range N, f n = ∑' n, f (n + N)
    linarith
  rw [hR]
  refine ⟨tsum_nonneg (fun n => hfnn _), ?_⟩
  calc ∑' n, f (n + N)
      ≤ ∑' n : ℕ, ((N : ℝ) + 1) * r ^ (N + 1) * (((n : ℝ) + 1) * r ^ n) :=
        hshift.tsum_le_tsum hle hB.summable
    _ = ((N : ℝ) + 1) * r ^ (N + 1) * (1 / (1 - r) ^ 2) := hB.tsum_eq
    _ = (N + 1 : ℝ) * r ^ (N + 1) / (1 - r) ^ 2 := by ring
