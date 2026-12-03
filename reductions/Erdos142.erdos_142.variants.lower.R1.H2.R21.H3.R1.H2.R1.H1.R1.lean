import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1_H2_R1

/-! Obtain an interval progression by counting progressions modulo four times its length. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1_H2_R1_H1_R1

open Real

/-- Cyclic supersaturation counting ordered starts and differences, including zero. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ (C : ℝ) (A : ℕ), 0 ≤ C ∧
    ∀ (M : ℕ) (S : Finset ℕ) (t : ℝ), 0 < M → S ⊆ Finset.range M →
      0 ≤ t → (M : ℝ) ≤ 4 * S.card * exp t →
      (M : ℝ) ^ 2 ≤ exp (C * (2 + t) ^ A) *
        (((Finset.range M ×ˢ Finset.range M).filter fun p =>
          ∀ i ∈ Finset.range k, (p.1 + i * p.2) % M ∈ S).card : ℝ)

/-- In a quarter interval every modular progression rectifies, up to reversal.
Only the diagonal can contribute when there is no increasing progression. -/
def H2 : Prop :=
  ∀ (k N : ℕ) (S : Finset ℕ), 3 ≤ k → 0 < N → S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    ((Finset.range (4 * N) ×ˢ Finset.range (4 * N)).filter fun p =>
      ∀ i ∈ Finset.range k, (p.1 + i * p.2) % (4 * N) ∈ S).card ≤ 4 * N

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1_H2_R1.H1 := by
  intro hcount hrect k hk
  obtain ⟨C, A, hC, h⟩ := hcount k hk
  refine ⟨C, A, ?_⟩
  intro N S t hS ht hden hcost
  have hN : 0 < N := by
    by_contra! hz
    have he : N = 0 := by omega
    rw [he] at hcost
    simp only [Nat.cast_zero, Real.log_zero] at hcost
    exact (not_lt_of_ge (by positivity)) hcost
  have hsub : S ⊆ Finset.range (4 * N) := by
    intro x hx
    have hxN := (Finset.mem_Icc.mp (hS hx)).2
    apply Finset.mem_range.mpr
    omega
  have hc := h (4 * N) S t (by omega) hsub ht (by push_cast; linarith)
  by_contra hnone
  have hu := hrect k N S hk hN hS hnone
  have hu' := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hu)
    (Real.exp_pos (C * (2 + t) ^ A)).le
  have hbound := hc.trans hu'
  have he := Real.exp_lt_exp.mpr hcost
  rw [Real.exp_log (by exact_mod_cast hN)] at he
  push_cast at hbound
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  nlinarith [mul_pos (sub_pos.mpr he) hp, sq_nonneg (N : ℝ)]

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1_H2_R1_H1_R1
