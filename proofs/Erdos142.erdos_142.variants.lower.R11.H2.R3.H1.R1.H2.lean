import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R3_H1_R1.H2 := by
  intro S
  refine ⟨S.sup id + 1, ?_⟩
  have key : ∀ x ∈ S, (x : ℝ)⁻¹ ≤ ∑ j ∈ Finset.range (S.sup id + 1),
      (if (2 ^ j ≤ x ∧ x < 2 ^ (j + 1)) then ((2 : ℝ) ^ j)⁻¹ else 0) := by
    intro x hx
    have hnn : ∀ j ∈ Finset.range (S.sup id + 1),
        (0 : ℝ) ≤ (if (2 ^ j ≤ x ∧ x < 2 ^ (j + 1)) then ((2 : ℝ) ^ j)⁻¹ else 0) := by
      intro j _
      split_ifs <;> positivity
    rcases Nat.eq_zero_or_pos x with h0 | hpos
    · subst h0
      simp
    · have hmem : Nat.log 2 x ∈ Finset.range (S.sup id + 1) := by
        rw [Finset.mem_range]
        have h3 : id x ≤ S.sup id := Finset.le_sup (f := id) hx
        have h4 := Nat.log_le_self 2 x
        simp only [id] at h3
        omega
      have h1 : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 hpos.ne'
      have h2 : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
      have hle : (x : ℝ)⁻¹ ≤ ((2 : ℝ) ^ (Nat.log 2 x))⁻¹ := by
        apply inv_anti₀ (by positivity)
        exact_mod_cast h1
      have hsingle := Finset.single_le_sum hnn hmem
      rw [if_pos ⟨h1, h2⟩] at hsingle
      exact hle.trans hsingle
  calc ∑ x ∈ S, (x : ℝ)⁻¹
      ≤ ∑ x ∈ S, ∑ j ∈ Finset.range (S.sup id + 1),
          (if (2 ^ j ≤ x ∧ x < 2 ^ (j + 1)) then ((2 : ℝ) ^ j)⁻¹ else 0) :=
        Finset.sum_le_sum key
    _ = ∑ j ∈ Finset.range (S.sup id + 1), ∑ x ∈ S,
          (if (2 ^ j ≤ x ∧ x < 2 ^ (j + 1)) then ((2 : ℝ) ^ j)⁻¹ else 0) :=
        Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
