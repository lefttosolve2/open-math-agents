import OMAReductions.R_Erdos264_erdos_264_parts_ii_R1
import Mathlib

-- Step Erdos264.erdos_264.parts.ii.R1.H1: hypothesis H1 of reduction Erdos264.erdos_264.parts.ii.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_Erdos264_erdos_264_parts_ii_R1.H1 := by
  intro h b hA hB _h0 hb0
  obtain ⟨U, hU⟩ := hA
  obtain ⟨L, hL⟩ := hB
  obtain ⟨B, hB1, hbB⟩ : ∃ B : ℕ, 1 ≤ B ∧ ∀ n, |b n| ≤ (B : ℤ) := by
    refine ⟨U.toNat + (-L).toNat + 1, by omega, fun n => ?_⟩
    have h1 : b n ≤ U := hU ⟨n, rfl⟩
    have h2 : L ≤ b n := hL ⟨n, rfl⟩
    have h3 := Int.self_le_toNat U
    have h4 := Int.self_le_toNat (-L)
    have h5 : (0:ℤ) ≤ (U.toNat : ℤ) := by positivity
    have h6 : (0:ℤ) ≤ ((-L).toNat : ℤ) := by positivity
    rw [abs_le]; push_cast; constructor <;> linarith
  have hbne : ∀ n, b n ≠ 0 := fun n hn => hb0 ⟨n, hn⟩
  set N0 : ℕ := 2 * B with hN0
  have hN0f : N0 ≤ N0.factorial := Nat.self_le_factorial N0
  have hBN0 : B < N0.factorial := by omega
  have htail := h B N0 (fun n => b (n + N0)) hB1 hBN0 (fun n => ⟨hbne _, hbB _⟩)
  set f : ℕ → ℝ := fun n => (1 : ℝ) / (((n.factorial : ℤ) + b n : ℤ) : ℝ) with hf
  -- summability of the tail
  have hbound : ∀ n, 0 ≤ f (n + N0) ∧ f (n + N0) ≤ 2 * (1 ^ (n + N0) / ((n + N0).factorial : ℝ)) := by
    intro n
    have hm : N0 ≤ (n + N0).factorial :=
      le_trans (Nat.le_add_left N0 n) (Nat.self_le_factorial _)
    have hmR : (2 * (B : ℝ)) ≤ ((n + N0).factorial : ℝ) := by
      have : ((N0 : ℕ) : ℝ) ≤ ((n + N0).factorial : ℝ) := by exact_mod_cast hm
      rw [hN0] at this; push_cast at this; linarith
    have hc := hbB (n + N0)
    rw [abs_le] at hc
    have hc1 : (-(B : ℝ)) ≤ (b (n + N0) : ℝ) := by exact_mod_cast hc.1
    have hc2 : (b (n + N0) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hc.2
    have hB1R : (1 : ℝ) ≤ B := by exact_mod_cast hB1
    have hpos : (0 : ℝ) < ((n + N0).factorial : ℝ) + (b (n + N0) : ℝ) := by linarith
    simp only [hf, Int.cast_add, Int.cast_natCast, one_pow]
    refine ⟨le_of_lt (by positivity), ?_⟩
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hpos (by linarith)]
    linarith
  have hsumT : Summable (fun n => f (n + N0)) := by
    refine Summable.of_nonneg_of_le (fun n => (hbound n).1) (fun n => (hbound n).2) ?_
    exact ((summable_nat_add_iff N0).mpr (Real.summable_pow_div_factorial 1)).mul_left 2
  have hsum : Summable f := (summable_nat_add_iff N0).mp hsumT
  have hsplit := hsum.sum_add_tsum_nat_add N0
  have hgoal : (∑' n, (1 : ℝ) / ((n.factorial : ℤ) + b n)) = ∑' n, f n := by
    simp only [hf, Int.cast_add, Int.cast_natCast]
  rw [hgoal, ← hsplit]
  have hq : (∑ i ∈ Finset.range N0, f i) =
      ((∑ i ∈ Finset.range N0, (1 : ℚ) / (((i.factorial : ℤ) + b i : ℤ) : ℚ) : ℚ) : ℝ) := by
    simp only [hf]; push_cast; rfl
  rw [hq]
  rw [irrational_ratCast_add_iff]
  have htf : (∑' n, f (n + N0)) =
      ∑' n : ℕ, (1 : ℝ) / ((((n + N0).factorial : ℤ) + b (n + N0) : ℤ) : ℝ) := rfl
  rw [htf]
  exact htail
