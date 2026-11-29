import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R1_H2_R1

open Finset

theorem OMA.aux_recip (B : ℕ) (hB : 1 ≤ B) : ∀ m : ℕ,
    ∑ n ∈ Ioc B (B + m), (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / (B : ℝ) - 1 / ((B + m : ℕ) : ℝ) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show B + (m + 1) = (B + m) + 1 by omega, Finset.sum_Ioc_succ_top (by omega)]
    have hN : (1 : ℝ) ≤ ((B + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ B + m)
    have hcast : (((B + m + 1 : ℕ)) : ℝ) = ((B + m : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    rw [hcast] at *
    generalize ((B + m : ℕ) : ℝ) = N at *
    have key : (1 : ℝ) / ((N + 1) ^ 2) ≤ 1 / N - 1 / (N + 1) := by
      have hpos : (0 : ℝ) < N := by linarith
      rw [div_sub_div _ _ (by positivity) (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1_H2_R1.H3 := by
  intro k C
  set c := C * (k + 1) with hc
  refine ⟨4 * c + k + 2, by omega, 4 * c + k + 2, le_refl _, ?_⟩
  intro Y hY
  set B := 4 * c + k + 2 with hBdef
  rw [← Nat.mul_assoc]
  have h1 : ∑ p ∈ (Ioc B Y).filter Nat.Prime, (Y ^ 2 / p ^ 2 + 1)
      ≤ ∑ n ∈ Ioc B Y, (Y ^ 2 / n ^ 2 + 1) :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  set T := ∑ n ∈ Ioc B Y, Y ^ 2 / n ^ 2 with hT
  have h1' : ∑ n ∈ Ioc B Y, (Y ^ 2 / n ^ 2 + 1) = T + (Y - B) := by
    rw [Finset.sum_add_distrib]
    simp [hT]
  rw [h1'] at h1
  have hBT : B * T ≤ Y ^ 2 := by
    have hreal : (T : ℝ) ≤ (Y : ℝ) ^ 2 * (1 / (B : ℝ)) := by
      rw [hT]; push_cast
      have := OMA.aux_recip B (by omega) (Y - B)
      rw [show B + (Y - B) = Y by omega] at this
      calc ∑ n ∈ Ioc B Y, (((Y ^ 2 / n ^ 2 : ℕ)) : ℝ)
          ≤ ∑ n ∈ Ioc B Y, (Y : ℝ) ^ 2 * (1 / ((n : ℝ) ^ 2)) := by
            apply Finset.sum_le_sum
            intro n _
            rw [mul_one_div]
            have := Nat.cast_div_le (α := ℝ) (m := Y ^ 2) (n := n ^ 2)
            push_cast at this
            exact this
        _ = (Y : ℝ) ^ 2 * ∑ n ∈ Ioc B Y, (1 / ((n : ℝ) ^ 2)) := by rw [Finset.mul_sum]
        _ ≤ (Y : ℝ) ^ 2 * (1 / (B : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have : (0 : ℝ) ≤ 1 / ((Y : ℕ) : ℝ) := by positivity
            linarith
    have hBpos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
    have : (B : ℝ) * T ≤ (Y : ℝ) ^ 2 := by
      calc (B : ℝ) * T ≤ B * ((Y : ℝ) ^ 2 * (1 / (B : ℝ))) :=
            mul_le_mul_of_nonneg_left hreal hBpos.le
        _ = (Y : ℝ) ^ 2 := by field_simp
    exact_mod_cast this
  have h2 : c * (T + (Y - B)) < Y ^ 2 := by
    have hYB : B ≤ Y := hY
    have e1 : 4 * c * T ≤ Y ^ 2 := le_trans (Nat.mul_le_mul_right T (by omega)) hBT
    have e2 : 4 * c * Y + 2 * Y ≤ Y * Y := by
      have : 4 * c + 2 ≤ Y := by omega
      nlinarith
    have e3 : c * (Y - B) ≤ c * Y := Nat.mul_le_mul_left c (by omega)
    have hY1 : 1 ≤ Y := by omega
    nlinarith
  calc c * ∑ p ∈ (Ioc B Y).filter Nat.Prime, (Y ^ 2 / p ^ 2 + 1)
      ≤ c * (T + (Y - B)) := Nat.mul_le_mul_left c h1
    _ < Y ^ 2 := h2
