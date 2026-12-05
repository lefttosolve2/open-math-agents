import OMAReductions.R_Erdos1210_erdos_1210_R1_H2_R1

/-!
Bridge step: the cleared-denominator natural-number inequality
`Q * ∑ P / b ≤ P * ∑ Q / p + C * P * Q` implies the rational reciprocal-sum bound
`∑ 1 / b ≤ ∑ 1 / p + C`. Each `b` divides `P` and each prime `p` divides `Q`, so the
natural divisions are exact; casting to `ℚ` and dividing by `P * Q > 0` gives the bound.
-/

namespace OMAErdos1210Bridge

open Finset

lemma sum_cast_div (T : Finset ℕ) (hpos : ∀ t ∈ T, 0 < t) :
    (∑ t ∈ T, (((∏ s ∈ T, s) / t : ℕ) : ℚ)) =
      ((∏ s ∈ T, s : ℕ) : ℚ) * ∑ t ∈ T, (1 : ℚ) / (t : ℚ) := by
  rw [mul_sum]
  refine sum_congr rfl (fun t ht => ?_)
  have hd : t ∣ ∏ s ∈ T, s := dvd_prod_of_mem _ ht
  have ht0 : (t : ℚ) ≠ 0 := by exact_mod_cast (hpos t ht).ne'
  rw [Nat.cast_div hd ht0]
  ring

end OMAErdos1210Bridge

open Finset in
theorem OMA.solution : OMA.R_Erdos1210_erdos_1210_R1_H2_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨C, fun n B hB hcop => ?_⟩
  have h := hC n B hB hcop
  simp only at h
  have hBpos : ∀ b ∈ B, 0 < b := fun b hb => by have := (hB b hb).1; omega
  have hSpos : ∀ p ∈ (range n).filter Nat.Prime, 0 < p :=
    fun p hp => (mem_filter.1 hp).2.pos
  have hP : (0 : ℚ) < ((∏ b ∈ B, b : ℕ) : ℚ) := by exact_mod_cast prod_pos hBpos
  have hQ : (0 : ℚ) < ((∏ p ∈ (range n).filter Nat.Prime, p : ℕ) : ℚ) := by
    exact_mod_cast prod_pos hSpos
  have hq := (Nat.cast_le (α := ℚ)).2 h
  push_cast only [Nat.cast_mul, Nat.cast_add, Nat.cast_sum] at hq
  rw [OMAErdos1210Bridge.sum_cast_div B hBpos,
    OMAErdos1210Bridge.sum_cast_div _ hSpos] at hq
  set P : ℚ := ((∏ b ∈ B, b : ℕ) : ℚ)
  set Q : ℚ := ((∏ p ∈ (range n).filter Nat.Prime, p : ℕ) : ℚ)
  set X := ∑ b ∈ B, (1 : ℚ) / (b : ℚ)
  set Y := ∑ p ∈ (range n).filter Nat.Prime, (1 : ℚ) / (p : ℚ)
  have hPQ : 0 < P * Q := mul_pos hP hQ
  have : (P * Q) * X ≤ (P * Q) * (Y + C) := by linarith
  exact le_of_mul_le_mul_left this hPQ
