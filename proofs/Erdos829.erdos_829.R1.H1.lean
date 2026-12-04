import OMAReductions.R_Erdos829_erdos_829_R1
import Mathlib

open AdditiveCombinatorics Asymptotics Filter
open scoped Classical
open Finset

namespace OMAE829

lemma sumRep_le (n : ℕ) :
    sumRep Erdos829.cubes n ≤
      ((Finset.range (n + 1)).filter fun a => ∃ b : ℕ, a ^ 3 + b ^ 3 = n).card := by
  rw [sumRep_def]
  set S := (Finset.range (n + 1)).filter fun a => ∃ b : ℕ, a ^ 3 + b ^ 3 = n
  have hsub : ((antidiagonal n).filter
      (fun (p : ℕ × ℕ) ↦ p.1 ∈ Erdos829.cubes ∧ p.2 ∈ Erdos829.cubes)) ⊆
      S.image (fun a => (a ^ 3, n - a ^ 3)) := by
    intro p hp
    rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    obtain ⟨hsum, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hp
    rw [Finset.mem_image]
    refine ⟨a, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, b, by rw [ha, hb]; exact hsum⟩
      have : a ≤ a ^ 3 := Nat.le_self_pow (by norm_num) a
      omega
    · ext
      · simp [ha]
      · simp only
        omega
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

end OMAE829

theorem OMA.solution : OMA.R_Erdos829_erdos_829_R1.H1 := by
  rintro ⟨C, K, N, h⟩
  refine ⟨C, ?_⟩
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  apply IsBigO.of_bound ((K : ℝ) * (1 / Real.log 2) ^ C)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hnr
  have h1 : (sumRep Erdos829.cubes n : ℝ) ≤ (K : ℝ) * ((Nat.log 2 n : ℕ) : ℝ) ^ C := by
    have := (OMAE829.sumRep_le n).trans (h n hnN)
    exact_mod_cast this
  have h2 : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.log n * (1 / Real.log 2) := by
    have := Real.natLog_le_logb n 2
    rw [Real.logb] at this
    push_cast at this
    rw [mul_one_div]; exact this
  have h3 : ((Nat.log 2 n : ℕ) : ℝ) ^ C ≤ (Real.log n * (1 / Real.log 2)) ^ C :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h2 C
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (pow_nonneg hlogn C)]
  calc (sumRep Erdos829.cubes n : ℝ) ≤ (K : ℝ) * ((Nat.log 2 n : ℕ) : ℝ) ^ C := h1
    _ ≤ (K : ℝ) * (Real.log n * (1 / Real.log 2)) ^ C :=
        mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    _ = (K : ℝ) * (1 / Real.log 2) ^ C * Real.log n ^ C := by rw [mul_pow]; ring
