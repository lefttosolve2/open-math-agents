import OMAReductions.R_Erdos950_erdos_950_parts_i_R1
import Mathlib

namespace OMA.Aux_Erdos950_erdos_950_parts_i_R1_H1

open Filter

/-- The catalogue sum over the reals is the cast of the rational sum of the hypothesis. -/
lemma f_eq (n : ℕ) : Erdos950.f n =
    ((∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℚ) / (n - p : ℚ) : ℚ) : ℝ) := by
  unfold Erdos950.f
  push_cast
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Nat.prime_iff]

/-- A real squeezed between 1 - 1/m and 1 + 1/m for every m ≥ 1 equals 1. -/
lemma real_eq_one (r : ℝ) (h1 : ∀ m : ℕ, 1 ≤ m → 1 - 1 / (m : ℝ) ≤ r)
    (h2 : ∀ m : ℕ, 1 ≤ m → r ≤ 1 + 1 / (m : ℝ)) : r = 1 := by
  apply le_antisymm
  · by_contra hc
    have hpos : 0 < r - 1 := by linarith [not_le.mp hc]
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (r - 1))
    have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
    have hm1 : 1 ≤ m := by exact_mod_cast hm0
    have h := h2 m hm1
    have h3 : 1 / (m : ℝ) < r - 1 := by
      rw [div_lt_iff₀ hm0]
      rw [div_lt_iff₀ hpos] at hm
      linarith
    linarith
  · by_contra hc
    have hpos : 0 < 1 - r := by linarith [not_le.mp hc]
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - r))
    have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
    have hm1 : 1 ≤ m := by exact_mod_cast hm0
    have h := h1 m hm1
    have h3 : 1 / (m : ℝ) < 1 - r := by
      rw [div_lt_iff₀ hm0]
      rw [div_lt_iff₀ hpos] at hm
      linarith
    linarith

end OMA.Aux_Erdos950_erdos_950_parts_i_R1_H1

open Filter OMA.Aux_Erdos950_erdos_950_parts_i_R1_H1 in
theorem OMA.solution : OMA.R_Erdos950_erdos_950_parts_i_R1.H1 := by
  rintro ⟨hlo, hhi⟩
  have lo : ∀ m : ℕ, 1 ≤ m → ((1 - 1 / (m : ℝ) : ℝ) : EReal) ≤
      atTop.liminf (fun n : ℕ ↦ (Erdos950.f n : EReal)) := by
    intro m hm
    obtain ⟨N, hN⟩ := hlo m hm
    apply Filter.le_liminf_of_le
    · isBoundedDefault
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [EReal.coe_le_coe_iff, f_eq]
    have h := (Rat.cast_le (K := ℝ)).mpr (hN n hn)
    push_cast at h ⊢
    exact h
  have hi : ∀ m : ℕ, 1 ≤ m → atTop.liminf (fun n : ℕ ↦ (Erdos950.f n : EReal)) ≤
      ((1 + 1 / (m : ℝ) : ℝ) : EReal) := by
    intro m hm
    apply Filter.liminf_le_of_frequently_le
    · rw [Filter.frequently_atTop]
      intro N
      obtain ⟨n, hn, h⟩ := hhi m hm N
      refine ⟨n, hn, ?_⟩
      rw [EReal.coe_le_coe_iff, f_eq]
      have h' := (Rat.cast_le (K := ℝ)).mpr h
      push_cast at h' ⊢
      exact h'
    · isBoundedDefault
  generalize atTop.liminf (fun n : ℕ ↦ (Erdos950.f n : EReal)) = L at lo hi
  have hbot : L ≠ ⊥ := by
    intro hb
    have h := lo 1 le_rfl
    rw [hb] at h
    exact absurd (le_bot_iff.mp h) (EReal.coe_ne_bot _)
  have htop : L ≠ ⊤ := by
    intro ht
    have h := hi 1 le_rfl
    rw [ht] at h
    exact absurd (top_le_iff.mp h) (EReal.coe_ne_top _)
  lift L to ℝ using ⟨htop, hbot⟩
  have hL : L = 1 := real_eq_one L (fun m hm => by exact_mod_cast lo m hm)
    (fun m hm => by exact_mod_cast hi m hm)
  rw [hL]
  rfl
