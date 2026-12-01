import OMAStatements.S_mo_258536
import Mathlib

open OMA.S_mo_258536

namespace OMA.P258536

def g (n l : ℕ) : ℕ := if 2 * l ≤ n then 2 * l else 2 * n + 1 - 2 * l

theorem sin_perm (n : ℕ) :
    ∏ l ∈ Finset.Icc 1 n, Real.sin (2 * Real.pi * (l : ℝ) / (2 * n + 1)) =
      ∏ m ∈ Finset.Icc 1 n, Real.sin (Real.pi * (m : ℝ) / (2 * n + 1)) := by
  refine Finset.prod_bij (fun l _ => g n l) ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_Icc] at hl ⊢
    unfold g
    split_ifs <;> omega
  · intro a ha b hb h
    rw [Finset.mem_Icc] at ha hb
    unfold g at h
    split_ifs at h <;> omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    by_cases h : m % 2 = 0
    · refine ⟨m / 2, ?_, ?_⟩
      · rw [Finset.mem_Icc]; omega
      · unfold g; split_ifs <;> omega
    · refine ⟨(2 * n + 1 - m) / 2, ?_, ?_⟩
      · rw [Finset.mem_Icc]; omega
      · unfold g; split_ifs <;> omega
  · intro l hl
    rw [Finset.mem_Icc] at hl
    have hN : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    unfold g
    split_ifs with h
    · push_cast; congr 1; ring
    · have h2 : ((2 * n + 1 - 2 * l : ℕ) : ℝ) = 2 * n + 1 - 2 * l := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [h2]
      rw [← Real.sin_pi_sub]
      congr 1
      field_simp

theorem prod_cos (n : ℕ) : ∏ l ∈ Finset.Icc 1 n, (2 * Real.cos (Real.pi * (l : ℝ) / (2 * n + 1))) = 1 := by
  have hN : (0 : ℝ) < 2 * n + 1 := by positivity
  have hsinpos : 0 < ∏ m ∈ Finset.Icc 1 n, Real.sin (Real.pi * (m : ℝ) / (2 * n + 1)) := by
    apply Finset.prod_pos
    intro m hm
    simp only [Finset.mem_Icc] at hm
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact div_pos (mul_pos Real.pi_pos (by exact_mod_cast hm.1)) hN
    · rw [div_lt_iff₀ hN]
      have : (m : ℝ) ≤ n := by exact_mod_cast hm.2
      nlinarith [Real.pi_pos]
  have key := sin_perm n
  have h2 : ∀ l ∈ Finset.Icc 1 n, Real.sin (2 * Real.pi * (l : ℝ) / (2 * n + 1)) =
      (2 * Real.cos (Real.pi * (l : ℝ) / (2 * n + 1))) * Real.sin (Real.pi * (l : ℝ) / (2 * n + 1)) := by
    intro l _
    rw [show 2 * Real.pi * (l : ℝ) / (2 * n + 1) = 2 * (Real.pi * (l : ℝ) / (2 * n + 1)) by ring,
      Real.sin_two_mul]
    ring
  rw [Finset.prod_congr rfl h2, Finset.prod_mul_distrib] at key
  have := mul_right_cancel₀ hsinpos.ne' (key.trans (one_mul _).symm)
  exact this

theorem K1 (n : ℕ) : K 1 n = 1 := by
  unfold K
  have h : ∏ l ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.Icc 1 n),
      ∑ j : Fin 1, 4 * Real.cos (Real.pi * (l j : ℝ) / (2 * n + 1)) ^ 2 =
      ∏ m ∈ Finset.Icc 1 n, (2 * Real.cos (Real.pi * (m : ℝ) / (2 * n + 1))) ^ 2 := by
    refine Finset.prod_bij' (fun l _ => l 0) (fun m _ => fun _ => m) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      simpa using Fintype.mem_piFinset.1 hl 0
    · intro m hm
      simp only [Fintype.mem_piFinset]
      intro _; exact hm
    · intro l hl
      funext j
      simp [Subsingleton.elim j 0]
    · intro m hm; rfl
    · intro l hl
      simp [Fin.sum_univ_one]
      ring
  rw [h, Finset.prod_pow, prod_cos]
  simp

end OMA.P258536

open OMA.P258536 in
theorem OMA.solution : type_of% @OMA.S_mo_258536.main := by
  intro n
  exact K1 n
