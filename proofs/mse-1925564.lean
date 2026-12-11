import OMAStatements.S_mse_1925564
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1925564.main := by
  intro n x m M h2 h1 _ hm _ hM
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at h2
    · exact h
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : ∑ k, (x k - m) * (x k - M) ≤ 0 :=
    Finset.sum_nonpos (fun k _ => mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hm k)) (sub_nonpos.mpr (hM k)))
  have e : ∀ k, (x k - m) * (x k - M) = x k ^ 2 - (m + M) * x k + m * M := fun k => by ring
  rw [Finset.sum_congr rfl (fun k _ => e k)] at hle
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, h2, h1,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  rw [le_div_iff₀ hnr]
  nlinarith
