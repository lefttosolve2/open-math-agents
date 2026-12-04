import OMAStatements.S_mse_3396302
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3396302.main := by
  intro n x hn hs hq
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_max x
  obtain ⟨j, hj⟩ := Finite.exists_min x
  refine ⟨i, j, ?_⟩
  have key : ∑ k, (x k - x j) * (x k - x i) ≤ 0 :=
    Finset.sum_nonpos (fun k _ => by nlinarith [hi k, hj k])
  have hterm : ∀ k, (x k - x j) * (x k - x i) = x k ^ 2 - (x j + x i) * x k + x j * x i := fun k => by ring
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hs, hq] at key
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn']
  nlinarith [key]
