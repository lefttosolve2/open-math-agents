import OMAStatements.S_mo_67553
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_67553.main := by
  constructor
  · intro R _ fx gx a b
    ring
  · intro n hn f g
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    let F : ℝ := ∑ i, f i
    let G : ℝ := ∑ i, g i
    let Q : ℝ := ∑ i, f i * g i
    change (∑ i, (f i - F / n) * (g i - G / n)) / n =
      Q / n - (F / n) * (G / n)
    have hpoint (i : Fin n) :
        (f i - F / n) * (g i - G / n) =
          (f i * g i - F / n * g i - f i * (G / n) + F / n * (G / n)) := by ring
    simp_rw [hpoint]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [F, G, Q]
    field_simp
    ring
