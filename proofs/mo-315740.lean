import OMAStatements.S_mo_315740
import Mathlib

-- Problem mo-315740: the guess max_H m_H = (n - 1)! is false. For n = 4, v = (1, 2, 3, 4) and
-- the hyperplane x₁ + x₂ = x₃ + x₄ (equivalently x₁ + x₂ = 5), 8 = 4 · 2! permutations of v lie
-- in H, while 3! = 6; in general n (n - 2)! > (n - 1)! for even n via x₁ + x₂ = n + 1.

open OMA.S_mo_315740

namespace OMA.P_mo_315740

theorem count_int :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) =>
      ∑ i, (![1, 1, -1, -1] : Fin 4 → ℤ) i * (![1, 2, 3, 4] : Fin 4 → ℤ) (σ i) = 0).card = 8 := by
  decide

theorem main_disproof : ¬ (type_of% @OMA.S_mo_315740.main) := by
  intro h
  have h1 := (h 4 (by norm_num) ![1, 2, 3, 4] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all)
    (by intro i; fin_cases i <;> simp)).1 ![1, 1, -1, -1] (by
      intro hc
      have := congrFun hc 0
      simp at this)
  have hm : mH (![1, 2, 3, 4] : Fin 4 → ℝ) ![1, 1, -1, -1] = 8 := by
    classical
    unfold mH
    rw [← count_int]
    congr 1
    apply Finset.filter_congr
    intro σ _
    have : (∑ i, (![1, 1, -1, -1] : Fin 4 → ℝ) i * (![1, 2, 3, 4] : Fin 4 → ℝ) (σ i)) =
        ((∑ i, (![1, 1, -1, -1] : Fin 4 → ℤ) i * (![1, 2, 3, 4] : Fin 4 → ℤ) (σ i) : ℤ) : ℝ) := by
      push_cast
      congr 1
      ext i
      congr 1
      · fin_cases i <;> simp
      · generalize σ i = j
        fin_cases j <;> simp
    rw [this]
    exact_mod_cast Iff.rfl
  rw [hm] at h1
  norm_num [Nat.factorial] at h1

end OMA.P_mo_315740

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315740.main) := OMA.P_mo_315740.main_disproof
