import OMAReductions.R_oeis_a000961_R2_H2_R1
import Mathlib

lemma aux (T : Finset ℕ) (h : ∀ r ∈ T, 1 ≤ r) :
    ((∏ r ∈ T, ((r : ℤ) - 1)) ≤ ∏ r ∈ T, (r : ℤ)) ∧
    (∏ r ∈ T, (r : ℤ)) ≤
      (∏ r ∈ T, ((r : ℤ) - 1)) + ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have h2 : ∀ r ∈ T, 1 ≤ r := fun r hr => h r (Finset.mem_insert_of_mem hr)
    have ha1 : 1 ≤ a := h a (Finset.mem_insert_self _ _)
    obtain ⟨ih1, ih2⟩ := ih h2
    have hQ : 0 ≤ ∏ r ∈ T, ((r : ℤ) - 1) :=
      Finset.prod_nonneg (fun r hr => by have := h2 r hr; omega)
    have hS : (∑ r ∈ insert a T, ∏ q ∈ (insert a T).erase r, (q : ℤ)) =
        (∏ q ∈ T, (q : ℤ)) + (a : ℤ) * ∑ r ∈ T, ∏ q ∈ T.erase r, (q : ℤ) := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      have hne : a ≠ r := fun e => ha (e ▸ hr)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert]
      intro hm
      exact ha (Finset.mem_of_mem_erase hm)
    rw [hS, Finset.prod_insert ha, Finset.prod_insert ha]
    have ha2 : (1 : ℤ) ≤ a := by exact_mod_cast ha1
    have hP : (0 : ℤ) ≤ ∏ r ∈ T, (r : ℤ) := le_trans hQ ih1
    constructor
    · nlinarith
    · nlinarith

theorem OMA.solution : OMA.R_oeis_a000961_R2_H2_R1.H2 := by
  intro T _ hT
  exact (aux T (fun r hr => (hT r hr).1.one_lt.le)).2
