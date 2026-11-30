import OMAReductions.R_oeis_a080149_R1
import Mathlib
open Polynomial
namespace A5A080149

lemma quad_facts (c : ℤ) (hc : 0 < c) :
    1 ≤ (X ^ 2 + C c : ℤ[X]).degree ∧ Irreducible (X ^ 2 + C c : ℤ[X]) ∧
      0 < (X ^ 2 + C c : ℤ[X]).leadingCoeff := by
  have hm : (X ^ 2 + C c : ℤ[X]).Monic := monic_X_pow_add_C c two_ne_zero
  have hd : (X ^ 2 + C c : ℤ[X]).natDegree = 2 := natDegree_X_pow_add_C
  refine ⟨?_, ?_, ?_⟩
  · rw [degree_eq_natDegree hm.ne_zero, hd]; norm_num
  · rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    apply Multiset.eq_zero_of_forall_notMem
    intro r hr
    rw [mem_roots hm.ne_zero, IsRoot, eval_add, eval_pow, eval_X, eval_C] at hr
    nlinarith [sq_nonneg r]
  · rw [hm.leadingCoeff]; norm_num

end A5A080149

theorem OMA.solution : OMA.R_oeis_a080149_R1.H2 := by
  show (1 ≤ (X ^ 2 + 1 : ℤ[X]).degree ∧ Irreducible (X ^ 2 + 1 : ℤ[X]) ∧
      0 < (X ^ 2 + 1 : ℤ[X]).leadingCoeff) ∧
    (1 ≤ (X ^ 2 + 3 : ℤ[X]).degree ∧ Irreducible (X ^ 2 + 3 : ℤ[X]) ∧
      0 < (X ^ 2 + 3 : ℤ[X]).leadingCoeff) ∧
    (∀ p : ℕ, p.Prime → ∃ n : ℕ,
      ¬ (p : ℤ) ∣ ((n : ℤ) ^ 2 + 1) ∧ ¬ (p : ℤ) ∣ ((n : ℤ) ^ 2 + 3))
  refine ⟨?_, ?_, ?_⟩
  · simpa using A5A080149.quad_facts 1 one_pos
  · have h := A5A080149.quad_facts 3 (by norm_num)
    have e : (C 3 : ℤ[X]) = 3 := rfl
    rw [e] at h
    exact h
  · intro p hp
    have h2 := hp.two_le
    by_cases h3 : p = 3
    · subst h3
      refine ⟨1, ?_, ?_⟩ <;> norm_num
    · refine ⟨0, ?_, ?_⟩
      · intro h
        have : (p : ℤ) ∣ 1 := by simpa using h
        have : p ∣ 1 := by exact_mod_cast this
        exact hp.one_lt.ne' (Nat.dvd_one.mp this)
      · intro h
        have : (p : ℤ) ∣ 3 := by simpa using h
        have h' : p ∣ 3 := by exact_mod_cast this
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h'
        exact h3 this
