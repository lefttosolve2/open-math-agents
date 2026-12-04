import OMAStatements.S_mo_470969
import Mathlib

theorem OMA.count_three (p : ℕ) [hp : Fact p.Prime] (h3 : p % 4 = 3) :
    OMA.S_mo_470969.count p = 1 := by
  unfold OMA.S_mo_470969.count
  rw [Finset.card_eq_one]
  refine ⟨(0, 0, 0), ?_⟩
  ext ⟨x, y, z⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h4⟩
    by_cases hy : y = 0
    · subst hy
      simp at h1 h4
      exact ⟨h1, rfl, h4⟩
    · exfalso
      have hns : ¬ IsSquare (-1 : ZMod p) := by
        rw [ZMod.exists_sq_eq_neg_one_iff]; omega
      apply hns
      refine ⟨x / y, ?_⟩
      have : x ^ 2 = - y ^ 2 := by linear_combination h1
      rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hy hy)]
      linear_combination (-1 : ZMod p) * this
  · rintro ⟨rfl, rfl, rfl⟩
    simp

theorem OMA.count_five : @OMA.S_mo_470969.count 5 ⟨by norm_num⟩ = 9 := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_470969.main := by
  intro P
  by_contra H
  push Not at H
  have hinf : {p : ℕ | p.Prime ∧ (p : ZMod 4) = 3}.Infinite :=
    Nat.infinite_setOfPred_prime_and_eq_mod (by decide)
  have hP : P = Polynomial.C 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ (hinf.image (Nat.cast_injective.injOn :
      Set.InjOn (fun n : ℕ => (n : ℚ)) _))
    rintro _ ⟨p, ⟨hp, hp3⟩, rfl⟩
    have h3 : p % 4 = 3 := by
      have := congrArg ZMod.val hp3
      rw [ZMod.val_natCast] at this
      exact this.trans rfl
    have := Fact.mk hp
    simp only [Set.mem_ofPred_eq, Polynomial.eval_C]
    rw [H p hp, OMA.count_three p h3]
    simp
  have := H 5 (by norm_num)
  rw [hP, OMA.count_five] at this
  norm_num at this
