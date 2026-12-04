import OMAStatements.S_mo_231449
import Mathlib

/-- A fixed-point-free involution of a finite type with `c` elements has sign `(-1) ^ (c / 2)`. -/
theorem OMA.sign_of_fixedPointFree_involution {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (h2 : σ ^ 2 = 1) (hfix : ∀ x, σ x ≠ x) :
    Equiv.Perm.sign σ = (-1) ^ (Fintype.card α / 2) := by
  have hall : ∀ n ∈ σ.cycleType, n = 2 := fun n hn =>
    le_antisymm
      (Nat.le_of_dvd zero_lt_two
        ((Equiv.Perm.dvd_of_mem_cycleType hn).trans (orderOf_dvd_of_pow_eq_one h2)))
      (Equiv.Perm.two_le_of_mem_cycleType hn)
  have hrep : σ.cycleType = Multiset.replicate (Multiset.card σ.cycleType) 2 :=
    Multiset.eq_replicate_card.2 hall
  have hsupp : σ.support = Finset.univ := by
    ext x
    simp [hfix x]
  have hsum : σ.cycleType.sum = Fintype.card α := by
    rw [Equiv.Perm.sum_cycleType, hsupp, Finset.card_univ]
  have hsum2 : Multiset.card σ.cycleType * 2 = Fintype.card α := by
    rw [← hsum]
    conv_rhs => rw [hrep]
    simp
  rw [Equiv.Perm.sign_of_cycleType, hsum, ← hsum2,
    Nat.mul_div_cancel _ (by norm_num : 0 < 2), pow_add,
    Even.neg_one_pow (even_two.mul_left _), one_mul]

/-- Left multiplication by a transposition on `Perm (Fin n)` has sign `(-1) ^ (n ! / 2)`. -/
theorem OMA.sign_mulLeft_swap (n : ℕ) (x y : Fin n) (hxy : x ≠ y) :
    Equiv.Perm.sign (Equiv.mulLeft (Equiv.swap x y)) = (-1) ^ (n.factorial / 2) := by
  have h := OMA.sign_of_fixedPointFree_involution (Equiv.mulLeft (Equiv.swap x y))
    (by
      ext f : 1
      simp [pow_two])
    (by
      intro f hf
      have hf' : Equiv.swap x y * f = f := hf
      rw [mul_eq_right, Equiv.swap_eq_one_iff] at hf'
      exact hxy hf')
  rw [h, Fintype.card_perm, Fintype.card_fin]

theorem OMA.solution : type_of% @OMA.S_mo_231449.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn g
    induction g using Equiv.Perm.swap_induction_on with
    | one => simp
    | swap_mul f x y hxy ih =>
      rw [Equiv.mulLeft_mul, map_mul, ih, mul_one, OMA.sign_mulLeft_swap n x y hxy]
      obtain ⟨k, hk⟩ := Nat.dvd_factorial (by norm_num : 0 < 4) hn
      have h2 : n.factorial / 2 = 2 * k := by omega
      rw [h2]
      exact Even.neg_one_pow (even_two_mul k)
  · rw [OMA.sign_mulLeft_swap 2 0 1 (by decide)]
    decide
  · rw [OMA.sign_mulLeft_swap 3 0 1 (by decide)]
    decide
