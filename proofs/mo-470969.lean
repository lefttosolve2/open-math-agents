import OMAStatements.S_mo_470969

namespace OMA.X_mo_470969

open OMA.S_mo_470969 Polynomial Finset

private theorem eq_zero_of_sum_squares_zero {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    {a b : ZMod p} (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · exact ⟨by simpa [hb] using h,hb⟩
  exfalso
  have hs : IsSquare (-1 : ZMod p) := by
    refine ⟨a/b,?_⟩
    have ha : a ^ 2 = -(b ^ 2) := eq_neg_of_add_eq_zero_left h
    rw [← pow_two, div_pow, ha]
    field_simp
  exact ((FiniteField.isSquare_neg_one_iff.mp hs) (by simpa using hp))

private theorem count_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) : count p = 1 := by
  unfold count
  have h : (univ.filter fun v : ZMod p × ZMod p × ZMod p =>
      v.1^2 + v.2.1^2 = 0 ∧ v.2.1 * (v.1 + v.2.2) = 0 ∧ v.2.1^2 + v.2.2^2 = 0) =
      {(0,0,0)} := by
    ext ⟨a,b,c⟩
    simp only [mem_filter,mem_univ,true_and,mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨h,_,h'⟩
      exact ⟨(eq_zero_of_sum_squares_zero hp h).1,
        (eq_zero_of_sum_squares_zero hp h').1,(eq_zero_of_sum_squares_zero hp h').2⟩
    · rintro ⟨rfl,rfl,rfl⟩
      simp
  rw [h,card_singleton]

theorem result : type_of% @OMA.S_mo_470969.main := by
  intro P
  by_contra! h
  have hinf : Set.Infinite {p : ℕ | p.Prime ∧ p ≡ 3 [MOD 4]} :=
    Nat.infinite_setOfPred_prime_and_modEq (by decide) (by decide)
  have hRat := hinf.image (f := fun p : ℕ => (p : ℚ))
    (by intro p hp q hq he; change (p : ℚ) = (q : ℚ) at he; exact_mod_cast he)
  have hEq : P = 1 := by
    apply eq_of_infinite_eval_eq
    apply hRat.mono
    rintro _ ⟨p,⟨hp,hm⟩,rfl⟩
    letI : Fact p.Prime := ⟨hp⟩
    simp [h p hp,count_eq_one (by simpa [Nat.ModEq] using hm)]
  have hCount : @count 5 ⟨by decide⟩ = 9 := by decide
  have hFive := h 5 (by decide)
  norm_num [hEq,hCount] at hFive

end OMA.X_mo_470969

theorem OMA.solution : type_of% @OMA.S_mo_470969.main := OMA.X_mo_470969.result
