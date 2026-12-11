import OMAStatements.S_mo_79728
import Mathlib

-- Problem: mo-79728
-- Upstream: https://mathoverflow.net/questions/79728
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_79728

open OMA.S_mo_79728
open scoped BigOperators

lemma euler_eq_prod {R : Type} [CommMonoid R] (n : ℕ) (x : Fin n → R) :
    eulerPoly n x = ∏ i, x i := by
  induction n with
  | zero => simp [eulerPoly]
  | succ n ih => rw [eulerPoly, ih, Fin.prod_univ_succ]

lemma euler_mul {R : Type} [CommMonoid R] (n : ℕ) (ε x : Fin n → R) :
    eulerPoly n (fun i => ε i * x i) = eulerPoly n ε * eulerPoly n x := by
  simp only [euler_eq_prod, Finset.prod_mul_distrib]

lemma pontryagin_eq_square {R : Type} [CommRing R] (n : ℕ) (x : Fin n → R) :
    topPontryagin n x = (eulerPoly n x) ^ 2 := by
  simp only [topPontryagin, euler_eq_prod, Finset.prod_pow]

lemma eq_zero_of_neg_eq {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (e : F)
    (he : -e = e) : e = 0 := by
  have h : (2 : F) * e = 0 := by
    rw [two_mul, ← neg_eq_iff_add_eq_zero]
    exact he
  exact (mul_eq_zero.mp h).resolve_left h2

end OMA.Aux_mo_79728

theorem OMA.solution : type_of% @OMA.S_mo_79728.main := by
  open OMA.S_mo_79728 OMA.Aux_mo_79728 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _
    refine ⟨eq_zero_of_neg_eq, ?_⟩
    intro h2
    refine ⟨1, one_ne_zero, ?_⟩
    rw [neg_eq_iff_add_eq_zero, one_add_one_eq_two]
    exact h2
  · intro R _ n ε x
    exact euler_mul n ε x
  · intro R _ n ε x
    rw [euler_mul]
    constructor
    · intro h
      rw [h, one_mul]
    · intro h
      rw [h, neg_one_mul]
  · intro R _ n a b x
    rw [euler_eq_prod, euler_eq_prod]
    refine Fintype.prod_equiv (Equiv.swap a b) _ _ (fun i => ?_)
    unfold swapFin
    rw [Equiv.swap_apply_def]
    split_ifs <;> rfl
  · intro R _ n x
    exact pontryagin_eq_square n x
  · intro R _ n ε x hε
    unfold topPontryagin
    congr 1
    funext i
    rcases hε i with hi | hi <;> simp [hi]
  · intro F _ h2 n hn
    cases n with
    | zero => omega
    | succ n =>
      let x : Fin (n + 1) → F := fun _ => 1
      let y : Fin (n + 1) → F := fun i => if i = 0 then -1 else 1
      have hx : eulerPoly (n + 1) x = 1 := by
        simp [euler_eq_prod, x]
      have hy : eulerPoly (n + 1) y = -1 := by
        simp [eulerPoly, y, euler_eq_prod]
      refine ⟨x, y, ?_, ?_, ?_⟩
      · rw [pontryagin_eq_square, pontryagin_eq_square, hx, hy, neg_sq]
      · rw [hx, hy]
      · rw [hx, hy]
        intro h
        exact one_ne_zero (eq_zero_of_neg_eq h2 1 h.symm)
  · intro H_M H_N gStar target e₁ e₂ hg h₁ h₂
    exact hg (h₁.trans h₂.symm)
  · intro H_M H_N _ _ gStar hadd ⟨k, hk, hgk⟩ e
    refine ⟨e + k, ?_, by rw [hadd, hgk, add_zero]⟩
    intro he
    exact hk (add_left_cancel (he.trans (add_zero e).symm))
