import OMAStatements.S_mo_79728
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Basic

open OMA.S_mo_79728
open scoped BigOperators

namespace OMA.P_mo_79728

lemma eq_zero_of_neg_eq {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    {e : F} (he : -e = e) : e = 0 :=
  (mul_eq_zero.mp ((two_mul e).trans (neg_eq_iff_add_eq_zero.mp he))).resolve_left h2

lemma euler_mul {R : Type} [CommRing R] (n : ℕ) (a b : Fin n → R) :
    eulerPoly n (fun i => a i * b i) = eulerPoly n a * eulerPoly n b := by
  induction n with
  | zero => simp [eulerPoly]
  | succ n ih =>
    simp only [eulerPoly, ih]
    exact mul_mul_mul_comm _ _ _ _

lemma euler_prod {R : Type} [CommRing R] (n : ℕ) (x : Fin n → R) :
    eulerPoly n x = ∏ i, x i := by
  induction n with
  | zero => simp [eulerPoly]
  | succ n ih => rw [eulerPoly, Fin.prod_univ_succ, ih]

lemma pontryagin_sq {R : Type} [CommRing R] (n : ℕ) (x : Fin n → R) :
    topPontryagin n x = eulerPoly n x ^ 2 := by
  simpa only [topPontryagin, pow_two] using euler_mul n x x

end OMA.P_mo_79728

open OMA.P_mo_79728

theorem OMA.solution : type_of% @OMA.S_mo_79728.main := by
  refine ⟨?_, @euler_mul, ?_, ?_, @pontryagin_sq, ?_, ?_, ?_, ?_⟩
  · intro F _inst
    constructor
    · intro h2 e he
      exact eq_zero_of_neg_eq h2 he
    · intro h2
      refine ⟨1, one_ne_zero, neg_eq_iff_add_eq_zero.mpr ?_⟩
      rwa [one_add_one_eq_two]
  · intro R _inst n ε x
    constructor
    · intro h
      rw [euler_mul, h, one_mul]
    · intro h
      rw [euler_mul, h, neg_one_mul]
  · intro R _inst n a b x
    have h : swapFin a b x = fun i => x (Equiv.swap a b i) := by
      funext i
      by_cases ha : i = a
      · simp only [swapFin, Equiv.swap_apply_def, if_pos ha]
      · by_cases hb : i = b
        · simp only [swapFin, Equiv.swap_apply_def, if_neg ha, if_pos hb]
        · simp only [swapFin, Equiv.swap_apply_def, if_neg ha, if_neg hb]
    rw [h, euler_prod, euler_prod]
    exact Equiv.prod_comp (Equiv.swap a b) x
  · intro R _inst n ε x h
    unfold topPontryagin
    congr 1
    funext i
    rcases h i with hi | hi <;> simp [hi, pow_two]
  · intro F _inst h2 n hn
    cases n with
    | zero => cases hn
    | succ n =>
      let x : Fin (n + 1) → F := fun _ => 1
      let y : Fin (n + 1) → F := fun i => if i = 0 then -1 else 1
      have hone : eulerPoly n (fun _ => (1 : F)) = 1 := by
        simp [euler_prod]
      have hx : eulerPoly (n + 1) x = 1 := by
        simp [x, euler_prod]
      have hy : eulerPoly (n + 1) y = -1 := by
        simpa [y, eulerPoly] using congrArg (fun z : F => -1 * z) hone
      refine ⟨x, y, ?_, ?_, ?_⟩
      · rw [pontryagin_sq, pontryagin_sq, hx, hy]
        simp [pow_two]
      · rw [hx, hy]
      · rw [hx, hy]
        intro he
        exact one_ne_zero (eq_zero_of_neg_eq h2 he.symm)
  · intro H_M H_N gStar target e₁ e₂ hg h₁ h₂
    exact hg (h₁.trans h₂.symm)
  · intro H_M H_N _instM _instN gStar hadd hk e
    obtain ⟨k, hk, hzero⟩ := hk
    refine ⟨e + k, ?_, ?_⟩
    · intro he
      apply hk
      exact add_left_cancel (he.trans (add_zero e).symm)
    · rw [hadd, hzero, add_zero]
