import OMAStatements.S_mo_413703
import Mathlib

/-!
Proof of mo-413703. Expanding the product over the sign vectors, `Q` is a polynomial in the
even power sums `p_k = ∑ xᵢ^(2k)`: for three variables `Q = 2 p₂ - p₁²`, and for four
`Q = -5/3 p₁⁴ + 12 p₁² p₂ - 4 p₂² - 64/3 p₁ p₃ + 16 p₄` (both checked by `ring` after the
expansion). Power sums are invariant under permuting the coordinates (`Equiv.sum_comp`), and
even powers are invariant under changing the sign of one coordinate.
-/

open OMA.S_mo_413703

namespace OMA.P_mo_413703

theorem prod_succ {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∏ κ, f κ = ∏ κ : Fin n → Bool, (f (Fin.cons true κ) * f (Fin.cons false κ)) := by
  rw [← Fintype.prod_equiv (Fin.consEquiv fun _ => Bool) (fun p => f (Fin.cons p.1 p.2)) f
    (fun _ => rfl), Fintype.prod_prod_type, Fintype.prod_bool, ← Finset.prod_mul_distrib]

theorem prod_zero (f : (Fin 0 → Bool) → ℝ) : ∏ κ, f κ = f Fin.elim0 := by
  rw [Fintype.prod_subsingleton _ Fin.elim0]

/-- Even power sum. -/
def ps {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : ℝ := ∑ i, x i ^ (2 * k)

theorem ps_perm {n : ℕ} (k : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    ps k (x ∘ σ) = ps k x :=
  Equiv.sum_comp σ (fun i => x i ^ (2 * k))

theorem ps_flip {n : ℕ} (k : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    ps k (Function.update x i (-x i)) = ps k x := by
  unfold ps
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst h; rw [Function.update_self, pow_mul, pow_mul, neg_sq]
  · rw [Function.update_of_ne h]

theorem Q3 (x : Fin 3 → ℝ) : Q x = 2 * ps 2 x - ps 1 x ^ 2 := by
  unfold Q ps
  rw [prod_succ, prod_succ, prod_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero, Fin.cons_succ]
  simp
  ring

theorem Q4 (x : Fin 4 → ℝ) : Q x = -5 / 3 * ps 1 x ^ 4 + 12 * ps 1 x ^ 2 * ps 2 x -
    4 * ps 2 x ^ 2 - 64 / 3 * ps 1 x * ps 3 x + 16 * ps 4 x := by
  unfold Q ps
  rw [prod_succ, prod_succ, prod_succ, prod_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.cons_zero, Fin.cons_succ]
  simp
  ring

end OMA.P_mo_413703

open OMA.P_mo_413703 in
theorem OMA.solution : type_of% @OMA.S_mo_413703.main := by
  refine ⟨fun x => ⟨fun σ => ?_, fun i => ?_⟩, fun x => ⟨fun σ => ?_, fun i => ?_⟩⟩
  · rw [Q3, Q3, ps_perm, ps_perm]
  · rw [Q3, Q3, ps_flip, ps_flip]
  · rw [Q4, Q4, ps_perm, ps_perm, ps_perm, ps_perm]
  · rw [Q4, Q4, ps_flip, ps_flip, ps_flip, ps_flip]
