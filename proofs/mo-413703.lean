import OMAStatements.S_mo_413703
import Mathlib

open OMA.S_mo_413703

lemma prod_bool_fun {m : ℕ} {β : Type*} [CommMonoid β] (f : (Fin (m+1) → Bool) → β) :
    ∏ κ, f κ = ∏ κ : Fin m → Bool, (f (Fin.cons true κ) * f (Fin.cons false κ)) := by
  rw [← (Fin.consEquiv (fun _ => Bool)).prod_comp, Fintype.prod_prod_type, Fintype.prod_bool]
  rw [← Finset.prod_mul_distrib]
  rfl

lemma Q3 (x : Fin 3 → ℝ) : Q x = (x 2 + x 0 + x 1) * (x 2 - x 0 + x 1) *
    ((x 2 + x 0 - x 1) * (x 2 - x 0 - x 1)) := by
  unfold Q
  simp only [prod_bool_fun, Fin.sum_univ_succ, Fin.sum_univ_zero, Fintype.prod_unique,
    Fin.cons_zero, Fin.cons_succ]
  simp
  ring

lemma Q4 (x : Fin 4 → ℝ) : Q x = (x 3 + x 0 + x 1 + x 2) * (x 3 - x 0 + x 1 + x 2) *
    ((x 3 + x 0 - x 1 + x 2) * (x 3 - x 0 - x 1 + x 2)) *
    ((x 3 + x 0 + x 1 - x 2) * (x 3 - x 0 + x 1 - x 2) *
    ((x 3 + x 0 - x 1 - x 2) * (x 3 - x 0 - x 1 - x 2))) := by
  unfold Q
  simp only [prod_bool_fun, Fin.sum_univ_succ, Fin.sum_univ_zero, Fintype.prod_unique,
    Fin.cons_zero, Fin.cons_succ]
  simp
  ring

lemma perm_inv {n : ℕ} (h : ∀ (x : Fin (n+1) → ℝ) (a b : Fin (n+1)), Q (x ∘ Equiv.swap a b) = Q x)
    (σ : Equiv.Perm (Fin (n+1))) : ∀ x : Fin (n+1) → ℝ, Q (x ∘ σ) = Q x := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => intro x; rfl
  | swap_mul f a b _ ih =>
    intro x
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ih, h]

theorem OMA.solution : type_of% @OMA.S_mo_413703.main := by
  refine ⟨fun x => ⟨fun σ => perm_inv ?_ σ x, ?_⟩, fun x => ⟨fun σ => perm_inv ?_ σ x, ?_⟩⟩
  · intro y a b
    rw [Q3, Q3]
    fin_cases a <;> fin_cases b <;> simp [Equiv.swap_apply_def] <;> ring
  · intro i
    rw [Q3, Q3]
    fin_cases i <;> simp [Function.update] <;> ring
  · intro y a b
    rw [Q4, Q4]
    fin_cases a <;> fin_cases b <;> simp [Equiv.swap_apply_def] <;> ring
  · intro i
    rw [Q4, Q4]
    fin_cases i <;> simp [Function.update] <;> ring
