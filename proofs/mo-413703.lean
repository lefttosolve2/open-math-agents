import OMAStatements.S_mo_413703

open OMA.S_mo_413703

namespace OMA.X_mo_413703

theorem prod_fun_succ {m : ℕ} (f : (Fin (m + 1) → Bool) → ℝ) :
    ∏ κ, f κ = ∏ b : Bool, ∏ κ : Fin m → Bool, f (Fin.cons b κ) := by
  rw [← (Fin.consEquiv (fun _ => Bool)).prod_comp, Fintype.prod_prod_type]
  rfl

def ps {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ := ∑ i, x i ^ k

theorem ps_perm {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    ps (x ∘ σ) k = ps x k := Equiv.sum_comp σ (fun i => x i ^ k)

theorem ps_flip {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (k : ℕ) (hk : Even k) :
    ps (Function.update x i (-x i)) k = ps x k := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj; simp [Function.update_self, hk.neg_pow]
  · simp [Function.update_of_ne hj]

theorem Q3 (x : Fin 3 → ℝ) : Q x = 2 * ps x 4 - ps x 2 ^ 2 := by
  simp only [Q, prod_fun_succ, Fintype.prod_bool, Fintype.prod_unique, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Finset.univ_eq_empty, Finset.sum_empty, ps,
    Fin.sum_univ_three]
  simp
  ring

theorem Q4 (x : Fin 4 → ℝ) :
    Q x = -5 / 3 * ps x 2 ^ 4 + 12 * ps x 2 ^ 2 * ps x 4 - 4 * ps x 4 ^ 2 -
      64 / 3 * ps x 2 * ps x 6 + 16 * ps x 8 := by
  simp only [Q, prod_fun_succ, Fintype.prod_bool, Fintype.prod_unique, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Finset.univ_eq_empty, Finset.sum_empty, ps,
    Fin.sum_univ_four]
  simp
  ring

end OMA.X_mo_413703

open OMA.X_mo_413703 in
theorem OMA.solution : type_of% @OMA.S_mo_413703.main := by
  refine ⟨fun x => ⟨fun σ => ?_, fun i => ?_⟩, fun x => ⟨fun σ => ?_, fun i => ?_⟩⟩
  · rw [Q3, Q3, ps_perm, ps_perm]
  · rw [Q3, Q3, ps_flip _ _ _ (by decide), ps_flip _ _ _ (by decide)]
  · rw [Q4, Q4, ps_perm, ps_perm, ps_perm, ps_perm]
  · rw [Q4, Q4, ps_flip _ _ _ (by decide), ps_flip _ _ _ (by decide),
      ps_flip _ _ _ (by decide), ps_flip _ _ _ (by decide)]
