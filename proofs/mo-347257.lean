import OMAStatements.S_mo_347257

open OMA.S_mo_347257
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_347257.main := by
  intro r k m t _ _
  classical
  have hcount (n : ℕ) (counts : Fin r → ℕ) :
      successfulWords k m n counts =
        ∑ word : Fin n → Fin r, if reached k m (counts + frequency word) then 1 else 0 := by
    induction n generalizing counts with
    | zero =>
      have hfreq (w : Fin 0 → Fin r) : frequency w = 0 := by
        funext i
        simp [frequency]
      simp [successfulWords, hfreq]
    | succ n ih =>
      simp only [successfulWords, ih]
      rw [← Fintype.sum_prod_type' (fun i word =>
        if reached k m (update counts i + frequency word) then 1 else 0)]
      apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => Fin r))
      rintro ⟨i, w⟩
      congr 2
      funext a
      simp only [Pi.add_apply, frequency, update, Fin.consEquiv, Equiv.coe_fn_mk,
        Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_assoc]
  congr 1
  norm_cast
  rw [hcount]
  simp only [zero_add, Finset.card_filter]
