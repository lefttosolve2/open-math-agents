import OMAStatements.S_mo_216251

namespace OMA.S_mo_216251

theorem addTerm_eval_eq {m : ℕ} (t : AddTerm m) (x : Fin m → ℤ) :
    t.eval x = t.constant + ∑ j, t.coeffs j * x j := by
  induction t with
  | atom i =>
    simp only [AddTerm.eval, AddTerm.constant, AddTerm.coeffs, zero_add]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  | integer z => simp [AddTerm.eval, AddTerm.constant, AddTerm.coeffs]
  | plus a b iha ihb =>
    simp only [AddTerm.eval, AddTerm.constant, AddTerm.coeffs, iha, ihb, add_mul,
      Finset.sum_add_distrib]
    ring

end OMA.S_mo_216251

theorem OMA.solution : type_of% @OMA.S_mo_216251.main := by
  intro n m s _ F G
  refine ⟨fun i => (F i).constant, fun i => (G i).constant, fun i => (F i).coeffs,
    fun i => (G i).coeffs, ?_, ?_⟩
  · intro x
    simp only [OMA.S_mo_216251.addTerm_eval_eq]
  · simp only [OMA.S_mo_216251.addTerm_eval_eq]
