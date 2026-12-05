import OMAStatements.S_mo_449793

theorem OMA.solution : type_of% @OMA.S_mo_449793.main := by
  have hs (F : (Fin 2 → Bool) → ℚ) :
      ∑ f, F f = ∑ p : Bool × Bool, F ![p.1,p.2] := by
    apply Fintype.sum_equiv (finTwoArrowEquiv Bool)
    intro f
    exact congrArg F ((finTwoArrowEquiv Bool).symm_apply_apply f).symm
  have hb (g : Bool → ℚ) : ∑ b, g b = g false + g true := by
    change Finset.univ.sum g = _
    rw [show (Finset.univ : Finset Bool) = {false,true} by decide]
    simp
  constructor <;> rw [hs, Fintype.sum_prod_type, hb] <;> simp_rw [hb] <;> norm_num
