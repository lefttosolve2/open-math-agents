import OMAStatements.S_mo_277318

open OMA.S_mo_277318 in
theorem OMA.solution : type_of% @OMA.S_mo_277318.main := by
  intro V E _ _ _ s t
  have h : (fun (e : E) (v : V) => (if t e = v then (1 : ℚ) else 0) - (if s e = v then 1 else 0)) = LinearMap.toMatrix' (cob s t) := by
    ext; simp [cob, Pi.single_apply]
  rw [h, Matrix.rank, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix', ← Module.finrank_fintype_fun_eq_card (R := ℚ),
    ← (LinearMap.range (cob s t)).finrank_quotient_add_finrank, Nat.add_sub_cancel]
