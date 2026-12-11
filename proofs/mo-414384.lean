import OMAStatements.S_mo_414384

open OMA.S_mo_414384

-- Soundness: every derivable sequent is valid under the valuation making all atoms true.
def ev : F → Prop
  | .bot => False
  | .neg a => ¬ev a
  | .conj a b => ev a ∧ ev b
  | .disj a b => ev a ∨ ev b
  | _ => True

theorem OMA.solution : type_of% @OMA.S_mo_414384.main := by
  suffices ∀ {Γ Δ}, PK Γ Δ → (∀ a ∈ Γ, ev a) → ∃ b ∈ Δ, ev b by simpa using @this [] []
  intro Γ Δ h
  induction h with
  | exL p _ ih => simpa [p.mem_iff] using ih
  | exR p _ ih => simpa [p.mem_iff] using ih
  | cut _ _ i j =>
    simp_all [or_imp, forall_and, or_and_right, exists_or]
    exact fun A B => (i A).elim (.inr <| j · B) .inl
  | _ => simp_all [ev] <;> tauto
