import OMAStatements.S_mo_231681
open OMA.S_mo_231681
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_231681.main := by
  classical
  intro k hk n d
  let s : Set ((Fin n × Fin n) →₀ ℕ) :=
    {a | BalancedDegree n d (fun i => a i)}
  change Module.finrank k (AddMonoidAlgebra.supported k k s) = _
  rw [Module.finrank_eq_nat_card_basis
    (Finsupp.basisSingleOne.map (AddMonoidAlgebra.supportedEquivFinsupp s).symm)]
  apply Nat.card_congr
  let e : ((Fin n × Fin n) →₀ ℕ) ≃ ((Fin n × Fin n) → ℕ) :=
    Finsupp.equivFunOnFinite
  refine
    { toFun := fun a => ⟨fun i => ⟨a.val i, ?_⟩, a.property⟩
      invFun := fun a => ⟨e.symm (fun i => (a.val i).val), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hb : BalancedDegree n d (fun i => a.val i) := a.property
    have hle : a.val i ≤ ∑ j, a.val j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (a.val j)) (Finset.mem_univ i)
    rw [hb.1] at hle
    exact Nat.lt_succ_of_le hle
  · have h : (fun i => e.symm (fun j => (a.val j).val) i) =
        (fun i => (a.val i).val) := e.apply_symm_apply _
    exact h.symm ▸ a.property
  · intro a
    apply Subtype.ext
    exact e.symm_apply_apply a.val
  · intro a
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact congrFun (e.apply_symm_apply (fun j => (a.val j).val)) i
