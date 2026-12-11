import OMAStatements.S_mo_81364

open Finset OMA.S_mo_81364

namespace OMA.S_mo_81364_Proof

private noncomputable def atomEquivFace {m n : ℕ} (u : Fin m → Exp n) (a : Exp n) (j : ℕ) :
    Atom u a j ≃ Face u a j where
  toFun := forget
  invFun s := ⟨(s.1, a - wt u s.1), s.2.1, tsub_add_cancel_of_le s.2.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact tsub_eq_of_eq_add p.2.2.symm
  right_inv s := by
    apply Subtype.ext
    rfl

private lemma exp_eq_of_erase_eq {m n : ℕ} {u : Fin m → Exp n} {a : Exp n} {j : ℕ}
    (p : Atom u a (j + 1)) (q : Atom u a j) {i : Fin m} (hi : i ∈ p.1.1)
    (he : p.1.1.erase i = q.1.1) : p.1.2 + u i = q.1.2 := by
  have hwt : u i + wt u (p.1.1.erase i) = wt u p.1.1 :=
    Finset.add_sum_erase p.1.1 u hi
  apply add_right_cancel (b := wt u q.1.1)
  calc
    (p.1.2 + u i) + wt u q.1.1 = p.1.2 + (u i + wt u (p.1.1.erase i)) := by
      rw [← he, add_assoc]
    _ = p.1.2 + wt u p.1.1 := by rw [hwt]
    _ = a := p.2.2
    _ = q.1.2 + wt u q.1.1 := q.2.2.symm

end OMA.S_mo_81364_Proof

theorem OMA.solution : type_of% @OMA.S_mo_81364.main := by
  intro K _ m n u a
  refine ⟨fun j => OMA.S_mo_81364_Proof.atomEquivFace u a j, fun j p => rfl, ?_⟩
  intro j x q
  unfold kd bd
  refine Fintype.sum_equiv (OMA.S_mo_81364_Proof.atomEquivFace u a (j + 1)) _ _ ?_
  intro p
  change (∑ i ∈ p.1.1, if p.1.1.erase i = q.1.1 ∧ p.1.2 + u i = q.1.2 then
      sign K p.1.1 i * x p else 0) =
    ∑ i ∈ p.1.1, if p.1.1.erase i = q.1.1 then
      sign K p.1.1 i * x ((OMA.S_mo_81364_Proof.atomEquivFace u a (j + 1)).symm
        (OMA.S_mo_81364_Proof.atomEquivFace u a (j + 1) p)) else 0
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Equiv.symm_apply_apply]
  by_cases he : p.1.1.erase i = q.1.1
  · simp [he, OMA.S_mo_81364_Proof.exp_eq_of_erase_eq p q hi he]
  · simp [he]
