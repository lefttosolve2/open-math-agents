import OMAStatements.S_mo_304776
import Mathlib

-- Problem: trace of powers of a 0-1 adjacency matrix counts closed walks.
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_304776

def WalkP {V : Type} (adj : V → V → Prop) (m : ℕ) (i j : V) (w : Fin (m + 1) → V) : Prop :=
  w 0 = i ∧ w (Fin.last m) = j ∧ ∀ t : Fin m, adj (w t.castSucc) (w t.succ)

lemma walkP_snoc {V : Type} (adj : V → V → Prop) (m : ℕ) (i j : V) (w' : Fin (m + 1) → V) (x : V) :
    WalkP adj (m + 1) i j (Fin.snoc w' x) ↔
      ((w' 0 = i ∧ ∀ t : Fin m, adj (w' t.castSucc) (w' t.succ)) ∧ adj (w' (Fin.last m)) x) ∧
        x = j := by
  have h0 : (Fin.snoc w' x : Fin (m + 2) → V) 0 = w' 0 := by
    simp [Fin.snoc]
  unfold WalkP
  rw [h0, Fin.snoc_last, Fin.forall_fin_succ']
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
  tauto

end OMA.P_mo_304776

open OMA.P_mo_304776 in
theorem OMA.solution : type_of% @OMA.S_mo_304776.main := by
  intro V _ _ adj _ n
  classical
  have key : ∀ m (i j : V), (OMA.S_mo_304776.adjMat adj ^ m) i j =
      ∑ w : Fin (m + 1) → V, if WalkP adj m i j w then 1 else 0 := by
    intro m
    induction m with
    | zero =>
      intro i j
      rw [pow_zero, Matrix.one_apply, ← (Equiv.funUnique (Fin 1) V).symm.sum_comp]
      simp only [WalkP, Equiv.funUnique_symm_apply, Fin.last_zero, IsEmpty.forall_iff, and_true]
      simp only [Fin.isValue, uniqueElim_const]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    | succ m ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply, ← (Fin.snocEquiv fun _ => V).sum_comp, Fintype.sum_prod_type]
      have hsn : ∀ (x : V) (w' : Fin (m + 1) → V),
          WalkP adj (m + 1) i j ((Fin.snocEquiv fun _ => V) (x, w')) ↔
            ((w' 0 = i ∧ ∀ t : Fin m, adj (w' t.castSucc) (w' t.succ)) ∧ adj (w' (Fin.last m)) x) ∧
              x = j := fun x w' => walkP_snoc adj m i j w' x
      simp only [hsn, ih]
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun w' _ => ?_)
      rw [Finset.sum_eq_single (w' (Fin.last m)), Finset.sum_eq_single j]
      · simp only [WalkP, OMA.S_mo_304776.adjMat, and_true]
        split_ifs <;> simp_all
      · intro b _ hb
        rw [ite_eq_right_iff]
        rintro ⟨-, h⟩
        exact absurd h hb
      · simp
      · intro b _ hb
        rw [mul_eq_zero]
        left
        rw [ite_eq_right_iff]
        rintro ⟨-, h, -⟩
        exact absurd h.symm hb
      · simp
  rw [Matrix.trace]
  simp only [Matrix.diag, key]
  rw [Finset.sum_comm, OMA.S_mo_304776.closedWalks, Finset.card_filter]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Finset.sum_eq_single (w 0)]
  · simp only [WalkP, true_and]
    split_ifs <;> simp_all [eq_comm]
  · intro b _ hb
    rw [ite_eq_right_iff]
    rintro ⟨h, -⟩
    exact absurd h.symm hb
  · simp
