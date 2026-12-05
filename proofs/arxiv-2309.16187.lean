import OMAStatements.S_arxiv_2309_16187

open scoped BigOperators

namespace OMA.S_arxiv_2309_16187

def augmentationKerEquiv (m : ℕ) :
    (augmentation (m + 1)).ker ≃ₗ[ℤ] (Fin m → ℤ) where
  toFun x i := x.val i.succ
  invFun x := ⟨Fin.cons (-∑ i, x i) x, by
    rw [LinearMap.mem_ker]
    change (∑ i, Fin.cons (-∑ j, x j) x i) = 0
    rw [Fin.sum_univ_succ]
    simp⟩
  left_inv x := by
    have hx : (∑ i, x.val i) = 0 := LinearMap.mem_ker.mp x.property
    rw [Fin.sum_univ_succ] at hx
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · change Fin.cons (α := fun _ : Fin (m + 1) => ℤ)
        (-∑ i : Fin m, x.val i.succ) (fun i => x.val i.succ) 0 = x.val 0
      rw [Fin.cons_zero]
      exact (eq_neg_of_add_eq_zero_left hx).symm
    · exact Fin.cons_succ (α := fun _ : Fin (m + 1) => ℤ)
        (-∑ j : Fin m, x.val j.succ) (fun j => x.val j.succ) i
  right_inv x := by
    funext i
    exact Fin.cons_succ (α := fun _ : Fin (m + 1) => ℤ) (-∑ j, x j) x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end OMA.S_arxiv_2309_16187

open OMA.S_arxiv_2309_16187

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16187.main := by
  intro n hn
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ m =>
    rw [Nat.succ_sub_one]
    let e := (augmentationKerEquiv m).symm.dualMap.trans
      (Pi.basisFun ℤ (Fin m)).dualBasis.equivFun
    exact ⟨⟨e⟩, e.finrank_eq.trans (by simp [Module.finrank_fintype_fun_eq_card])⟩
