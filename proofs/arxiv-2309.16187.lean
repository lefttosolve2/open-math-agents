import OMAStatements.S_arxiv_2309_16187

open OMA.S_arxiv_2309_16187

namespace OMA.X_arxiv_2309_16187

private def tailEquiv (k : ℕ) : (augmentation (k + 1)).ker ≃ₗ[ℤ] (Fin k → ℤ) where
  toFun x i := x.val i.succ
  invFun y := ⟨Fin.cons (-∑ i, y i) y, by
    rw [LinearMap.mem_ker]
    change (∑ i, Fin.cons (-∑ j, y j) y i) = 0
    simp [Fin.sum_univ_succ]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    change Fin.cons (α := fun _ => ℤ) (-∑ j : Fin k, x.val j.succ) (fun j => x.val j.succ) i = x.val i
    refine Fin.cases ?_ (fun _ => by simp) i
    have hx := LinearMap.mem_ker.mp x.property
    change (∑ j, x.val j) = 0 at hx
    rw [Fin.sum_univ_succ] at hx
    simp only [Fin.cons_zero]
    omega
  right_inv y := by
    funext i
    simp
  map_add' x y := by
    rfl
  map_smul' c x := by
    rfl

end OMA.X_arxiv_2309_16187

open OMA.X_arxiv_2309_16187

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_16187.main := by
  intro n hn
  cases n with
  | zero => omega
  | succ k =>
      let b := Pi.basisFun ℤ (Fin k)
      let e := (tailEquiv k).symm.dualMap.trans b.toDualEquiv.symm
      refine ⟨⟨e⟩, e.finrank_eq.trans ?_⟩
      simpa using b.finrank_eq_card
