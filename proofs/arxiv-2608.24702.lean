import OMAStatements.S_arxiv_2608_24702

namespace OMA.P_arxiv_2608_24702

open OMA.S_arxiv_2608_24702

theorem solution : type_of% @OMA.S_arxiv_2608_24702.main := by
  intro n k _ _ f _ x
  congr 1
  unfold hilbertSchmidtSq
  -- Reindex (Fin (k + 1) → Fin n) ≃ Fin n × (Fin k → Fin n) via j ↦ (j 0, j ∘ Fin.succ)!
  let e : (Fin (k + 1) → Fin n) ≃ Fin n × (Fin k → Fin n) :=
    { toFun := fun j => (j 0, fun a => j a.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun j => Fin.cons_self_tail j
      right_inv := fun ⟨i, tail⟩ => Prod.ext rfl (funext fun a => rfl) }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun tail _ => ?_
  have h1 := iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := f) (n := k) (x := x)
    (fun a : Fin (k + 1) => PiLp.single (2 : ENNReal) (e.symm (i, tail) a) (1 : ℝ))
  have h0 : (fun a : Fin (k + 1) =>
      (PiLp.single (2 : ENNReal) (e.symm (i, tail) a) (1 : ℝ) : E n)) 0 =
      (PiLp.single (2 : ENNReal) i (1 : ℝ) : E n) := rfl
  have htail : Fin.tail (fun a : Fin (k + 1) =>
        (PiLp.single (2 : ENNReal) (e.symm (i, tail) a) (1 : ℝ) : E n)) =
      fun a : Fin k => (PiLp.single (2 : ENNReal) (tail a) (1 : ℝ) : E n) := by
    ext a b
    rfl
  rw [h1, htail]
  rfl

end OMA.P_arxiv_2608_24702

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_24702.main :=
  OMA.P_arxiv_2608_24702.solution
