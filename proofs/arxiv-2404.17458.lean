import OMAStatements.S_arxiv_2404_17458
import Mathlib

/-- Reindexing: a sum over edges against the shear is a sum over oriented face corners. -/
theorem OMA.shear_sum_aux {F E : Type*} [Fintype F] [Fintype E]
    (edge : F × Fin 3 ≃ E × Bool) (c d : E → ℝ) :
    ∑ e : E, c e * OMA.S_arxiv_2404_17458.shear edge d e =
      ∑ f : F, ∑ j : Fin 3,
        c (edge (f, j)).1 * (d (edge (f, j + 2)).1 - d (edge (f, j + 1)).1) := by
  have h1 : ∑ e : E, c e * OMA.S_arxiv_2404_17458.shear edge d e =
      ∑ x : E × Bool, c x.1 *
        (d (edge ((edge.symm x).1, (edge.symm x).2 + 2)).1 -
          d (edge ((edge.symm x).1, (edge.symm x).2 + 1)).1) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    unfold OMA.S_arxiv_2404_17458.shear
    rw [Finset.mul_sum]
  rw [h1, ← Equiv.sum_comp edge, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun j _ => ?_))
  simp only [Equiv.symm_apply_apply]

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_17458.main := by
  intro F E _ _ edge a b
  have key : OMA.S_arxiv_2404_17458.faceForm edge a b =
      2 * ∑ e : E, a e * OMA.S_arxiv_2404_17458.shear edge b e := by
    rw [OMA.shear_sum_aux edge a b]
    unfold OMA.S_arxiv_2404_17458.faceForm
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  refine ⟨key, ?_⟩
  rw [OMA.shear_sum_aux edge b a]
  unfold OMA.S_arxiv_2404_17458.faceForm
  have hsum : ∑ f : F, ∑ j : Fin 3,
        a (edge (f, j)).1 * (b (edge (f, j + 1)).1 - b (edge (f, j + 2)).1) =
      ∑ f : F, ∑ j : Fin 3,
        b (edge (f, j)).1 * (a (edge (f, j + 2)).1 - a (edge (f, j + 1)).1) := by
    refine Finset.sum_congr rfl (fun f _ => ?_)
    have h01 : (0 : Fin 3) + 1 = 1 := by decide
    have h02 : (0 : Fin 3) + 2 = 2 := by decide
    have h11 : (1 : Fin 3) + 1 = 2 := by decide
    have h12 : (1 : Fin 3) + 2 = 0 := by decide
    have h21 : (2 : Fin 3) + 1 = 0 := by decide
    have h22 : (2 : Fin 3) + 2 = 1 := by decide
    simp only [Fin.sum_univ_three, h01, h02, h11, h12, h21, h22]
    ring
  rw [hsum]
