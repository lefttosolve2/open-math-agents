import OMAStatements.S_arxiv_2404_17458

open OMA.S_arxiv_2404_17458

lemma OMA.reidx {F E : Type*} [Fintype F] [Fintype E]
    (edge : F × Fin 3 ≃ E × Bool) (g : E × Bool → ℝ) :
    ∑ e : E, ∑ s : Bool, g (e, s) = ∑ f : F, ∑ j : Fin 3, g (edge (f, j)) := by
  rw [← Fintype.sum_prod_type' (f := fun e s => g (e, s)),
    ← Fintype.sum_prod_type' (f := fun f j => g (edge (f, j)))]
  exact (Equiv.sum_comp edge g).symm

lemma OMA.shear_sum {F E : Type*} [Fintype F] [Fintype E]
    (edge : F × Fin 3 ≃ E × Bool) (a b : E → ℝ) :
    ∑ e : E, a e * shear edge b e = ∑ f : F, ∑ j : Fin 3,
      a (edge (f, j)).1 * (b (edge (f, j + 2)).1 - b (edge (f, j + 1)).1) := by
  simp only [shear, Finset.mul_sum]
  have := OMA.reidx edge (fun x => a x.1 * (b (edge ((edge.symm x).1, (edge.symm x).2 + 2)).1
      - b (edge ((edge.symm x).1, (edge.symm x).2 + 1)).1))
  simpa using this

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_17458.main := by
  intro F E _ _ edge a b
  refine ⟨?_, ?_⟩
  · rw [OMA.shear_sum, faceForm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Fin.sum_univ_three]
    ring
  · rw [OMA.shear_sum, faceForm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Fin.sum_univ_three]
    have h1 : (0 : Fin 3) + 1 = 1 := rfl
    have h2 : (0 : Fin 3) + 2 = 2 := rfl
    have h3 : (1 : Fin 3) + 1 = 2 := rfl
    have h4 : (1 : Fin 3) + 2 = 0 := rfl
    have h5 : (2 : Fin 3) + 1 = 0 := rfl
    have h6 : (2 : Fin 3) + 2 = 1 := rfl
    rw [h1, h2, h3, h4, h5, h6]
    ring
