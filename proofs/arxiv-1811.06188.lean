import OMAStatements.S_arxiv_1811_06188
import Mathlib

open OMA.S_arxiv_1811_06188 SemidirectProduct

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_06188.main := by
  intro n τ weight
  let proj : CylindricalBraid n τ →* Multiplicative ℤ := rightHom
  have hcross (i : Fin (n + 2)) : proj (crossing τ i) = 1 := by
    exact rightHom_inl _
  have hprod (l : List (Fin (n + 2))) :
      proj (l.map (crossing τ)).prod = 1 ∧
      proj (l.map fun i => (crossing τ i)⁻¹).prod = 1 := by
    induction l with
    | nil => simp
    | cons i l ih => simp [hcross, ih.1, ih.2]
  have hwind (i : Fin (n + 2)) :
      proj (strandWinding τ i) = Multiplicative.ofAdd 1 := by
    simp only [strandWinding, map_mul, (hprod _).2, (hprod _).1, one_mul, mul_one]
    exact rightHom_inr _
  have ht : proj (translation τ weight) = Multiplicative.ofAdd (∑ i, weight i) := by
    rw [translation, map_list_prod, List.map_ofFn, List.prod_ofFn]
    trans ∏ i, (Multiplicative.ofAdd (1 : ℤ)) ^ weight i
    · apply Finset.prod_congr rfl
      intro i _
      change proj (strandWinding τ i ^ weight i) = _
      rw [map_zpow, hwind]
    · change _ = ∏ i, Multiplicative.ofAdd (weight i)
      apply Finset.prod_congr rfl
      intro i _
      simpa only [one_mul] using (Int.ofAdd_mul 1 (weight i)).symm
  constructor
  · rintro ⟨g, hg⟩
    have h := congrArg proj hg
    rw [ht] at h
    change (1 : Multiplicative ℤ) = Multiplicative.ofAdd (∑ i, weight i) at h
    exact congrArg Multiplicative.toAdd h.symm
  · intro hs
    refine ⟨(translation τ weight).left, ?_⟩
    apply SemidirectProduct.ext
    · simp
    · simpa [proj, hs] using ht.symm
