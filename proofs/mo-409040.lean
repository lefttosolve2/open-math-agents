import OMAStatements.S_mo_409040
import Mathlib

/-!
The image of A is the kernel of the bottom projection after E: a vector y with (E y).2 = 0 has
(E y).1 hit by some A x, and then E (A x) = E y. The vectors v i are the images of the standard
basis vectors under the injective maps inl and E.symm, and E y = (w, 0) gives
y = sum of w i • v i, so v spans that kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_409040.main := by
  intro m r s A E hsurj hzero E₂
  have hker : A.range = LinearMap.ker E₂ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact LinearMap.mem_ker.mpr (hzero x)
    · intro hy
      have hy' : (E y).2 = 0 := LinearMap.mem_ker.mp hy
      obtain ⟨x, hx⟩ := hsurj (E y).1
      exact ⟨x, E.injective (Prod.ext hx ((hzero x).trans hy'.symm))⟩
  refine ⟨hker, ?_⟩
  intro v
  have hli1 := (Pi.linearIndependent_single_one (Fin r) ℝ).map'
    (LinearMap.inl ℝ (Fin r → ℝ) (Fin s → ℝ)) (LinearMap.ker_eq_bot.mpr LinearMap.inl_injective)
  have hli2 := hli1.map' E.symm.toLinearMap E.symm.ker
  refine ⟨hli2, ?_⟩
  rw [hker]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    show (E (E.symm (Pi.single i 1, 0))).2 = 0
    simp
  · intro y hy
    have hy' : (E y).2 = 0 := LinearMap.mem_ker.mp hy
    have key : E y = ∑ i, (E y).1 i • ((Pi.single i 1 : Fin r → ℝ), (0 : Fin s → ℝ)) := by
      refine Prod.ext ?_ ?_
      · ext j
        simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum, hy']
    have hyy : y = ∑ i, (E y).1 i • v i := by
      apply E.injective
      rw [map_sum]
      simp only [map_smul, v, LinearEquiv.apply_symm_apply]
      exact key
    rw [hyy]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
