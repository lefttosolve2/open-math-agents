import OMAStatements.S_mo_197787
open OMA.S_mo_197787
namespace OMAAux_S_mo_197787

theorem main_aux : ¬ (∀ k t : ℕ, 1 ≤ k → k + 1 ≤ t →
    Subsingleton (Overlap ⧸ boundaries ((t : ℤ) - 2 * (k : ℤ)))) := by
  intro h
  have h1 := h 3 4 (by norm_num) (by norm_num)
  have hm : ((4 : ℕ) : ℤ) - 2 * ((3 : ℕ) : ℤ) = -2 := by norm_num
  rw [hm, Submodule.Quotient.subsingleton_iff] at h1
  have h2 : (Finsupp.single (-1 : ℤ) (1 : ℂ)) ∈ boundaries (-2) := by rw [h1]; trivial
  have h3 : boundaries (-2) ≤ LinearMap.ker (Finsupp.lapply (R := ℂ) (M := ℂ) (-1 : ℤ)) := by
    unfold boundaries
    rw [Submodule.span_le]
    rintro f (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.lapply_apply]
      exact Finsupp.single_eq_of_ne (by omega)
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.lapply_apply]
      exact Finsupp.single_eq_of_ne (by omega)
  have h4 := h3 h2
  simp at h4
end OMAAux_S_mo_197787

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_197787.main) := by exact @OMAAux_S_mo_197787.main_aux
