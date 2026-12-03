import OMAStatements.S_mo_357689
import Mathlib

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_357689.main := by
  intro K _ n m d orders points
  have hspan : Submodule.span K
        ((fun a : Fin n →₀ ℕ => OMA.S_mo_357689.jet orders points (monomial a 1)) ''
          {a | a.sum (fun _ e => e) ≤ d})
      = (restrictTotalDegree (Fin n) K d).map (OMA.S_mo_357689.jet orders points) := by
    rw [restrictTotalDegree, restrictSupport_eq_span, Submodule.map_span, Set.image_image]
  rw [hspan]
  have hfr : Module.finrank K (Fin m → K) = m := by simp
  constructor
  · intro h
    have htop : (restrictTotalDegree (Fin n) K d).map (OMA.S_mo_357689.jet orders points) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      obtain ⟨p, hp, hv⟩ := h v
      exact ⟨p, (mem_restrictTotalDegree (Fin n) d p).2 hp, hv⟩
    rw [htop, finrank_top, hfr]
  · intro h values
    have htop : (restrictTotalDegree (Fin n) K d).map (OMA.S_mo_357689.jet orders points) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (h.trans hfr.symm)
    have hv : values ∈ (restrictTotalDegree (Fin n) K d).map (OMA.S_mo_357689.jet orders points) := by
      rw [htop]; trivial
    obtain ⟨p, hp, hv⟩ := hv
    exact ⟨p, (mem_restrictTotalDegree (Fin n) d p).1 hp, hv⟩
