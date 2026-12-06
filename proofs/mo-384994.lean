import OMAStatements.S_mo_384994
import Mathlib.Tactic

/-!
# Proof of mo-384994

For `Z ∈ irreducibleComponents X`, `X` is a `Scheme` hence `QuasiSober`, so `Z` has a generic
point `x` (`closure {x} = Z`). Continuity of `f` gives `closure (f '' Z) = closure {f x}`, so
`closure (f '' Z) = W` holds iff `IsGenericPoint (f x) W`.
-/

namespace OMA.Proof.mo_384994

open AlgebraicGeometry CategoryTheory TopologicalSpace

private lemma closure_image_genericPoint {X S : Scheme} (f : X ⟶ S) {x : X} {Z : Set X}
    (hx : IsGenericPoint x Z) :
    closure (f '' Z) = closure {f x} := by
  have hz : closure {x} = Z := hx
  rw [← hz]
  apply le_antisymm
  · refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨y, hy, rfl⟩
    have hpre : closure {x} ⊆ f ⁻¹' closure {f x} :=
      closure_minimal (fun z hz' => by simp only [Set.mem_singleton_iff] at hz'; subst hz'; exact subset_closure rfl)
        (isClosed_closure.preimage f.continuous)
    exact hpre hy
  · refine closure_mono ?_
    rintro _ rfl
    exact ⟨x, subset_closure rfl, rfl⟩

end OMA.Proof.mo_384994

open AlgebraicGeometry TopologicalSpace OMA.Proof.mo_384994 in
theorem OMA.solution : type_of% @OMA.S_mo_384994.main := by
  intro X S f Z hZ
  constructor
  · rintro ⟨W, hW, hcl⟩
    obtain ⟨x, hx⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
    refine ⟨x, W, hx, hW, ?_⟩
    rw [IsGenericPoint, ← hcl]
    exact (closure_image_genericPoint f hx).symm
  · rintro ⟨x, W, hx, hW, hfx⟩
    refine ⟨W, hW, ?_⟩
    rw [closure_image_genericPoint f hx, hfx]
