import OMAStatements.S_mo_217873
import Mathlib

/-!
The map `x ↦ (r i x)_i` from `X` to the product is continuous and injective by the separation
hypothesis. Its range is dense: every nonempty open set of the product contains a box given by
finitely many coordinates around one of its points, and the finite interpolation hypothesis gives
a point of `X` whose image lies in that box. The range is also compact, hence closed, so the map is
onto. A continuous bijection from a compact space to a Hausdorff space is a homeomorphism.
-/

theorem OMA.solution : type_of% @OMA.S_mo_217873.main := by
  intro X _ _ _ Y _ I r hr _ hsep hint
  have hΦ : Continuous (fun (x : X) (i : I) => r i x) := continuous_pi fun i => hr i
  have hinj : Function.Injective (fun (x : X) (i : I) => r i x) :=
    fun x z h => hsep x z fun i => congrFun h i
  have hclosed : IsClosed (Set.range (fun (x : X) (i : I) => r i x)) :=
    (isCompact_range hΦ).isClosed
  have hsurj : Function.Surjective (fun (x : X) (i : I) => r i x) := by
    intro v
    have hv : v ∈ closure (Set.range (fun (x : X) (i : I) => r i x)) := by
      rw [mem_closure_iff]
      intro U hU hvU
      obtain ⟨s, u, hu, hsub⟩ := isOpen_pi_iff.mp hU v hvU
      obtain ⟨x, hx⟩ := hint s v
      refine ⟨fun i => r i x, hsub ?_, x, rfl⟩
      intro i hi
      show r i x ∈ u i
      rw [hx i (Finset.mem_coe.mp hi)]
      exact (hu i (Finset.mem_coe.mp hi)).2
    rwa [hclosed.closure_eq] at hv
  exact ⟨hΦ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩)⟩
