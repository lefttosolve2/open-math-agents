import OMAStatements.S_mo_488521

open OMA.S_mo_488521 AlgebraicGeometry CategoryTheory

namespace OMA.X_mo_488521

theorem no_split (U : Scheme) [ConnectedSpace U] (u₀ u₁ : U) (t : Γ(U, ⊤)) (ht : t ^ 2 = t)
    (h0 : U.Γevaluation u₀ t = 0) (h1 : U.Γevaluation u₁ t = 1) : False := by
  have hA : u₁ ∈ U.basicOpen t := by
    rw [← U.evaluation_ne_zero_iff_mem_basicOpen (U := ⊤) u₁ trivial]
    change U.Γevaluation u₁ t ≠ 0
    rw [h1]; exact one_ne_zero
  have hB : u₀ ∈ U.basicOpen (1 - t) := by
    rw [← U.evaluation_ne_zero_iff_mem_basicOpen (U := ⊤) u₀ trivial]
    change U.Γevaluation u₀ (1 - t) ≠ 0
    rw [map_sub, map_one, h0, sub_zero]; exact one_ne_zero
  have hcov : (Set.univ : Set U) ⊆ (U.basicOpen t : Set U) ∪ (U.basicOpen (1 - t) : Set U) := by
    intro x _
    by_contra hx
    simp only [Set.mem_union, SetLike.mem_coe, not_or] at hx
    rw [← U.evaluation_ne_zero_iff_mem_basicOpen (U := ⊤) x trivial,
      ← U.evaluation_ne_zero_iff_mem_basicOpen (U := ⊤) x trivial, not_not, not_not] at hx
    have := congrArg (U.evaluation ⊤ x trivial) (add_sub_cancel t (1 : Γ(U, ⊤)))
    rw [map_add, hx.1, hx.2, map_one, add_zero] at this
    exact zero_ne_one this
  obtain ⟨x, -, hxA, hxB⟩ := isPreconnected_univ _ _ (U.basicOpen t).isOpen (U.basicOpen (1 - t)).isOpen
    hcov ⟨u₁, trivial, hA⟩ ⟨u₀, trivial, hB⟩
  have hx : x ∈ U.basicOpen (t * (1 - t)) := by
    rw [Scheme.basicOpen_mul]; exact ⟨hxA, hxB⟩
  have h00 : t * (1 - t) = 0 := by rw [mul_sub, mul_one, ← sq, ht, sub_self]
  rw [h00, Scheme.basicOpen_zero] at hx
  exact hx

end OMA.X_mo_488521

open OMA.X_mo_488521 in
theorem OMA.solution : type_of% @OMA.S_mo_488521.main := by
  refine ⟨?_, ?_, ?_, ?_, by simp, by simp, ?_⟩
  · show ConnectedSpace (PrimeSpectrum (Polynomial ℂ))
    infer_instance
  · intro h
    have := congrArg PrimeSpectrum.asIdeal h
    simp only [point] at this
    have hX : Polynomial.X ∈ RingHom.ker (Polynomial.evalRingHom (0 : ℂ)) := by simp
    rw [this] at hX
    simp at hX
  · exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal (point 0)).mpr
      (RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨Polynomial.C c, by simp⟩))
  · exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal (point 1)).mpr
      (RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨Polynomial.C c, by simp⟩))
  · rintro ⟨U, p, -, hconn, u₀, u₁, -, -, t, ht, h0, h1⟩
    exact no_split U u₀ u₁ t ht h0 h1
