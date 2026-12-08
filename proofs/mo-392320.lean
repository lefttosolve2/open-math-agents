import OMAStatements.S_mo_392320
import Mathlib

open Polynomial in
theorem key392320 {K : Type} [Field K] [Algebra ℚ K] (f : ℚ[X]) (hf : f.natDegree = 3) :
    ¬ Irreducible (f.map (algebraMap ℚ K)) ↔ ∃ β : K, aeval β f = 0 := by
  have hd : (f.map (algebraMap ℚ K)).natDegree = 3 := (natDegree_map _).trans hf
  have h0 : f.map (algebraMap ℚ K) ≠ 0 := fun h => by simp [h] at hd
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  simp [mem_roots h0, eval_map_algebraMap]

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_392320.main := by
  intro f g hf hg hgi
  have : Fact (Irreducible g) := ⟨hgi⟩
  have hQ : ¬ Irreducible f ↔ ∃ r : ℚ, aeval r f = 0 := by
    simpa using key392320 (K := ℚ) f hf
  refine (key392320 (K := AdjoinRoot g) f hf).trans ?_
  rw [hQ]
  constructor
  · rintro ⟨β, hβ⟩
    by_cases hfi : Irreducible f
    · have : Fact (Irreducible f) := ⟨hfi⟩
      let φ : AdjoinRoot f →ₐ[ℚ] AdjoinRoot g :=
        AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ _) β (by simpa [Polynomial.aeval_def] using hβ)
      have hinj : Function.Injective φ := φ.toRingHom.injective
      have := (AdjoinRoot.powerBasis hfi.ne_zero).finite
      have := (AdjoinRoot.powerBasis hgi.ne_zero).finite
      exact Or.inr ⟨AlgEquiv.ofBijective φ ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [(AdjoinRoot.powerBasis hfi.ne_zero).finrank, (AdjoinRoot.powerBasis hgi.ne_zero).finrank]; simp [hf, hg])
          (f := φ.toLinearMap)).mp hinj⟩⟩
    · exact Or.inl (hQ.mp hfi)
  · rintro (⟨r, hr⟩ | ⟨⟨e⟩⟩)
    · exact ⟨algebraMap ℚ _ r, by rw [aeval_algebraMap_apply, hr, map_zero]⟩
    · exact ⟨e (AdjoinRoot.root f), by
        rw [show e (AdjoinRoot.root f) = e.toAlgHom (AdjoinRoot.root f) from rfl,
          aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]⟩
