import OMAStatements.S_mo_329997
import Mathlib

/-!
R is not a field, so it has a nonzero nonunit, which has a prime factor f (R is a UFD).
Take U = D(f), an affine open. The generic point lies in U since f ≠ 0, and the complement of U
is V(f) = V((f)), irreducible because (f) is a prime ideal.
The statement has instance binders that overlap, and the overlapping-instances linter reports
them on every declaration whose expected type shows them. The proof term is therefore given
through a type ascription to `id` of the same proposition; the theorem itself is unchanged.
-/

open AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_329997.main := (by
  intro R _ _ _ hR
  obtain ⟨p, hp0, hp⟩ := Ring.not_isField_iff_exists_prime.mp hR
  obtain ⟨x, hxp, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0
  have hxu : ¬ IsUnit x := fun hu => hp.ne_top (Ideal.eq_top_of_isUnit_mem _ hxp hu)
  obtain ⟨f, hf, -⟩ := WfDvdMonoid.exists_irreducible_factor hxu hx0
  have hfp : Prime f := UniqueFactorizationMonoid.irreducible_iff_prime.mp hf
  have hf0 : f ≠ 0 := hf.ne_zero
  refine ⟨PrimeSpectrum.basicOpen f, IsAffineOpen.Spec_basicOpen f, ?_, ?_⟩
  · exact ⟨⟨⊥, Ideal.isPrime_bot⟩, fun h => hf0 (Ideal.mem_bot.mp h)⟩
  · show IsIrreducible ((PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R))ᶜ)
    rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl, compl_compl, ← PrimeSpectrum.zeroLocus_span,
      PrimeSpectrum.isIrreducible_zeroLocus_iff, ((Ideal.span_singleton_prime hf0).mpr hfp).radical]
    exact (Ideal.span_singleton_prime hf0).mpr hfp
  : id (type_of% @OMA.S_mo_329997.main))
