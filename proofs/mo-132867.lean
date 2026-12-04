import OMAStatements.S_mo_132867
import Mathlib

/-!
Rabinowitsch trick. If the ideal is proper, a maximal ideal above it is the ideal of a point `y`
(weak Nullstellensatz); then `y ∘ some` is a common zero of `S` where `p` does not vanish. If the ideal
is the whole ring, a common zero `x` of `S` with `p x ≠ 0` extends by `(p x)⁻¹` to a zero of the ideal,
absurd. The second part follows from the first, and `a = 1, b = 0, c = 1` refutes the third.
-/

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_132867.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ n S p
    constructor
    · intro h
      by_contra hI
      obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal _ hI
      obtain ⟨y, hy⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hM
      have hz : ∀ q ∈ OMA.S_mo_132867.redundancyIdeal S p, eval y q = 0 := fun q hq =>
        (MvPolynomial.mem_vanishingIdeal_singleton_iff y q).1 (hy ▸ hIM hq)
      have hx : eval (y ∘ some) p = 0 := h _ fun f hf => by
        rw [← eval_rename]
        exact hz _ (Ideal.subset_span (Set.mem_union_left _ ⟨f, hf, rfl⟩))
      have h1 := hz (1 - X none * rename some p) (Ideal.subset_span (Set.mem_union_right _ rfl))
      rw [map_sub, map_mul, eval_rename, hx, mul_zero, map_one, sub_zero] at h1
      exact one_ne_zero h1
    · intro hI x hS
      by_contra hp
      let y : Option (Fin n) → K := fun o => o.elim (eval x p)⁻¹ x
      have hle : OMA.S_mo_132867.redundancyIdeal S p ≤ RingHom.ker (eval y) := by
        refine Ideal.span_le.2 ?_
        rintro q (⟨f, hf, rfl⟩ | hq)
        · show eval y (rename some f) = 0
          rw [eval_rename]
          exact hS f hf
        · rw [Set.mem_singleton_iff] at hq
          subst hq
          show eval y (1 - X none * rename some p) = 0
          rw [map_sub, map_mul, eval_rename, eval_X, map_one]
          exact sub_eq_zero.2 (inv_mul_cancel₀ hp).symm
      have h1 := hle (hI ▸ Submodule.mem_top : (1 : MvPolynomial (Option (Fin n)) K) ∈ _)
      rw [RingHom.mem_ker, map_one] at h1
      exact one_ne_zero h1
  · intro K _ _ n S T
    have key : ∀ (S : Set (MvPolynomial (Fin n) K)) (p : MvPolynomial (Fin n) K),
        (∀ x : Fin n → K, (∀ f ∈ S, eval x f = 0) → eval x p = 0) ↔
          OMA.S_mo_132867.redundancyIdeal S p = ⊤ := by
      intro S p
      constructor
      · intro h
        by_contra hI
        obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal _ hI
        obtain ⟨y, hy⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hM
        have hz : ∀ q ∈ OMA.S_mo_132867.redundancyIdeal S p, eval y q = 0 := fun q hq =>
          (MvPolynomial.mem_vanishingIdeal_singleton_iff y q).1 (hy ▸ hIM hq)
        have hx : eval (y ∘ some) p = 0 := h _ fun f hf => by
          rw [← eval_rename]
          exact hz _ (Ideal.subset_span (Set.mem_union_left _ ⟨f, hf, rfl⟩))
        have h1 := hz (1 - X none * rename some p) (Ideal.subset_span (Set.mem_union_right _ rfl))
        rw [map_sub, map_mul, eval_rename, hx, mul_zero, map_one, sub_zero] at h1
        exact one_ne_zero h1
      · intro hI x hS
        by_contra hp
        let y : Option (Fin n) → K := fun o => o.elim (eval x p)⁻¹ x
        have hle : OMA.S_mo_132867.redundancyIdeal S p ≤ RingHom.ker (eval y) := by
          refine Ideal.span_le.2 ?_
          rintro q (⟨f, hf, rfl⟩ | hq)
          · show eval y (rename some f) = 0
            rw [eval_rename]
            exact hS f hf
          · rw [Set.mem_singleton_iff] at hq
            subst hq
            show eval y (1 - X none * rename some p) = 0
            rw [map_sub, map_mul, eval_rename, eval_X, map_one]
            exact sub_eq_zero.2 (inv_mul_cancel₀ hp).symm
        have h1 := hle (hI ▸ Submodule.mem_top : (1 : MvPolynomial (Option (Fin n)) K) ∈ _)
        rw [RingHom.mem_ker, map_one] at h1
        exact one_ne_zero h1
    have hZ : ∀ (U : Finset (MvPolynomial (Fin n) K)) (x : Fin n → K),
        x ∈ MvPolynomial.zeroLocus K (Ideal.span (U : Set (MvPolynomial (Fin n) K))) ↔
          ∀ f ∈ U, eval x f = 0 := by
      intro U x
      rw [MvPolynomial.zeroLocus_span]
      exact Iff.rfl
    constructor
    · intro h
      refine ⟨fun p hp => (key _ p).1 fun x hx => ?_, fun p hp => (key _ p).1 fun x hx => ?_⟩
      · have hxT := (hZ T x).2 hx
        rw [h] at hxT
        exact (hZ S x).1 hxT p hp
      · have hxS := (hZ S x).2 hx
        rw [← h] at hxS
        exact (hZ T x).1 hxS p hp
    · rintro ⟨h1, h2⟩
      ext x
      rw [hZ, hZ]
      exact ⟨fun hx p hp => (key _ p).2 (h1 p hp) x hx, fun hx p hp => (key _ p).2 (h2 p hp) x hx⟩
  · intro h
    have := h 1 0 1 (by norm_num)
    norm_num at this
