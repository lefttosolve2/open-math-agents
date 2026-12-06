import OMAStatements.S_mo_132867

/-!
Rabinowitsch trick: one direction evaluates at `(x, (p x)⁻¹)`; the other uses the weak
Nullstellensatz `MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal`. Part 2 follows from
part 1 and `MvPolynomial.zeroLocus_span`; part 3 is `a = 1, b = c = 0`.
Joint work of MELBKIMT and Claude.
-/

namespace OMA.P_mo_132867

open MvPolynomial

theorem part1 {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (S : Set (MvPolynomial (Fin n) K)) (p : MvPolynomial (Fin n) K) :
    (∀ x : Fin n → K, (∀ f ∈ S, eval x f = 0) → eval x p = 0) ↔
      OMA.S_mo_132867.redundancyIdeal S p = ⊤ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨y, hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hM
    have hmem : ∀ q ∈ OMA.S_mo_132867.redundancyIdeal S p, eval y q = 0 := by
      intro q hq
      have h1 := hle hq
      rw [hy, mem_vanishingIdeal_singleton_iff] at h1
      exact h1
    have hS : ∀ f ∈ S, eval (y ∘ some) f = 0 := by
      intro f hf
      have h1 := hmem (rename some f)
        (Ideal.subset_span (Set.mem_union_left _ (Set.mem_image_of_mem _ hf)))
      rwa [eval_rename] at h1
    have hp := h _ hS
    have h2 := hmem (1 - X none * rename some p)
      (Ideal.subset_span (Set.mem_union_right _ (Set.mem_singleton _)))
    rw [map_sub, map_one, map_mul, eval_X, eval_rename, hp, mul_zero, sub_zero] at h2
    exact one_ne_zero h2
  · intro h x hx
    by_contra hp
    let y : Option (Fin n) → K := fun o => Option.elim o (eval x p)⁻¹ x
    have hys : y ∘ some = x := rfl
    have hyn : y none = (eval x p)⁻¹ := rfl
    have hle : OMA.S_mo_132867.redundancyIdeal S p ≤ RingHom.ker (eval y) := by
      unfold OMA.S_mo_132867.redundancyIdeal
      rw [Ideal.span_le]
      rintro q (⟨f, hf, rfl⟩ | hq)
      · rw [SetLike.mem_coe, RingHom.mem_ker, eval_rename, hys]
        exact hx f hf
      · rw [Set.mem_singleton_iff] at hq
        subst hq
        rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, map_mul, eval_X, eval_rename,
          hys, hyn, inv_mul_cancel₀ hp, sub_self]
    have h1 : (1 : MvPolynomial (Option (Fin n)) K) ∈ RingHom.ker (eval y) :=
      hle (h ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1

end OMA.P_mo_132867

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_132867.main := by
  refine ⟨fun S p => OMA.P_mo_132867.part1 S p, ?_, ?_⟩
  · intro K _ _ n S T
    simp only [← OMA.P_mo_132867.part1, zeroLocus_span]
    constructor
    · intro h
      constructor
      · intro p hp x hx
        have hx' : x ∈ {x : Fin n → K | ∀ q ∈ (T : Set (MvPolynomial (Fin n) K)), aeval x q = 0} :=
          hx
        rw [h] at hx'
        exact hx' p hp
      · intro p hp x hx
        have hx' : x ∈ {x : Fin n → K | ∀ q ∈ (S : Set (MvPolynomial (Fin n) K)), aeval x q = 0} :=
          hx
        rw [← h] at hx'
        exact hx' p hp
    · rintro ⟨h1, h2⟩
      ext x
      simp only [Set.mem_setOf_eq]
      constructor
      · intro hx p hp
        exact h1 p hp x hx
      · intro hx p hp
        exact h2 p hp x hx
  · intro h
    have h1 := h 1 0 0 (by simp)
    norm_num at h1
