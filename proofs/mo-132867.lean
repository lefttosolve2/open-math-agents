import OMAStatements.S_mo_132867

open MvPolynomial

namespace OMA.Aux

theorem part1 {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (S : Set (MvPolynomial (Fin n) K)) (p : MvPolynomial (Fin n) K) :
    (∀ x : Fin n → K, (∀ f ∈ S, eval x f = 0) → eval x p = 0) ↔
      OMA.S_mo_132867.redundancyIdeal S p = ⊤ := by
  unfold OMA.S_mo_132867.redundancyIdeal
  constructor
  · intro h
    by_contra hne
    obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨y, hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal (K := K) hM
    have hmem : ∀ q ∈ (rename some '' S ∪ {1 - X none * rename some p} :
        Set (MvPolynomial (Option (Fin n)) K)), aeval y q = 0 := by
      intro q hq
      have : q ∈ M := hJM (Ideal.subset_span hq)
      rw [hy, mem_vanishingIdeal_singleton_iff] at this
      exact this
    have hS : ∀ f ∈ S, eval (fun i => y (some i)) f = 0 := by
      intro f hf
      have := hmem _ (Or.inl ⟨f, hf, rfl⟩)
      rw [aeval_rename] at this
      simpa [aeval_eq_eval, Function.comp_def] using this
    have hp := h _ hS
    have := hmem _ (Or.inr rfl)
    rw [map_sub, map_one, map_mul, aeval_rename] at this
    simp [aeval_eq_eval, Function.comp_def, hp] at this
  · intro h x hx
    by_contra hp
    let y : Option (Fin n) → K := fun o => Option.elim o (eval x p)⁻¹ x
    have hle : Ideal.span (rename some '' S ∪ {1 - X none * rename some p} :
        Set (MvPolynomial (Option (Fin n)) K)) ≤ RingHom.ker (eval y) := by
      rw [Ideal.span_le]
      rintro q (⟨f, hf, rfl⟩ | hq)
      · simp only [SetLike.mem_coe, RingHom.mem_ker, eval_rename]
        exact hx f hf
      · rw [Set.mem_singleton_iff] at hq
        subst hq
        simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, map_mul, eval_X,
          eval_rename]
        have : (y ∘ some) = x := rfl
        rw [this]
        simp [y, inv_mul_cancel₀ hp]
    rw [h] at hle
    have := hle (Submodule.mem_top (x := 1))
    simp at this

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_132867.main := by
  refine ⟨fun S p => OMA.Aux.part1 S p, ?_, ?_⟩
  · intro K _ _ n S T
    simp only [zeroLocus_span, ← OMA.Aux.part1]
    constructor
    · intro h
      constructor
      · intro p hp x hx
        have : x ∈ {x : Fin n → K | ∀ p ∈ (T : Set (MvPolynomial (Fin n) K)), aeval x p = 0} := by
          simpa [aeval_eq_eval] using hx
        rw [h] at this
        simpa [aeval_eq_eval] using this p hp
      · intro p hp x hx
        have : x ∈ {x : Fin n → K | ∀ p ∈ (S : Set (MvPolynomial (Fin n) K)), aeval x p = 0} := by
          simpa [aeval_eq_eval] using hx
        rw [← h] at this
        simpa [aeval_eq_eval] using this p hp
    · rintro ⟨h1, h2⟩
      ext x
      simp only [Set.mem_ofPred_eq, aeval_eq_eval, Finset.mem_coe]
      exact ⟨fun hx p hp => h1 p hp x hx, fun hx p hp => h2 p hp x hx⟩
  · intro h
    have := h 1 0 1 (by ring)
    norm_num at this
