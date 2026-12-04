import OMAStatements.S_mo_132867

open OMA.S_mo_132867 MvPolynomial Set
namespace OMA.X_mo_132867
theorem crit {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (S : Set (MvPolynomial (Fin n) K)) (p : MvPolynomial (Fin n) K) :
    (∀ x : Fin n → K, (∀ f ∈ S, eval x f = 0) → eval x p = 0) ↔ redundancyIdeal S p = ⊤ := by
  let I := redundancyIdeal S p
  have mem (x : Option (Fin n) → K) : x ∈ zeroLocus K I ↔
      (∀ f ∈ S, eval (x ∘ some) f = 0) ∧ 1 - x none * eval (x ∘ some) p = 0 := by
    rw [show I = Ideal.span (rename some '' S ∪ {1 - X none * rename some p}) from rfl,zeroLocus_span]
    simp [aeval_eq_eval,eval_rename,and_comm]
  constructor
  · intro h
    have hz : zeroLocus K I = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hS,hp⟩ := (mem x).mp hx
      simpa [h _ hS] using hp
    apply Ideal.radical_eq_top.mp
    change I.radical = ⊤
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K),hz,vanishingIdeal_empty]
  · intro he x hx
    by_contra hp
    let y : Option (Fin n) → K := Option.elim' (eval x p)⁻¹ x
    have hy : y ∘ some = x := rfl
    have hym : y ∈ zeroLocus K I := (mem y).mpr ⟨hy ▸ hx, by simp [hy,y,hp]⟩
    rw [show I = ⊤ from he,zeroLocus_top] at hym
    exact hym
end OMA.X_mo_132867

open OMA.X_mo_132867 in
theorem OMA.solution : type_of% @OMA.S_mo_132867.main := by
  classical
  refine ⟨fun S p => crit S p,?_,?_⟩
  · intro K _ _ n S T
    simp only [← crit,zeroLocus_span,aeval_eq_eval,Set.ext_iff,Set.mem_setOf_eq,Finset.mem_coe]
    constructor
    · intro h
      exact ⟨fun p hp x hx => (h x).mp hx p hp,fun p hp x hx => (h x).mpr hx p hp⟩
    · rintro ⟨h,h'⟩ x
      exact ⟨fun hx p hp => h p hp x hx,fun hx p hp => h' p hp x hx⟩
  · intro h
    have := h 1 0 0 (by norm_num)
    norm_num at this
