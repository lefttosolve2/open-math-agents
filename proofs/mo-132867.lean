import OMAStatements.S_mo_132867
import Mathlib

open MvPolynomial

theorem OMA.aux1_mo_132867 {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (S : Set (MvPolynomial (Fin n) K)) (p : MvPolynomial (Fin n) K) :
    (∀ x : Fin n → K, (∀ f ∈ S, eval x f = 0) → eval x p = 0) ↔
      OMA.S_mo_132867.redundancyIdeal S p = ⊤ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨pt, rfl⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton).1 hM
    have hS : ∀ f ∈ S, eval (pt ∘ some) f = 0 := by
      intro f hf
      have h1 : rename some f ∈ OMA.S_mo_132867.redundancyIdeal S p :=
        Ideal.subset_span (Or.inl ⟨f, hf, rfl⟩)
      have h2 := hle h1
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, MvPolynomial.aeval_eq_eval,
        MvPolynomial.eval_rename] at h2
      exact h2
    have hp := h _ hS
    have h1 : (1 - X none * rename some p : MvPolynomial (Option (Fin n)) K) ∈
        OMA.S_mo_132867.redundancyIdeal S p :=
      Ideal.subset_span (Or.inr rfl)
    have h2 := hle h1
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, MvPolynomial.aeval_eq_eval] at h2
    simp only [map_sub, map_one, map_mul, MvPolynomial.eval_rename, hp, mul_zero, sub_zero] at h2
    exact one_ne_zero h2
  · intro h x hx
    by_contra hp
    have hle : OMA.S_mo_132867.redundancyIdeal S p ≤
        RingHom.ker (eval (fun o : Option (Fin n) => o.elim (eval x p)⁻¹ x)) := by
      unfold OMA.S_mo_132867.redundancyIdeal
      rw [Ideal.span_le]
      rintro g (⟨f, hf, rfl⟩ | hg)
      · simp only [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.eval_rename]
        exact hx f hf
      · rw [Set.mem_singleton_iff] at hg
        subst hg
        simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, map_mul,
          MvPolynomial.eval_X, MvPolynomial.eval_rename]
        change 1 - (eval x p)⁻¹ * eval x p = 0
        rw [inv_mul_cancel₀ hp, sub_self]
    have h1 : (1 : MvPolynomial (Option (Fin n)) K) ∈
        RingHom.ker (eval (fun o : Option (Fin n) => o.elim (eval x p)⁻¹ x)) :=
      hle (h ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1

theorem OMA.aux2_mo_132867 {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (S : Finset (MvPolynomial (Fin n) K)) (T : Finset (MvPolynomial (Fin n) K)) :
    (zeroLocus K (Ideal.span (T : Set (MvPolynomial (Fin n) K))) =
        zeroLocus K (Ideal.span (S : Set (MvPolynomial (Fin n) K)))) ↔
      (∀ p ∈ S, OMA.S_mo_132867.redundancyIdeal (↑T : Set (MvPolynomial (Fin n) K)) p = ⊤) ∧
      (∀ p ∈ T, OMA.S_mo_132867.redundancyIdeal (↑S : Set (MvPolynomial (Fin n) K)) p = ⊤) := by
  rw [MvPolynomial.zeroLocus_span, MvPolynomial.zeroLocus_span]
  simp only [← OMA.aux1_mo_132867, MvPolynomial.aeval_eq_eval]
  constructor
  · intro h
    refine ⟨fun p hp x hx => ?_, fun p hp x hx => ?_⟩
    · have hmem : x ∈ {x : Fin n → K | ∀ q ∈ (T : Set (MvPolynomial (Fin n) K)), eval x q = 0} :=
        hx
      rw [h] at hmem
      exact hmem p hp
    · have hmem : x ∈ {x : Fin n → K | ∀ q ∈ (S : Set (MvPolynomial (Fin n) K)), eval x q = 0} :=
        hx
      rw [← h] at hmem
      exact hmem p hp
  · rintro ⟨h1, h2⟩
    ext x
    constructor
    · intro hx p hp
      exact h1 p hp x hx
    · intro hx p hp
      exact h2 p hp x hx

theorem OMA.solution : type_of% @OMA.S_mo_132867.main := by
  refine ⟨fun S p => OMA.aux1_mo_132867 S p, fun S T => OMA.aux2_mo_132867 S T, ?_⟩
  intro h
  have h1 := h 1 0 0 (by simp)
  norm_num at h1
