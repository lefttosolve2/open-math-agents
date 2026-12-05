import OMAStatements.S_mo_132867
open scoped BigOperators
open MvPolynomial
open OMA.S_mo_132867
namespace OMAAux_S_mo_132867
lemma rab {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (S : Set (MvPolynomial (Fin n) K)) (p : MvPolynomial (Fin n) K) :
    (∀ x : Fin n → K, (∀ f ∈ S, eval x f = 0) → eval x p = 0) ↔ redundancyIdeal S p = ⊤ := by
  have ev : ∀ (y : Option (Fin n) → K) (q : MvPolynomial (Fin n) K),
      eval y (rename some q) = eval (fun i => y (some i)) q := fun y q => by
    rw [eval_rename]
    rfl
  constructor
  · intro h
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨y, hy⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hM
    have van : ∀ q ∈ M, eval y q = 0 := by
      intro q hq
      rw [hy, mem_vanishingIdeal_iff] at hq
      have := hq y rfl
      rwa [aeval_eq_eval] at this
    have h1 : ∀ f ∈ S, eval (fun i => y (some i)) f = 0 := by
      intro f hf
      rw [← ev]
      exact van _ (hle (Ideal.subset_span (Or.inl ⟨f, hf, rfl⟩)))
    have h2 := van _ (hle (Ideal.subset_span (Or.inr rfl)))
    rw [map_sub, map_one, map_mul, ev, h _ h1, mul_zero, sub_zero] at h2
    exact one_ne_zero h2
  · intro htop x hx
    by_contra hp
    let y : Option (Fin n) → K := fun o => o.elim (eval x p)⁻¹ x
    have le : redundancyIdeal S p ≤ RingHom.ker (eval y) := by
      refine Ideal.span_le.mpr ?_
      rintro q (⟨f, hf, rfl⟩ | hq)
      · rw [SetLike.mem_coe, RingHom.mem_ker, ev]
        exact hx f hf
      · rw [Set.mem_singleton_iff] at hq
        rw [hq, SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, map_mul, ev, eval_X]
        show 1 - (eval x p)⁻¹ * eval x p = 0
        rw [inv_mul_cancel₀ hp, sub_self]
    have : (1 : MvPolynomial (Option (Fin n)) K) ∈ RingHom.ker (eval y) := le (htop ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at this
    exact one_ne_zero this

lemma zl {K : Type*} [Field K] {n : ℕ} (T : Set (MvPolynomial (Fin n) K)) (x : Fin n → K) :
    x ∈ zeroLocus K (Ideal.span T) ↔ ∀ f ∈ T, eval x f = 0 := by
  rw [mem_zeroLocus_iff]
  constructor
  · intro h f hf
    have := h f (Ideal.subset_span hf)
    rwa [aeval_eq_eval] at this
  · intro h q hq
    rw [aeval_eq_eval]
    have le : Ideal.span T ≤ RingHom.ker (eval x) := Ideal.span_le.mpr fun f hf => h f hf
    exact le hq
theorem main_aux :
    (∀ {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
      (S : Set (MvPolynomial (Fin n) K)) (p : MvPolynomial (Fin n) K),
      (∀ x : Fin n → K, (∀ f ∈ S, eval x f = 0) → eval x p = 0) ↔
        redundancyIdeal S p = ⊤) ∧
    (∀ {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
      (S : Finset (MvPolynomial (Fin n) K)) (T : Finset (MvPolynomial (Fin n) K)),
      (zeroLocus K (Ideal.span (T : Set (MvPolynomial (Fin n) K))) = zeroLocus K (Ideal.span (S : Set (MvPolynomial (Fin n) K)))) ↔
        (∀ p ∈ S, redundancyIdeal (↑T : Set (MvPolynomial (Fin n) K)) p = ⊤) ∧
        (∀ p ∈ T, redundancyIdeal (↑S : Set (MvPolynomial (Fin n) K)) p = ⊤)) ∧
    ¬ (∀ a b c : ℂ, a * b + b * c = 0 → a = -c)  := by
  refine ⟨fun S p => rab S p, ?_, ?_⟩
  · intro K _ _ n S T
    constructor
    · intro h
      refine ⟨fun p hp => (rab _ p).mp fun x hx => ?_, fun p hp => (rab _ p).mp fun x hx => ?_⟩
      · have : x ∈ zeroLocus K (Ideal.span (S : Set (MvPolynomial (Fin n) K))) := h ▸ (zl _ x).mpr hx
        exact (zl _ x).mp this p hp
      · have : x ∈ zeroLocus K (Ideal.span (T : Set (MvPolynomial (Fin n) K))) := h.symm ▸ (zl _ x).mpr hx
        exact (zl _ x).mp this p hp
    · rintro ⟨h1, h2⟩
      ext x
      rw [zl, zl]
      constructor
      · intro hx p hp
        exact (rab _ p).mpr (h1 p hp) x hx
      · intro hx p hp
        exact (rab _ p).mpr (h2 p hp) x hx
  · intro h
    have := h 1 0 0 (by ring)
    rw [neg_zero] at this
    exact one_ne_zero this
end OMAAux_S_mo_132867

theorem OMA.solution : type_of% @OMA.S_mo_132867.main := by exact @OMAAux_S_mo_132867.main_aux
