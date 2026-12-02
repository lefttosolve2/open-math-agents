import OMAStatements.S_mo_326100
import Mathlib

namespace OMA.H326100
open scoped TensorProduct

lemma hyp (K : Type) [Field K] [Algebra ℝ K] : Nontrivial (ℂ ⊗[ℝ] K) ∧ IsReduced (ℂ ⊗[ℝ] K) := by
  have h0 : Algebra.FormallyEtale ℝ ℂ := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
  have : Algebra.FormallyUnramified K (K ⊗[ℝ] ℂ) := inferInstance
  have hr : IsReduced (K ⊗[ℝ] ℂ) := Algebra.FormallyUnramified.isReduced_of_field K _
  have hn : Nontrivial (K ⊗[ℝ] ℂ) :=
    (Algebra.TensorProduct.includeLeft_injective (S := K) (A := K) (B := ℂ)
      (algebraMap ℝ ℂ).injective).nontrivial
  exact ⟨(Algebra.TensorProduct.comm ℝ K ℂ).injective.nontrivial,
    isReduced_of_injective (Algebra.TensorProduct.comm ℝ ℂ K) (Algebra.TensorProduct.comm ℝ ℂ K).injective⟩

lemma exists_psi (K : Type) [Field K] [Algebra ℝ K] (c : K) (hc : c * c = -1) :
    ∃ ψ : (ℂ ⧸ (⊥ : Ideal ℂ)) →ₐ[ℝ] K, ψ (Ideal.Quotient.mk _ Complex.I) = c := by
  refine ⟨Ideal.Quotient.liftₐ (⊥ : Ideal ℂ) (Complex.liftAux c hc) (fun a ha => by
      rw [Ideal.mem_bot] at ha; subst ha; exact map_zero _), ?_⟩
  exact Complex.liftAux_apply_I c hc

lemma disc (K : Type) [Field K] [IsAlgClosed K] [Algebra ℝ K] :
    ¬ IsConnected (Set.univ : Set (PrimeSpectrum ((ℂ ⧸ (⊥ : Ideal ℂ)) ⊗[ℝ] K))) := by
  intro hc
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_eq_mul_self (-1 : K)
  let Φ : ((ℂ ⧸ (⊥ : Ideal ℂ)) →ₐ[ℝ] K) → ((ℂ ⧸ (⊥ : Ideal ℂ)) ⊗[ℝ] K →ₐ[ℝ] K) := fun ψ =>
    Algebra.TensorProduct.lift ψ (AlgHom.id ℝ K) (fun _ _ => Commute.all _ _)
  let J : ℂ ⧸ (⊥ : Ideal ℂ) := Ideal.Quotient.mk _ Complex.I
  let t : (ℂ ⧸ (⊥ : Ideal ℂ)) ⊗[ℝ] K := J ⊗ₜ[ℝ] ι
  have hJ : J * J = -1 := by
    show Ideal.Quotient.mk _ (Complex.I * Complex.I) = _
    simp
  have htt : t * t = 1 := by
    simp only [t, Algebra.TensorProduct.tmul_mul_tmul, hJ, ← hι]
    rw [Algebra.TensorProduct.one_def, TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
  have hΦ : ∀ ψ : (ℂ ⧸ (⊥ : Ideal ℂ)) →ₐ[ℝ] K, Φ ψ t = ψ J * ι := by
    intro ψ
    simp only [Φ, t, Algebra.TensorProduct.lift_tmul]
    simp
  have h2 : IsUnit (2 : (ℂ ⧸ (⊥ : Ideal ℂ)) ⊗[ℝ] K) := by
    have := (isUnit_iff_ne_zero.mpr (two_ne_zero : (2:ℝ) ≠ 0)).map
      (algebraMap ℝ ((ℂ ⧸ (⊥ : Ideal ℂ)) ⊗[ℝ] K))
    rwa [map_ofNat] at this
  have hprod : (1 - t) * (1 + t) = 0 := by
    have : (1 - t) * (1 + t) = 1 - t * t := by ring
    rw [this, htt, sub_self]
  obtain ⟨ψ1, h1⟩ := exists_psi K ι (by rw [← hι])
  obtain ⟨ψ2, h2'⟩ := exists_psi K (-ι) (by rw [neg_mul_neg, ← hι])
  let U := PrimeSpectrum.zeroLocus ({1 - t} : Set ((ℂ ⧸ (⊥ : Ideal ℂ)) ⊗[ℝ] K))
  let V := PrimeSpectrum.zeroLocus ({1 + t} : Set ((ℂ ⧸ (⊥ : Ideal ℂ)) ⊗[ℝ] K))
  have key := (isPreconnected_closed_iff.mp hc.isPreconnected) U V
    (PrimeSpectrum.isClosed_zeroLocus _) (PrimeSpectrum.isClosed_zeroLocus _) ?_ ?_ ?_
  · obtain ⟨p, -, hpU, hpV⟩ := key
    have a1 : 1 - t ∈ p.asIdeal := hpU rfl
    have a2 : 1 + t ∈ p.asIdeal := hpV rfl
    have : (2 : (ℂ ⧸ (⊥ : Ideal ℂ)) ⊗[ℝ] K) ∈ p.asIdeal := by
      have := p.asIdeal.add_mem a1 a2
      rwa [sub_add_add_cancel, one_add_one_eq_two] at this
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ this h2)
  · intro p _
    have : (1 - t) * (1 + t) ∈ p.asIdeal := by rw [hprod]; exact p.asIdeal.zero_mem
    rcases p.isPrime.mem_or_mem this with h | h
    · left; intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact h
    · right; intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact h
  · -- U nonempty: Φ ψ2 kills 1 - t
    refine ⟨⟨RingHom.ker (Φ ψ2), RingHom.ker_isPrime _⟩, trivial, ?_⟩
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    show Φ ψ2 (1 - t) = 0
    rw [map_sub, map_one, hΦ, h2']
    have : -ι * ι = 1 := by rw [neg_mul, ← hι]; simp
    rw [this, sub_self]
  · refine ⟨⟨RingHom.ker (Φ ψ1), RingHom.ker_isPrime _⟩, trivial, ?_⟩
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    show Φ ψ1 (1 + t) = 0
    rw [map_add, map_one, hΦ, h1, ← hι]; simp

end OMA.H326100

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326100.main) := by
  intro h
  obtain ⟨I, hI, -, hcon⟩ := h ℝ ℂ (fun K _ _ => OMA.H326100.hyp K)
  have hb : I = ⊥ := (Ideal.eq_bot_or_top I).resolve_right hI
  subst hb
  exact OMA.H326100.disc ℂ (hcon ℂ)
