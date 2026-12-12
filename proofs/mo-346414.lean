import OMAStatements.S_mo_346414
import Mathlib
-- Credit: @pankajarm

open MvPolynomial

namespace OMA.X181w4

theorem nonempty_zero {m : ℕ} (I : Ideal (MvPolynomial (Fin m) ℂ)) (h : I ≠ ⊤) :
    ∃ x : Fin m → ℂ, ∀ f ∈ I, eval x f = 0 := by
  by_contra hc
  push Not at hc
  have hz : zeroLocus ℂ I = ∅ := by
    ext x
    simp only [mem_zeroLocus_iff, Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨f, hf, hne⟩ := hc x
    exact hne (by simpa [coe_aeval_eq_eval] using hx f hf)
  have := vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I
  rw [hz, vanishingIdeal_empty] at this
  exact h (Ideal.radical_eq_top.mp this.symm)

theorem eval_aeval' {N n : ℕ} (Z : Fin N → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ)
    (f : MvPolynomial (Fin N) ℂ) :
    eval x (aeval Z f) = eval (fun i => eval x (Z i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

theorem fwd (N K n : ℕ) (p : Fin K → MvPolynomial (Fin N) ℂ)
    (Z : Fin N → MvPolynomial (Fin n) ℂ)
    (hZ : {z : Fin N → ℂ | ∀ k, eval z (p k) = 0} =
          Set.range (fun x : Fin n → ℂ => fun i => eval x (Z i))) :
    ∃ φ : MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ,
        RingHom.ker φ = (Ideal.span (Set.range p)).radical ∧
        ∀ J : Ideal (MvPolynomial (Fin N) ℂ), Ideal.span (Set.range p) ≤ J →
          J ≠ ⊤ → Ideal.map φ J ≠ ⊤ := by
  have hzl : (zeroLocus ℂ (Ideal.span (Set.range p)) : Set (Fin N → ℂ)) =
      {z : Fin N → ℂ | ∀ k, eval z (p k) = 0} := by
    rw [zeroLocus_span]
    ext z
    simp [coe_aeval_eq_eval]
  refine ⟨aeval Z, ?_, ?_⟩
  · rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), hzl, hZ]
    ext f
    simp only [RingHom.mem_ker, mem_vanishingIdeal_iff, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff, coe_aeval_eq_eval]
    constructor
    · intro hf x
      have := congrArg (eval x) hf
      rw [eval_aeval'] at this
      simpa using this
    · intro hf
      apply MvPolynomial.funext
      intro x
      simp only [coe_aeval_eq_eval, eval_aeval', map_zero]
      simpa [coe_aeval_eq_eval] using hf x
  · intro J hpJ hJ
    obtain ⟨z, hz⟩ := nonempty_zero J hJ
    have hzV : z ∈ {z : Fin N → ℂ | ∀ k, eval z (p k) = 0} := by
      intro k
      exact hz _ (hpJ (Ideal.subset_span ⟨k, rfl⟩))
    rw [hZ] at hzV
    obtain ⟨x, rfl⟩ := hzV
    intro htop
    have hle : Ideal.map (aeval Z) J ≤ RingHom.ker (eval x) := by
      rw [Ideal.map_le_iff_le_comap]
      intro f hf
      simp only [Ideal.mem_comap, RingHom.mem_ker]
      rw [show (aeval Z : MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ) f = aeval Z f
        from rfl, eval_aeval']
      exact hz f hf
    rw [htop] at hle
    have : (1 : MvPolynomial (Fin n) ℂ) ∈ RingHom.ker (eval x) := hle Submodule.mem_top
    simp at this

theorem bwd (N K n : ℕ) (p : Fin K → MvPolynomial (Fin N) ℂ)
    (φ : MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ)
    (hker : RingHom.ker φ = (Ideal.span (Set.range p)).radical)
    (hJ : ∀ J : Ideal (MvPolynomial (Fin N) ℂ), Ideal.span (Set.range p) ≤ J →
          J ≠ ⊤ → Ideal.map φ J ≠ ⊤) :
    ∃ Z : Fin N → MvPolynomial (Fin n) ℂ,
        {z : Fin N → ℂ | ∀ k, eval z (p k) = 0} =
          Set.range (fun x : Fin n → ℂ => fun i => eval x (Z i)) := by
  refine ⟨fun i => φ (X i), ?_⟩
  have hφ : φ = aeval (fun i => φ (X i)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  have hpk : ∀ k, φ (p k) = 0 := by
    intro k
    have : p k ∈ RingHom.ker φ := by
      rw [hker]
      exact Ideal.le_radical (Ideal.subset_span ⟨k, rfl⟩)
    simpa using this
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · intro hz
    set J : Ideal (MvPolynomial (Fin N) ℂ) := RingHom.ker (eval z) with hJdef
    have hpJ : Ideal.span (Set.range p) ≤ J := by
      rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      exact hz k
    have hJne : J ≠ ⊤ := by
      intro h
      have : (1 : MvPolynomial (Fin N) ℂ) ∈ J := h ▸ Submodule.mem_top
      simp [J] at this
    obtain ⟨x, hx⟩ := nonempty_zero _ (hJ J hpJ hJne)
    refine ⟨x, ?_⟩
    funext i
    have hmem : X i - C (z i) ∈ J := by simp [J]
    have := hx _ (Ideal.mem_map_of_mem φ hmem)
    rw [map_sub, map_sub, show φ (C (z i)) = C (z i) from φ.commutes (z i), eval_C] at this
    exact sub_eq_zero.mp this
  · rintro ⟨x, rfl⟩ k
    have := congrArg (eval x) (hpk k)
    rw [hφ, eval_aeval'] at this
    simpa using this

end OMA.X181w4

theorem OMA.solution : type_of% @OMA.S_mo_346414.main := by
  intro N K n p
  constructor
  · rintro ⟨Z, hZ⟩
    exact OMA.X181w4.fwd N K n p Z hZ
  · rintro ⟨φ, h1, h2⟩
    exact OMA.X181w4.bwd N K n p φ h1 h2
