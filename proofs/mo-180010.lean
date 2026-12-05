import OMAStatements.S_mo_180010
open OMA.S_mo_180010
open MvPolynomial
namespace OMAAux_S_mo_180010
open MvPolynomial
theorem main_aux : ¬ (∀ (m n : ℕ) (f : Fin m → MvPolynomial (Fin n) ℂ)
    (I : Ideal (MvPolynomial (Fin n) ℂ)), Ideal.span (Set.range f) = I →
    (I.radical).IsPrime → (torusPart I).Nonempty →
    ∃ p ∈ torusPart I,
      ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ vanishingIdeal ℂ (torusPart I)) =
        ((n - (jacobian f p).rank : ℕ) : WithBot ℕ∞)) := by
  intro h
  let f : Fin 1 → MvPolynomial (Fin 1) ℂ := fun _ => (X 0 - 1)^2
  let pt : Fin 1 → ℂ := fun _ => 1
  let E : MvPolynomial (Fin 1) ℂ →+* ℂ := eval pt
  have hsub : ∀ p : MvPolynomial (Fin 1) ℂ, p - C (E p) ∈ Ideal.span {(X 0 - 1 : MvPolynomial (Fin 1) ℂ)} := by
    intro p
    rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    have : (Ideal.Quotient.mk (Ideal.span {(X 0 - 1 : MvPolynomial (Fin 1) ℂ)}))
        = (Ideal.Quotient.mk (Ideal.span {(X 0 - 1 : MvPolynomial (Fin 1) ℂ)})).comp (C.comp E) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [E]
      · intro i
        have hi : i = 0 := Subsingleton.elim _ _
        subst hi
        simp only [RingHom.comp_apply, E, eval_X, pt, map_one]
        rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.mk_eq_mk_iff_sub_mem]
        exact Ideal.mem_span_singleton_self _
    exact congrArg (fun g : MvPolynomial (Fin 1) ℂ →+* _ => g p) this
  have hEf : E (f 0) = 0 := by simp [E, f, pt]
  have hrange : Set.range f = {f 0} := by
    ext x
    simp [f, eq_comm]
  have hsurj : Function.Surjective E := fun c => ⟨C c, by simp [E]⟩
  have hmax : (RingHom.ker E).IsMaximal := RingHom.ker_isMaximal_of_surjective E hsurj
  have hrad : (Ideal.span (Set.range f)).radical = RingHom.ker E := by
    rw [hrange]
    apply le_antisymm
    · rw [hmax.isPrime.radical_le_iff, Ideal.span_le]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact hEf
    · intro p hp
      have h1 := hsub p
      rw [RingHom.mem_ker] at hp
      rw [hp, map_zero, sub_zero, Ideal.mem_span_singleton] at h1
      refine ⟨2, ?_⟩
      rw [Ideal.mem_span_singleton]
      exact pow_dvd_pow_of_dvd h1 2
  have haev : ∀ (x : Fin 1 → ℂ) (p : MvPolynomial (Fin 1) ℂ), aeval x p = eval x p := by
    intro x p
    rw [aeval_eq_eval]
  have htorus : torusPart (Ideal.span (Set.range f)) = {pt} := by
    ext x
    constructor
    · rintro ⟨hx, _⟩
      have h1 := hx (f 0) (Ideal.subset_span ⟨0, rfl⟩)
      have h2 : x 0 - 1 = 0 := by
        rw [haev] at h1
        simpa [f] using h1
      rw [Set.mem_singleton_iff]
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      simpa [pt, sub_eq_zero] using h2
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      refine ⟨?_, fun _ => one_ne_zero⟩
      intro p hp
      have : p ∈ RingHom.ker E := hrad ▸ Ideal.le_radical hp
      rw [haev]
      exact this
  obtain ⟨p, hp, hd⟩ := h 1 1 f _ rfl (hrad ▸ hmax.isPrime) (by rw [htorus]; exact Set.singleton_nonempty _)
  rw [htorus] at hp hd
  rw [Set.mem_singleton_iff] at hp
  subst hp
  have hj : jacobian f pt = 0 := by
    ext i j
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    simp only [jacobian, f, Matrix.zero_apply]
    rw [pderiv_pow]
    simp [pt]
  rw [hj, Matrix.rank_zero] at hd
  have hv : vanishingIdeal ℂ ({pt} : Set (Fin 1 → ℂ)) = RingHom.ker E := by
    ext q
    rw [mem_vanishingIdeal_iff, RingHom.mem_ker]
    constructor
    · intro hq
      have := hq pt rfl
      rwa [haev] at this
    · intro hq x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      rwa [haev]
  rw [hv] at hd
  letI := Ideal.Quotient.field (RingHom.ker E)
  rw [ringKrullDim_eq_zero_of_field] at hd
  exact absurd hd (by decide)
end OMAAux_S_mo_180010

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180010.main) := by exact @OMAAux_S_mo_180010.main_aux
