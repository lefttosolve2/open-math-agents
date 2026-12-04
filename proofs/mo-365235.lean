import OMAStatements.S_mo_365235
import Mathlib

theorem OMA.mo365235_key {k ι : Type*} [Field k] [DecidableEq ι] (c : Multiplicative (ι →₀ ℕ) →* k)
    (e : (ι →₀ ℕ) ≃+ (ι →₀ ℕ)) (F G : (ι →₀ ℕ) → k)
    (hF : ∀ a, c (Multiplicative.ofAdd a) * F a = c (Multiplicative.ofAdd (e a)) * F (e a))
    (hG : ∀ a, c (Multiplicative.ofAdd a) * G a = c (Multiplicative.ofAdd (e a)) * G (e a))
    (a : ι →₀ ℕ) :
    c (Multiplicative.ofAdd a) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal a, F p.1 * G p.2 =
      c (Multiplicative.ofAdd (e a)) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (e a), F p.1 * G p.2 := by
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_nbij' (fun p => (e p.1, e p.2)) (fun p => (e.symm p.1, e.symm p.2))
  · intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    rw [← map_add, hp]
  · intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    rw [← map_add, hp, AddEquiv.symm_apply_apply]
  · intro p _
    show (e.symm (e p.1), e.symm (e p.2)) = p
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  · intro p _
    show (e (e.symm p.1), e (e.symm p.2)) = p
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  · intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h1 : c (Multiplicative.ofAdd a) =
        c (Multiplicative.ofAdd p.1) * c (Multiplicative.ofAdd p.2) := by
      rw [← hp, ofAdd_add, map_mul]
    have h2 : c (Multiplicative.ofAdd (e a)) =
        c (Multiplicative.ofAdd (e p.1)) * c (Multiplicative.ofAdd (e p.2)) := by
      rw [← hp, map_add, ofAdd_add, map_mul]
    rw [h1, h2]
    calc c (Multiplicative.ofAdd p.1) * c (Multiplicative.ofAdd p.2) * (F p.1 * G p.2)
        = (c (Multiplicative.ofAdd p.1) * F p.1) * (c (Multiplicative.ofAdd p.2) * G p.2) := by ring
      _ = (c (Multiplicative.ofAdd (e p.1)) * F (e p.1)) *
            (c (Multiplicative.ofAdd (e p.2)) * G (e p.2)) := by rw [hF, hG]
      _ = _ := by ring

theorem OMA.mo365235_zero {k ι : Type*} [Field k] [DecidableEq (ι →₀ ℕ)] (c : Multiplicative (ι →₀ ℕ) →* k)
    (e : (ι →₀ ℕ) ≃+ (ι →₀ ℕ)) (r : k) (a : ι →₀ ℕ) :
    c (Multiplicative.ofAdd a) * (if a = 0 then r else 0) =
      c (Multiplicative.ofAdd (e a)) * (if e a = 0 then r else 0) := by
  by_cases ha : a = 0
  · subst ha; simp
  · have : e a ≠ 0 := fun h => ha (by simpa using congrArg e.symm h)
    rw [if_neg ha, if_neg this, mul_zero, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_365235.main := by
  intro k _ ι c E
  classical
  refine ⟨⟨{ carrier := {f | ∀ e ∈ E, ∀ a : ι →₀ ℕ,
                  c (Multiplicative.ofAdd a) * MvPolynomial.coeff a f =
                  c (Multiplicative.ofAdd (e a)) * MvPolynomial.coeff (e a) f}
             mul_mem' := ?_, one_mem' := ?_, add_mem' := ?_, zero_mem' := ?_, algebraMap_mem' := ?_ },
      fun f => Iff.rfl⟩,
    ⟨{ carrier := {f | ∀ e ∈ E, ∀ a : ι →₀ ℕ,
                  c (Multiplicative.ofAdd a) * MvPowerSeries.coeff a f =
                  c (Multiplicative.ofAdd (e a)) * MvPowerSeries.coeff (e a) f}
       mul_mem' := ?_, one_mem' := ?_, add_mem' := ?_, zero_mem' := ?_, algebraMap_mem' := ?_ },
      fun f => Iff.rfl⟩⟩
  · intro f g hf hg e he a
    simp only [MvPolynomial.coeff_mul]
    exact OMA.mo365235_key c e _ _ (hf e he) (hg e he) a
  · intro e he a
    have := OMA.mo365235_zero c e (1 : k) a
    simpa [MvPolynomial.coeff_one, eq_comm] using this
  · intro f g hf hg e he a
    simp only [MvPolynomial.coeff_add, mul_add, hf e he a, hg e he a]
  · intro e he a; simp
  · intro r e he a
    have := OMA.mo365235_zero c e r a
    simpa [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C, eq_comm] using this
  · intro f g hf hg e he a
    simp only [MvPowerSeries.coeff_mul]
    exact OMA.mo365235_key c e _ _ (hf e he) (hg e he) a
  · intro e he a
    have := OMA.mo365235_zero c e (1 : k) a
    simpa [MvPowerSeries.coeff_one] using this
  · intro f g hf hg e he a
    simp only [map_add, mul_add, hf e he a, hg e he a]
  · intro e he a; simp
  · intro r e he a
    have := OMA.mo365235_zero c e r a
    simpa [MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C] using this
