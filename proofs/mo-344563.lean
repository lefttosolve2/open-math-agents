import OMAStatements.S_mo_344563
import Mathlib

open Polynomial OMA.S_mo_344563
noncomputable section
private abbrev A := imageRing (X^2) (X^4) (X^3)
private theorem gen2 : (X^2 : P) ∈ A := Algebra.subset_adjoin (by simp)
private theorem gen3 : (X^3 : P) ∈ A := Algebra.subset_adjoin (by simp)
private theorem powers (n : ℕ) : (X^(n+2) : P) ∈ A := by
  induction n using Nat.twoStepInduction with
  | zero => exact gen2
  | one => exact gen3
  | more n ih _ => rw [pow_add]; exact A.mul_mem ih gen2
private theorem memA (p : P) : p ∈ A ↔ p.coeff 1 = 0 := by
  constructor
  · intro h
    induction h using Algebra.adjoin_induction with
    | mem x hx => simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx; rcases hx with rfl|rfl|rfl <;> simp [coeff_X_pow]
    | algebraMap r => simp
    | add p q _ _ hp hq => simp [hp,hq]
    | mul p q _ _ hp hq => simp [coeff_mul,Finset.Nat.antidiagonal_succ,hp,hq]
  · intro h
    rw [p.as_sum_support]
    apply A.sum_mem
    intro n _
    rw [← C_mul_X_pow_eq_monomial]
    cases n with
    | zero => simpa using A.algebraMap_mem (p.coeff 0)
    | succ n => cases n with
      | zero => simp [h]
      | succ n => exact A.mul_mem (A.algebraMap_mem _) (powers n)
private theorem normA : normalized A := by
  refine ⟨inferInstance, ?_, ?_⟩
  · intro p
    have hX : IsIntegral A (X : P) := IsIntegral.of_pow (n := 2) (by decide) (isIntegral_algebraMap (x := (⟨X^2,gen2⟩ : A)))
    induction p using Polynomial.induction_on' with
    | add p q hp hq => exact hp.add hq
    | monomial n a => rw [← C_mul_X_pow_eq_monomial]; exact (isIntegral_algebraMap (x := (⟨C a,A.algebraMap_mem a⟩ : A))).mul (hX.pow n)
  · intro p
    refine ⟨X^2,gen2,by simp, (memA _).2 ?_⟩
    simp [coeff_mul, Finset.Nat.antidiagonal_succ, coeff_X_pow]
private theorem line : imageRing X 0 0 = ⊤ := by
  apply top_unique
  rw [← Polynomial.adjoin_X]
  apply Algebra.adjoin_mono
  simp

theorem OMA.solution : type_of% @OMA.S_mo_344563.main := by
  refine ⟨X,0,0,X^2,X^4,X^3,?_,?_,?_,normA,?_,?_⟩
  · simp [arc]
  · simp [arc,Polynomial.coe_pow]; ring
  · rw [line]
    exact ⟨inferInstance,fun p => isIntegral_algebraMap (x := (⟨p,trivial⟩ : (⊤ : Subalgebra ℂ P))), fun p => ⟨1,trivial,one_ne_zero,trivial⟩⟩
  · rw [line]
    haveI : Subsingleton (P ⧸ (⊤ : Subalgebra ℂ P).toSubmodule) := Submodule.Quotient.subsingleton_iff.mpr rfl
    exact Module.finrank_zero_of_subsingleton
  · change Module.finrank ℂ (P ⧸ A.toSubmodule) = 1
    have eq : A.toSubmodule = (lcoeff ℂ 1).ker := by ext p; exact memA p
    rw [eq]
    have hs : Function.Surjective (lcoeff ℂ 1) := fun c => ⟨C c * X,by simp⟩
    simpa using ((lcoeff ℂ 1).quotKerEquivOfSurjective hs).finrank_eq
