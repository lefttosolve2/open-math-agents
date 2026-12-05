import OMAStatements.S_mo_201589
import Mathlib

namespace OMA.Counterexample
noncomputable section
abbrev R := Polynomial ℂ
abbrev A := QuadraticAlgebra R 0 Polynomial.X
def f : A →ₐ[R] R := QuadraticAlgebra.lift ⟨0, by simp⟩
def g : A →ₐ[R] R := QuadraticAlgebra.lift ⟨Polynomial.X, by simp [smul_eq_mul]⟩
abbrev I : Ideal A := RingHom.ker f
abbrev J : Ideal A := RingHom.ker g
lemma f_apply (a : A) : f a = a.re := by simp [f, QuadraticAlgebra.lift]
lemma g_apply (a : A) : g a = a.re + a.im * Polynomial.X := by
  simp [g, QuadraticAlgebra.lift, smul_eq_mul]
lemma fsurj : Function.Surjective f := by
  intro r
  exact ⟨algebraMap R A r, f.commutes r⟩
lemma gsurj : Function.Surjective g := by
  intro r
  exact ⟨algebraMap R A r, g.commutes r⟩
def eI : (A ⧸ I) ≃ₐ[R] R := Ideal.quotientKerAlgEquivOfSurjective fsurj
def eJ : (A ⧸ J) ≃ₐ[R] R := Ideal.quotientKerAlgEquivOfSurjective gsurj
lemma injA : Function.Injective (algebraMap R A) := by
  intro x y h
  have := congrArg f h
  simpa only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] using this
lemma injI : Function.Injective (algebraMap R (A ⧸ I)) := by
  intro x y h
  have := congrArg eI h
  simpa using this
lemma injJ : Function.Injective (algebraMap R (A ⧸ J)) := by
  intro x y h
  have := congrArg eJ h
  simpa using this
lemma inf_eq : I ⊓ J = ⊥ := by
  apply le_antisymm _ bot_le
  intro a ha
  have h0 : a.re = 0 := (f_apply a).symm.trans ha.1
  have h1 : a.re + a.im * Polynomial.X = 0 := (g_apply a).symm.trans ha.2
  have hi : a.im = 0 := (mul_eq_zero.mp (by simpa [h0] using h1)).resolve_right Polynomial.X_ne_zero
  exact QuadraticAlgebra.ext h0 hi
lemma Xmem : algebraMap R A Polynomial.X ∈ I ⊔ J := by
  apply Submodule.mem_sup.mpr
  refine ⟨⟨0, 1⟩, ?_, ⟨Polynomial.X, -1⟩, ?_, ?_⟩
  · change f _ = 0
    simp [f_apply]
  · change g _ = 0
    simp [g_apply]
  · apply QuadraticAlgebra.ext <;> simp
lemma one_not_mem : (1 : A) ∉ I ⊔ J := by
  intro h
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h
  have ha' : a.re = 0 := (f_apply a).symm.trans ha
  have hb' : b.re + b.im * Polynomial.X = 0 := (g_apply b).symm.trans hb
  have hr : a.re + b.re = (1 : R) := congrArg QuadraticAlgebra.re hab
  have he : Polynomial.eval 0 b.re = (0 : ℂ) := by
    simpa using congrArg (Polynomial.eval (0 : ℂ)) hb'
  have he' : Polynomial.eval 0 b.re = (1 : ℂ) := by
    simpa [ha'] using congrArg (Polynomial.eval (0 : ℂ)) hr
  exact zero_ne_one (he.symm.trans he')
lemma not_flat : ¬ Module.Flat R (A ⧸ (I ⊔ J)) := by
  intro hf
  have hx : (Polynomial.X : R) • (1 : A ⧸ (I ⊔ J)) = 0 := by
    rw [Algebra.smul_def, mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr Xmem
  have h1 : (1 : A ⧸ (I ⊔ J)) = 0 :=
    (smul_eq_zero.mp hx).resolve_left Polynomial.X_ne_zero
  apply one_not_mem
  exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using h1)
end
end OMA.Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201589.main) := by
  intro h
  open OMA.Counterexample in
    exact not_flat (h A I J injA inf_eq injI injJ
      (Module.Flat.of_linearEquiv eI.toLinearEquiv)
      (Module.Flat.of_linearEquiv eJ.toLinearEquiv)
      ⟨Polynomial.X, Polynomial.X_ne_zero, Xmem⟩)
