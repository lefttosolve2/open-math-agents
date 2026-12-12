import OMAStatements.S_mo_313633

open OMA.S_mo_313633
open scoped TensorProduct
open Algebra.TensorProduct

namespace OMA.P_mo_313633

lemma trivialization {S A H T : Type*}
    [CommRing S] [CommRing A] [CommRing H] [CommRing T]
    [Algebra S A] [Algebra S H] [Algebra S T]
    (p : A →ₐ[S] T) (e : (A ⊗[S] A) ≃ₐ[A] (A ⊗[S] H)) :
    ∃ triv : (T ⊗[S] A) ≃ₐ[T] (T ⊗[S] H),
      ∀ a : A, triv (1 ⊗ₜ[S] a) =
        Algebra.TensorProduct.map p (AlgHom.id S H) (e (1 ⊗ₜ[S] a)) := by
  letI : Algebra A T := p.toRingHom.toAlgebra
  letI : IsScalarTower S A T := IsScalarTower.of_algHom p
  let left := cancelBaseChange S A T T A
  let right := cancelBaseChange S A T T H
  refine ⟨left.symm.trans ((Algebra.TensorProduct.congr (AlgEquiv.refl : T ≃ₐ[T] T) e).trans right), ?_⟩
  have eval (x : A ⊗[S] H) :
      right (1 ⊗ₜ[A] x) = Algebra.TensorProduct.map p (AlgHom.id S H) x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a h =>
      simp [right, Algebra.smul_def]
      rfl
    | add x y hx hy => simp [TensorProduct.tmul_add, hx, hy]
  intro a
  simpa [left] using eval (e (1 ⊗ₜ[S] a))

end OMA.P_mo_313633

theorem OMA.solution : type_of% @OMA.S_mo_313633.main := by
  intro R A H _ _ _ _ _ _ _ e
  let S := PowerSeries R
  letI : Algebra (PowerSeries R) R := centerAlgebra R
  let B := CentralFiber R A
  let T := PowerSeries B
  letI : Algebra S T := discAlgebra R B
  let c : A →ₐ[S] B := includeRight
  refine ⟨?_, ?_⟩
  · change Module.FaithfullyFlat R (R ⊗[PowerSeries R] A)
    infer_instance
  let r : T →ₐ[S] B :=
    { PowerSeries.constantCoeff with
      commutes' := fun s => by
        change PowerSeries.constantCoeff (PowerSeries.map (algebraMap R B) s) =
          algebraMap R B (PowerSeries.constantCoeff s)
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff] }
  have hk : RingHom.ker r.toRingHom = Ideal.span ({PowerSeries.X} : Set T) := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  have hcomplete : IsAdicComplete (RingHom.ker r.toRingHom) T := by rw [hk]; infer_instance
  have hr : Function.Surjective r := PowerSeries.constantCoeff_surj
  let q := Ideal.quotientKerAlgEquivOfSurjective hr
  obtain ⟨p, hp⟩ := @Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete S A _ _ _ T _ _ _ _ hcomplete
    (q.symm.toAlgHom.comp c)
  obtain ⟨triv, htriv⟩ := OMA.P_mo_313633.trivialization p e
  refine ⟨p, triv, ?_, htriv⟩
  intro a
  have ha := congrArg (fun f : A →ₐ[S] T ⧸ RingHom.ker r.toRingHom => f a) hp
  have hqa : q (Ideal.Quotient.mk _ (p a)) = q (q.symm (c a)) :=
    congrArg (fun x => q x) ha
  rw [AlgEquiv.apply_symm_apply] at hqa
  exact (Ideal.quotientKerAlgEquivOfSurjective_mk hr (p a)).symm.trans hqa
