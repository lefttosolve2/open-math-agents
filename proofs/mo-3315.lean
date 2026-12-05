import OMAStatements.S_mo_3315
import Mathlib

namespace OMA.S_mo_3315_Proof

open OMA.S_mo_3315

private lemma mk_one_ne_zero {R : Type*} [CommRing R] (t : R) (ht_nu : ¬ IsUnit t) :
    (Ideal.Quotient.mk (Ideal.span ({t} : Set R)) (1 : R)) ≠ 0 := by
  intro h
  have h1 : (1 : R) ∈ Ideal.span ({t} : Set R) := Ideal.Quotient.eq_zero_iff_mem.mp h
  have htop : Ideal.span ({t} : Set R) = ⊤ := Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  exact ht_nu (Ideal.span_singleton_eq_top.mp htop)

private lemma t_smul_T_eq_zero {R : Type*} [CommRing R] (t : R) (q : T t) :
    t • q = 0 := by
  rcases Ideal.Quotient.mk_surjective q with ⟨r, rfl⟩
  change Ideal.Quotient.mk (Ideal.span ({t} : Set R)) (t * r) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right r _ (Ideal.subset_span rfl)

private lemma not_free_M {R : Type*} [CommRing R] [IsDomain R] (t : R)
    (ht0 : t ≠ 0) (ht_nu : ¬ IsUnit t) : ¬ Module.Free R (M t) := by
  intro hfree
  let b := Module.Free.chooseBasis R (M t)
  let x : M t := (0, Ideal.Quotient.mk (Ideal.span ({t} : Set R)) (1 : R))
  have htx : t • x = 0 := by
    apply Prod.ext
    · simp [x]
    · exact t_smul_T_eq_zero t _
  have hrepr : b.repr x = 0 := by
    ext i
    have h0 : (b.repr (t • x)) i = 0 := by rw [htx, map_zero, Finsupp.zero_apply]
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left ht0
  have hx0 : x = 0 := b.repr.injective (hrepr.trans (map_zero b.repr).symm)
  exact mk_one_ne_zero t ht_nu (congrArg Prod.snd hx0)

private lemma dual_eq_smul_fst {R : Type*} [CommRing R] [IsDomain R] (t : R)
    (ht0 : t ≠ 0) (f : Module.Dual R (M t)) :
    f = f (1, 0) • LinearMap.fst R R (T t) := by
  apply LinearMap.ext
  rintro ⟨r, q⟩
  have hfq : f (0, q) = 0 := by
    have h0 : t * f (0, q) = 0 := by
      calc t * f (0, q) = f (t • (0, q)) := by rw [map_smul, smul_eq_mul]
        _ = f (0, 0) := by
          congr 1
          apply Prod.ext
          · simp
          · exact t_smul_T_eq_zero t q
        _ = 0 := map_zero f
    exact (mul_eq_zero.mp h0).resolve_left ht0
  have hsplit : (r, q) = r • ((1 : R), (0 : T t)) + (0, q) := by
    apply Prod.ext <;> simp
  calc f (r, q) = f (r • ((1 : R), (0 : T t)) + (0, q)) := congrArg f hsplit
    _ = r * f (1, 0) + f (0, q) := by rw [map_add, map_smul, smul_eq_mul]
    _ = f (1, 0) * r := by rw [hfq, add_zero, mul_comm]
    _ = (f (1, 0) • LinearMap.fst R R (T t)) (r, q) := rfl

private noncomputable def symDualEquivPoly {R : Type*} [CommRing R] [IsDomain R] (t : R)
    (ht0 : t ≠ 0) : SymmetricAlgebra R (Module.Dual R (M t)) ≃ₐ[R] Polynomial R := by
  let toLin : Module.Dual R (M t) →ₗ[R] Polynomial R :=
    { toFun := fun f => Polynomial.C (f (1, 0)) * Polynomial.X
      map_add' := fun f g => by simp [add_mul]
      map_smul' := fun c f => by simp [Polynomial.C_mul, Polynomial.smul_eq_C_mul, mul_assoc] }
  let fwd : SymmetricAlgebra R (Module.Dual R (M t)) →ₐ[R] Polynomial R :=
    SymmetricAlgebra.lift toLin
  let u : Module.Dual R (M t) := LinearMap.fst R R (T t)
  let bwd : Polynomial R →ₐ[R] SymmetricAlgebra R (Module.Dual R (M t)) :=
    Polynomial.aeval (SymmetricAlgebra.ι R (Module.Dual R (M t)) u)
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply Polynomial.algHom_ext
    simp [fwd, bwd, toLin, u]
  · apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro f
    have hf : f = f (1, 0) • u := dual_eq_smul_fst t ht0 f
    change bwd (fwd (SymmetricAlgebra.ι R (Module.Dual R (M t)) f)) =
      SymmetricAlgebra.ι R (Module.Dual R (M t)) f
    have h1 : fwd (SymmetricAlgebra.ι R (Module.Dual R (M t)) f) =
        Polynomial.C (f (1, 0)) * Polynomial.X :=
      SymmetricAlgebra.lift_ι_apply toLin f
    rw [h1]
    simp only [bwd, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [← Algebra.smul_def, ← map_smul, ← hf]

end OMA.S_mo_3315_Proof

theorem OMA.solution : type_of% @OMA.S_mo_3315.main := by
  intro R _ _ _ t ht0 ht_nu
  exact ⟨OMA.S_mo_3315_Proof.not_free_M t ht0 ht_nu,
    ⟨OMA.S_mo_3315_Proof.symDualEquivPoly t ht0⟩⟩
