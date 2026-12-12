import OMAStatements.S_mo_346179
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Algebra.Prod

open OMA.S_mo_346179
open scoped TensorProduct

namespace OMA.P_mo_346179

noncomputable def inclusion (R : Type*) [CommRing R] {I : Type*} (A : I → Type*)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] (i : I) : A i →ₐ[R] algCoproduct R A := by
  let q := Ideal.Quotient.mkₐ R (Ideal.span (algCoproductRelSet R A))
  have ha (a b : A i) : q (MvPolynomial.X ⟨i, a + b⟩) =
      q (MvPolynomial.X ⟨i, a⟩) + q (MvPolynomial.X ⟨i, b⟩) := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (s := algCoproductRelSet R A) (Or.inl ⟨i, a, b, rfl⟩))
    change q _ = 0 at h
    simpa only [map_sub, sub_eq_zero, sub_eq_iff_eq_add, zero_add, add_comm] using h
  have hm (a b : A i) : q (MvPolynomial.X ⟨i, a * b⟩) =
      q (MvPolynomial.X ⟨i, a⟩) * q (MvPolynomial.X ⟨i, b⟩) := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (s := algCoproductRelSet R A) (Or.inr (Or.inl ⟨i, a, b, rfl⟩)))
    change q _ = 0 at h
    simpa only [map_sub, map_mul, sub_eq_zero] using h
  have hc (r : R) : q (MvPolynomial.X ⟨i, algebraMap R (A i) r⟩) =
      algebraMap R (algCoproduct R A) r := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (s := algCoproductRelSet R A) (Or.inr (Or.inr ⟨i, r, rfl⟩)))
    change q _ = 0 at h
    simpa only [map_sub, sub_eq_zero, MvPolynomial.algebraMap_eq, ← q.commutes] using h
  exact
    { toFun := fun a => q (MvPolynomial.X ⟨i, a⟩)
      map_add' := ha
      map_mul' := hm
      commutes' := hc
      map_zero' := by simpa using hc 0
      map_one' := by simpa using hc 1 }

theorem universal (R : Type*) [CommRing R] {I : Type*} (A : I → Type*)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    (C : Type*) [CommRing C] [Algebra R C] (f : ∀ i, A i →ₐ[R] C) :
    ∃! Φ : algCoproduct R A →ₐ[R] C, ∀ i, Φ.comp (inclusion R A i) = f i := by
  let ev : MvPolynomial (Σ i, A i) R →ₐ[R] C := MvPolynomial.aeval fun s => f s.1 s.2
  have hz : Ideal.span (algCoproductRelSet R A) ≤ RingHom.ker ev.toRingHom := by
    apply Ideal.span_le.mpr
    intro p hp
    change ev p = 0
    rcases hp with ⟨i, a, b, rfl⟩ | ⟨i, a, b, rfl⟩ | ⟨i, r, rfl⟩ <;> simp [ev]
  let Φ := Ideal.Quotient.liftₐ _ ev fun _ h => hz h
  have hΦ (i : I) : Φ.comp (inclusion R A i) = f i := by
    apply AlgHom.ext
    intro a
    change ev (MvPolynomial.X ⟨i, a⟩) = _
    simp [ev]
  refine ⟨Φ, hΦ, ?_⟩
  intro g hg
  apply Ideal.Quotient.algHom_ext R
  apply MvPolynomial.algHom_ext
  rintro ⟨i, a⟩
  exact (DFunLike.congr_fun (hg i) a).trans (DFunLike.congr_fun (hΦ i) a).symm

theorem changeSplits {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B)
    {X : Type*} [AddCommGroup X] [Module R X] {d : ℕ}
    (h : splitsModule R A X d) : splitsModule R B X d := by
  letI : Algebra A B := f.toRingHom.toAlgebra
  letI : IsScalarTower R A B := IsScalarTower.of_algHom f
  obtain ⟨e⟩ := h
  exact ⟨(TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B X).symm.trans
    (((Module.Basis.ofEquivFun e).baseChange B).equivFun)⟩

theorem tensorNontrivial (k I : Type*) [Field k] (A : I → Type*)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)] [∀ i, Nontrivial (A i)] :
    Nontrivial (⨂[k] i, A i) := by
  classical
  let g (x : I → k) := if (Function.mulSupport x).Finite then finprod x else 0
  have update [DecidableEq I] (x : I → k) (i : I) (a : k) :
      g (Function.update x i a) = a * g (Function.update x i 1) := by
    have hfin (z : k) : (Function.mulSupport (Function.update x i z)).Finite ↔
        (Function.mulSupport x).Finite := by
      by_cases hz : z = 1
      · subst z
        rw [Function.mulSupport_update_one]
        exact ⟨fun h => h.of_sdiff (Set.finite_singleton i), fun h => h.sdiff⟩
      · rw [Function.mulSupport_update_of_ne_one _ _ hz, Set.finite_insert]
    by_cases hx : (Function.mulSupport x).Finite
    · let u := Function.update (fun _ : I => (1 : k)) i a
      have hu : (Function.mulSupport u).Finite := (Set.finite_singleton i).subset <| by
        intro j hj
        by_contra hj'
        exact hj (Function.update_of_ne (by simpa using hj') _ _)
      have he : Function.update x i a = u * Function.update x i 1 := by
        funext j
        by_cases h : j = i <;> simp [h, u]
      dsimp only [g]
      rw [if_pos ((hfin a).2 hx), if_pos ((hfin 1).2 hx), he]
      change finprod (fun j => u j * Function.update x i 1 j) = _
      rw [finprod_mul_distrib hu ((hfin 1).2 hx)]
      rw [finprod_eq_single u i (fun j hj => Function.update_of_ne hj _ _)]
      simp [u]
    · simp only [g, if_neg (hx ∘ (hfin a).1), if_neg (hx ∘ (hfin 1).1), mul_zero]
  let m : MultilinearMap k (fun _ : I => k) k :=
    { toFun := g
      map_update_add' := fun x i a b => by
        change g (Function.update x i (a + b)) =
          g (Function.update x i a) + g (Function.update x i b)
        rw [update x i (a + b), update x i a, update x i b, add_mul]
      map_update_smul' := fun x i a b => by
        change g (Function.update x i (a * b)) = a * g (Function.update x i b)
        rw [update x i (a * b), update x i b, mul_assoc] }
  choose f hf using fun i => Module.Projective.exists_dual_eq_one k (one_ne_zero (α := A i))
  refine ⟨⟨1, 0, fun h => one_ne_zero (α := k) ?_⟩⟩
  have h' := congrArg (fun t => PiTensorProduct.lift m (PiTensorProduct.map f t)) h
  have hone : (fun i => f i (1 : A i)) = fun _ => (1 : k) := funext hf
  simpa only [PiTensorProduct.one_def, PiTensorProduct.map_tprod, PiTensorProduct.lift.tprod,
    Pi.one_apply, hone, map_zero, show m (fun _ => 1) = 1 by simp [m, g, Function.mulSupport_fun_one]] using h'

end OMA.P_mo_346179

open OMA.P_mo_346179

theorem OMA.solution : type_of% @OMA.S_mo_346179.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intros R _ I A _ _
    exact ⟨inclusion R A, fun _ _ => rfl, fun C _ _ f => universal R A C f⟩
  · intros R _ I A _ _ X _ _ d h i
    exact changeSplits (inclusion R A i) (h i)
  · intros k _ I A _ _ _
    classical
    letI := tensorNontrivial k I A
    obtain ⟨f, _, _⟩ := universal k A (⨂[k] i, A i) (PiTensorProduct.singleAlgHom (R := k))
    letI := f.toRingHom.domain_nontrivial
    exact ⟨inferInstance, (algebraMap k (algCoproduct k A)).injective⟩
  · intros I _ A _ _
    classical
    rintro ⟨⟨e, he⟩, h⟩
    obtain ⟨i, hi⟩ := he.exists_notMem
    let x : ∀ j, A j := Function.update 0 i 1
    have hx : {j | x j ≠ 0}.Finite := (Set.finite_singleton i).subset <| by
      intro j hj
      by_contra hj'
      exact hj (Function.update_of_ne (by simpa using hj') _ _)
    have hei : e i = 0 := by simpa using hi
    have hh := h ⟨x, hx⟩ i
    simpa [hei, x] using hh
  · intros R _ A₁ A₂ _ _ _ _ X _ _ d h
    exact ⟨changeSplits (AlgHom.fst R A₁ A₂) h, changeSplits (AlgHom.snd R A₁ A₂) h⟩
