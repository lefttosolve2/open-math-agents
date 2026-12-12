import OMAStatements.S_mo_346179
import Mathlib

-- Credit: @pankajarm

open scoped TensorProduct
open OMA.S_mo_346179

theorem x5b_split {R : Type*} [CommRing R] {A B : Type*} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) {X : Type*} [AddCommGroup X] [Module R X]
    {d : ℕ} (h : splitsModule R A X d) : splitsModule R B X d := by
  obtain ⟨e⟩ := h
  let _ : Algebra A B := φ.toRingHom.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq (fun r => (φ.commutes r).symm)
  exact ⟨(TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B X).symm ≪≫ₗ
    (LinearEquiv.baseChange A B _ _ e) ≪≫ₗ TensorProduct.piScalarRight A B B (Fin d)⟩

section
variable (R : Type*) [CommRing R] {I : Type*} (A : I → Type*) [∀ i, CommRing (A i)]
  [∀ i, Algebra R (A i)]

theorem x5b_mem1 (i : I) (a b : A i) :
    MvPolynomial.X ⟨i, a + b⟩ - MvPolynomial.X ⟨i, a⟩ - MvPolynomial.X ⟨i, b⟩ ∈
      Ideal.span (algCoproductRelSet R A) :=
  Ideal.subset_span (Or.inl ⟨i, a, b, rfl⟩)

theorem x5b_mem2 (i : I) (a b : A i) :
    MvPolynomial.X ⟨i, a * b⟩ - MvPolynomial.X ⟨i, a⟩ * MvPolynomial.X ⟨i, b⟩ ∈
      Ideal.span (algCoproductRelSet R A) :=
  Ideal.subset_span (Or.inr (Or.inl ⟨i, a, b, rfl⟩))

theorem x5b_mem3 (i : I) (r : R) :
    MvPolynomial.X ⟨i, algebraMap R (A i) r⟩ - MvPolynomial.C r ∈
      Ideal.span (algCoproductRelSet R A) :=
  Ideal.subset_span (Or.inr (Or.inr ⟨i, r, rfl⟩))

noncomputable def x5bι (i : I) : A i →ₐ[R] algCoproduct R A where
  toFun a := Ideal.Quotient.mk (Ideal.span (algCoproductRelSet R A)) (MvPolynomial.X ⟨i, a⟩)
  map_one' := by
    have h := Ideal.Quotient.eq.mpr (x5b_mem3 R A i 1)
    simpa using h
  map_mul' a b := by
    rw [← map_mul]
    exact Ideal.Quotient.eq.mpr (x5b_mem2 R A i a b)
  map_zero' := by
    have h := x5b_mem1 R A i 0 0
    simp only [add_zero, sub_self, zero_sub] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa using h)
  map_add' a b := by
    rw [← map_add]
    refine Ideal.Quotient.eq.mpr ?_
    rw [← sub_sub]
    exact x5b_mem1 R A i a b
  commutes' r := by
    change _ = Ideal.Quotient.mk _ (MvPolynomial.C r)
    exact Ideal.Quotient.eq.mpr (x5b_mem3 R A i r)

theorem x5b_part1 :
    ∃ ι : ∀ i : I, A i →ₐ[R] algCoproduct R A,
        (∀ (i : I) (a : A i),
          ι i a = Ideal.Quotient.mk (Ideal.span (algCoproductRelSet R A))
            (MvPolynomial.X ⟨i, a⟩)) ∧
        (∀ (C : Type*) [CommRing C] [Algebra R C] (f : ∀ i : I, A i →ₐ[R] C),
          ∃! Φ : algCoproduct R A →ₐ[R] C, ∀ i : I, Φ.comp (ι i) = f i) := by
  refine ⟨x5bι R A, fun i a => rfl, ?_⟩
  intro C _ _ f
  have hker : ∀ p ∈ Ideal.span (algCoproductRelSet R A),
      MvPolynomial.aeval (fun x : (Σ i : I, A i) => f x.1 x.2) p = 0 := by
    intro p hp
    have : Ideal.span (algCoproductRelSet R A) ≤
        RingHom.ker (MvPolynomial.aeval (R := R) (fun x : (Σ i : I, A i) => f x.1 x.2)) := by
      rw [Ideal.span_le]
      rintro q (⟨i, a, b, rfl⟩ | ⟨i, a, b, rfl⟩ | ⟨i, r, rfl⟩) <;>
        simp [RingHom.mem_ker]
    exact this hp
  have hΦ : ∀ (i : I) (a : A i), Ideal.Quotient.liftₐ _ _ hker
      (Ideal.Quotient.mk (Ideal.span (algCoproductRelSet R A)) (MvPolynomial.X ⟨i, a⟩)) = f i a := by
    intro i a
    rw [Ideal.Quotient.liftₐ_apply]
    erw [Ideal.Quotient.lift_mk]
    simp
  refine ⟨Ideal.Quotient.liftₐ _ _ hker, ?_, ?_⟩
  · intro i
    ext a
    exact hΦ i a
  · intro Ψ hΨ
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    rintro ⟨i, a⟩
    have := congrArg (fun h => h a) (hΨ i)
    exact this.trans (hΦ i a).symm
end

theorem x5b_part2 (R : Type*) [CommRing R] (I : Type*) (A : I → Type*)
        [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
        (X : I → Type*) [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
        (d : I → ℕ) :
      (∀ i : I, splitsModule R (A i) (X i) (d i)) →
      (∀ i : I, splitsModule R (algCoproduct R A) (X i) (d i)) :=
  fun h i => x5b_split (x5bι R A i) (h i)

theorem x5b_part4a (I : Type*) [Infinite I] (A : I → Type*) [∀ i, Ring (A i)]
    [∀ i, Nontrivial (A i)] :
    ¬ ∃ e : { f : ∀ i : I, A i // Set.Finite { i : I | f i ≠ 0 } },
            ∀ x : { f : ∀ i : I, A i // Set.Finite { i : I | f i ≠ 0 } },
              ∀ i : I, e.1 i * x.1 i = x.1 i := by
  classical
  rintro ⟨e, he⟩
  obtain ⟨i, hi⟩ := e.2.infinite_compl.nonempty
  have hfin : Set.Finite { j : I | (Pi.single i (1 : A i) : ∀ j, A j) j ≠ 0 } := by
    refine (Set.finite_singleton i).subset ?_
    intro j hj
    by_contra h
    simp only [Set.mem_singleton_iff] at h
    simp [h] at hj
  have := he ⟨_, hfin⟩ i
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hi
  simp [hi] at this

theorem x5b_part4b (R : Type*) [CommRing R] (A₁ A₂ : Type*)
        [CommRing A₁] [CommRing A₂] [Algebra R A₁] [Algebra R A₂]
        (X : Type*) [AddCommGroup X] [Module R X] (d : ℕ) :
      splitsModule R (A₁ × A₂) X d →
      splitsModule R A₁ X d ∧ splitsModule R A₂ X d :=
  fun h => ⟨x5b_split (AlgHom.fst R A₁ A₂) h, x5b_split (AlgHom.snd R A₁ A₂) h⟩

universe u1 u2 u3

theorem x5b_fin (k : Type u1) [Field k] {I : Type u2} (A : I → Type u3) [∀ i, CommRing (A i)]
    [∀ i, Algebra k (A i)] [∀ i, Nontrivial (A i)] (J : Finset I) :
    ∃ (C : Type (max u1 u3)) (_ : CommRing C) (_ : Algebra k C) (_ : Nontrivial C),
      ∀ i ∈ J, Nonempty (A i →ₐ[k] C) := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨ULift.{u3} k, inferInstance, inferInstance, inferInstance, by simp⟩
  | insert a J _ ih =>
    obtain ⟨C, _, _, _, hC⟩ := ih
    have hinj : Function.Injective (algebraMap k (A a)) := (algebraMap k (A a)).injective
    have : Nontrivial (C ⊗[k] A a) :=
      Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left k C (A a) hinj
    refine ⟨C ⊗[k] A a, inferInstance, inferInstance, this, ?_⟩
    intro i hi
    by_cases hia : i = a
    · subst hia
      exact ⟨Algebra.TensorProduct.includeRight⟩
    · have hiJ : i ∈ J := by
        rcases Finset.mem_insert.mp hi with h | h
        · exact absurd h hia
        · exact h
      obtain ⟨f⟩ := hC i hiJ
      exact ⟨(Algebra.TensorProduct.includeLeft (R := k) (S := k)).comp f⟩

def x5bRel (R : Type*) [CommRing R] {I : Type*} (A : I → Type*)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] (i : I) (p : MvPolynomial (Σ i : I, A i) R) :
    Prop :=
  (∃ (a b : A i),
          p = MvPolynomial.X ⟨i, a + b⟩ - MvPolynomial.X ⟨i, a⟩ - MvPolynomial.X ⟨i, b⟩) ∨
        (∃ (a b : A i),
          p = MvPolynomial.X ⟨i, a * b⟩ - MvPolynomial.X ⟨i, a⟩ * MvPolynomial.X ⟨i, b⟩) ∨
        (∃ (r : R),
          p = MvPolynomial.X ⟨i, algebraMap R (A i) r⟩ - MvPolynomial.C r)

theorem x5b_part3 (k : Type u1) [Field k] (I : Type u2) (A : I → Type u3)
    [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)] [∀ i, Nontrivial (A i)] :
    Nontrivial (algCoproduct k A) ∧ Function.Injective (algebraMap k (algCoproduct k A)) := by
  classical
  have hnt : Nontrivial (algCoproduct k A) := by
    by_contra hcon
    rw [not_nontrivial_iff_subsingleton, Ideal.Quotient.subsingleton_iff,
      Ideal.span_eq_top_iff_finite] at hcon
    obtain ⟨s, hs, hspan⟩ := hcon
    have hex : ∀ p ∈ s, ∃ i, x5bRel k A i p := by
      intro p hp
      rcases hs hp with ⟨i, a, b, h⟩ | ⟨i, a, b, h⟩ | ⟨i, r, h⟩
      · exact ⟨i, Or.inl ⟨a, b, h⟩⟩
      · exact ⟨i, Or.inr (Or.inl ⟨a, b, h⟩)⟩
      · exact ⟨i, Or.inr (Or.inr ⟨r, h⟩)⟩
    by_cases hI : Nonempty I
    swap
    · have hs0 : s = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨i, _⟩ := hex p hp
        exact hI ⟨i⟩
      rw [hs0, Finset.coe_empty, Ideal.span_empty] at hspan
      exact bot_ne_top hspan
    choose! idx hidx using hex
    obtain ⟨C, _, _, _, hC⟩ := x5b_fin k A (s.image idx)
    let F : MvPolynomial (Σ i : I, A i) k →ₐ[k] C := MvPolynomial.aeval fun x =>
      if h : x.1 ∈ s.image idx then (hC x.1 h).some x.2 else 0
    have hle : Ideal.span (s : Set (MvPolynomial (Σ i : I, A i) k)) ≤ RingHom.ker F := by
      rw [Ideal.span_le]
      intro p hp
      have hJ : idx p ∈ s.image idx := Finset.mem_image_of_mem idx hp
      rw [SetLike.mem_coe, RingHom.mem_ker]
      rcases hidx p hp with ⟨a, b, h⟩ | ⟨a, b, h⟩ | ⟨r, h⟩ <;> rw [h] <;>
        simp only [F, map_sub, map_mul, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
          dif_pos hJ, AlgHom.commutes, sub_self]
      all_goals abel
    have h1 : (1 : MvPolynomial (Σ i : I, A i) k) ∈ RingHom.ker F := hle (hspan ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  exact ⟨hnt, (algebraMap k (algCoproduct k A)).injective⟩

theorem OMA.solution : type_of% @OMA.S_mo_346179.main :=
  ⟨fun R _ I A _ _ => x5b_part1 R A, x5b_part2,
    fun k _ I A _ _ _ => x5b_part3 k I A, fun I _ A _ _ => x5b_part4a I A, x5b_part4b⟩
