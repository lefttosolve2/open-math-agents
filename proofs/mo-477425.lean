import OMAStatements.S_mo_477425
import Mathlib

open Polynomial DirectSum

noncomputable section

def OMA.triv (k A : Type*) [Field k] [Ring A] [Algebra k A] : ℤ → Submodule k A :=
  fun i => if i = 0 then ⊤ else ⊥

theorem OMA.triv_zero {k A : Type*} [Field k] [Ring A] [Algebra k A] (a : A) :
    a ∈ OMA.triv k A 0 := by simp [OMA.triv]

theorem OMA.triv_ne {k A : Type*} [Field k] [Ring A] [Algebra k A] {i : ℤ} (hi : i ≠ 0) {a : A}
    (ha : a ∈ OMA.triv k A i) : a = 0 := by simpa [OMA.triv, hi] using ha

instance OMA.trivGM (k A : Type*) [Field k] [Ring A] [Algebra k A] :
    SetLike.GradedMonoid (OMA.triv k A) where
  one_mem := OMA.triv_zero 1
  mul_mem := by
    intro i j a b ha hb
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi; subst hj; exact OMA.triv_zero _
      · rw [OMA.triv_ne hj hb, mul_zero]; exact zero_mem _
    · rw [OMA.triv_ne hi ha, zero_mul]; exact zero_mem _

def OMA.trivDec (k A : Type*) [Field k] [Ring A] [Algebra k A] :
    A →+ ⨁ i, OMA.triv k A i where
  toFun a := DirectSum.of (fun i => OMA.triv k A i) 0 ⟨a, OMA.triv_zero a⟩
  map_zero' := by
    rw [← map_zero (DirectSum.of (fun i => OMA.triv k A i) 0)]; rfl
  map_add' a b := by
    rw [← map_add]; rfl

instance OMA.trivGA (k A : Type*) [Field k] [Ring A] [Algebra k A] :
    GradedAlgebra (OMA.triv k A) where
  decompose' := OMA.trivDec k A
  left_inv a := by
    simp [OMA.trivDec, DirectSum.coeAddMonoidHom_of]
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i y =>
      by_cases hi : i = 0
      · subst hi
        simp [OMA.trivDec, DirectSum.coeAddMonoidHom_of]
      · have : (y : A) = 0 := OMA.triv_ne hi y.2
        have hy : y = 0 := Subtype.ext this
        subst hy
        simp
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy]

theorem OMA.triv_homog {k A : Type*} [Field k] [Ring A] [Algebra k A] (I : Ideal A) :
    Ideal.IsHomogeneous (OMA.triv k A) I := by
  intro i m hm
  by_cases hi : i = 0
  · subst hi
    rw [DirectSum.decompose_of_mem_same _ (OMA.triv_zero m)]; exact hm
  · rw [DirectSum.decompose_of_mem_ne _ (OMA.triv_zero m) (Ne.symm hi)]; exact zero_mem _

abbrev OMA.K := RatFunc (ZMod 2)

def OMA.p : (OMA.K)[X] := X ^ 2 + C (RatFunc.X : OMA.K)

theorem OMA.p_natDegree : OMA.p.natDegree = 2 := by
  unfold OMA.p; exact natDegree_X_pow_add_C

theorem OMA.p_ne_zero : OMA.p ≠ 0 := by
  intro h; have := OMA.p_natDegree; rw [h] at this; simp at this

theorem OMA.p_irr : Irreducible OMA.p := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [OMA.p_natDegree]; decide
  · intro r hr
    unfold OMA.p at hr
    simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at hr
    have hrr : r * r = RatFunc.X := by
      have : r ^ 2 = - (RatFunc.X : OMA.K) := eq_neg_of_add_eq_zero_left hr
      rw [CharTwo.neg_eq] at this
      rw [← this]; ring
    have hr0 : r ≠ 0 := by
      rintro rfl; simp at hrr; exact RatFunc.X_ne_zero hrr.symm
    have := RatFunc.intDegree_mul hr0 hr0
    rw [hrr, RatFunc.intDegree_X] at this
    omega

abbrev OMA.A := AdjoinRoot (OMA.p ^ 2)

def OMA.n : OMA.A := AdjoinRoot.mk (OMA.p ^ 2) OMA.p

theorem OMA.n_ne_zero : OMA.n ≠ 0 := by
  intro h
  unfold OMA.n at h
  rw [AdjoinRoot.mk_eq_zero] at h
  have := natDegree_le_of_dvd h OMA.p_ne_zero
  rw [natDegree_pow, OMA.p_natDegree] at this
  omega

theorem OMA.n_sq : OMA.n * OMA.n = 0 := by
  unfold OMA.n
  rw [← map_mul, AdjoinRoot.mk_eq_zero, sq]

theorem OMA.sq_of_mem {j : OMA.A} (hj : j ∈ Ideal.span {OMA.n}) : j * j = 0 := by
  rw [Ideal.mem_span_singleton'] at hj
  obtain ⟨a, rfl⟩ := hj
  calc a * OMA.n * (a * OMA.n) = (a * a) * (OMA.n * OMA.n) := by ring
    _ = 0 := by rw [OMA.n_sq, mul_zero]

theorem OMA.M_max : (Ideal.span {OMA.n}).IsMaximal := by
  have hmax : (Ideal.span {OMA.p}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible OMA.p_irr
  have hmap : Ideal.map (AdjoinRoot.mk (OMA.p ^ 2)) (Ideal.span {OMA.p}) = Ideal.span {OMA.n} := by
    rw [Ideal.map_span, Set.image_singleton]; rfl
  rcases Ideal.map_eq_top_or_isMaximal_of_surjective (AdjoinRoot.mk (OMA.p ^ 2)) AdjoinRoot.mk_surjective hmax with h | h
  · exfalso
    rw [hmap] at h
    have h1 : (1 : OMA.A) ∈ Ideal.span {OMA.n} := by rw [h]; trivial
    have := OMA.sq_of_mem h1
    rw [one_mul] at this
    apply OMA.n_ne_zero
    rw [← mul_one OMA.n, this, mul_zero]
  · rwa [hmap] at h

theorem OMA.two_eq : (2 : OMA.A) = 0 := by
  have : (2 : OMA.K) = 0 := CharTwo.two_eq_zero
  rw [← map_ofNat (algebraMap OMA.K OMA.A) 2, this, map_zero]

theorem OMA.n_eq : OMA.n = AdjoinRoot.root (OMA.p ^ 2) * AdjoinRoot.root (OMA.p ^ 2)
    + algebraMap OMA.K OMA.A RatFunc.X := by
  show AdjoinRoot.mk (OMA.p ^ 2) (X ^ 2 + C RatFunc.X) = _
  rw [map_add, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq,
    pow_two (AdjoinRoot.root (OMA.p ^ 2))]

universe u v

theorem OMA.key {k : Type u} {A : Type v} [Field k] [CommRing A] [Algebra k A]
    [Module.Finite k A] (x : A) (t : k) (n : A) (h2 : (2 : A) = 0)
    (hn : n = x * x + algebraMap k A t) (hn0 : n ≠ 0) (hnn : n * n = 0)
    (hM : (Ideal.span {n}).IsMaximal) (S : Subalgebra k A) :
    ¬ IsCompl S.toSubmodule
      ((OMA.S_mo_477425.gradedJacobsonRadical (OMA.triv k A) : Submodule A A).restrictScalars k) := by
  intro hS
  have sq_of_mem : ∀ j : A, j ∈ Ideal.span {n} → j * j = 0 := by
    intro j hj
    rw [Ideal.mem_span_singleton'] at hj
    obtain ⟨a, rfl⟩ := hj
    calc a * n * (a * n) = (a * a) * (n * n) := by ring
      _ = 0 := by rw [hnn, mul_zero]
  set J := OMA.S_mo_477425.gradedJacobsonRadical (OMA.triv k A) with hJ
  have hnJ : n ∈ J := by
    rw [hJ, OMA.S_mo_477425.gradedJacobsonRadical, Ideal.mem_sInf]
    rintro I ⟨-, hne, hmax⟩
    have hIm : I.IsMaximal := ⟨⟨hne, fun L hL => hmax L (OMA.triv_homog L) hL⟩⟩
    have hmem : n * n ∈ I := by rw [hnn]; exact zero_mem _
    rcases hIm.isPrime.mem_or_mem hmem with h | h <;> exact h
  have hJM : J ≤ Ideal.span {n} := by
    rw [hJ, OMA.S_mo_477425.gradedJacobsonRadical]
    apply sInf_le
    exact ⟨OMA.triv_homog _, hM.ne_top, fun L _ hL => hM.1.2 L hL⟩
  have hcod := codisjoint_iff.mp hS.2
  have hx : x ∈ S.toSubmodule ⊔ ((J : Submodule A A).restrictScalars k) := by
    rw [hcod]; trivial
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hx
  have hzJ : z ∈ J := hz
  have hzz : z * z = 0 := sq_of_mem z (hJM hzJ)
  have hyy : y * y = x * x := by
    have : y = x - z := by rw [← hyz]; ring
    rw [this]
    linear_combination hzz - x * z * h2
  have hnS : n ∈ S.toSubmodule := by
    rw [hn, ← hyy]
    exact S.add_mem (S.mul_mem hy hy) (S.algebraMap_mem _)
  have hnJ' : n ∈ ((J : Submodule A A).restrictScalars k) := hnJ
  exact hn0 ((Submodule.disjoint_def.mp hS.1) _ hnS hnJ')

theorem OMA.noS : ∃ (k : Type u) (_ : Field k) (A : Type v) (_ : CommRing A) (_ : Algebra k A)
    (_ : Module.Finite k A), ∀ S : Subalgebra k A, ¬ IsCompl S.toSubmodule
      ((OMA.S_mo_477425.gradedJacobsonRadical (OMA.triv k A) : Submodule A A).restrictScalars k) := by
  letI : Algebra (ULift.{u} OMA.K) (ULift.{v} OMA.A) := ULift.algebra' OMA.K (ULift.{v} OMA.A)
  haveI : Module.Finite OMA.K OMA.A :=
    (AdjoinRoot.powerBasis (pow_ne_zero 2 OMA.p_ne_zero)).finite
  haveI : Module.Finite OMA.K (ULift.{v} OMA.A) :=
    Module.Finite.equiv ULift.moduleEquiv.symm
  haveI : Module.Finite (ULift.{u} OMA.K) (ULift.{v} OMA.A) :=
    Module.Finite.of_restrictScalars_finite OMA.K (ULift.{u} OMA.K) (ULift.{v} OMA.A)
  refine ⟨ULift.{u} OMA.K, inferInstance, ULift.{v} OMA.A, inferInstance, inferInstance,
    inferInstance, fun S => ?_⟩
  let e : ULift.{v} OMA.A ≃+* OMA.A := ULift.ringEquiv
  refine OMA.key (ULift.up (AdjoinRoot.root (OMA.p ^ 2))) (ULift.up RatFunc.X) (ULift.up OMA.n)
    ?_ ?_ ?_ ?_ ?_ S
  · rw [← map_ofNat e.symm 2, OMA.two_eq, map_zero]
  · apply ULift.ext
    show OMA.n = _
    rw [OMA.n_eq]; rfl
  · intro hc; exact OMA.n_ne_zero (congrArg ULift.down hc)
  · apply ULift.ext
    show OMA.n * OMA.n = 0
    exact OMA.n_sq
  · have hmap : Ideal.map e.symm (Ideal.span {OMA.n}) = Ideal.span {ULift.up OMA.n} := by
      rw [Ideal.map_span, Set.image_singleton]; rfl
    haveI := OMA.M_max
    rw [← hmap]
    infer_instance

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477425.main) := by
  intro h
  obtain ⟨k, _, A, _, _, _, hno⟩ := OMA.noS
  obtain ⟨S, hS⟩ := h k A (OMA.triv k A) (fun i => inferInstance)
  exact hno S hS
