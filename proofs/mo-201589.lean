import OMAStatements.S_mo_201589

namespace OMA.X_mo_201589

open Polynomial

abbrev R := ℂ[X]

noncomputable def atZero : R →+* ℂ := Polynomial.evalRingHom 0

noncomputable def cross : Subalgebra R (R × R) where
  carrier := {p | atZero p.1 = atZero p.2}
  mul_mem' := by
    intro a b ha hb
    change atZero a.1 = atZero a.2 at ha
    change atZero b.1 = atZero b.2 at hb
    change atZero (a.1 * b.1) = atZero (a.2 * b.2)
    rw [map_mul, map_mul, ha, hb]
  add_mem' := by
    intro a b ha hb
    change atZero a.1 = atZero a.2 at ha
    change atZero b.1 = atZero b.2 at hb
    change atZero (a.1 + b.1) = atZero (a.2 + b.2)
    rw [map_add, map_add, ha, hb]
  algebraMap_mem' := by intro a; rfl

abbrev A := ↥cross

noncomputable def first : A →ₐ[R] R :=
  (AlgHom.fst R R R).comp cross.val

noncomputable def second : A →ₐ[R] R :=
  (AlgHom.snd R R R).comp cross.val

lemma agree (a : A) : atZero (first a) = atZero (second a) := a.property

lemma joint (a b : A) (h₁ : first a = first b) (h₂ : second a = second b) : a = b :=
  Subtype.ext (Prod.ext h₁ h₂)

lemma map_inj {T : Type*} [CommRing T] [Algebra R T] (f : T →ₐ[R] R) :
    Function.Injective (algebraMap R T) := by
  intro x y h
  simpa using congrArg f h

lemma surj {T : Type*} [CommRing T] [Algebra R T] (f : T →ₐ[R] R) :
    Function.Surjective f := fun x => ⟨algebraMap R T x, by simp⟩

lemma atZero_X : atZero Polynomial.X = 0 := Polynomial.eval_X

noncomputable def coordinates : R × R →ₗ[R] A where
  toFun p := ⟨(p.1, p.1 + Polynomial.X * p.2), by
    change atZero _ = atZero (_ + _)
    simp [atZero_X]⟩
  map_add' p q := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change (p.1 + q.1) + Polynomial.X * (p.2 + q.2) =
      (p.1 + Polynomial.X * p.2) + (q.1 + Polynomial.X * q.2)
    ring
  map_smul' r p := by
    apply Subtype.ext
    exact Prod.ext rfl (by change r * p.1 + Polynomial.X * (r * p.2) =
      r * (p.1 + Polynomial.X * p.2); ring)

lemma coord_one (p : R × R) : first (coordinates p) = p.1 := rfl
lemma coord_two (p : R × R) : second (coordinates p) = p.1 + Polynomial.X * p.2 := rfl

lemma coord_bijective : Function.Bijective coordinates := by
  constructor
  · intro p q h
    have h₁ := congrArg first h
    have h₂ := congrArg second h
    rw [coord_one, coord_one] at h₁
    rw [coord_two, coord_two, h₁, add_right_inj] at h₂
    exact Prod.ext h₁ (mul_left_cancel₀ Polynomial.X_ne_zero h₂)
  · intro a
    have hd : Polynomial.X ∣ second a - first a := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, sub_eq_zero]
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero]
      exact (agree a).symm
    obtain ⟨b, hb⟩ := hd
    refine ⟨(first a, b), joint _ _ rfl ?_⟩
    rw [coord_two]
    change first a + Polynomial.X * b = second a
    rw [← hb]
    ring

noncomputable def coordEquiv : (R × R) ≃ₗ[R] A := LinearEquiv.ofBijective coordinates coord_bijective

noncomputable def I : Ideal A := RingHom.ker first.toRingHom
noncomputable def J : Ideal A := RingHom.ker second.toRingHom

lemma inter_zero : I ⊓ J = ⊥ := by
  apply le_antisymm _ bot_le
  intro a ha
  have h₁ : first a = 0 := RingHom.mem_ker.mp (Ideal.mem_inf.mp ha).1
  have h₂ : second a = 0 := RingHom.mem_ker.mp (Ideal.mem_inf.mp ha).2
  exact (Submodule.mem_bot R).mpr (joint a 0 (by simpa using h₁) (by simpa using h₂))

noncomputable def firstEquiv : (A ⧸ I) ≃ₐ[R] R :=
  Ideal.quotientKerAlgEquivOfSurjective (surj first)

noncomputable def secondEquiv : (A ⧸ J) ≃ₐ[R] R :=
  Ideal.quotientKerAlgEquivOfSurjective (surj second)

lemma X_mem : algebraMap R A Polynomial.X ∈ I ⊔ J := by
  have h₁ : coordinates (0, 1) ∈ I := by
    change first (coordinates (0, 1)) = 0
    rfl
  have h₂ : coordinates (Polynomial.X, -1) ∈ J := by
    change second (coordinates (Polynomial.X, -1)) = 0
    rw [coord_two]
    simp
  have hsum : coordinates (0, 1) + coordinates (Polynomial.X, -1) = algebraMap R A Polynomial.X := by
    apply joint <;> simp [coord_one, coord_two]
  rw [← hsum]
  exact (I ⊔ J).add_mem (Ideal.mem_sup_left h₁) (Ideal.mem_sup_right h₂)

lemma no_flat : ¬ Module.Flat R (A ⧸ (I ⊔ J)) := by
  intro hflat
  let f : A →+* ℂ := atZero.comp first.toRingHom
  have hp : I ⊔ J ≤ RingHom.ker f := by
    refine sup_le ?_ ?_
    · intro a ha
      have h₁ : first a = 0 := RingHom.mem_ker.mp ha
      change atZero (first a) = 0
      rw [h₁, map_zero]
    · intro a ha
      have h₂ : second a = 0 := RingHom.mem_ker.mp ha
      change atZero (first a) = 0
      rw [agree, h₂, map_zero]
  have hone : (1 : A ⧸ (I ⊔ J)) ≠ 0 := by
    intro h
    have hmk : Ideal.Quotient.mk (I ⊔ J) (1 : A) = 0 := (map_one _).trans h
    have hmem : (1 : A) ∈ I ⊔ J := Ideal.Quotient.eq_zero_iff_mem.mp hmk
    have hzero := RingHom.mem_ker (f := f).mp (hp hmem)
    simp at hzero
  have hx : (Polynomial.X : R) • (1 : A ⧸ (I ⊔ J)) = 0 := by
    rw [Algebra.smul_def, mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr X_mem
  exact (smul_eq_zero.mp hx).elim Polynomial.X_ne_zero hone

end OMA.X_mo_201589

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201589.main) := by
  open OMA.X_mo_201589 in
  intro h
  let instFinite : Module.Finite R A :=
    Module.Finite.of_surjective coordEquiv.toLinearMap coordEquiv.surjective
  let instFlat : Module.Flat R A := Module.Flat.of_linearEquiv coordEquiv.symm
  exact no_flat (h A I J (map_inj first) inter_zero
    (map_inj (T := A ⧸ I) firstEquiv.toAlgHom)
    (map_inj (T := A ⧸ J) secondEquiv.toAlgHom)
    (Module.Flat.of_linearEquiv firstEquiv.toLinearEquiv)
    (Module.Flat.of_linearEquiv secondEquiv.toLinearEquiv)
    ⟨Polynomial.X, Polynomial.X_ne_zero, X_mem⟩)
