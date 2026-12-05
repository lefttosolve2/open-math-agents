import OMAStatements.S_mo_201589
import Mathlib

open Polynomial

theorem OMA.aux_quot {A : Type} [CommRing A] [Algebra ℂ[X] A] (π : A →ₐ[ℂ[X]] ℂ[X])
    (hπ : Function.Surjective π) :
    Function.Injective (algebraMap ℂ[X] (A ⧸ RingHom.ker π)) ∧
      Module.Flat ℂ[X] (A ⧸ RingHom.ker π) := by
  refine ⟨?_, Module.Flat.of_linearEquiv
    (Ideal.quotientKerAlgEquivOfSurjective hπ).toLinearEquiv⟩
  have h1 : Function.Injective
      ((Ideal.quotientKerAlgEquivOfSurjective hπ) ∘ algebraMap ℂ[X] (A ⧸ RingHom.ker π)) := by
    have h2 : ((Ideal.quotientKerAlgEquivOfSurjective hπ) ∘
        algebraMap ℂ[X] (A ⧸ RingHom.ker π)) = id := by
      funext r
      simp
    rw [h2]
    exact Function.injective_id
  exact Function.Injective.of_comp h1

theorem OMA.aux_fin (S : Subalgebra ℂ[X] (ℂ[X] × ℂ[X])) : Module.Finite ℂ[X] ↥S := by
  have h : Module.Finite ℂ[X] ↥(Subalgebra.toSubmodule S) := inferInstance
  exact h

theorem OMA.aux_flat (S : Subalgebra ℂ[X] (ℂ[X] × ℂ[X])) : Module.Flat ℂ[X] ↥S := by
  infer_instance

theorem OMA.aux_main (S : Subalgebra ℂ[X] (ℂ[X] × ℂ[X]))
    (hS : ∀ q, q ∈ S ↔ q.1.eval 0 = q.2.eval 0) :
    ¬ (type_of% @OMA.S_mo_201589.main) := by
  intro h
  haveI := OMA.aux_fin S
  haveI := OMA.aux_flat S
  let π₁ : ↥S →ₐ[ℂ[X]] ℂ[X] := (AlgHom.fst ℂ[X] ℂ[X] ℂ[X]).comp S.val
  let π₂ : ↥S →ₐ[ℂ[X]] ℂ[X] := (AlgHom.snd ℂ[X] ℂ[X] ℂ[X]).comp S.val
  have hπ₁ : Function.Surjective π₁ := fun g => ⟨⟨(g, g), (hS _).2 rfl⟩, rfl⟩
  have hπ₂ : Function.Surjective π₂ := fun g => ⟨⟨(g, g), (hS _).2 rfl⟩, rfl⟩
  obtain ⟨injI, flatI⟩ := OMA.aux_quot π₂ hπ₂
  obtain ⟨injJ, flatJ⟩ := OMA.aux_quot π₁ hπ₁
  have hinj : Function.Injective (algebraMap ℂ[X] ↥S) := by
    intro a b hab
    have := congrArg π₁ hab
    simpa using this
  have hIJ : RingHom.ker π₂ ⊓ RingHom.ker π₁ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_inf, RingHom.mem_ker, RingHom.mem_ker] at hx
    rw [Ideal.mem_bot]
    exact Subtype.ext (Prod.ext hx.2 hx.1)
  have hX1 : ((X : ℂ[X]), (0 : ℂ[X])) ∈ S := (hS _).2 (by simp)
  have hX2 : ((0 : ℂ[X]), (X : ℂ[X])) ∈ S := (hS _).2 (by simp)
  have hr : algebraMap ℂ[X] ↥S X ∈ RingHom.ker π₂ ⊔ RingHom.ker π₁ := by
    have e : algebraMap ℂ[X] ↥S X = (⟨(X, 0), hX1⟩ : ↥S) + ⟨(0, X), hX2⟩ := by
      apply Subtype.ext
      apply Prod.ext <;> simp
    rw [e]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [RingHom.mem_ker]; rfl
    · rw [RingHom.mem_ker]; rfl
  have hflat := h ↥S (RingHom.ker π₂) (RingHom.ker π₁) hinj hIJ injI injJ flatI flatJ
    ⟨X, X_ne_zero, hr⟩
  -- torsion-free
  have htf : Module.IsTorsionFree ℂ[X] (↥S ⧸ (RingHom.ker π₂ ⊔ RingHom.ker π₁)) := inferInstance
  have hreg : IsRegular (X : ℂ[X]) := isRegular_of_ne_zero X_ne_zero
  have hsm : (X : ℂ[X]) • (1 : ↥S ⧸ (RingHom.ker π₂ ⊔ RingHom.ker π₁)) =
      (X : ℂ[X]) • (0 : ↥S ⧸ (RingHom.ker π₂ ⊔ RingHom.ker π₁)) := by
    rw [smul_zero, Algebra.smul_def, mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hr
  have h10 : (1 : ↥S ⧸ (RingHom.ker π₂ ⊔ RingHom.ker π₁)) = 0 :=
    htf.isSMulRegular hreg hsm
  have h1mem : (1 : ↥S) ∈ RingHom.ker π₂ ⊔ RingHom.ker π₁ :=
    Ideal.Quotient.eq_zero_iff_mem.1 h10
  let ε : ↥S →+* ℂ := (Polynomial.evalRingHom 0).comp π₁.toRingHom
  have hle : RingHom.ker π₂ ⊔ RingHom.ker π₁ ≤ RingHom.ker ε := by
    refine sup_le ?_ ?_
    · intro x hx
      rw [RingHom.mem_ker] at hx ⊢
      have hx2 : (x : ℂ[X] × ℂ[X]).2 = 0 := hx
      have := (hS _).1 x.2
      show (x : ℂ[X] × ℂ[X]).1.eval 0 = 0
      rw [this, hx2]; simp
    · intro x hx
      rw [RingHom.mem_ker] at hx ⊢
      have hx1 : (x : ℂ[X] × ℂ[X]).1 = 0 := hx
      show (x : ℂ[X] × ℂ[X]).1.eval 0 = 0
      rw [hx1]; simp
  have := hle h1mem
  rw [RingHom.mem_ker, map_one] at this
  exact one_ne_zero this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201589.main) := by
  obtain ⟨S, hS⟩ : ∃ S : Subalgebra ℂ[X] (ℂ[X] × ℂ[X]),
      ∀ q, q ∈ S ↔ q.1.eval 0 = q.2.eval 0 :=
    ⟨{ carrier := {q | q.1.eval 0 = q.2.eval 0}
       mul_mem' := by
         intro a b ha hb
         simp only [Set.mem_setOf_eq] at ha hb ⊢
         simp [ha, hb]
       add_mem' := by
         intro a b ha hb
         simp only [Set.mem_setOf_eq] at ha hb ⊢
         simp [ha, hb]
       algebraMap_mem' := by
         intro r
         simp }, fun q => Iff.rfl⟩
  exact OMA.aux_main S hS
