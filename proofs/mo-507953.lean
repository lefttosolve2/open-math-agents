import OMAStatements.S_mo_507953
import Mathlib

-- Problem: Dimension formula for the pullback of smooth affine schemes along a retraction
-- Upstream: formal-conjectures statements/mo-507953.lean:0 (declaration OMA.S_mo_507953.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)

/-!
Counterexample (k = ℚ). Take `B = k × k` (as `Fin 2 → k`), `A = k × k[X]` (as the product
`Π i : Fin 2, k[X_1,…,X_i]`, with `B` acting componentwise) and `C = k` with `B → C` the first
projection. The retraction `A → B` evaluates at `0`; `B → C` has the diagonal `C → B` as right
inverse. Then `A ⊗[B] C ≅ k` (the factor `k[X]` is killed), so
`dim (A ⊗[B] C) + dim B = 0 + 0` while `dim A + dim C = 1 + 0`.
-/

open scoped TensorProduct

namespace OMA.MO507953

variable (K : Type) [Field K]


def Bt := Fin 2 → K
def At := Π i : Fin 2, MvPolynomial (Fin i) K

instance : CommRing (Bt K) := inferInstanceAs (CommRing (Fin 2 → K))
instance : Algebra K (Bt K) := inferInstanceAs (Algebra K (Fin 2 → K))
noncomputable instance : CommRing (At K) :=
  inferInstanceAs (CommRing (Π i : Fin 2, MvPolynomial (Fin i) K))
noncomputable instance : Algebra K (At K) :=
  inferInstanceAs (Algebra K (Π i : Fin 2, MvPolynomial (Fin i) K))

noncomputable def rBA : Bt K →+* At K :=
  RingHom.pi fun i => (algebraMap K (MvPolynomial (Fin i) K)).comp
    (Pi.evalRingHom (fun _ : Fin 2 => K) i)

def rBC : Bt K →+* K := Pi.evalRingHom (fun _ : Fin 2 => K) 0

noncomputable instance : Algebra (Bt K) (At K) := (rBA K).toAlgebra
instance : Algebra (Bt K) K := (rBC K).toAlgebra

instance : IsScalarTower K (Bt K) (At K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
instance : IsScalarTower K (Bt K) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance : Algebra.FormallySmooth K (At K) :=
  inferInstanceAs (Algebra.FormallySmooth K (Π i : Fin 2, MvPolynomial (Fin i) K))
instance : Algebra.FormallySmooth K (Bt K) :=
  inferInstanceAs (Algebra.FormallySmooth K (Fin 2 → K))

noncomputable def eA : (MvPolynomial (Fin 0) K × MvPolynomial (Fin 1) K) ≃ₐ[K] At K :=
  AlgEquiv.ofRingEquiv (f := (RingEquiv.piFinTwo (fun i : Fin 2 => MvPolynomial (Fin i) K)).symm)
    (fun x => by funext i; fin_cases i <;> rfl)

def eB : (K × K) ≃ₐ[K] Bt K :=
  AlgEquiv.ofRingEquiv (f := (RingEquiv.piFinTwo (fun _ : Fin 2 => K)).symm)
    (fun x => by funext i; fin_cases i <;> rfl)

instance : Algebra.FiniteType K (At K) := Algebra.FiniteType.equiv inferInstance (eA K)
instance : Algebra.FiniteType K (Bt K) := Algebra.FiniteType.equiv inferInstance (eB K)
instance : Algebra.FinitePresentation K (At K) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
instance : Algebra.FinitePresentation K (Bt K) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
instance : Algebra.Smooth K (At K) := Algebra.Smooth.mk inferInstance inferInstance
instance : Algebra.Smooth K (Bt K) := Algebra.Smooth.mk inferInstance inferInstance
instance : Algebra.Smooth K K := Algebra.Smooth.mk inferInstance inferInstance

instance : Nontrivial (At K) := inferInstanceAs (Nontrivial (Π i : Fin 2, MvPolynomial (Fin i) K))
instance : Nontrivial (Bt K) := inferInstanceAs (Nontrivial (Fin 2 → K))

noncomputable def fA : At K →ₐ[Bt K] K where
  toRingHom := MvPolynomial.constantCoeff.comp
    (Pi.evalRingHom (fun i : Fin 2 => MvPolynomial (Fin i) K) 0)
  commutes' b := by
    show MvPolynomial.constantCoeff (MvPolynomial.C (b 0)) = b 0
    simp

noncomputable def phi : At K ⊗[Bt K] K →ₐ[Bt K] K :=
  Algebra.TensorProduct.lift (fA K) (AlgHom.id (Bt K) K) (fun _ _ => Commute.all _ _)

instance : Nontrivial (At K ⊗[Bt K] K) := (phi K).toRingHom.domain_nontrivial

lemma alg_tmul (b : Bt K) (c : K) :
    (algebraMap (Bt K) (At K) b) ⊗ₜ[Bt K] c = (1 : At K) ⊗ₜ[Bt K] (rBC K b * c) := by
  rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.smul_def]
  rfl

lemma tmul_eq (a : At K) (c : K) :
    a ⊗ₜ[Bt K] c = algebraMap K (At K ⊗[Bt K] K)
      (MvPolynomial.constantCoeff (a 0) * c) := by
  let e0 : Bt K := Pi.single (0 : Fin 2) (1 : K)
  let b' : Bt K := Pi.single (0 : Fin 2) (MvPolynomial.constantCoeff (a 0))
  have h1 : (e0 • c : K) = c := by
    show (Pi.single (0 : Fin 2) (1 : K) : Fin 2 → K) 0 * c = c
    simp
  have h2 : (e0 • a : At K) = algebraMap (Bt K) (At K) b' := by
    show rBA K e0 * a = rBA K b'
    funext i
    fin_cases i
    · show MvPolynomial.C ((Pi.single (0 : Fin 2) (1 : K) : Fin 2 → K) 0) * a 0 =
        MvPolynomial.C ((Pi.single (0 : Fin 2) (MvPolynomial.constantCoeff (a 0)) : Fin 2 → K) 0)
      have : IsEmpty (Fin ((0 : Fin 2) : ℕ)) := ⟨fun x => absurd x.2 (by simp)⟩
      simp only [Pi.single_eq_same, map_one, one_mul]
      exact MvPolynomial.eq_C_of_isEmpty (a 0)
    · show MvPolynomial.C ((Pi.single (0 : Fin 2) (1 : K) : Fin 2 → K) 1) * a 1 =
        MvPolynomial.C ((Pi.single (0 : Fin 2) (MvPolynomial.constantCoeff (a 0)) : Fin 2 → K) 1)
      simp
  have h3 : ∀ y : K, algebraMap K (At K ⊗[Bt K] K) y = (1 : At K) ⊗ₜ[Bt K] y := by
    intro y
    rw [Algebra.TensorProduct.algebraMap_apply, IsScalarTower.algebraMap_apply K (Bt K) (At K),
      alg_tmul, mul_one]
    rfl
  rw [h3, ← h1, ← TensorProduct.smul_tmul, h2, alg_tmul, h1]
  rfl

lemma surj : Function.Surjective (algebraMap K (At K ⊗[Bt K] K)) := by
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul a c => exact ⟨_, (tmul_eq K a c).symm⟩
  | add x y hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u + v, by rw [map_add, hu, hv]⟩

noncomputable def eT : K ≃ₐ[K] At K ⊗[Bt K] K :=
  AlgEquiv.ofBijective (Algebra.ofId K _) ⟨(algebraMap K _).injective, surj K⟩

lemma dimT : ringKrullDim (At K ⊗[Bt K] K) = 0 :=
  (ringKrullDim_eq_of_ringEquiv (eT K).toRingEquiv).symm.trans (ringKrullDim_eq_zero_of_field K)

instance : IsArtinianRing (Bt K) := inferInstanceAs (IsArtinianRing (Fin 2 → K))

lemma dimB : ringKrullDim (Bt K) = 0 :=
  ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance

lemma dimA : 1 ≤ ringKrullDim (At K) := by
  have h := ringKrullDim_le_of_surjective
    (Pi.evalRingHom (fun i : Fin 2 => MvPolynomial (Fin i) K) 1)
    (fun p => ⟨Pi.single (1 : Fin 2) p, by simp⟩)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field] at h
  have h2 : 1 ≤ ringKrullDim ((i : Fin 2) → MvPolynomial (Fin i) K) := by simpa using h
  exact h2

noncomputable def sR : At K →ₐ[K] Bt K :=
  AlgHom.pi (fun i => (MvPolynomial.aeval (fun _ => (0 : K))).comp
    (Pi.evalAlgHom K (fun i : Fin 2 => MvPolynomial (Fin i) K) i))

lemma sR_spec : (sR K).comp (IsScalarTower.toAlgHom K (Bt K) (At K)) = AlgHom.id K (Bt K) := by
  ext b : 1
  refine funext fun i => ?_
  show MvPolynomial.aeval (fun _ => (0 : K)) (MvPolynomial.C (b i)) = b i
  simp

lemma g_spec : (IsScalarTower.toAlgHom K (Bt K) K).comp (Algebra.ofId K (Bt K)) = AlgHom.id K K := by
  ext x
end OMA.MO507953

open OMA.MO507953 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507953.main) := by
  intro h
  have key := h ℚ (At ℚ) (Bt ℚ) ℚ ⟨sR ℚ, sR_spec ℚ⟩ (Or.inl ⟨Algebra.ofId ℚ (Bt ℚ), g_spec ℚ⟩)
    (Algebra.Smooth.of_equiv (eT ℚ)) inferInstance
  rw [dimT, dimB, ringKrullDim_eq_zero_of_field, add_zero, add_zero] at key
  have := dimA ℚ
  rw [← key] at this
  exact absurd this (by decide)
