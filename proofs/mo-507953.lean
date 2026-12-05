import OMAStatements.S_mo_507953
import Mathlib

/-
Disproof of mo-507953 (the statement is false as formalized).

Counterexample, for any field k (used with k = ℚ):
  B = k × k,  A = k × k[X] (a B-algebra by (a, b) ↦ (a, C b)),  C = k (a B-algebra by the first
  projection; realised on a copy `CC k` of k so that no instance on k × k[X] is derived from it).
* B → A has the retraction (a, p) ↦ (a, p(0)); B → C has the right inverse c ↦ (c, c).
* A, B, C are smooth over k: a product of two smooth algebras over a field is smooth (formal
  smoothness of a finite product via the Pi instance over Bool, finite presentation from finite type).
* A ⊗[B] C is isomorphic to k as a k-algebra: with e = (1, 0) in B one has e • 1 = 1 in C, so
  a ⊗ c = ((c, 0) • a) ⊗ 1 = (c * a.1, 0) ⊗ 1 = algebraMap k _ (a.1 * c); hence k → A ⊗[B] C is onto,
  and it is injective since the tensor product maps to k. So A ⊗[B] C is smooth, nontrivial, of
  Krull dimension 0.
* dim B = 0 (Artinian), dim C = 0, but dim A ≥ dim k[X] = 1 (k[X] is a quotient of A).
The claimed equality would read 0 + 0 = dim A + 0, contradicting 1 ≤ dim A.
-/


namespace Cex

open scoped TensorProduct

/-- the two-element family -/
def F (A₁ A₂ : Type) : Bool → Type := fun b => cond b A₂ A₁

instance instCR (A₁ A₂ : Type) [CommRing A₁] [CommRing A₂] (b : Bool) : CommRing (F A₁ A₂ b) :=
  match b with
  | false => (inferInstance : CommRing A₁)
  | true => (inferInstance : CommRing A₂)

instance instAlg (R A₁ A₂ : Type) [CommRing R] [CommRing A₁] [CommRing A₂] [Algebra R A₁]
    [Algebra R A₂] (b : Bool) : Algebra R (F A₁ A₂ b) :=
  match b with
  | false => (inferInstance : Algebra R A₁)
  | true => (inferInstance : Algebra R A₂)

instance instFS (R A₁ A₂ : Type) [CommRing R] [CommRing A₁] [CommRing A₂] [Algebra R A₁]
    [Algebra R A₂] [Algebra.FormallySmooth R A₁] [Algebra.FormallySmooth R A₂] (b : Bool) :
    Algebra.FormallySmooth R (F A₁ A₂ b) :=
  match b with
  | false => (inferInstance : Algebra.FormallySmooth R A₁)
  | true => (inferInstance : Algebra.FormallySmooth R A₂)

def piEquiv (R A₁ A₂ : Type) [CommRing R] [CommRing A₁] [CommRing A₂] [Algebra R A₁]
    [Algebra R A₂] : (∀ b, F A₁ A₂ b) ≃ₐ[R] A₁ × A₂ where
  toFun f := (f false, f true)
  invFun p := fun b => match b with
    | false => p.1
    | true => p.2
  left_inv f := by
    funext b
    cases b <;> rfl
  right_inv p := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem formallySmooth_prod (R A₁ A₂ : Type) [CommRing R] [CommRing A₁] [CommRing A₂]
    [Algebra R A₁] [Algebra R A₂] [Algebra.FormallySmooth R A₁] [Algebra.FormallySmooth R A₂] :
    Algebra.FormallySmooth R (A₁ × A₂) :=
  Algebra.FormallySmooth.of_equiv (piEquiv R A₁ A₂)

theorem smooth_prod (k A₁ A₂ : Type) [Field k] [CommRing A₁] [CommRing A₂]
    [Algebra k A₁] [Algebra k A₂] [Algebra.Smooth k A₁] [Algebra.Smooth k A₂] :
    Algebra.Smooth k (A₁ × A₂) where
  formallySmooth := formallySmooth_prod k A₁ A₂
  finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance


/-- a copy of `k`, to be made a `k × k`-algebra through the first projection -/
def CC (k : Type) : Type := k

instance instFieldCC (k : Type) [Field k] : Field (CC k) := inferInstanceAs (Field k)

instance instAlgCC (k : Type) [Field k] : Algebra k (CC k) := inferInstanceAs (Algebra k k)

instance instSmoothCC (k : Type) [Field k] : Algebra.Smooth k (CC k) :=
  inferInstanceAs (Algebra.Smooth k k)

noncomputable instance algBA (k : Type) [Field k] : Algebra (k × k) (k × Polynomial k) :=
  (RingHom.prodMap (RingHom.id k) (Polynomial.C : k →+* Polynomial k)).toAlgebra

instance algBC (k : Type) [Field k] : Algebra (k × k) (CC k) :=
  (show (k × k) →+* CC k from RingHom.fst k k).toAlgebra

instance towerA (k : Type) [Field k] : IsScalarTower k (k × k) (k × Polynomial k) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

instance towerC (k : Type) [Field k] : IsScalarTower k (k × k) (CC k) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem smoothPoly (k : Type) [Field k] : Algebra.Smooth k (Polynomial k) := {}

instance smoothA (k : Type) [Field k] : Algebra.Smooth k (k × Polynomial k) :=
  haveI := smoothPoly k
  smooth_prod k k (Polynomial k)

instance smoothB (k : Type) [Field k] : Algebra.Smooth k (k × k) :=
  smooth_prod k k k

def CC.mk {k : Type} (x : k) : CC k := x

def CC.val {k : Type} (c : CC k) : k := c

theorem smul_one_C (k : Type) [Field k] (b : k × k) : b • (1 : CC k) = CC.mk b.1 := by
  rw [Algebra.smul_def, mul_one]; rfl

theorem smul_A (k : Type) [Field k] (b : k × k) (a : k × Polynomial k) :
    b • a = (b.1 * a.1, Polynomial.C b.2 * a.2) := by
  rw [Algebra.smul_def]; rfl

theorem tmul_one (k : Type) [Field k] (b : k × k) (a : k × Polynomial k) :
    (b • a) ⊗ₜ[k × k] (1 : CC k) = a ⊗ₜ[k × k] CC.mk b.1 := by
  rw [TensorProduct.smul_tmul, smul_one_C]

theorem surjT (k : Type) [Field k] (t : (k × Polynomial k) ⊗[k × k] CC k) :
    ∃ c : k, algebraMap k ((k × Polynomial k) ⊗[k × k] CC k) c = t := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul a c =>
    refine ⟨a.1 * c.val, ?_⟩
    rw [Algebra.TensorProduct.algebraMap_apply]
    have h1 : (((1 : k), (0 : k)) • algebraMap k (k × Polynomial k) (a.1 * c.val)) ⊗ₜ[k × k]
        (1 : CC k) = algebraMap k (k × Polynomial k) (a.1 * c.val) ⊗ₜ[k × k] (1 : CC k) :=
      tmul_one k (1, 0) _
    have h2 : ((c.val, (0 : k)) • a) ⊗ₜ[k × k] (1 : CC k) = a ⊗ₜ[k × k] c :=
      tmul_one k (c.val, 0) a
    rw [← h1, ← h2]
    congr 1
    rw [smul_A, smul_A]
    ext <;> simp [mul_comm]
  | add x y hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    exact ⟨c + d, map_add _ _ _⟩

noncomputable def fstB (k : Type) [Field k] : (k × Polynomial k) →ₐ[k × k] CC k :=
  { (show (k × Polynomial k) →+* CC k from RingHom.fst k (Polynomial k)) with
    commutes' := fun _ => rfl }

theorem nontrivT (k : Type) [Field k] : Nontrivial ((k × Polynomial k) ⊗[k × k] CC k) :=
  (Algebra.TensorProduct.productMap (fstB k) (AlgHom.id (k × k) (CC k))).toRingHom.domain_nontrivial

noncomputable def equivT (k : Type) [Field k] : k ≃ₐ[k] (k × Polynomial k) ⊗[k × k] CC k :=
  haveI := nontrivT k
  AlgEquiv.ofBijective (Algebra.ofId k _)
    ⟨(algebraMap k ((k × Polynomial k) ⊗[k × k] CC k)).injective, surjT k⟩

theorem dimB (k : Type) [Field k] : ringKrullDim (k × k) = 0 := by
  have := IsArtinianRing.of_finite k (k × k)
  exact ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance

theorem dimA (k : Type) [Field k] : 1 ≤ ringKrullDim (k × Polynomial k) := by
  rw [← IsPrincipalIdealRing.ringKrullDim_eq_one (Polynomial k) (Polynomial.not_isField k)]
  exact ringKrullDim_le_of_surjective (RingHom.snd k (Polynomial k)) Prod.snd_surjective

theorem key (k : Type) [Field k] : (∀ (A B C : Type) [CommRing A] [CommRing B] [CommRing C]
      [Algebra k A] [Algebra k B] [Algebra k C]
      [Nontrivial A] [Nontrivial B] [Nontrivial C]
      [Algebra.Smooth k A] [Algebra.Smooth k B] [Algebra.Smooth k C]
      [Algebra B A] [IsScalarTower k B A]
      [Algebra B C] [IsScalarTower k B C],
      (∃ s : A →ₐ[k] B, s.comp (IsScalarTower.toAlgHom k B A) = AlgHom.id k B) →
      ((∃ g : C →ₐ[k] B, (IsScalarTower.toAlgHom k B C).comp g = AlgHom.id k C) ∨
       (∃ g : C →ₐ[k] B, g.comp (IsScalarTower.toAlgHom k B C) = AlgHom.id k B)) →
      Algebra.Smooth k (A ⊗[B] C) →
      Nontrivial (A ⊗[B] C) →
      ringKrullDim (A ⊗[B] C) + ringKrullDim B =
        ringKrullDim A + ringKrullDim C) → False := by
  intro h
  have hs : ∃ s : (k × Polynomial k) →ₐ[k] (k × k),
      s.comp (IsScalarTower.toAlgHom k (k × k) (k × Polynomial k)) = AlgHom.id k (k × k) := by
    refine ⟨AlgHom.prodMap (AlgHom.id k k) (Polynomial.aeval (0 : k)), ?_⟩
    ext x
    · rfl
    · show Polynomial.aeval (0 : k) (Polynomial.C x.2) = x.2
      simp
  have hg : ∃ g : CC k →ₐ[k] (k × k),
      (IsScalarTower.toAlgHom k (k × k) (CC k)).comp g = AlgHom.id k (CC k) :=
    ⟨(show k →ₐ[k] (k × k) from Algebra.ofId k (k × k)), AlgHom.ext fun _ => rfl⟩
  have hsm : Algebra.Smooth k ((k × Polynomial k) ⊗[k × k] CC k) :=
    Algebra.Smooth.of_equiv (equivT k)
  have hdim := h (k × Polynomial k) (k × k) (CC k) hs (Or.inl hg) hsm (nontrivT k)
  rw [← ringKrullDim_eq_of_ringEquiv (equivT k).toRingEquiv, ringKrullDim_eq_zero_of_field,
    ringKrullDim_eq_zero_of_field, dimB, add_zero, add_zero] at hdim
  have h1 := dimA k
  rw [← hdim] at h1
  exact absurd h1 (by decide)

end Cex

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507953.main) := by
  intro h
  exact Cex.key ℚ (fun A B C => @h ℚ A B C _)
