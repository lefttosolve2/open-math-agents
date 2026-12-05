import OMAStatements.S_mo_72928
import Mathlib

namespace MO72928
open OMA.S_mo_72928

variable {G : Type} [Group G]

-- additive extension of a map on group elements
noncomputable def lin {A : Type} [AddCommGroup A] (f : G → A) : MonoidAlgebra ℤ G →+ A :=
  (Finsupp.liftAddHom (fun g => zmultiplesHom A (f g))).comp
    (MonoidAlgebra.coeffAddEquiv (R := ℤ) (M := G)).toAddMonoidHom

lemma lin_single {A : Type} [AddCommGroup A] (f : G → A) (g : G) (n : ℤ) :
    lin f (MonoidAlgebra.single g n) = n • f g := by
  simp [lin]

lemma lin_of {A : Type} [AddCommGroup A] (f : G → A) (g : G) :
    lin f (MonoidAlgebra.of ℤ G g) = f g := by
  simp [MonoidAlgebra.of_apply, lin_single]

noncomputable def phi (G : Type) [Group G] : MonoidAlgebra ℤ G →+ Additive (Abelianization G) :=
  lin (fun g => Additive.ofMul (Abelianization.of g))

lemma phi_mul (a b : MonoidAlgebra ℤ G) :
    phi G (a * b) = augmentation G a • phi G b + augmentation G b • phi G a := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    induction b using MonoidAlgebra.induction_on with
    | of h =>
      rw [← map_mul]
      simp [phi, lin_single, augmentation, add_comm]
    | add x y hx hy =>
      rw [mul_add, map_add, hx, hy]
      simp only [map_add, add_smul, smul_add]
      abel
    | smul r x hx =>
      rw [mul_smul_comm, map_zsmul, hx]
      simp only [map_smul, smul_add, smul_eq_mul, mul_smul, map_zsmul]
      congr 1
      rw [smul_comm]
  | add x y hx hy =>
    rw [add_mul, map_add, hx, hy]
    simp only [map_add, add_smul, smul_add]
    abel
  | smul r x hx =>
    rw [smul_mul_assoc, map_zsmul, hx]
    simp only [map_smul, smul_add, smul_eq_mul, mul_smul, map_zsmul]
    congr 1
    rw [smul_comm]

lemma mem_aug (a : AugIdeal G) : augmentation G (a : MonoidAlgebra ℤ G) = 0 := by
  exact LinearMap.mem_ker.1 a.2

noncomputable def D (G : Type) [Group G] : MonoidAlgebra ℤ G →+ AugIdeal G := lin (delta G)

lemma delta_coe (g : G) : ((delta G g : AugIdeal G) : MonoidAlgebra ℤ G)
    = MonoidAlgebra.single g 1 - MonoidAlgebra.single 1 1 := rfl

lemma D_coe (x : MonoidAlgebra ℤ G) :
    ((D G x : AugIdeal G) : MonoidAlgebra ℤ G) = x - MonoidAlgebra.single 1 (augmentation G x) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    simp [D, lin_single, delta_coe, augmentation]
  | add x y hx hy =>
    simp only [map_add, Submodule.coe_add, hx, hy, MonoidAlgebra.single_add]
    abel
  | smul r x hx =>
    rw [map_zsmul, Submodule.coe_smul, hx]
    simp only [map_smul, smul_sub, smul_eq_mul, MonoidAlgebra.smul_single']

lemma D_aug (a : AugIdeal G) : D G (a : MonoidAlgebra ℤ G) = a := by
  apply Subtype.ext
  rw [D_coe, mem_aug]
  simp

-- the forward map on the augmentation ideal
noncomputable def fwd0 (G : Type) [Group G] : AugIdeal G →ₗ[ℤ] Additive (Abelianization G) :=
  ((phi G).comp (AugIdeal G).subtype.toAddMonoidHom).toIntLinearMap

lemma fwd0_apply (a : AugIdeal G) : fwd0 G a = phi G (a : MonoidAlgebra ℤ G) := rfl

lemma fwd0_kills : augSquare G ≤ LinearMap.ker (fwd0 G) := by
  refine Submodule.span_le.2 ?_
  rintro z ⟨a, b, hz⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker]
  rw [fwd0_apply, hz, phi_mul, mem_aug, mem_aug]
  simp

noncomputable def fwd (G : Type) [Group G] :
    (AugIdeal G ⧸ augSquare G) →ₗ[ℤ] Additive (Abelianization G) :=
  (augSquare G).liftQ (fwd0 G) fwd0_kills

lemma fwd_mk (a : AugIdeal G) : fwd G ((augSquare G).mkQ a) = phi G (a : MonoidAlgebra ℤ G) := rfl

lemma phi_delta (g : G) :
    phi G ((delta G g : AugIdeal G) : MonoidAlgebra ℤ G) = Additive.ofMul (Abelianization.of g) := by
  rw [delta_coe, map_sub]
  simp [phi, lin_single]

lemma delta_one : delta G (1 : G) = 0 := by
  apply Subtype.ext
  rw [delta_coe]
  simp

lemma delta_mul (g h : G) :
    (augSquare G).mkQ (delta G (g * h)) = (augSquare G).mkQ (delta G g) + (augSquare G).mkQ (delta G h) := by
  rw [← map_add, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  refine Submodule.subset_span ⟨delta G g, delta G h, ?_⟩
  simp only [Submodule.coe_sub, Submodule.coe_add, delta_coe]
  simp only [sub_mul, mul_sub, MonoidAlgebra.single_mul_single, mul_one, one_mul]
  abel

-- the inverse map before passing to the abelianization
noncomputable def bwd0 (G : Type) [Group G] : G →* Multiplicative (AugIdeal G ⧸ augSquare G) where
  toFun g := Multiplicative.ofAdd ((augSquare G).mkQ (delta G g))
  map_one' := by rw [delta_one]; simp
  map_mul' g h := by rw [delta_mul]; rfl

noncomputable def bwd (G : Type) [Group G] :
    Additive (Abelianization G) →+ (AugIdeal G ⧸ augSquare G) :=
  MonoidHom.toAdditiveLeft (Abelianization.lift (bwd0 G))

lemma bwd_of (g : G) :
    bwd G (Additive.ofMul (Abelianization.of g)) = (augSquare G).mkQ (delta G g) := by
  simp [bwd, bwd0]

lemma bwd_phi (x : MonoidAlgebra ℤ G) : bwd G (phi G x) = (augSquare G).mkQ (D G x) := by
  have h : (bwd G).comp (phi G) = ((augSquare G).mkQ.toAddMonoidHom).comp (D G) := by
    apply MonoidAlgebra.addMonoidHom_ext
    intro g n
    simp only [AddMonoidHom.comp_apply, phi, D, lin_single, map_zsmul, bwd_of]
    rfl
  exact DFunLike.congr_fun h x

lemma bwd_fwd (q : AugIdeal G ⧸ augSquare G) : bwd G (fwd G q) = q := by
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective (augSquare G) q
  rw [fwd_mk, bwd_phi, D_aug]

lemma fwd_bwd (y : Additive (Abelianization G)) : fwd G (bwd G y) = y := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Additive.toMul y)
  have : y = Additive.ofMul (Abelianization.of g) := by
    rw [← ofMul_toMul y]; congr 1; exact hg.symm
  rw [this, bwd_of, fwd_mk, phi_delta]

end MO72928

theorem OMA.solution : type_of% @OMA.S_mo_72928.main := by
  intro G _
  refine ⟨{ toFun := MO72928.fwd G
            invFun := MO72928.bwd G
            left_inv := MO72928.bwd_fwd
            right_inv := MO72928.fwd_bwd
            map_add' := fun x y => map_add _ x y }, ?_⟩
  intro g
  exact (MO72928.fwd_mk _).trans (MO72928.phi_delta g)
