import OMAStatements.S_mo_237194
import Mathlib

namespace OMA.P237194

open Polynomial TensorProduct WithConv Coalgebra

universe u v w

section general
variable {R : Type u} {S : Type v} {B : Type w} [CommRing R] [CommRing S] [Algebra R S] [Ring B]
  [Bialgebra R B]

/-- Base change of an endomorphism, between the convolution rings. -/
noncomputable def Phi (f : WithConv (B →ₗ[R] B)) : WithConv (S ⊗[R] B →ₗ[S] S ⊗[R] B) :=
  toConv (f.ofConv.baseChange S)

lemma Phi_mul_aux (f g : B →ₗ[R] B) (t : B ⊗[R] B) :
    (1 : S) ⊗ₜ[R] (LinearMap.mul' R B (TensorProduct.map f g t)) =
    LinearMap.mul' S (S ⊗[R] B) (TensorProduct.map (f.baseChange S) (g.baseChange S)
      (AlgebraTensorModule.tensorTensorTensorComm R S R S S S B B
        (((1 : S) ⊗ₜ[S] (1 : S)) ⊗ₜ[R] t))) := by
  induction t with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, tmul_add, hx, hy]

lemma Phi_mul (f g : WithConv (B →ₗ[R] B)) : Phi (S := S) (f * g) = Phi f * Phi g := by
  apply WithConv.ofConv_injective
  ext x
  simp only [Phi, LinearMap.convMul_def, ofConv_toConv, AlgebraTensorModule.curry_apply,
    LinearMap.restrictScalars_comp, curry_apply, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
    Function.comp_apply, LinearMap.baseChange_tmul, TensorProduct.comul_tmul,
    CommSemiring.comul_apply]
  exact Phi_mul_aux f.ofConv g.ofConv (comul x)

lemma Phi_one : Phi (S := S) (1 : WithConv (B →ₗ[R] B)) = 1 := by
  apply WithConv.ofConv_injective
  ext x
  simp [Phi, LinearMap.convOne_def, Algebra.algebraMap_eq_smul_one]
  rfl

lemma Phi_sub (f g : WithConv (B →ₗ[R] B)) : Phi (S := S) (f - g) = Phi f - Phi g := by
  apply WithConv.ofConv_injective
  simp [Phi, LinearMap.baseChange_sub]

lemma one_tmul_surj (hs : Function.Surjective (algebraMap R S)) (z : S ⊗[R] B) :
    ∃ y : B, (1 : S) ⊗ₜ[R] y = z := by
  induction z with
  | zero => exact ⟨0, by simp⟩
  | tmul c y =>
    obtain ⟨r, rfl⟩ := hs c
    exact ⟨r • y, by rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]⟩
  | add z1 z2 h1 h2 =>
    obtain ⟨y1, rfl⟩ := h1
    obtain ⟨y2, rfl⟩ := h2
    exact ⟨y1 + y2, by rw [tmul_add]⟩

lemma one_tmul_ker {ι : Type*} (b : Module.Basis ι R B) (h : R) (hk : ∀ r : R, algebraMap R S r = 0 → ∃ s, r = h * s) (y : B)
    (hy : (1 : S) ⊗ₜ[R] y = 0) : ∃ z : B, y = h • z := by
  have hc : ∀ i, algebraMap R S (b.repr y i) = 0 := by
    intro i
    have := congrArg (fun t => (Algebra.TensorProduct.basis S b).repr t i) hy
    simpa [Algebra.TensorProduct.basis_repr_tmul] using this
  have hmem : y ∈ LinearMap.range (h • (LinearMap.id : B →ₗ[R] B)) := by
    rw [← b.linearCombination_repr y, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    obtain ⟨s, hs⟩ := hk _ (hc i)
    exact ⟨s • b i, by simp [hs, mul_smul, smul_comm s h]⟩
  obtain ⟨z, hz⟩ := hmem
  exact ⟨z, by simpa using hz.symm⟩

lemma Phi_surj {ι : Type*} (b : Module.Basis ι R B) (hs : Function.Surjective (algebraMap R S))
    (g' : WithConv (S ⊗[R] B →ₗ[S] S ⊗[R] B)) :
    ∃ g : WithConv (B →ₗ[R] B), Phi g = g' := by
  choose y hy using one_tmul_surj (R := R) (S := S) (B := B) hs
  refine ⟨toConv (b.constr R (fun i => y (g'.ofConv (1 ⊗ₜ b i)))), ?_⟩
  apply WithConv.ofConv_injective
  apply (Algebra.TensorProduct.basis S b).ext
  intro i
  simp [Phi, Algebra.TensorProduct.basis_apply, hy]

lemma Phi_ker {ι : Type*} (b : Module.Basis ι R B) (h : R) (hk : ∀ r : R, algebraMap R S r = 0 → ∃ s, r = h * s)
    (f : WithConv (B →ₗ[R] B)) (hf : Phi (S := S) f = 0) :
    ∃ X : WithConv (B →ₗ[R] B), f = h • X := by
  have h1 : ∀ i, ∃ z : B, f.ofConv (b i) = h • z := by
    intro i
    apply one_tmul_ker (S := S) b h hk
    have := congrArg (fun F => F.ofConv ((1 : S) ⊗ₜ[R] b i)) hf
    simpa [Phi] using this
  choose z hz using h1
  refine ⟨toConv (b.constr R z), ?_⟩
  apply WithConv.ofConv_injective
  apply b.ext
  intro i
  simp [hz]

lemma isUnit_of_Phi {ι : Type*} (b : Module.Basis ι R B) (h : R) (N : ℕ) (hN : h ^ N = 0)
    (hs : Function.Surjective (algebraMap R S))
    (hk : ∀ r : R, algebraMap R S r = 0 → ∃ s, r = h * s)
    (f : WithConv (B →ₗ[R] B)) (hu : IsUnit (Phi (S := S) f)) : IsUnit f := by
  obtain ⟨g', hg1, hg2⟩ := isUnit_iff_exists.mp hu
  obtain ⟨g, rfl⟩ := Phi_surj b hs g'
  have key : ∀ a : WithConv (B →ₗ[R] B), Phi (S := S) a = 1 → IsUnit a := by
    intro a ha
    obtain ⟨X, hX⟩ := Phi_ker b h hk (a - 1) (by rw [Phi_sub, ha, Phi_one, sub_self])
    have hnil : IsNilpotent (a - 1) := ⟨N, by rw [hX, _root_.smul_pow, hN, zero_smul]⟩
    simpa using hnil.isUnit_add_one
  have h1 := key (f * g) (by rw [Phi_mul, hg1])
  have h2 := key (g * f) (by rw [Phi_mul, hg2])
  obtain ⟨u, hu1, -⟩ := isUnit_iff_exists.mp h1
  obtain ⟨v, -, hv2⟩ := isUnit_iff_exists.mp h2
  exact isUnit_iff_exists_and_exists.mpr ⟨⟨g * u, by rw [← mul_assoc, hu1]⟩,
    ⟨v * g, by rw [mul_assoc, hv2]⟩⟩

end general

section transport
variable {k : Type u} {A : Type v} {K : Type w} [CommRing k] [Ring A] [HopfAlgebra k A] [Ring K]
  [Bialgebra k K]

lemma isUnit_id_of_equiv (e : K ≃ₐc[k] A) :
    IsUnit (toConv (LinearMap.id : K →ₗ[k] K)) := by
  let S' : K →ₗ[k] K :=
    (e.symm : A →ₗ[k] K) ∘ₗ HopfAlgebra.antipode k ∘ₗ (e : K →ₗ[k] A)
  have hc : ∀ c : k, e (algebraMap k K c) = algebraMap k A c :=
    fun c => (e : K ≃ₐ[k] A).commutes c
  refine isUnit_iff_exists.mpr ⟨toConv S', ?_, ?_⟩
  · apply WithConv.ofConv_injective
    ext x
    apply EquivLike.injective e
    have h1 := HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit ((ℛ k x).induced e)
    rw [(ℛ k x).convMul_apply]
    simpa [S', map_sum, map_mul, hc] using h1
  · apply WithConv.ofConv_injective
    ext x
    apply EquivLike.injective e
    have h1 := HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit ((ℛ k x).induced e)
    rw [(ℛ k x).convMul_apply]
    simpa [S', map_sum, map_mul, hc] using h1

end transport

section trunc
open OMA.S_mo_237194
variable (k : Type u) [Field k] (n : ℕ)

lemma aug_mk (p : k[X]) :
    algebraMap (TruncRing k n) k (Ideal.Quotient.mk _ p) = p.eval 0 := by
  change modH k n (Ideal.Quotient.mk _ p) = _
  simp [modH]

lemma aug_surj : Function.Surjective (algebraMap (TruncRing k n) k) := fun c =>
  ⟨algebraMap k (TruncRing k n) c, (modH k n).commutes c⟩

lemma aug_ker (r : TruncRing k n) (hr : algebraMap (TruncRing k n) k r = 0) :
    ∃ s, r = Ideal.Quotient.mk _ X * s := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [aug_mk] at hr
  have : X ∣ p := Polynomial.X_dvd_iff.mpr (by rwa [Polynomial.coeff_zero_eq_eval_zero])
  obtain ⟨q, rfl⟩ := this
  exact ⟨Ideal.Quotient.mk _ q, by simp⟩

lemma h_pow : (Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ (n + 1)}) X) ^ (n + 1) = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

end trunc

end OMA.P237194

open OMA.P237194 OMA.S_mo_237194 WithConv

/-- A deformation (mod h^(n+1)) of a Hopf algebra, as a bialgebra, has an antipode. -/
theorem OMA.solution : type_of% @OMA.S_mo_237194.main := by
  intro k _ n A _ _ B _ bi ⟨φ⟩ ⟨e⟩
  have hfree : Module.Free (TruncRing k n) B := Module.Free.of_equiv φ.symm
  let b := Module.Free.chooseBasis (TruncRing k n) B
  have hu' := isUnit_id_of_equiv e
  have hΦ : Phi (S := k) (toConv (LinearMap.id : B →ₗ[TruncRing k n] B)) = toConv LinearMap.id := by
    apply WithConv.ofConv_injective
    simp [Phi]
  have hu : IsUnit (toConv (LinearMap.id : B →ₗ[TruncRing k n] B)) :=
    isUnit_of_Phi (S := k) b _ (n + 1) (h_pow k n) (aug_surj k n) (aug_ker k n) _
      (by rw [hΦ]; exact hu')
  obtain ⟨S, h1, h2⟩ := isUnit_iff_exists.mp hu
  refine ⟨{ toBialgebra := bi, antipode := S.ofConv, mul_antipode_rTensor_comul := ?_,
            mul_antipode_lTensor_comul := ?_ }, rfl⟩
  · exact congrArg WithConv.ofConv h2
  · exact congrArg WithConv.ofConv h1
