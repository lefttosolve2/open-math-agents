import OMAStatements.S_mo_100857
import Mathlib

open OMA.S_mo_100857

open scoped TensorProduct
open WithConv

namespace OMA.P_mo_100857
open OMA.S_mo_100857

variable {H : Type} [Ring H] [HopfAlgebra ℂ H]

noncomputable def ch (A : Rep H) : WithConv (H →ₗ[ℂ] ℂ) :=
  toConv ((LinearMap.trace ℂ A.V).comp A.ρ.toLinearMap)

lemma ch_apply (A : Rep H) (h : H) : (ch A).ofConv h = LinearMap.trace ℂ A.V (A.ρ h) := rfl

lemma ch_tensor (A B : Rep H) : ch (A.tensor B) = ch A * ch B := by
  apply WithConv.ofConv_injective
  apply LinearMap.ext
  intro h
  rw [LinearMap.convMul_apply]
  show LinearMap.trace ℂ _ ((Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ))
    (Algebra.TensorProduct.map A.ρ B.ρ (Coalgebra.comul h))) = _
  induction (Coalgebra.comul (R := ℂ) h) using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp [Module.endTensorEndAlgHom_apply, ch_apply]
    exact LinearMap.trace_tensorProduct' (A.ρ a) (B.ρ b)
  | add x y hx hy => simp only [map_add, hx, hy]

lemma ch_unit : ch (Rep.unit : Rep H) = 1 := by
  apply WithConv.ofConv_injective
  apply LinearMap.ext
  intro h
  show LinearMap.trace ℂ ℂ (algebraMap ℂ (Module.End ℂ ℂ) (Coalgebra.counit h)) = _
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.trace_one]
  simp

lemma ch_iso {A B : Rep H} (hAB : A.Iso B) : ch A = ch B := by
  obtain ⟨e, he⟩ := hAB
  apply WithConv.ofConv_injective
  apply LinearMap.ext
  intro h
  rw [ch_apply, ch_apply]
  have : B.ρ h = e.conj (A.ρ h) := by
    apply LinearMap.ext
    intro v
    rw [LinearEquiv.conj_apply_apply, he, e.apply_symm_apply]
  rw [this, LinearMap.trace_conj']

lemma eq_smul_of_finrank {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (d : Module.finrank ℂ V = 1) (f : Module.End ℂ V) :
    f = LinearMap.trace ℂ V f • (1 : Module.End ℂ V) := by
  obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one d f
  rw [← Module.End.one_eq_id] at hc
  have : LinearMap.trace ℂ V f = c := by
    rw [hc, map_smul, LinearMap.trace_one, d]; simp
  rw [this]; exact hc

lemma iso_of_ch {A B : Rep H} (dA : Module.finrank ℂ A.V = 1) (dB : Module.finrank ℂ B.V = 1)
    (hc : ch A = ch B) : A.Iso B := by
  let e := LinearEquiv.ofFinrankEq A.V B.V (dA.trans dB.symm)
  refine ⟨e, fun h v => ?_⟩
  have h3 : LinearMap.trace ℂ A.V (A.ρ h) = LinearMap.trace ℂ B.V (B.ρ h) := by
    rw [← ch_apply, ← ch_apply, hc]
  rw [eq_smul_of_finrank dA (A.ρ h), eq_smul_of_finrank dB (B.ρ h), h3]
  simp

noncomputable def chAlg (A : Rep H) (d : Module.finrank ℂ A.V = 1) : H →ₐ[ℂ] ℂ :=
  AlgHom.ofLinearMap (ch A).ofConv
    (by
      show LinearMap.trace ℂ A.V (A.ρ 1) = 1
      rw [map_one, LinearMap.trace_one, d]; simp)
    (fun a b => by
      show LinearMap.trace ℂ A.V (A.ρ (a * b)) =
        LinearMap.trace ℂ A.V (A.ρ a) * LinearMap.trace ℂ A.V (A.ρ b)
      rw [map_mul]
      conv_lhs => rw [eq_smul_of_finrank d (A.ρ a)]
      rw [smul_mul_assoc, one_mul, map_smul, smul_eq_mul])

lemma conv_antipode (χ : H →ₐ[ℂ] ℂ) :
    toConv χ.toLinearMap * toConv (χ.toLinearMap ∘ₗ HopfAlgebra.antipode ℂ) = 1 := by
  have := LinearMap.algHom_comp_convMul_distrib χ (toConv LinearMap.id)
    (toConv (HopfAlgebra.antipode ℂ (A := H)))
  rw [LinearMap.id_mul_antipode] at this
  apply WithConv.ofConv_injective
  rw [LinearMap.comp_id] at this
  rw [← this]
  apply LinearMap.ext
  intro h
  simp

theorem aux : ¬ ∃ (H : Type) (_ : Ring H) (_ : HopfAlgebra ℂ H) (X Xs : Rep H),
    Module.finrank ℂ X.V = 1 ∧ Module.finrank ℂ Xs.V = 1 ∧
    (∀ A : Rep H, Generated X Xs A) ∧
    (Xs.tensor X).Iso Rep.unit ∧
    ∀ m n m' n' : ℕ, ((X.tpow m).tensor (Xs.tpow n)).Iso ((X.tpow m').tensor (Xs.tpow n')) →
      m = m' ∧ n = n' := by
  rintro ⟨H, _, _, X, Xs, dX, dXs, -, hI, hinj⟩
  have hψχ : ch Xs * ch X = 1 := by rw [← ch_tensor, ch_iso hI, ch_unit]
  have hχs : ch X * toConv ((chAlg X dX).toLinearMap ∘ₗ HopfAlgebra.antipode ℂ) = 1 :=
    conv_antipode (chAlg X dX)
  have hψ : ch Xs = toConv ((chAlg X dX).toLinearMap ∘ₗ HopfAlgebra.antipode ℂ) := by
    calc ch Xs = ch Xs * 1 := (mul_one _).symm
      _ = ch Xs * (ch X * toConv ((chAlg X dX).toLinearMap ∘ₗ HopfAlgebra.antipode ℂ)) := by
        rw [hχs]
      _ = _ := by rw [← mul_assoc, hψχ, one_mul]
  have hχψ : ch X * ch Xs = 1 := by rw [hψ]; exact hχs
  have fr : ∀ A B : Rep H, Module.finrank ℂ (A.tensor B).V =
      Module.finrank ℂ A.V * Module.finrank ℂ B.V := fun A B => Module.finrank_tensorProduct
  have fu : Module.finrank ℂ (Rep.unit : Rep H).V = 1 := Module.finrank_self ℂ
  have key : ((Rep.unit.tensor X).tensor (Rep.unit.tensor Xs)).Iso
      ((Rep.unit : Rep H).tensor Rep.unit) := by
    apply iso_of_ch
    · rw [fr, fr, fr, fu, dX, dXs]
    · rw [fr, fu]
    · rw [ch_tensor, ch_tensor, ch_tensor, ch_tensor, ch_unit, one_mul, one_mul, one_mul, hχψ]
  have := hinj 1 1 0 0 key
  omega

end OMA.P_mo_100857

theorem OMA.solution : type_of% @OMA.S_mo_100857.main := OMA.P_mo_100857.aux
