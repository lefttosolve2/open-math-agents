import OMAStatements.S_mo_511454
open OMA.S_mo_511454
open Bialgebra Algebra.TensorProduct
namespace OMAAux_S_mo_511454
open MonoidAlgebra TensorProduct
abbrev Gk : Type := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
abbrev Hk : Type := MonoidAlgebra ℂ Gk
noncomputable def sw : Gk →* Gk := (MulEquiv.prodComm : Gk ≃* Gk).toMonoidHom
noncomputable def phi : Hk →+* Hk :=
  MonoidAlgebra.liftNCRingHom ((algebraMap ℂ Hk).comp (starRingEnd ℂ))
    ((MonoidAlgebra.of ℂ Gk).comp sw) (fun _ _ => Commute.all _ _)
lemma phi_single (g : Gk) (c : ℂ) : phi (single g c) = single (sw g) (starRingEnd ℂ c) := by
  show MonoidAlgebra.liftNC _ _ (single g c) = _
  rw [MonoidAlgebra.liftNC_single]
  simp [MonoidAlgebra.single_mul_single]
lemma sw_sw (g : Gk) : sw (sw g) = g := rfl
lemma phi_phi (x : Hk) : phi (phi x) = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single g c => rw [phi_single, phi_single, sw_sw, Complex.conj_conj]
theorem main_aux : ¬ (∀ (H : Type) [Ring H] [HopfAlgebra ℂ H] [StarRing H] [StarModule ℂ H],
      IsKacAlgebra H →
        ∀ (K : Subalgebra ℂ H),
          IsLeftCoidealSubalgebra K →
            ∀ k ∈ K, star k ∈ K) := by
  intro h
  letI : StarRing Hk :=
    { star := fun x => phi x
      star_involutive := phi_phi
      star_mul := fun a b => by
        show phi (a*b) = phi b * phi a
        rw [map_mul, mul_comm]
      star_add := fun a b => map_add phi a b }
  have hst : ∀ x : Hk, star x = phi x := fun _ => rfl
  letI : StarModule ℂ Hk :=
    { star_smul := fun c x => by
        show phi (c • x) = (star c) • phi x
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
        show phi (single 1 c) = single 1 (star c)
        rw [phi_single, map_one]
        rfl }
  have hkac : IsKacAlgebra Hk := by
    refine ⟨inferInstanceAs (Module.Finite ℂ (MonoidAlgebra ℂ Gk)), fun a => ?_⟩
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [star_add, map_add, map_add, star_add, ha, hb]
    | single g c =>
      have hc : ∀ (g : Gk) (c : ℂ), Bialgebra.comulAlgHom ℂ Hk (single g c)
          = (single g (1:ℂ) : Hk) ⊗ₜ[ℂ] (single g c : Hk) := by
        intro g c
        show Coalgebra.comul (R := ℂ) (single g c) = _
        rw [MonoidAlgebra.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul]
        rfl
      rw [hst, phi_single, hc, hc, TensorProduct.star_tmul, hst, hst, phi_single, phi_single, map_one]
  let g1 : Gk := (Multiplicative.ofAdd 1, 1)
  let k1 : Hk := single g1 1
  let K : Subalgebra ℂ Hk := Algebra.adjoin ℂ {k1}
  have hk1 : k1 ∈ K := Algebra.subset_adjoin rfl
  have hco : IsLeftCoidealSubalgebra K := by
    intro k hk
    have : K ≤ (Algebra.TensorProduct.map (AlgHom.id ℂ Hk) K.val).range.comap
        (Bialgebra.comulAlgHom ℂ Hk) := by
      refine Algebra.adjoin_le ?_
      rintro _ rfl
      refine ⟨k1 ⊗ₜ[ℂ] (⟨k1, hk1⟩ : K), ?_⟩
      show k1 ⊗ₜ[ℂ] k1 = Coalgebra.comul (R := ℂ) (single g1 (1:ℂ))
      rw [MonoidAlgebra.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul]
      rfl
    exact this hk
  have hs := h Hk hkac K hco k1 hk1
  let sgn : Multiplicative (ZMod 2) →* ℂ :=
    { toFun := fun a => if Multiplicative.toAdd a = 0 then 1 else -1
      map_one' := by simp
      map_mul' := by
        intro a b
        have key : ∀ x y : ZMod 2, (if x + y = 0 then (1:ℂ) else -1)
            = (if x = 0 then 1 else -1) * (if y = 0 then 1 else -1) := by
          intro x y
          have two : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
          have h11 : (1:ZMod 2) + 1 = 0 := by decide
          rcases two x with rfl | rfl <;> rcases two y with rfl | rfl <;> simp [h11]
        exact key _ _ }
  let χ : Hk →ₐ[ℂ] ℂ := MonoidAlgebra.lift ℂ ℂ Gk (sgn.comp (MonoidHom.snd _ _))
  let τ : Hk →ₐ[ℂ] ℂ := MonoidAlgebra.lift ℂ ℂ Gk 1
  have heq : Set.EqOn χ τ K := by
    refine AlgHom.eqOn_adjoin_iff.mpr ?_
    rintro _ rfl
    simp [χ, τ, k1, g1, sgn, MonoidAlgebra.lift_single]
  have := heq hs
  have e : star k1 = single (sw g1) 1 := by
    rw [hst, phi_single, map_one]
  rw [e] at this
  have h10 : (1:ZMod 2) ≠ 0 := by decide
  have e2 : sw g1 = (1, Multiplicative.ofAdd 1) := rfl
  rw [e2] at this
  simp [χ, τ, sgn, MonoidAlgebra.lift_single, h10] at this
  norm_num at this
end OMAAux_S_mo_511454

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511454.main) := by exact @OMAAux_S_mo_511454.main_aux
