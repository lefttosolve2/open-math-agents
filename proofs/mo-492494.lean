import OMAStatements.S_mo_492494

/-!
# Disproof of `OMA.S_mo_492494.main`

We answer MathOverflow 492494 in the negative in every universe `u`, using the locally compact
second-countable Hausdorff topological abelian groups `X = Y = ULift.{u + 1} ℝ` (for which `X`,
`Y`, and `X × Y` are sequential and hence `u`-compactly generated).

On the profinite space `S = ULift.{u} (OnePoint ℕ)` (the one-point compactification of `ℕ`),
define continuous functions `f, g : C(S, ℝ)` by `f(n) = (n + 1)⁻¹`, `g(n) = ((n + 1)²)⁻¹`, and
`f(∞) = g(∞) = 0`, and consider the presheaf section

  `w = f ⊗ₜ g - g ⊗ₜ f`

over `S` in `(condense X).obj ⊗ (condense X).obj`:

1. For every point morphism `p : {*} ⟶ S`, the pullback `p* w` vanishes already in the presheaf
   tensor product: at `s = ∞` because `f(∞) = 0`, and at `s = n` because `f(n) = (n + 1) • g(n)`
   and the integer scalar `n + 1` moves across `⊗[ℤ]`. Hence the sheafified section `uSh` over `S`
   vanishes upon pullback to every point of `S`.
2. Nevertheless `uSh ≠ 0` in `condensedTensor (condense X) (condense X)`: if `uSh = 0`, separation
   of the plus construction gives a coherent covering sieve on `S` killing `w`, hence a finite
   jointly surjective family `π_a : Y_a ⟶ S` killing `w`. By finite pigeonhole, some `Y_a` hits two
   distinct natural numbers `k₁ ≠ k₂`, and evaluating the `ℤ`-bilinear `2 × 2` determinant
   `(h₁, h₂) ↦ h₁(t₁) h₂(t₂) - h₁(t₂) h₂(t₁)` on `(π_a)* w` gives
   `2 (k₁ - k₂) / ((k₁ + 1)² (k₂ + 1)²) ≠ 0`, a contradiction.
3. By contrast, for any topological abelian group `Z` (in particular `ProjTensor X X`), sections of
   `condense Z` over `S` are continuous maps `C(S, Z)` and are detected by evaluation at points
   `{*} ⟶ S`. Thus `condense (ProjTensor X X)` cannot be isomorphic in `CondensedAb.{u}` to
   `condensedTensor (condense X) (condense X)` (neither via the canonical comparison morphism nor
   via any abstract isomorphism).
-/

namespace Mathoverflow492494

open CategoryTheory Opposite MonoidalCategory Topology Filter
open scoped TensorProduct
open OMA.S_mo_492494

universe u

private abbrev Rz := ULift.{u + 1} ℤ
private abbrev ModZ := ModuleCat.{u + 1} Rz.{u}
private abbrev Jcoh : GrothendieckTopology CompHaus.{u} := coherentTopology CompHaus.{u}
private abbrev RTop := ULift.{u + 1} ℝ
private abbrev SeqCH : CompHaus.{u} := CompHaus.of (ULift.{u} (OnePoint ℕ))
private abbrev PtCH : CompHaus.{u} := CompHaus.of PUnit.{u + 1}

private noncomputable def invBase : C(OnePoint ℕ, ℝ) :=
  OnePoint.continuousMapMkNat (fun n : ℕ => ((n : ℝ) + 1)⁻¹) 0
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

private lemma invBase_infty : invBase (OnePoint.infty : OnePoint ℕ) = 0 := rfl

private lemma invBase_coe (n : ℕ) : invBase (n : OnePoint ℕ) = ((n : ℝ) + 1)⁻¹ := rfl

private noncomputable def invSeq : C(SeqCH.{u}, RTop.{u}) where
  toFun s := ULift.up (invBase s.down)
  continuous_toFun :=
    continuous_uliftUp.comp (invBase.continuous.comp continuous_uliftDown)

private noncomputable def invSqSeq : C(SeqCH.{u}, RTop.{u}) where
  toFun s := ULift.up (invBase s.down * invBase s.down)
  continuous_toFun :=
    continuous_uliftUp.comp
      ((invBase.continuous.comp continuous_uliftDown).mul
        (invBase.continuous.comp continuous_uliftDown))

private noncomputable abbrev Prr : CompHaus.{u}ᵒᵖ ⥤ ModZ.{u} :=
  (condense.{u} RTop.{u}).obj ⊗ (condense.{u} RTop.{u}).obj

private noncomputable abbrev MObj (S : CompHaus.{u}) : ModZ.{u} :=
  (condense.{u} RTop.{u}).obj.obj (op S)

private def toMObj {S : CompHaus.{u}} (f : C(S, RTop.{u})) : MObj.{u} S := f

private def ofMObj {S : CompHaus.{u}} (f : MObj.{u} S) : C(S, RTop.{u}) := f

private noncomputable def mkElem {S : CompHaus.{u}} (f g : C(S, RTop.{u})) : Prr.{u}.obj (op S) :=
  (toMObj.{u} f) ⊗ₜ[Rz.{u}] (toMObj.{u} g)

private noncomputable def witnessRaw : Prr.{u}.obj (op SeqCH.{u}) :=
  mkElem.{u} invSeq.{u} invSqSeq.{u} - mkElem.{u} invSqSeq.{u} invSeq.{u}

private lemma map_mkElem {S T : CompHaus.{u}} (π : T ⟶ S) (f g : C(S, RTop.{u})) :
    Prr.{u}.map π.op (mkElem.{u} f g) =
      mkElem.{u} (f.comp π.hom.hom) (g.comp π.hom.hom) :=
  ModuleCat.MonoidalCategory.tensorHom_tmul
    ((condense.{u} RTop.{u}).obj.map π.op) ((condense.{u} RTop.{u}).obj.map π.op)
    (toMObj.{u} f) (toMObj.{u} g)

private lemma map_witnessRaw {T : CompHaus.{u}} (π : T ⟶ SeqCH.{u}) :
    Prr.{u}.map π.op witnessRaw.{u} =
      mkElem.{u} (invSeq.{u}.comp π.hom.hom) (invSqSeq.{u}.comp π.hom.hom) -
        mkElem.{u} (invSqSeq.{u}.comp π.hom.hom) (invSeq.{u}.comp π.hom.hom) := by
  unfold witnessRaw
  rw [map_sub, map_mkElem, map_mkElem]

/-- Pullback of `witnessRaw` along any morphism hitting two distinct natural numbers `k₁ ≠ k₂` in
`OnePoint ℕ` is nonzero, witnessed by a `ℤ`-bilinear `2 × 2` determinant functional. -/
private lemma map_witnessRaw_ne_zero {T : CompHaus.{u}} (π : T ⟶ SeqCH.{u})
    {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) {t₁ t₂ : T}
    (ht₁ : π t₁ = ULift.up (k₁ : OnePoint ℕ))
    (ht₂ : π t₂ = ULift.up (k₂ : OnePoint ℕ)) :
    Prr.{u}.map π.op witnessRaw.{u} ≠ 0 := by
  let instR : Module Rz.{u} RTop.{u} := uliftIntModule.{u} RTop.{u}
  let RMod : ModZ.{u} := @ModuleCat.of Rz.{u} _ RTop.{u} _ instR
  let evalAt (h : MObj.{u} T) (t : T) : ℝ := ((ofMObj.{u} h) t).down
  let detFn : MObj.{u} T → MObj.{u} T → RMod := fun h g =>
    (ULift.up (evalAt h t₁ * evalAt g t₂ - evalAt h t₂ * evalAt g t₁) : RTop.{u})
  let detHom : Prr.{u}.obj (op T) ⟶ RMod :=
    ModuleCat.MonoidalCategory.tensorLift detFn
      (fun m₁ m₂ n => by
        apply ULift.ext
        change (evalAt m₁ t₁ + evalAt m₂ t₁) * evalAt n t₂ -
            (evalAt m₁ t₂ + evalAt m₂ t₂) * evalAt n t₁ =
          (evalAt m₁ t₁ * evalAt n t₂ - evalAt m₁ t₂ * evalAt n t₁) +
            (evalAt m₂ t₁ * evalAt n t₂ - evalAt m₂ t₂ * evalAt n t₁)
        ring)
      (fun a m n => by
        apply ULift.ext
        change (a.down • evalAt m t₁) * evalAt n t₂ -
            (a.down • evalAt m t₂) * evalAt n t₁ =
          a.down • (evalAt m t₁ * evalAt n t₂ - evalAt m t₂ * evalAt n t₁)
        simp only [zsmul_eq_mul]
        ring)
      (fun m n₁ n₂ => by
        apply ULift.ext
        change evalAt m t₁ * (evalAt n₁ t₂ + evalAt n₂ t₂) -
            evalAt m t₂ * (evalAt n₁ t₁ + evalAt n₂ t₁) =
          (evalAt m t₁ * evalAt n₁ t₂ - evalAt m t₂ * evalAt n₁ t₁) +
            (evalAt m t₁ * evalAt n₂ t₂ - evalAt m t₂ * evalAt n₂ t₁)
        ring)
      (fun a m n => by
        apply ULift.ext
        change evalAt m t₁ * (a.down • evalAt n t₂) -
            evalAt m t₂ * (a.down • evalAt n t₁) =
          a.down • (evalAt m t₁ * evalAt n t₂ - evalAt m t₂ * evalAt n t₁)
        simp only [zsmul_eq_mul]
        ring)
  intro hzero
  have h0 : detHom (Prr.{u}.map π.op witnessRaw.{u}) = 0 := by
    rw [hzero, map_zero]
  rw [map_witnessRaw, map_sub] at h0
  have hval : (detHom (mkElem.{u} (invSeq.{u}.comp π.hom.hom) (invSqSeq.{u}.comp π.hom.hom)) :
      RTop.{u}).down -
      (detHom (mkElem.{u} (invSqSeq.{u}.comp π.hom.hom) (invSeq.{u}.comp π.hom.hom)) :
        RTop.{u}).down = 0 :=
    congr_arg ULift.down h0
  have hdet_mk : ∀ f g : C(T, RTop.{u}),
      (detHom (mkElem.{u} f g) : RTop.{u}).down =
        (f t₁).down * (g t₂).down - (f t₂).down * (g t₁).down := fun f g =>
    congr_arg ULift.down
      (ModuleCat.MonoidalCategory.tensorLift_tmul detFn _ _ _ _ (toMObj.{u} f) (toMObj.{u} g))
  have ht₁' : π.hom.hom t₁ = ULift.up (k₁ : OnePoint ℕ) := ht₁
  have ht₂' : π.hom.hom t₂ = ULift.up (k₂ : OnePoint ℕ) := ht₂
  have he1 : (detHom (mkElem.{u} (invSeq.{u}.comp π.hom.hom) (invSqSeq.{u}.comp π.hom.hom)) :
      RTop.{u}).down =
      invBase (k₁ : OnePoint ℕ) * (invBase (k₂ : OnePoint ℕ) * invBase (k₂ : OnePoint ℕ)) -
        invBase (k₂ : OnePoint ℕ) * (invBase (k₁ : OnePoint ℕ) * invBase (k₁ : OnePoint ℕ)) := by
    rw [hdet_mk]
    simp [invSeq, invSqSeq, ContinuousMap.comp_apply, ht₁', ht₂']
  have he2 : (detHom (mkElem.{u} (invSqSeq.{u}.comp π.hom.hom) (invSeq.{u}.comp π.hom.hom)) :
      RTop.{u}).down =
      (invBase (k₁ : OnePoint ℕ) * invBase (k₁ : OnePoint ℕ)) * invBase (k₂ : OnePoint ℕ) -
        (invBase (k₂ : OnePoint ℕ) * invBase (k₂ : OnePoint ℕ)) * invBase (k₁ : OnePoint ℕ) := by
    rw [hdet_mk]
    simp [invSeq, invSqSeq, ContinuousMap.comp_apply, ht₁', ht₂']
  rw [he1, he2, invBase_coe, invBase_coe] at hval
  set c₁ : ℝ := (k₁ : ℝ) + 1
  set c₂ : ℝ := (k₂ : ℝ) + 1
  have hc₁ : c₁ ≠ 0 := by positivity
  have hc₂ : c₂ ≠ 0 := by positivity
  have hdiff : c₁ - c₂ ≠ 0 := by
    intro h
    apply hk
    have : (k₁ : ℝ) = (k₂ : ℝ) := by linarith
    exact Nat.cast_injective this
  have hcalc : (c₁⁻¹ * (c₂⁻¹ * c₂⁻¹) - c₂⁻¹ * (c₁⁻¹ * c₁⁻¹)) -
      (c₁⁻¹ * c₁⁻¹ * c₂⁻¹ - c₂⁻¹ * c₂⁻¹ * c₁⁻¹) =
      2 * (c₁ - c₂) / (c₁ ^ 2 * c₂ ^ 2) := by
    field_simp
    ring
  rw [hcalc, div_eq_zero_iff] at hval
  rcases hval with hnum | hden
  · apply hdiff; linarith
  · exact mul_ne_zero (pow_ne_zero 2 hc₁) (pow_ne_zero 2 hc₂) hden

/-- Pullback of `witnessRaw` along any point `PtCH ⟶ SeqCH` vanishes. -/
private lemma map_witnessRaw_point (p : PtCH.{u} ⟶ SeqCH.{u}) :
    Prr.{u}.map p.op witnessRaw.{u} = 0 := by
  rw [map_witnessRaw]
  rcases hs : (p PUnit.unit).down with _ | n
  · have hf : toMObj.{u} (invSeq.{u}.comp p.hom.hom) = 0 := by
      apply ContinuousMap.ext
      intro x
      cases x
      apply ULift.ext
      change invBase (p PUnit.unit).down = 0
      rw [hs]
      exact invBase_infty
    rw [sub_eq_zero, mkElem, mkElem, hf, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
  · let c : Rz.{u} := ULift.up ((n : ℤ) + 1)
    have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hf : toMObj.{u} (invSeq.{u}.comp p.hom.hom) =
        c • toMObj.{u} (invSqSeq.{u}.comp p.hom.hom) := by
      apply ContinuousMap.ext
      intro x
      cases x
      apply ULift.ext
      have hval_s : invBase (p PUnit.unit).down = ((n : ℝ) + 1)⁻¹ := by
        rw [hs]; exact invBase_coe n
      change invBase (p PUnit.unit).down =
        ((n : ℤ) + 1) • (invBase (p PUnit.unit).down * invBase (p PUnit.unit).down)
      rw [hval_s, zsmul_eq_mul]
      push_cast
      field_simp
    rw [sub_eq_zero, mkElem, mkElem, hf, TensorProduct.smul_tmul]

/-- The image of `witnessRaw` under concrete sheafification `Jcoh.toSheafify` is nonzero. -/
private lemma witness_sheafify_ne_zero :
    (Jcoh.{u}.toSheafify Prr.{u}).app (op SeqCH.{u}) witnessRaw.{u} ≠ 0 := by
  intro hzero
  have hinj := GrothendieckTopology.Plus.inj_of_sep (J := Jcoh.{u}) (Jcoh.{u}.plusObj Prr.{u})
    (fun X S x y hxy => GrothendieckTopology.Plus.sep (J := Jcoh.{u}) Prr.{u} S x y hxy)
    SeqCH.{u}
  have hplus : (Jcoh.{u}.toPlus Prr.{u}).app (op SeqCH.{u}) witnessRaw.{u} =
      (Jcoh.{u}.toPlus Prr.{u}).app (op SeqCH.{u}) 0 := by
    apply hinj
    have hfac : Jcoh.{u}.toPlus Prr.{u} ≫ Jcoh.{u}.toPlus (Jcoh.{u}.plusObj Prr.{u}) =
        Jcoh.{u}.toSheafify Prr.{u} :=
      (congr_arg (Jcoh.{u}.toPlus Prr.{u} ≫ ·) (Jcoh.{u}.plusMap_toPlus Prr.{u})).symm
    have hcomp := congr_arg (fun α => α.app (op SeqCH.{u}) witnessRaw.{u}) hfac
    dsimp at hcomp
    have hrhs : (Jcoh.{u}.toPlus (Jcoh.{u}.plusObj Prr.{u})).app (op SeqCH.{u})
        ((Jcoh.{u}.toPlus Prr.{u}).app (op SeqCH.{u}) 0) = 0 := by
      rw [map_zero, map_zero]
    exact (hcomp.trans hzero).trans hrhs.symm
  rw [GrothendieckTopology.Plus.toPlus_eq_mk, GrothendieckTopology.Plus.toPlus_eq_mk,
    GrothendieckTopology.Plus.eq_mk_iff_exists] at hplus
  rcases hplus with ⟨W, h1, h2, hmeq⟩
  have hkill : ∀ {T : CompHaus.{u}} (π : T ⟶ SeqCH.{u}), W.1.arrows π →
      Prr.{u}.map π.op witnessRaw.{u} = 0 := by
    intro T π hπ
    let arr : W.Arrow := ⟨T, π, hπ⟩
    have hstep := congr_arg (fun m => m arr) hmeq
    rw [Meq.refine_apply, Meq.refine_apply, Meq.mk_apply, Meq.mk_apply, map_zero] at hstep
    exact hstep
  have hmem : W.1 ∈ Jcoh.{u} SeqCH.{u} := W.2
  rw [coherentTopology.mem_sieves_iff_hasEffectiveEpiFamily] at hmem
  rcases hmem with ⟨α, hfin, Y, π, hepi, harrows⟩
  have : Finite α := hfin
  cases nonempty_fintype α
  have hsurj : ∀ b : SeqCH.{u}, ∃ (a : α) (x : Y a), π a x = b :=
    ((CompHaus.effectiveEpiFamily_tfae Y π).out 0 2).mp hepi
  let m : ℕ := Fintype.card α + 1
  choose idx pt hpt using fun k : Fin m => hsurj (ULift.up ((k : ℕ) : OnePoint ℕ))
  have hlt : Fintype.card α < Fintype.card (Fin m) := by simp [m]
  obtain ⟨k₁, k₂, hkne, hidx⟩ := Fintype.exists_ne_map_eq_of_card_lt idx hlt
  have hk_nat : (k₁ : ℕ) ≠ (k₂ : ℕ) := fun h => hkne (Fin.ext h)
  let a₀ : α := idx k₁
  let t₁ : Y a₀ := pt k₁
  have ht₁ : π a₀ t₁ = ULift.up ((k₁ : ℕ) : OnePoint ℕ) := hpt k₁
  obtain ⟨t₂, ht₂⟩ : ∃ t₂ : Y a₀, π a₀ t₂ = ULift.up ((k₂ : ℕ) : OnePoint ℕ) := by
    have : idx k₂ = a₀ := hidx.symm
    exact this ▸ ⟨pt k₂, hpt k₂⟩
  exact map_witnessRaw_ne_zero.{u} (π a₀) hk_nat ht₁ ht₂ (hkill (π a₀) (harrows a₀))

theorem not_main :
    ¬ (∀ (X Y : Type (u + 1)) [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
        [UCompactlyGeneratedSpace.{u} X] [TopologicalSpace Y] [AddCommGroup Y]
        [IsTopologicalAddGroup Y] [UCompactlyGeneratedSpace.{u} Y]
        [UCompactlyGeneratedSpace.{u} (X × Y)],
        Nonempty (condense.{u} (ProjTensor X Y) ≅
          condensedTensor.{u} (condense.{u} X) (condense.{u} Y))) := by
  intro hall
  have hseqR : SequentialSpace RTop.{u} :=
    Homeomorph.ulift.symm.isQuotientMap.sequentialSpace
  have hseqRR : SequentialSpace (RTop.{u} × RTop.{u}) :=
    (Homeomorph.prodCongr Homeomorph.ulift.symm Homeomorph.ulift.symm).isQuotientMap.sequentialSpace
  obtain ⟨iso⟩ := hall RTop.{u} RTop.{u}
  let sh : CondensedAb.{u} := condensedTensor.{u} (condense.{u} RTop.{u}) (condense.{u} RTop.{u})
  let η : Prr.{u} ⟶ sh.obj := CategoryTheory.toSheafify Jcoh.{u} Prr.{u}
  let uSh : sh.obj.obj (op SeqCH.{u}) := η.app (op SeqCH.{u}) witnessRaw.{u}
  have hu_ne : uSh ≠ 0 := by
    intro hu
    let liftHom : sh.obj ⟶ Jcoh.{u}.sheafify Prr.{u} :=
      CategoryTheory.sheafifyLift Jcoh.{u} (Jcoh.{u}.toSheafify Prr.{u})
        (GrothendieckTopology.Plus.isSheaf_plus_plus Jcoh.{u} Prr.{u})
    have hfac : η ≫ liftHom = Jcoh.{u}.toSheafify Prr.{u} :=
      CategoryTheory.toSheafify_sheafifyLift Jcoh.{u} _ _
    have hkill : (Jcoh.{u}.toSheafify Prr.{u}).app (op SeqCH.{u}) witnessRaw.{u} = 0 := by
      rw [← hfac, NatTrans.comp_app, ConcreteCategory.comp_apply]
      change liftHom.app (op SeqCH.{u}) uSh = 0
      rw [hu, map_zero]
    exact witness_sheafify_ne_zero.{u} hkill
  let ct : CondensedAb.{u} := condense.{u} (ProjTensor RTop.{u} RTop.{u})
  let v : ct.obj.obj (op SeqCH.{u}) := iso.inv.hom.app (op SeqCH.{u}) uSh
  have hv_ne : v ≠ 0 := by
    intro hv
    apply hu_ne
    have h1 : iso.hom.hom.app (op SeqCH.{u}) v = 0 := by
      rw [hv, map_zero]
    have h2 : iso.hom.hom.app (op SeqCH.{u}) v = uSh :=
      congr_arg (fun f : sh ⟶ sh => f.hom.app (op SeqCH.{u}) uSh) iso.inv_hom_id
    exact h2.symm.trans h1
  have hv_zero : v = 0 := by
    apply ContinuousMap.ext
    intro s₀
    let p : PtCH.{u} ⟶ SeqCH.{u} := PtCH.{u}.const s₀
    have hp_sh : sh.obj.map p.op uSh = 0 := by
      have hnat := NatTrans.naturality_apply η p.op witnessRaw.{u}
      change sh.obj.map p.op (η.app (op SeqCH.{u}) witnessRaw.{u}) = 0
      rw [← hnat, map_witnessRaw_point.{u} p, map_zero]
    have hnat_iso := NatTrans.naturality_apply iso.inv.hom p.op uSh
    rw [hp_sh, map_zero] at hnat_iso
    have hcb : (ct.obj.map p.op v : C(PtCH.{u}, ProjTensor RTop.{u} RTop.{u})) = 0 := hnat_iso.symm
    exact congr_arg (fun g : C(PtCH.{u}, ProjTensor RTop.{u} RTop.{u}) => g PUnit.unit) hcb
  exact hv_ne hv_zero

end Mathoverflow492494

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492494.main) :=
  Mathoverflow492494.not_main
