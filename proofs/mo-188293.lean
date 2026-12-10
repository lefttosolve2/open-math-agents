import OMAStatements.S_mo_188293
import Mathlib.Tactic.Module

/- Crux. For every type V with instances LieRing V and LieAlgebra ℚ V,
   for every δ : V →ₗ[ℚ] V ⊗[ℚ] V and every f : V →ₗ[ℚ] V,
   if coJacobiMap δ δ = 0 then dCoCE12 δ (dCoCE11 δ f) = 0. -/

open OMA.S_mo_188293
open scoped TensorProduct

namespace OMA.Mo188293

section General

variable {V : Type} [LieRing V] [LieAlgebra ℚ V]

private noncomputable def tensorAction (f : V →ₗ[ℚ] V) :
    V ⊗[ℚ] V →ₗ[ℚ] V ⊗[ℚ] V :=
  f.rTensor V + f.lTensor V

private noncomputable def tripleAction (f : V →ₗ[ℚ] V) :
    (V ⊗[ℚ] V) ⊗[ℚ] V →ₗ[ℚ] (V ⊗[ℚ] V) ⊗[ℚ] V :=
  (tensorAction f).rTensor V + f.lTensor (V ⊗[ℚ] V)

private noncomputable def cyclicSum :
    (V ⊗[ℚ] V) ⊗[ℚ] V →ₗ[ℚ] (V ⊗[ℚ] V) ⊗[ℚ] V :=
  LinearMap.id + tensorCyc + tensorCyc.comp tensorCyc

private theorem action_tmul (f : V →ₗ[ℚ] V) (x y : V) :
    tensorAction f (x ⊗ₜ[ℚ] y) = f x ⊗ₜ[ℚ] y + x ⊗ₜ[ℚ] f y := by
  simp [tensorAction]

private theorem action_swap (f : V →ₗ[ℚ] V) (t : V ⊗[ℚ] V) :
    tensorSwap (tensorAction f t) = tensorAction f (tensorSwap t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [action_tmul, tensorSwap, add_comm]
  | add a b ha hb => simp [ha, hb]

private theorem cyc_tmul (x y z : V) :
    tensorCyc ((x ⊗ₜ[ℚ] y) ⊗ₜ[ℚ] z) = (y ⊗ₜ[ℚ] z) ⊗ₜ[ℚ] x := by
  simp [tensorCyc]

private theorem triple_tmul (f : V →ₗ[ℚ] V) (x y z : V) :
    tripleAction f ((x ⊗ₜ[ℚ] y) ⊗ₜ[ℚ] z) =
      (f x ⊗ₜ[ℚ] y) ⊗ₜ[ℚ] z + (x ⊗ₜ[ℚ] f y) ⊗ₜ[ℚ] z +
        (x ⊗ₜ[ℚ] y) ⊗ₜ[ℚ] f z := by
  simp [tripleAction, action_tmul, TensorProduct.add_tmul]

private theorem action_cycle (f : V →ₗ[ℚ] V) (t : (V ⊗[ℚ] V) ⊗[ℚ] V) :
    tensorCyc (tripleAction f t) = tripleAction f (tensorCyc t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a z =>
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [triple_tmul, map_add, cyc_tmul]
      abel
    | add a b ha hb => simp [TensorProduct.add_tmul, ha, hb]
  | add a b ha hb => simp [ha, hb]

private theorem action_cyclicSum (f : V →ₗ[ℚ] V) (t : (V ⊗[ℚ] V) ⊗[ℚ] V) :
    cyclicSum (tripleAction f t) = tripleAction f (cyclicSum t) := by
  simp [cyclicSum, action_cycle]

private theorem coJacobi_variation
    (δ : V →ₗ[ℚ] V ⊗[ℚ] V) (f : V →ₗ[ℚ] V)
    (h : coJacobiMap δ δ = 0) : dCoCE12 δ (dCoCE11 δ f) = 0 := by
  have hd (t : V ⊗[ℚ] V) :
      (dCoCE11 δ f).rTensor V t + tripleAction f (δ.rTensor V t) =
        δ.rTensor V (tensorAction f t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp [tripleAction, action_tmul, dCoCE11, tensorAction, TensorProduct.add_tmul,
        TensorProduct.sub_tmul]
      abel
    | add a b ha hb =>
      simp only [map_add]
      rw [show ∀ (a b c d : (V ⊗[ℚ] V) ⊗[ℚ] V), a + b + (c + d) = a + c + (b + d)
        from fun a b c d => by abel, ha, hb]
  apply LinearMap.ext
  intro x
  change cyclicSum (δ.rTensor V (dCoCE11 δ f x)) +
    cyclicSum ((dCoCE11 δ f).rTensor V (δ x)) = 0
  change cyclicSum (δ.rTensor V (δ (f x) - tensorAction f (δ x))) + _ = 0
  rw [← map_add, map_sub, ← hd (δ x)]
  rw [show ∀ (a b c : (V ⊗[ℚ] V) ⊗[ℚ] V), a - (b + c) + b = a - c
    from fun a b c => by abel, map_sub, action_cyclicSum]
  have hz (y : V) : cyclicSum (δ.rTensor V (δ y)) = 0 :=
    LinearMap.congr_fun h y
  simp [hz]

private theorem dCE11_apply (f : V →ₗ[ℚ] V) (x y : V) :
    dCE11 f x y = ⁅f x, y⁆ + ⁅x, f y⁆ - f ⁅x, y⁆ := rfl

private theorem bracketMap_apply (x y : V) : lieBracketMap V x y = ⁅x, y⁆ := rfl

private theorem skew_add (x y : V) : ⁅x, y⁆ + ⁅y, x⁆ = 0 :=
  add_eq_zero_iff_eq_neg.mpr (lie_skew x y).symm

private theorem dCE_squared (f : V →ₗ[ℚ] V) (x y z : V) :
    dCE21 (dCE11 f) x y z = 0 := by
  calc
    _ = (⁅f x, ⁅y, z⁆⁆ + ⁅y, ⁅z, f x⁆⁆ + ⁅z, ⁅f x, y⁆⁆) +
        (⁅x, ⁅f y, z⁆⁆ + ⁅f y, ⁅z, x⁆⁆ + ⁅z, ⁅x, f y⁆⁆) +
        (⁅x, ⁅y, f z⁆⁆ + ⁅y, ⁅f z, x⁆⁆ + ⁅f z, ⁅x, y⁆⁆) -
        f (⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆) := by
      simp only [dCE21, dCE11_apply, lie_add, lie_sub, map_add]
      abel
    _ = 0 := by simp only [lie_jacobi, add_zero, map_zero, sub_zero]

private theorem ad_tmul (μ : V →ₗ[ℚ] V →ₗ[ℚ] V) (x u v : V) :
    ad2 μ x (u ⊗ₜ[ℚ] v) = μ x u ⊗ₜ[ℚ] v + u ⊗ₜ[ℚ] μ x v :=
  action_tmul (μ x) u v

private theorem ad_variation (f : V →ₗ[ℚ] V) (x : V) (t : V ⊗[ℚ] V) :
    ad2 (dCE11 f) x t = ad2 (lieBracketMap V) (f x) t +
      ad2 (lieBracketMap V) x (tensorAction f t) -
      tensorAction f (ad2 (lieBracketMap V) x t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    simp only [ad_tmul, action_tmul, dCE11_apply, bracketMap_apply, map_add, map_sub,
      TensorProduct.add_tmul, TensorProduct.sub_tmul, TensorProduct.tmul_add,
      TensorProduct.tmul_sub]
    abel
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    abel

private theorem mixed_squared
    (δ : V →ₗ[ℚ] V ⊗[ℚ] V) (f : V →ₗ[ℚ] V) (h : IsLieBialgebra δ) (x y : V) :
    dCoCE21 δ (dCE11 f) x y + dCE12 (dCoCE11 δ f) x y = 0 := by
  have dc (v : V) : dCoCE11 δ f v = δ (f v) - tensorAction f (δ v) := rfl
  simp only [dCoCE21, dCE12, dCE11_apply, dc, ad_variation,
    map_add, map_sub]
  rw [h.2.2 (f x) y, h.2.2 x (f y), h.2.2 x y, map_sub]
  abel

private theorem coboundary_cocycle
    (δ : V →ₗ[ℚ] V ⊗[ℚ] V) (h : IsLieBialgebra δ) (f : V →ₗ[ℚ] V) :
    IsDef2Cocycle δ (dCE11 f) (dCoCE11 δ f) := by
  refine ⟨?_, ?_, dCE_squared f, mixed_squared δ f h, coJacobi_variation δ f h.2.1⟩
  · intro x
    simp only [dCE11_apply, skew_add, lie_self, map_zero, sub_zero]
  · intro x
    change tensorSwap (δ (f x) - tensorAction f (δ x)) = -(δ (f x) - tensorAction f (δ x))
    rw [map_sub, action_swap, h.1 (f x), h.1 x, map_neg]
    abel

end General

section Orders

variable {V : Type} [LieRing V] [LieAlgebra ℚ V]

private theorem ad_zero_left (μ : V →ₗ[ℚ] V →ₗ[ℚ] V) (t : V ⊗[ℚ] V) :
    ad2 μ 0 t = 0 := by
  rw [ad2, map_zero, LinearMap.rTensor_zero, LinearMap.lTensor_zero, add_zero]
  rfl

private def jacobiSum (x y z : V) : V :=
  ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆

private theorem jacobiSum_zero (x y z : V) : jacobiSum x y z = 0 := lie_jacobi x y z

private theorem base_compat (δ : V →ₗ[ℚ] V ⊗[ℚ] V) (h : IsLieBialgebra δ) (x y : V) :
    dCE12 δ x y = 0 := by
  rw [dCE12, h.2.2 x y]
  abel

private theorem first_order_iff
    (δ : V →ₗ[ℚ] V ⊗[ℚ] V) (h : IsLieBialgebra δ)
    (μ₁ : V →ₗ[ℚ] V →ₗ[ℚ] V) (δ₁ : V →ₗ[ℚ] V ⊗[ℚ] V) :
    IsFirstOrderDeformation δ μ₁ δ₁ ↔ IsDef2Cocycle δ μ₁ δ₁ := by
  constructor
  · rintro ⟨halt, hjac, hsk, hco, hcompat⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x
      simpa only [dualBracket, lie_zero, zero_lie, zero_add, Prod.snd_zero]
        using congrArg Prod.snd (halt (x, 0))
    · intro x
      simpa only [dualCobracket, map_zero, zero_add] using congrArg Prod.snd (hsk (x, 0))
    · intro x y z
      calc
        _ = ((dualBracket μ₁ (x, 0) (dualBracket μ₁ (y, 0) (z, 0))) +
            dualBracket μ₁ (y, 0) (dualBracket μ₁ (z, 0) (x, 0)) +
            dualBracket μ₁ (z, 0) (dualBracket μ₁ (x, 0) (y, 0))).2 := by
          simp only [dCE21, dualBracket, Prod.snd_add, lie_zero, zero_lie, zero_add]
          abel
        _ = 0 := congrArg Prod.snd (hjac (x, 0) (y, 0) (z, 0))
    · intro x y
      have he := sub_eq_zero.mpr (congrArg Prod.snd (hcompat (x, 0) (y, 0)))
      simp only [dualCobracket, dualBracket, dualAd2, Prod.snd_sub, lie_zero, zero_lie,
        zero_add, add_zero, map_zero, ad_zero_left] at he
      convert he using 1
      simp only [dCoCE21, dCE12]
      abel
    · apply LinearMap.ext
      intro x
      simpa only [map_zero, zero_add, Prod.snd_zero, dCoCE12, LinearMap.add_apply,
        LinearMap.zero_apply] using congrArg Prod.snd (hco (x, 0))
  · rintro ⟨halt, hsk, hjac, hcompat, hco⟩
    have hz (x : V) : coJacobiMap δ δ x = 0 := LinearMap.congr_fun h.2.1 x
    have hz₁ (x : V) : coJacobiMap δ δ₁ x + coJacobiMap δ₁ δ x = 0 :=
      LinearMap.congr_fun hco x
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x
      refine Prod.ext (lie_self _) ?_
      change ⁅x.1, x.2⁆ + ⁅x.2, x.1⁆ + μ₁ x.1 x.1 = 0
      simp only [skew_add, halt, add_zero]
    · intro x y z
      refine Prod.ext (lie_jacobi _ _ _) ?_
      change (_ : V) = 0
      calc
        _ = jacobiSum x.2 y.1 z.1 + jacobiSum x.1 y.2 z.1 + jacobiSum x.1 y.1 z.2 +
            dCE21 μ₁ x.1 y.1 z.1 := by
          simp only [dualBracket, Prod.snd_add, jacobiSum, dCE21, lie_add]
          abel
        _ = 0 := by simp only [jacobiSum_zero, hjac, add_zero]
    · intro x
      refine Prod.ext (h.1 _) ?_
      change tensorSwap (δ x.2 + δ₁ x.1) = -(δ x.2 + δ₁ x.1)
      simp only [map_add, h.1, hsk, neg_add_rev, add_comm]
    · intro x
      refine Prod.ext (hz _) ?_
      change coJacobiMap δ δ x.2 + coJacobiMap δ δ₁ x.1 + coJacobiMap δ₁ δ x.1 = 0
      rw [hz, zero_add, hz₁]
    · intro x y
      refine Prod.ext (h.2.2 _ _) (sub_eq_zero.mp ?_)
      change (_ : V ⊗[ℚ] V) = 0
      calc
        _ = dCE12 δ x.1 y.2 + dCE12 δ x.2 y.1 +
            (dCoCE21 δ μ₁ x.1 y.1 + dCE12 δ₁ x.1 y.1) := by
          simp only [dualCobracket, dualBracket, dualAd2, Prod.snd_sub, dCE12, dCoCE21,
            map_add]
          abel
        _ = 0 := by simp only [base_compat δ h, hcompat, add_zero]

private theorem gauge_iff
    (δ : V →ₗ[ℚ] V ⊗[ℚ] V)
    (μ₁ μ₁' : V →ₗ[ℚ] V →ₗ[ℚ] V) (δ₁ δ₁' : V →ₗ[ℚ] V ⊗[ℚ] V) :
    AreGaugeEquivalent δ μ₁ μ₁' δ₁ δ₁' ↔
      IsDef2Coboundary δ (μ₁' - μ₁) (δ₁' - δ₁) := by
  constructor
  · rintro ⟨f, hb, hc⟩
    refine ⟨-f, ?_, ?_⟩
    · apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      have he := congrArg Prod.snd (hb (x, 0) (y, 0))
      simp only [dualBracket, lie_zero, zero_lie, zero_add, Prod.snd] at he
      change μ₁' x y - μ₁ x y = ⁅(-f) x, y⁆ + ⁅x, (-f) y⁆ - (-f) ⁅x, y⁆
      simp only [LinearMap.neg_apply, neg_lie, lie_neg]
      rw [eq_sub_of_add_eq (show μ₁' x y + (⁅x, f y⁆ + ⁅f x, y⁆) =
          μ₁ x y + f ⁅x, y⁆ by rw [he]; abel)]
      abel
    · apply LinearMap.ext
      intro x
      have he := congrArg Prod.snd (hc (x, 0))
      simp only [dualCobracket, map_zero, zero_add, Prod.snd] at he
      simp only [LinearMap.sub_apply, dCoCE11, LinearMap.comp_apply, LinearMap.neg_apply,
        LinearMap.rTensor_neg, LinearMap.lTensor_neg, map_neg, LinearMap.add_apply]
      rw [eq_sub_of_add_eq (show δ₁' x + δ (f x) =
          δ₁ x + (f.rTensor V + f.lTensor V) (δ x) by rw [he]; abel)]
      simp only [LinearMap.add_apply]
      abel
  · rintro ⟨f, hb, hc⟩
    refine ⟨-f, ?_, ?_⟩
    · intro x y
      have he := LinearMap.congr_fun (LinearMap.congr_fun hb x.1) y.1
      change μ₁' x.1 y.1 - μ₁ x.1 y.1 =
        ⁅f x.1, y.1⁆ + ⁅x.1, f y.1⁆ - f ⁅x.1, y.1⁆ at he
      have he' := (sub_eq_iff_eq_add.mp he)
      refine Prod.ext rfl ?_
      simp only [dualBracket, LinearMap.neg_apply, lie_add, add_lie, neg_lie, lie_neg]
      rw [he']
      abel
    · intro x
      have he := LinearMap.congr_fun hc x.1
      simp only [LinearMap.sub_apply, dCoCE11, LinearMap.comp_apply] at he
      have he' := (sub_eq_iff_eq_add.mp he)
      refine Prod.ext rfl ?_
      simp only [dualCobracket, LinearMap.neg_apply, LinearMap.rTensor_neg,
        LinearMap.lTensor_neg, LinearMap.add_apply, map_add, map_neg]
      rw [he']
      simp only [LinearMap.add_apply]
      abel

private theorem alternating_swap (μ : V →ₗ[ℚ] V →ₗ[ℚ] V)
    (h : ∀ x, μ x x = 0) (x y : V) : μ x y + μ y x = 0 := by
  simpa only [map_add, LinearMap.add_apply, h, zero_add, add_zero] using h (y + x)

private def low {A : Type} (x : A × A × A) : A × A := (x.1, x.2.1)

private theorem triple_ext {A : Type} {x y : A × A × A}
    (h : low x = low y) (hh : x.2.2 = y.2.2) : x = y :=
  Prod.ext (congrArg (fun p : A × A => p.1) h) (Prod.ext (congrArg Prod.snd h) hh)

private theorem second_order_iff
    (δ : V →ₗ[ℚ] V ⊗[ℚ] V) (h : IsLieBialgebra δ)
    (μ₁ μ₂ : V →ₗ[ℚ] V →ₗ[ℚ] V) (δ₁ δ₂ : V →ₗ[ℚ] V ⊗[ℚ] V) :
    IsSecondOrderDeformation δ μ₁ μ₂ δ₁ δ₂ ↔
      IsDef2Cocycle δ μ₁ δ₁ ∧
      (∀ x : V, μ₂ x x = 0) ∧
      (∀ x : V, tensorSwap (δ₂ x) = -δ₂ x) ∧
      (∀ x y z : V, dCE21 μ₂ x y z = -obs31 μ₁ x y z) ∧
      (∀ x y : V, dCoCE21 δ μ₂ x y + dCE12 δ₂ x y = -obs22 μ₁ δ₁ x y) ∧
      (dCoCE12 δ δ₂ = -obs13 δ₁) := by
  constructor
  · rintro ⟨halt, hjac, hsk, hco, hcompat⟩
    have hfirst : IsFirstOrderDeformation δ μ₁ δ₁ := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x
        exact congrArg low (halt (x.1, x.2, 0))
      · intro x y z
        exact congrArg low (hjac (x.1, x.2, 0) (y.1, y.2, 0) (z.1, z.2, 0))
      · intro x
        exact congrArg low (hsk (x.1, x.2, 0))
      · intro x
        exact congrArg low (hco (x.1, x.2, 0))
      · intro x y
        exact congrArg low (hcompat (x.1, x.2, 0) (y.1, y.2, 0))
    refine ⟨(first_order_iff δ h μ₁ δ₁).mp hfirst, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      simpa only [trunc3Bracket, lie_zero, zero_lie, zero_add, map_zero,
        LinearMap.zero_apply, Prod.snd_zero] using congrArg (fun t => t.2.2) (halt (x, 0, 0))
    · intro x
      simpa only [trunc3Cobracket, map_zero, zero_add] using
        congrArg (fun t => t.2.2) (hsk (x, 0, 0))
    · intro x y z
      apply eq_neg_iff_add_eq_zero.mpr
      have he := congrArg (fun t => t.2.2) (hjac (x, 0, 0) (y, 0, 0) (z, 0, 0))
      simp only [trunc3Bracket, Prod.snd_add, Prod.snd_zero, lie_zero, zero_lie, zero_add,
        map_zero, LinearMap.zero_apply] at he
      convert he using 1
      simp only [dCE21, obs31]
      abel
    · intro x y
      apply eq_neg_iff_add_eq_zero.mpr
      have he := sub_eq_zero.mpr (congrArg (fun t => t.2.2) (hcompat (x, 0, 0) (y, 0, 0)))
      simp only [trunc3Cobracket, trunc3Bracket, trunc3Ad2, Prod.snd_sub, lie_zero, zero_lie,
        zero_add, add_zero, map_zero, ad_zero_left, LinearMap.zero_apply] at he
      convert he using 1
      simp only [dCE12, dCoCE21, obs22]
      abel
    · apply LinearMap.ext
      intro x
      apply eq_neg_iff_add_eq_zero.mpr
      have he := congrArg (fun t => t.2.2) (hco (x, 0, 0))
      simp only [map_zero, zero_add, Prod.snd_zero] at he
      convert he using 1
      simp only [dCoCE12, obs13, LinearMap.add_apply, LinearMap.neg_apply]
      abel
  · rintro ⟨hc₁, halt₂, hsk₂, hjac₂, hcompat₂, hco₂⟩
    have hfirst := (first_order_iff δ h μ₁ δ₁).mpr hc₁
    obtain ⟨halt₁, hsk₁, hjac₁, hcompat₁, hco₁⟩ := hc₁
    have hz (x : V) : coJacobiMap δ δ x = 0 := LinearMap.congr_fun h.2.1 x
    have hz₁ (x : V) : coJacobiMap δ δ₁ x + coJacobiMap δ₁ δ x = 0 :=
      LinearMap.congr_fun hco₁ x
    have hz₂ (x : V) : coJacobiMap δ δ₂ x + coJacobiMap δ₂ δ x + coJacobiMap δ₁ δ₁ x = 0 :=
      eq_neg_iff_add_eq_zero.mp (LinearMap.congr_fun hco₂ x)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x
      refine triple_ext (hfirst.1 (low x)) ?_
      change ⁅x.1, x.2.2⁆ + ⁅x.2.1, x.2.1⁆ + ⁅x.2.2, x.1⁆ +
        μ₁ x.1 x.2.1 + μ₁ x.2.1 x.1 + μ₂ x.1 x.1 = 0
      rw [lie_self, add_zero, skew_add, zero_add, alternating_swap μ₁ halt₁,
        halt₂, add_zero]
    · intro x y z
      refine triple_ext (hfirst.2.1 (low x) (low y) (low z)) ?_
      change (_ : V) = 0
      calc
        _ = jacobiSum x.2.2 y.1 z.1 + jacobiSum x.1 y.2.2 z.1 +
            jacobiSum x.1 y.1 z.2.2 + jacobiSum x.2.1 y.2.1 z.1 +
            jacobiSum x.2.1 y.1 z.2.1 + jacobiSum x.1 y.2.1 z.2.1 +
            dCE21 μ₁ x.2.1 y.1 z.1 + dCE21 μ₁ x.1 y.2.1 z.1 +
            dCE21 μ₁ x.1 y.1 z.2.1 + (dCE21 μ₂ x.1 y.1 z.1 + obs31 μ₁ x.1 y.1 z.1) := by
          simp only [trunc3Bracket, Prod.snd_add, jacobiSum, dCE21, obs31, lie_add, map_add]
          abel
        _ = 0 := by
          simp only [jacobiSum_zero, hjac₁, hjac₂, add_zero, neg_add_cancel]
    · intro x
      refine triple_ext (hfirst.2.2.1 (low x)) ?_
      change tensorSwap (δ x.2.2 + δ₁ x.2.1 + δ₂ x.1) = -(δ x.2.2 + δ₁ x.2.1 + δ₂ x.1)
      simp only [map_add, h.1, hsk₁, hsk₂, neg_add_rev]
      abel
    · intro x
      refine triple_ext (hfirst.2.2.2.1 (low x)) ?_
      change (_ : (V ⊗[ℚ] V) ⊗[ℚ] V) = 0
      calc
        _ = coJacobiMap δ δ x.2.2 + (coJacobiMap δ δ₁ x.2.1 + coJacobiMap δ₁ δ x.2.1) +
            (coJacobiMap δ δ₂ x.1 + coJacobiMap δ₂ δ x.1 + coJacobiMap δ₁ δ₁ x.1) := by abel
        _ = 0 := by simp only [hz, hz₁, hz₂, add_zero]
    · intro x y
      refine triple_ext (hfirst.2.2.2.2 (low x) (low y)) (sub_eq_zero.mp ?_)
      change (_ : V ⊗[ℚ] V) = 0
      calc
        _ = dCE12 δ x.1 y.2.2 + dCE12 δ x.2.1 y.2.1 + dCE12 δ x.2.2 y.1 +
            (dCoCE21 δ μ₁ x.1 y.2.1 + dCE12 δ₁ x.1 y.2.1) +
            (dCoCE21 δ μ₁ x.2.1 y.1 + dCE12 δ₁ x.2.1 y.1) +
            (dCoCE21 δ μ₂ x.1 y.1 + dCE12 δ₂ x.1 y.1 + obs22 μ₁ δ₁ x.1 y.1) := by
          simp only [trunc3Cobracket, trunc3Bracket, trunc3Ad2, Prod.snd_sub, dCE12, dCoCE21,
            obs22, map_add]
          abel
        _ = 0 := by simp only [base_compat δ h, hcompat₁, hcompat₂, neg_add_cancel, add_zero]

end Orders

section Borel

private noncomputable def wedgeHE : Borel2 ⊗[ℚ] Borel2 :=
  borelH ⊗ₜ[ℚ] borelE - borelE ⊗ₜ[ℚ] borelH

private theorem borel_basis (x : Borel2) : x = x.h • borelH + x.e • borelE := by
  refine congrArg₂ Borel2.mk ?_ ?_
  · change x.h = x.h * 1 + x.e * 0
    ring
  · change x.e = x.h * 0 + x.e * 1
    ring

private theorem borel_bracket (x y : Borel2) :
    ⁅x, y⁆ = (x.h * y.e - y.h * x.e) • borelE := by
  refine congrArg₂ Borel2.mk ?_ ?_
  · change (0 : ℚ) = (x.h * y.e - y.h * x.e) * 0
    ring
  · change x.h * y.e - y.h * x.e = (x.h * y.e - y.h * x.e) * 1
    ring

private theorem bracket_H (x : Borel2) : ⁅x, borelH⁆ = (-x.e) • borelE := by
  rw [borel_bracket]
  congr 1
  change x.h * 0 - 1 * x.e = -x.e
  ring

private theorem bracket_E (x : Borel2) : ⁅x, borelE⁆ = x.h • borelE := by
  rw [borel_bracket]
  congr 1
  change x.h * 1 - 0 * x.e = x.h
  ring

private theorem H_bracket (x : Borel2) : ⁅borelH, x⁆ = x.e • borelE := by
  rw [← lie_skew, bracket_H, neg_smul, neg_neg]

private theorem bracket_HE : ⁅borelH, borelE⁆ = borelE := by
  rw [H_bracket]
  exact one_smul ℚ borelE

private theorem delta_apply (x : Borel2) : borelDelta x = x.e • wedgeHE := rfl

private theorem delta_H : borelDelta borelH = 0 := zero_smul ℚ wedgeHE

private theorem delta_E : borelDelta borelE = wedgeHE := one_smul ℚ wedgeHE

private theorem swap_tmul (x y : Borel2) :
    tensorSwap (x ⊗ₜ[ℚ] y) = y ⊗ₜ[ℚ] x := by
  simp [tensorSwap]

private theorem wedge_skew : tensorSwap wedgeHE = -wedgeHE := by
  simp only [wedgeHE, map_sub, swap_tmul, neg_sub]

private theorem wedge_cyclic :
    cyclicSum (wedgeHE ⊗ₜ[ℚ] borelH) = 0 := by
  simp only [wedgeHE, TensorProduct.sub_tmul, map_sub, cyclicSum, LinearMap.add_apply,
    LinearMap.id_apply, LinearMap.comp_apply, cyc_tmul]
  abel

private theorem borel_ad_wedge (x : Borel2) :
    ad2 (lieBracketMap Borel2) x wedgeHE = x.h • wedgeHE := by
  simp only [wedgeHE, map_sub, ad_tmul, bracketMap_apply, bracket_H, bracket_E,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_sub]
  module

private theorem borel_scaled (t : ℚ) : IsLieBialgebra (t • borelDelta) := by
  have δt (x : Borel2) : (t • borelDelta) x = (t * x.e) • wedgeHE :=
    smul_smul t x.e wedgeHE
  have δH : (t • borelDelta) borelH = 0 := by
    simp only [LinearMap.smul_apply, delta_H, smul_zero]
  have δE : (t • borelDelta) borelE = t • wedgeHE := by
    simp only [LinearMap.smul_apply, delta_E]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [δt, map_smul, wedge_skew, smul_neg]
  · apply LinearMap.ext
    intro x
    change cyclicSum (((t • borelDelta).rTensor Borel2) ((t • borelDelta) x)) = 0
    rw [δt, map_smul, map_smul]
    have hw : cyclicSum (((t • borelDelta).rTensor Borel2) wedgeHE) = 0 := by
      change cyclicSum (((t • borelDelta).rTensor Borel2)
        (borelH ⊗ₜ[ℚ] borelE - borelE ⊗ₜ[ℚ] borelH)) = 0
      simp only [map_sub, LinearMap.rTensor_tmul, δH, δE, TensorProduct.zero_tmul, zero_sub,
        map_neg, ← TensorProduct.smul_tmul', map_smul, wedge_cyclic, smul_zero, neg_zero]
    rw [hw, smul_zero]
  · intro x y
    conv_lhs => rw [borel_bracket, map_smul, δE]
    conv_rhs => simp only [δt, map_smul, borel_ad_wedge]
    module

private def hCoord : Borel2 →ₗ[ℚ] ℚ where
  toFun := Borel2.h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def eCoord : Borel2 →ₗ[ℚ] ℚ where
  toFun := Borel2.e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def wedgeCoord : Borel2 ⊗[ℚ] Borel2 →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).toLinearMap.comp (TensorProduct.map hCoord eCoord)

private theorem wedgeCoord_wedge : wedgeCoord wedgeHE = 1 := by
  simp only [wedgeCoord, wedgeHE, map_sub, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul]
  change (1 : ℚ) * 1 - 0 * 0 = 1
  ring

private theorem skew_tensor_span (t : Borel2 ⊗[ℚ] Borel2) (h : tensorSwap t = -t) :
    ∃ c : ℚ, t = c • wedgeHE := by
  have hspan (s : Borel2 ⊗[ℚ] Borel2) : ∃ c : ℚ, s - tensorSwap s = c • wedgeHE := by
    induction s using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul x y =>
      refine ⟨x.h * y.e - y.h * x.e, ?_⟩
      conv_lhs => rw [swap_tmul, borel_basis x, borel_basis y]
      simp only [wedgeHE, TensorProduct.add_tmul, TensorProduct.tmul_add,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_sub]
      module
    | add a b ha hb =>
      obtain ⟨ca, ha⟩ := ha
      obtain ⟨cb, hb⟩ := hb
      refine ⟨ca + cb, ?_⟩
      rw [map_add, add_smul, ← ha, ← hb]
      abel
  obtain ⟨c, hc⟩ := hspan t
  have ht : (2 : ℚ) • t = c • wedgeHE := by
    rw [← hc, h]
    module
  refine ⟨(1 / 2) * c, ?_⟩
  calc
    t = (1 / 2 : ℚ) • ((2 : ℚ) • t) := by rw [smul_smul]; norm_num
    _ = _ := by rw [ht, smul_smul]

private theorem action_wedge (f : Borel2 →ₗ[ℚ] Borel2) :
    tensorAction f wedgeHE = ((f borelH).h + (f borelE).e) • wedgeHE := by
  conv_lhs =>
    simp only [wedgeHE, map_sub, action_tmul]
    rw [borel_basis (f borelH), borel_basis (f borelE)]
  simp only [wedgeHE, TensorProduct.add_tmul, TensorProduct.tmul_add,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_sub]
  module

private theorem coboundary_H (f : Borel2 →ₗ[ℚ] Borel2) :
    dCoCE11 borelDelta f borelH = (f borelH).e • wedgeHE := by
  change borelDelta (f borelH) - tensorAction f (borelDelta borelH) = _
  rw [delta_H, map_zero, sub_zero, delta_apply]

private theorem coboundary_E (f : Borel2 →ₗ[ℚ] Borel2) :
    dCoCE11 borelDelta f borelE = -(f borelH).h • wedgeHE := by
  change borelDelta (f borelE) - tensorAction f (borelDelta borelE) = _
  rw [delta_E, action_wedge, delta_apply]
  module

private theorem coboundary_HE (f : Borel2 →ₗ[ℚ] Borel2) :
    dCE11 f borelH borelE = -(f borelE).h • borelH + (f borelH).h • borelE := by
  rw [dCE11_apply, bracket_HE, bracket_E, H_bracket]
  conv_lhs => arg 2; rw [borel_basis (f borelE)]
  module

private theorem borel_bialgebra : IsLieBialgebra borelDelta := by
  simpa only [one_smul] using borel_scaled 1

private theorem borel_cocycle : IsDef2Cocycle borelDelta 0 borelDelta := by
  refine ⟨?_, borel_bialgebra.1, ?_, ?_, ?_⟩
  · intro x
    simp
  · intro x y z
    simp [dCE21]
  · intro x y
    simpa only [dCoCE21, ad2, LinearMap.zero_apply, map_zero, LinearMap.rTensor_zero,
      LinearMap.lTensor_zero, add_zero, sub_zero, zero_add]
      using base_compat borelDelta borel_bialgebra x y
  · simp only [dCoCE12, borel_bialgebra.2.1, add_zero]

private theorem borel_nontrivial : ¬ IsDef2Coboundary borelDelta 0 borelDelta := by
  rintro ⟨f, hm, hd⟩
  have hz : dCE11 f borelH borelE = 0 :=
    (LinearMap.congr_fun (LinearMap.congr_fun hm borelH) borelE).symm
  rw [coboundary_HE] at hz
  have he := congrArg Borel2.e hz
  change (-(f borelE).h) * 0 + (f borelH).h * 1 = 0 at he
  have hf : (f borelH).h = 0 := by
    simpa only [mul_zero, zero_add, mul_one] using he
  have hδ := LinearMap.congr_fun hd borelE
  rw [delta_E, coboundary_E, hf, neg_zero, zero_smul] at hδ
  have h1 := congrArg wedgeCoord hδ
  rw [wedgeCoord_wedge, map_zero] at h1
  exact one_ne_zero h1

private def borelEnd (u v : Borel2) : Borel2 →ₗ[ℚ] Borel2 where
  toFun x := x.h • u + x.e • v
  map_add' x y := by
    change (x.h + y.h) • u + (x.e + y.e) • v =
      (x.h • u + x.e • v) + (y.h • u + y.e • v)
    module
  map_smul' c x := by
    change (c * x.h) • u + (c * x.e) • v = c • (x.h • u + x.e • v)
    module

private theorem borelEnd_H (u v : Borel2) : borelEnd u v borelH = u := by
  change (1 : ℚ) • u + (0 : ℚ) • v = u
  simp

private theorem borelEnd_E (u v : Borel2) : borelEnd u v borelE = v := by
  change (0 : ℚ) • u + (1 : ℚ) • v = v
  simp

private theorem borel_ext {W : Type} [AddCommMonoid W] [Module ℚ W]
    {f g : Borel2 →ₗ[ℚ] W} (hH : f borelH = g borelH) (hE : f borelE = g borelE) : f = g := by
  apply LinearMap.ext
  intro x
  calc
    f x = f (x.h • borelH + x.e • borelE) := congrArg f (borel_basis x)
    _ = g (x.h • borelH + x.e • borelE) := by simp only [map_add, map_smul, hH, hE]
    _ = g x := (congrArg g (borel_basis x)).symm

private theorem borel_normal_form
    (μ₁ : Borel2 →ₗ[ℚ] Borel2 →ₗ[ℚ] Borel2) (δ₁ : Borel2 →ₗ[ℚ] Borel2 ⊗[ℚ] Borel2)
    (hc : IsDef2Cocycle borelDelta μ₁ δ₁) :
    ∃ (c : ℚ) (f : Borel2 →ₗ[ℚ] Borel2),
      μ₁ = dCE11 f ∧ δ₁ = c • borelDelta + dCoCE11 borelDelta f := by
  obtain ⟨a, ha⟩ := skew_tensor_span (δ₁ borelH) (hc.2.1 borelH)
  obtain ⟨b, hb⟩ := skew_tensor_span (δ₁ borelE) (hc.2.1 borelE)
  let v := μ₁ borelH borelE
  let f := borelEnd ⟨v.e, a⟩ ⟨-v.h, 0⟩
  have hfH : f borelH = ⟨v.e, a⟩ := borelEnd_H _ _
  have hfE : f borelE = ⟨-v.h, 0⟩ := borelEnd_E _ _
  have hHE : μ₁ borelH borelE = dCE11 f borelH borelE := by
    rw [coboundary_HE, hfH, hfE]
    change v = - -v.h • borelH + v.e • borelE
    rw [neg_neg]
    exact borel_basis v
  have halt := (coboundary_cocycle borelDelta borel_bialgebra f).1
  refine ⟨b + v.e, f, ?_, ?_⟩
  · apply borel_ext
    · exact borel_ext ((hc.1 borelH).trans (halt borelH).symm) hHE
    · apply borel_ext
      · rw [eq_neg_iff_add_eq_zero.mpr (alternating_swap μ₁ hc.1 borelE borelH),
          eq_neg_iff_add_eq_zero.mpr (alternating_swap (dCE11 f) halt borelE borelH), hHE]
      · exact (hc.1 borelE).trans (halt borelE).symm
  · apply borel_ext
    · change δ₁ borelH = (b + v.e) • borelDelta borelH + dCoCE11 borelDelta f borelH
      rw [ha, delta_H, smul_zero, zero_add, coboundary_H, hfH]
    · change δ₁ borelE = (b + v.e) • borelDelta borelE + dCoCE11 borelDelta f borelE
      rw [hb, delta_E, coboundary_E, hfH]
      change b • wedgeHE = (b + v.e) • wedgeHE + (-v.e) • wedgeHE
      module

end Borel

end OMA.Mo188293

open OMA.Mo188293 in
theorem OMA.solution : type_of% @OMA.S_mo_188293.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ _ δ h f
    obtain hc := coboundary_cocycle δ h f
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2, hc⟩
  · intro V _ _ δ h
    exact ⟨first_order_iff δ h, gauge_iff δ⟩
  · intro V _ _ δ h
    exact second_order_iff δ h
  · refine ⟨borel_bialgebra, borel_cocycle, borel_nontrivial, ?_, ?_, ?_,
      borel_scaled, borel_normal_form⟩
    · intro x y z
      simp [obs31]
    · intro x y
      simp [obs22, ad2, LinearMap.rTensor_zero, LinearMap.lTensor_zero]
    · exact borel_bialgebra.2.1
