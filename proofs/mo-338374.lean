import OMAStatements.S_mo_338374

-- Credit: @Oceanswave

/-!
# Semidirect products of finite simple groups vs. split composition series (MathOverflow 338374)

We show `Generated G ↔ HasSplitSeries G` for every `G : GrpCat.{0}`:
- `HasSplitSeries G → Generated G` follows by induction on `HasSplitSeries`: a split
  extension `(p : G →* S, s : S →* G)` with `p ∘ s = id` decomposes as
  `p.ker ⋊[conjAction p s] S ≃* G`.
- `Generated G → HasSplitSeries G` reduces to closure of `HasSplitSeries` under
  semidirect products `H ⋊[φ] K`, proved by induction on `HasSplitSeries K`:
  for a simple `K`, peel off `rightHom`; for an isomorphism `e : K' ≃* K`, pull back
  `φ` along `e`; for a peeled simple quotient `(p : K →* S, s : S →* K)`, peel off
  `p.comp rightHom` with section `inr.comp s`, whose kernel is canonically isomorphic
  to `H ⋊[φ.comp p.ker.subtype] p.ker`.
-/

namespace OMA.P_mo_338374

open OMA.S_mo_338374

private def conjAut {G S : Type} [Group G] [Group S]
    (p : G →* S) (s : S →* G) (x : S) : MulAut p.ker where
  toFun n := ⟨s x * n.1 * (s x)⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp n.2, mul_one,
      mul_inv_cancel]⟩
  invFun n := ⟨(s x)⁻¹ * n.1 * s x, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp n.2, mul_one,
      inv_mul_cancel]⟩
  left_inv n := Subtype.ext (by show (s x)⁻¹ * (s x * n.1 * (s x)⁻¹) * s x = n.1; group)
  right_inv n := Subtype.ext (by show s x * ((s x)⁻¹ * n.1 * s x) * (s x)⁻¹ = n.1; group)
  map_mul' m n := Subtype.ext (by
    show s x * (m.1 * n.1) * (s x)⁻¹ = (s x * m.1 * (s x)⁻¹) * (s x * n.1 * (s x)⁻¹)
    group)

private def conjAction {G S : Type} [Group G] [Group S]
    (p : G →* S) (s : S →* G) : S →* MulAut p.ker where
  toFun := conjAut p s
  map_one' := MulEquiv.ext fun n => Subtype.ext (by
    show s 1 * n.1 * (s 1)⁻¹ = n.1
    rw [map_one]
    group)
  map_mul' x y := MulEquiv.ext fun n => Subtype.ext (by
    show s (x * y) * n.1 * (s (x * y))⁻¹ = s x * (s y * n.1 * (s y)⁻¹) * (s x)⁻¹
    rw [map_mul, mul_inv_rev]
    group)

private def splitEquiv {G S : Type} [Group G] [Group S]
    (p : G →* S) (s : S →* G) (hr : Function.RightInverse s p) :
    (p.ker ⋊[conjAction p s] S) ≃* G where
  toFun x := x.left.1 * s x.right
  invFun g := ⟨⟨g * (s (p g))⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hr (p g), mul_inv_cancel]⟩, p g⟩
  left_inv x := by
    rcases x with ⟨⟨n, hn⟩, y⟩
    have hp : p (n * s y) = y := by
      rw [map_mul, MonoidHom.mem_ker.mp hn, one_mul, hr y]
    refine SemidirectProduct.ext (Subtype.ext ?_) hp
    show (n * s y) * (s (p (n * s y)))⁻¹ = n
    rw [hp]
    group
  right_inv g := by
    show (g * (s (p g))⁻¹) * s (p g) = g
    group
  map_mul' x y := by
    rcases x with ⟨⟨n₁, hn₁⟩, k₁⟩
    rcases y with ⟨⟨n₂, hn₂⟩, k₂⟩
    show (n₁ * (s k₁ * n₂ * (s k₁)⁻¹)) * s (k₁ * k₂) = (n₁ * s k₁) * (n₂ * s k₂)
    rw [map_mul]
    group

private def rightHomKerEquiv {H K : Type} [Group H] [Group K] (φ : K →* MulAut H) :
    H ≃* (SemidirectProduct.rightHom (φ := φ)).ker where
  toFun h := ⟨⟨h, 1⟩, rfl⟩
  invFun x := x.1.left
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨⟨h, k⟩, hk⟩
    have hk1 : k = 1 := hk
    subst hk1
    rfl
  map_mul' h₁ h₂ := Subtype.ext (SemidirectProduct.ext
    (by show h₁ * h₂ = h₁ * φ 1 h₂; rw [map_one]; rfl)
    (by show (1 : K) = 1 * 1; rw [one_mul]))

private def semidirectEquivRight {H K' K : Type} [Group H] [Group K'] [Group K]
    (φ : K →* MulAut H) (e : K' ≃* K) :
    (H ⋊[φ.comp e.toMonoidHom] K') ≃* (H ⋊[φ] K) where
  toFun x := ⟨x.left, e x.right⟩
  invFun y := ⟨y.left, e.symm y.right⟩
  left_inv := fun ⟨_, k'⟩ => SemidirectProduct.ext rfl (e.symm_apply_apply k')
  right_inv := fun ⟨_, k⟩ => SemidirectProduct.ext rfl (e.apply_symm_apply k)
  map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ => SemidirectProduct.ext rfl (map_mul e _ _)

private def compRightHomKerEquiv {H K S : Type} [Group H] [Group K] [Group S]
    (φ : K →* MulAut H) (p : K →* S) :
    (H ⋊[φ.comp p.ker.subtype] p.ker) ≃*
      (p.comp (SemidirectProduct.rightHom (φ := φ))).ker where
  toFun x := ⟨⟨x.left, x.right.1⟩, x.right.2⟩
  invFun y := ⟨y.1.left, ⟨y.1.right, y.2⟩⟩
  left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  map_mul' := fun ⟨_, ⟨_, _⟩⟩ ⟨_, ⟨_, _⟩⟩ => rfl

private lemma hasSplitSeries_to_generated {G : GrpCat.{0}} (h : HasSplitSeries G) :
    Generated G := by
  induction h with
  | simple G hfin hsimp => exact Generated.simple G hfin hsimp
  | iso e _ ih => exact Generated.iso e ih
  | peel p s hr hfin hsimp _ ih =>
    exact Generated.iso (splitEquiv p s hr)
      (Generated.semidirect (conjAction p s) ih (Generated.simple _ hfin hsimp))

private lemma hasSplitSeries_semidirect {K : GrpCat.{0}} (hK : HasSplitSeries K) :
    ∀ (H : GrpCat.{0}), HasSplitSeries H → ∀ (φ : K →* MulAut H),
      HasSplitSeries (GrpCat.of (H ⋊[φ] K)) := by
  induction hK with
  | simple K hfin hsimp =>
    intro H hH φ
    exact HasSplitSeries.peel (SemidirectProduct.rightHom (φ := φ))
      (SemidirectProduct.inr (φ := φ)) SemidirectProduct.rightHom_inr hfin hsimp
      (HasSplitSeries.iso (rightHomKerEquiv φ) hH)
  | iso e _ ih =>
    intro H hH φ
    exact HasSplitSeries.iso (semidirectEquivRight φ e)
      (ih H hH (φ.comp e.toMonoidHom))
  | peel p s hr hfin hsimp _ ih =>
    intro H hH φ
    have hright : Function.RightInverse
        ((SemidirectProduct.inr (φ := φ)).comp s)
        (p.comp (SemidirectProduct.rightHom (φ := φ))) := fun x => by
      show p (SemidirectProduct.rightHom (SemidirectProduct.inr (s x))) = x
      rw [SemidirectProduct.rightHom_inr, hr x]
    exact HasSplitSeries.peel (p.comp (SemidirectProduct.rightHom (φ := φ)))
      ((SemidirectProduct.inr (φ := φ)).comp s) hright hfin hsimp
      (HasSplitSeries.iso (compRightHomKerEquiv φ p) (ih H hH (φ.comp p.ker.subtype)))

private lemma generated_to_hasSplitSeries {G : GrpCat.{0}} (h : Generated G) :
    HasSplitSeries G := by
  induction h with
  | simple G hfin hsimp => exact HasSplitSeries.simple G hfin hsimp
  | iso e _ ih => exact HasSplitSeries.iso e ih
  | semidirect φ _ _ ihH ihK => exact hasSplitSeries_semidirect ihK _ ihH φ

end OMA.P_mo_338374

theorem OMA.solution : type_of% @OMA.S_mo_338374.main :=
  fun _ => ⟨OMA.P_mo_338374.generated_to_hasSplitSeries,
    OMA.P_mo_338374.hasSplitSeries_to_generated⟩
