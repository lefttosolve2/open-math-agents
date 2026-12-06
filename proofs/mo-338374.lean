import OMAStatements.S_mo_338374

namespace OMA.P_mo_338374

open OMA.S_mo_338374

private def conjAction {G S : GrpCat.{0}} (p : G →* S) (s : S →* G) :
    S →* MulAut p.ker where
  toFun x :=
    { toFun := fun h => ⟨s x * h.1 * (s x)⁻¹, by
        rw [MonoidHom.mem_ker, map_mul, map_mul, MonoidHom.mem_ker.mp h.2, map_inv, mul_one,
          mul_inv_cancel]⟩
      invFun := fun h => ⟨(s x)⁻¹ * h.1 * s x, by
        rw [MonoidHom.mem_ker, map_mul, map_mul, MonoidHom.mem_ker.mp h.2, map_inv, mul_one,
          inv_mul_cancel]⟩
      left_inv := fun ⟨h, _⟩ => Subtype.ext (by group)
      right_inv := fun ⟨h, _⟩ => Subtype.ext (by group)
      map_mul' := fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext (by
        change s x * (a * b) * (s x)⁻¹ = (s x * a * (s x)⁻¹) * (s x * b * (s x)⁻¹)
        group) }
  map_one' := by
    ext ⟨h, _⟩
    simp
  map_mul' x y := by
    ext ⟨h, _⟩
    simp [map_mul]
    group

private def mulEquivOfSection {G S : GrpCat.{0}} (p : G →* S) (s : S →* G)
    (hs : Function.RightInverse s p) :
    G ≃* p.ker ⋊[conjAction p s] S where
  toFun g := ⟨⟨g * (s (p g))⁻¹, by simp [MonoidHom.mem_ker, hs (p g)]⟩, p g⟩
  invFun hk := hk.left.1 * s hk.right
  left_inv g := by simp
  right_inv hk := by
    rcases hk with ⟨⟨h, hh⟩, x⟩
    ext
    · dsimp
      rw [map_mul, MonoidHom.mem_ker.mp hh, one_mul, hs x]
      group
    · dsimp
      rw [map_mul, MonoidHom.mem_ker.mp hh, one_mul, hs x]
  map_mul' g₁ g₂ := by
    ext
    · change (g₁ * g₂) * (s (p (g₁ * g₂)))⁻¹ =
          (g₁ * (s (p g₁))⁻¹) * (s (p g₁) * (g₂ * (s (p g₂))⁻¹) * (s (p g₁))⁻¹)
      rw [map_mul, map_mul]
      group
    · change p (g₁ * g₂) = p g₁ * p g₂
      exact map_mul p g₁ g₂

private def semidirectIsoRight {H K₁ K₂ : GrpCat.{0}} (e : K₁ ≃* K₂)
    (φ₂ : K₂ →* MulAut H) :
    H ⋊[φ₂.comp e.toMonoidHom] K₁ ≃* H ⋊[φ₂] K₂ where
  toFun x := ⟨x.left, e x.right⟩
  invFun y := ⟨y.left, e.symm y.right⟩
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp
  map_mul' x y := by
    refine SemidirectProduct.ext ?_ ?_
    · change (x * y).left = x.left * φ₂ (e x.right) y.left
      rw [SemidirectProduct.mul_left]
      rfl
    · change e (x * y).right = e x.right * e y.right
      rw [SemidirectProduct.mul_right, map_mul]

private def semidirectInlIso {H K : GrpCat.{0}} (φ : K →* MulAut H) :
    H ≃* (SemidirectProduct.rightHom : H ⋊[φ] K →* K).ker where
  toFun h := ⟨SemidirectProduct.inl h, SemidirectProduct.rightHom_inl h⟩
  invFun x := x.1.left
  left_inv h := by simp
  right_inv x := by
    rcases x with ⟨⟨h, k⟩, hk⟩
    rw [MonoidHom.mem_ker] at hk
    dsimp at hk
    subst hk
    ext <;> rfl
  map_mul' a b := Subtype.ext (map_mul SemidirectProduct.inl a b)

private def semidirectKerIso {H K S : GrpCat.{0}} (φ : K →* MulAut H) (pK : K →* S) :
    H ⋊[φ.comp pK.ker.subtype] pK.ker ≃*
      (pK.comp (SemidirectProduct.rightHom : H ⋊[φ] K →* K)).ker where
  toFun x := ⟨⟨x.left, x.right.1⟩, MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp x.right.2)⟩
  invFun y := ⟨y.1.left, ⟨y.1.right, MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp y.2)⟩⟩
  left_inv x := by ext <;> rfl
  right_inv y := by ext <;> rfl
  map_mul' x y := by
    refine Subtype.ext (SemidirectProduct.ext ?_ ?_)
    · change (x * y).left = x.left * φ x.right.1 y.left
      rw [SemidirectProduct.mul_left]
      rfl
    · change (x * y).right.1 = x.right.1 * y.right.1
      rw [SemidirectProduct.mul_right]
      rfl

private lemma generated_of_hasSplitSeries {G : GrpCat.{0}} (h : HasSplitSeries G) :
    Generated G := by
  induction h with
  | simple G hfin hsimp => exact Generated.simple G hfin hsimp
  | iso e _ ih => exact Generated.iso e ih
  | peel p s hs hfin hsimp _ ih =>
    have hsemi : Generated (GrpCat.of (p.ker ⋊[conjAction p s] _)) :=
      Generated.semidirect (conjAction p s) ih (Generated.simple _ hfin hsimp)
    exact Generated.iso (mulEquivOfSection p s hs).symm hsemi

private lemma hasSplitSeries_semidirect {K : GrpCat.{0}} (hK : HasSplitSeries K) :
    ∀ {H : GrpCat.{0}}, HasSplitSeries H → ∀ (φ : K →* MulAut H),
      HasSplitSeries (GrpCat.of (H ⋊[φ] K)) := by
  induction hK with
  | simple K hfin hsimp =>
    intro H hH φ
    have hker : HasSplitSeries (GrpCat.of (SemidirectProduct.rightHom : H ⋊[φ] K →* K).ker) :=
      HasSplitSeries.iso (semidirectInlIso φ) hH
    exact HasSplitSeries.peel (SemidirectProduct.rightHom : H ⋊[φ] K →* K)
      SemidirectProduct.inr (fun _ => SemidirectProduct.rightHom_inr _) hfin hsimp hker
  | iso e _ ih =>
    intro H hH φ₂
    exact HasSplitSeries.iso (semidirectIsoRight e φ₂) (ih hH (φ₂.comp e.toMonoidHom))
  | peel pK sK hsK hfin hsimp _ ih =>
    intro H hH φ
    let p := pK.comp (SemidirectProduct.rightHom : H ⋊[φ] _ →* _)
    let s := (SemidirectProduct.inr : _ →* H ⋊[φ] _).comp sK
    have hs : Function.RightInverse s p := fun x => by
      simp [p, s, hsK x]
    have hsub := ih hH (φ.comp pK.ker.subtype)
    have hker : HasSplitSeries (GrpCat.of p.ker) :=
      HasSplitSeries.iso (semidirectKerIso φ pK) hsub
    exact HasSplitSeries.peel p s hs hfin hsimp hker

private lemma hasSplitSeries_of_generated {G : GrpCat.{0}} (h : Generated G) :
    HasSplitSeries G := by
  induction h with
  | simple G hfin hsimp => exact HasSplitSeries.simple G hfin hsimp
  | iso e _ ih => exact HasSplitSeries.iso e ih
  | semidirect φ _ _ ihH ihK => exact hasSplitSeries_semidirect ihK ihH φ

end OMA.P_mo_338374

open OMA.S_mo_338374 OMA.P_mo_338374 in
theorem OMA.solution : type_of% @OMA.S_mo_338374.main :=
  fun _ => ⟨hasSplitSeries_of_generated, generated_of_hasSplitSeries⟩
