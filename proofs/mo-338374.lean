import OMAStatements.S_mo_338374

namespace OMA.X_mo_338374
open OMA.S_mo_338374 SemidirectProduct

theorem split_equiv {G S : Type} [Group G] [Group S] (p : G →* S) (s : S →* G)
    (hs : Function.RightInverse s p) :
    Nonempty (p.ker ⋊[(MulAut.conjNormal).comp s] S ≃* G) := by
  let F : p.ker ⋊[(MulAut.conjNormal).comp s] S →* G :=
    SemidirectProduct.lift p.ker.subtype s (fun g => by
      ext n
      simp [MulAut.conjNormal_apply])
  have hF : ∀ z : p.ker ⋊[(MulAut.conjNormal).comp s] S, F z = (z.left : G) * s z.right :=
    fun z => rfl
  have hs' : ∀ t, p (s t) = t := hs
  have hk : ∀ n : p.ker, p (n : G) = 1 := fun n => MonoidHom.mem_ker.mp n.2
  refine ⟨MulEquiv.ofBijective F ⟨?_, ?_⟩⟩
  · intro x y hxy
    rw [hF, hF] at hxy
    have h1 := congrArg p hxy
    simp only [map_mul, hk, one_mul, hs'] at h1
    rw [h1] at hxy
    have h2 : (x.left : G) = y.left := mul_right_cancel hxy
    exact SemidirectProduct.ext (Subtype.ext h2) h1
  · intro g
    refine ⟨⟨⟨g * s (p g)⁻¹, ?_⟩, p g⟩, ?_⟩
    · rw [MonoidHom.mem_ker, map_mul, map_inv, map_inv, hs', mul_inv_cancel]
    · rw [hF]; simp

def kerEquiv {H K S : Type} [Group H] [Group K] [Group S] (φ : K →* MulAut H) (p : K →* S) :
    H ⋊[φ.comp p.ker.subtype] p.ker ≃* (p.comp (rightHom : H ⋊[φ] K →* K)).ker where
  toFun x := ⟨⟨x.left, x.right⟩, by
    rw [MonoidHom.mem_ker]; exact MonoidHom.mem_ker.mp x.right.2⟩
  invFun y := ⟨y.1.left, ⟨y.1.right, MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp y.2)⟩⟩
  left_inv x := rfl
  right_inv y := rfl
  map_mul' x y := rfl

theorem sd : ∀ K : GrpCat.{0}, HasSplitSeries K → ∀ (H : GrpCat.{0}), HasSplitSeries H →
    ∀ φ : K →* MulAut H, HasSplitSeries (GrpCat.of (H ⋊[φ] K)) := by
  intro K hK
  induction hK with
  | simple K hf hs =>
    intro H hH φ
    have e : H ≃* (rightHom : H ⋊[φ] K →* K).ker :=
      (MonoidHom.ofInjective (inl_injective (φ := φ))).trans
        (MulEquiv.subgroupCongr range_inl_eq_ker_rightHom)
    exact HasSplitSeries.peel (G := GrpCat.of (H ⋊[φ] K)) (S := K) rightHom inr
      (fun k => rightHom_inr k) hf hs (HasSplitSeries.iso e hH)
  | iso e hK ih =>
    rename_i K K'
    intro H hH φ'
    have E : H ⋊[φ'.comp e.toMonoidHom] K ≃* H ⋊[φ'] K' :=
      SemidirectProduct.congr (MulEquiv.refl _) e (fun g => by ext; simp)
    exact HasSplitSeries.iso E (ih H hH _)
  | peel p s hps hf hs hker ih =>
    rename_i K S
    intro H hH φ
    refine HasSplitSeries.peel (G := GrpCat.of (H ⋊[φ] K)) (S := S)
      (p.comp rightHom) (inr.comp s) (fun t => by simp [hps t]) hf hs ?_
    exact HasSplitSeries.iso (kerEquiv φ p) (ih H hH (φ.comp p.ker.subtype))

theorem fwd : ∀ G : GrpCat.{0}, Generated G → HasSplitSeries G := by
  intro G hG
  induction hG with
  | simple G hf hs => exact HasSplitSeries.simple G hf hs
  | iso e _ ih => exact HasSplitSeries.iso e ih
  | semidirect φ _ _ ihH ihK => exact sd _ ihK _ ihH φ

theorem bwd : ∀ G : GrpCat.{0}, HasSplitSeries G → Generated G := by
  intro G hG
  induction hG with
  | simple G hf hs => exact Generated.simple G hf hs
  | iso e _ ih => exact Generated.iso e ih
  | peel p s hps hf hs hk ih =>
    rename_i G S
    obtain ⟨E⟩ := split_equiv p s hps
    exact Generated.iso E (Generated.semidirect (H := GrpCat.of p.ker) (K := S)
      ((MulAut.conjNormal).comp s) ih (Generated.simple S hf hs))

end OMA.X_mo_338374

theorem OMA.solution : type_of% @OMA.S_mo_338374.main :=
  fun G => ⟨OMA.X_mo_338374.fwd G, OMA.X_mo_338374.bwd G⟩
