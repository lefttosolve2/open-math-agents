import OMAStatements.S_mo_338374
import Mathlib

open OMA.S_mo_338374 SemidirectProduct

private def kerMap {G K S : GrpCat.{0}} (p : G →* K) (q : K →* S) :
    (q.comp p).ker →* q.ker where
  toFun x := ⟨p x.val, x.property⟩
  map_one' := Subtype.ext (map_one p)
  map_mul' a b := Subtype.ext (map_mul p a.val b.val)

private def kerSection {G K S : GrpCat.{0}} (p : G →* K) (q : K →* S)
    (s : K →* G) (hs : Function.RightInverse s p) :
    q.ker →* (q.comp p).ker where
  toFun x := ⟨s x.val, by change q (p (s x.val)) = 1; rw [hs]; exact x.property⟩
  map_one' := Subtype.ext (map_one s)
  map_mul' a b := Subtype.ext (map_mul s a.val b.val)

private def kerEquiv {G K S : GrpCat.{0}} (p : G →* K) (q : K →* S) :
    p.ker ≃* (kerMap p q).ker where
  toFun x := ⟨⟨x.val, by change q (p x.val) = 1; rw [show p x.val = 1 from x.property, map_one]⟩,
    Subtype.ext (show p x.val = 1 from x.property)⟩
  invFun x := ⟨x.val.val, congrArg Subtype.val (show kerMap p q x.val = 1 from x.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private theorem series_extension {K : GrpCat.{0}} (hk : HasSplitSeries K) :
    ∀ {G : GrpCat.{0}} (p : G →* K) (s : K →* G), Function.RightInverse s p →
      HasSplitSeries (GrpCat.of p.ker) → HasSplitSeries G := by
  induction hk with
  | simple K hK hsimple =>
    exact fun p s hs hker => HasSplitSeries.peel p s hs hK hsimple hker
  | @iso K K' e _ ih =>
    intro G p s hs hker
    let p' := e.symm.toMonoidHom.comp p
    let s' := s.comp e.toMonoidHom
    have hs' : Function.RightInverse s' p' := by
      intro x
      change e.symm (p (s (e x))) = x
      rw [hs, e.symm_apply_apply]
    have he : p.ker = p'.ker := (MonoidHom.ker_comp_of_injective p _ e.symm.injective).symm
    exact ih p' s' hs' (HasSplitSeries.iso (MulEquiv.subgroupCongr he) hker)
  | @peel K S q t ht hS hsimple _ ih =>
    intro G p s hs hker
    have hsplit : Function.RightInverse (kerSection p q s hs) (kerMap p q) := by
      intro x
      exact Subtype.ext (hs x.val)
    have hmid : HasSplitSeries (GrpCat.of (q.comp p).ker) :=
      ih (kerMap p q) (kerSection p q s hs) hsplit (HasSplitSeries.iso (kerEquiv p q) hker)
    have hcomp : Function.RightInverse (s.comp t) (q.comp p) := by
      intro x
      change q (p (s (t x))) = x
      rw [hs, ht]
    exact HasSplitSeries.peel (q.comp p) (s.comp t) hcomp hS hsimple hmid

private theorem split_complement {G K : GrpCat.{0}} (p : G →* K) (s : K →* G)
    (hs : Function.RightInverse s p) : p.ker.IsComplement' s.range := by
  apply (Subgroup.isComplement_iff_bijective p.ker s.range).mpr
  constructor
  · rintro ⟨x, ⟨_, a, rfl⟩⟩ ⟨y, ⟨_, b, rfl⟩⟩ h
    have he := congrArg p h
    change p (x.val * s a) = p (y.val * s b) at he
    rw [map_mul, map_mul, show p x.val = 1 from x.property,
      show p y.val = 1 from y.property, hs, hs, one_mul, one_mul] at he
    subst b
    apply Prod.ext
    · exact Subtype.ext (mul_right_cancel h)
    · rfl
  · intro g
    let z := s (p g)
    have hz : p z = p g := hs (p g)
    refine ⟨(⟨g * z⁻¹, by change p (g * z⁻¹) = 1; rw [map_mul, map_inv, hz, mul_inv_cancel]⟩,
      ⟨z, ⟨p g, rfl⟩⟩), ?_⟩
    change g * z⁻¹ * z = g
    simp

theorem OMA.solution : type_of% @OMA.S_mo_338374.main := by
  intro G
  constructor
  · intro h
    induction h with
    | simple G hG hs => exact HasSplitSeries.simple G hG hs
    | iso e _ ih => exact HasSplitSeries.iso e ih
    | @semidirect H K φ _ _ ihH ihK =>
      let p : H ⋊[φ] K →* K := rightHom
      let s : K →* H ⋊[φ] K := inr
      have hs : Function.RightInverse s p := fun _ => rfl
      let e := (MonoidHom.ofInjective (f := (inl : H →* H ⋊[φ] K)) inl_injective).trans
        (MulEquiv.subgroupCongr range_inl_eq_ker_rightHom)
      exact series_extension ihK p s hs (HasSplitSeries.iso e ihH)
  · intro h
    induction h with
    | simple G hG hs => exact Generated.simple G hG hs
    | iso e _ ih => exact Generated.iso e ih
    | @peel G S p s hs hS hsimple _ ih =>
      let e := MonoidHom.ofInjective (f := s) hs.injective
      have hr : Generated (GrpCat.of s.range) := Generated.iso e (Generated.simple S hS hsimple)
      let prod := SemidirectProduct.mulEquivSubgroup (split_complement p s hs)
      exact Generated.iso prod (Generated.semidirect _ ih hr)
