import OMAStatements.S_mo_390751
import Mathlib

theorem OMA.refl_congr_390751 {n : ℕ} (s t : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    [Nonempty s] [Nonempty t] (h : t = s) (p : EuclideanSpace ℝ (Fin n)) :
    EuclideanGeometry.reflection t p = EuclideanGeometry.reflection s p := by
  subst h; rfl

theorem OMA.solution : type_of% @OMA.S_mo_390751.main := by
  intro n s _
  set r := EuclideanGeometry.reflection s with hr
  have hrr : ∀ p, r (r p) = p := fun p => EuclideanGeometry.reflection_reflection s p
  have hrinv : r⁻¹ = r := by
    refine AffineIsometryEquiv.ext fun p => ?_
    exact congrFun (congrArg DFunLike.coe (EuclideanGeometry.reflection_symm s)) p
  have hconj : ∀ g p, (MulAut.conj r g) p = r (g (r p)) := by
    intro g p
    rw [MulAut.conj_apply, hrinv]
    rfl
  refine ⟨MulAut.conj r, ?_, ?_⟩
  · intro g
    refine AffineIsometryEquiv.ext fun p => ?_
    rw [hconj, hconj, hrr, hrr]
  · intro g
    constructor
    · intro hg
      have hc : ∀ p, r (g (r p)) = g p := fun p => by rw [← hconj, hg]
      have hc' : ∀ p, r (g p) = g (r p) := fun p => by rw [← hc (r p), hrr]
      apply le_antisymm
      · rintro _ ⟨p, hp, rfl⟩
        rw [← EuclideanGeometry.reflection_eq_self_iff]
        show r (g p) = g p
        rw [hc', (EuclideanGeometry.reflection_eq_self_iff p).mpr hp]
      · intro q hq
        refine ⟨g.symm q, ?_, by simp⟩
        change g.symm q ∈ s
        rw [← EuclideanGeometry.reflection_eq_self_iff]
        show r (g.symm q) = g.symm q
        have h1 := hc' (g.symm q)
        rw [AffineIsometryEquiv.apply_symm_apply, (EuclideanGeometry.reflection_eq_self_iff q).mpr hq] at h1
        apply g.injective
        rw [AffineIsometryEquiv.apply_symm_apply]
        exact h1.symm
    · intro hg
      refine AffineIsometryEquiv.ext fun p => ?_
      rw [hconj]
      have := EuclideanGeometry.reflection_map s g.toAffineIsometry (r p)
      have hg' : s.map g.toAffineIsometry.toAffineMap = s := hg
      rw [OMA.refl_congr_390751 s _ hg'] at this
      have h2 : r (g (r p)) = g (r (r p)) := this
      rw [h2, hrr]
