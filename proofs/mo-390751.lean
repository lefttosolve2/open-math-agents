import OMAStatements.S_mo_390751
import Mathlib

open EuclideanGeometry

theorem OMA.solution : type_of% @OMA.S_mo_390751.main := by
  intro n s hs
  let r := reflection s
  have hr : r * r = 1 := by
    apply AffineIsometryEquiv.ext
    intro x
    exact reflection_involutive s x
  refine ⟨MulAut.conj r, ?_, ?_⟩
  · intro g
    rw [← MulAut.mul_apply, ← map_mul, hr, map_one]
    rfl
  · intro g
    let t := s.map g.toAffineEquiv.toAffineMap
    have : Nonempty t := by
      obtain ⟨x⟩ := hs
      exact ⟨⟨g x, ⟨x, x.property, rfl⟩⟩⟩
    have hmap (x) : reflection t (g x) = g (r x) :=
      reflection_map s g.toAffineIsometry x
    have hcomm : MulAut.conj r g = g ↔ r * g = g * r := by
      rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
    rw [hcomm]
    constructor
    · intro hc
      ext y
      obtain ⟨x, rfl⟩ := g.surjective y
      have heq : r (g x) = g (r x) :=
        congrArg (fun f : _ ≃ᵃⁱ[ℝ] _ => f x) hc
      rw [← reflection_eq_self_iff, ← reflection_eq_self_iff]
      change (reflection t (g x) = g x) ↔ (r (g x) = g x)
      rw [hmap, heq]
    · intro ht
      have refl_congr (u v : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
          [Nonempty u] [Nonempty v] (h : u = v) : reflection u = reflection v := by
        subst v
        rfl
      have heq : reflection t = reflection s := refl_congr t s ht
      apply AffineIsometryEquiv.ext
      intro x
      change r (g x) = g (r x)
      rw [← hmap, heq]
