import OMAStatements.S_mo_390751
import Mathlib

/-!
Take σ := conjugation by the reflection r in s. Since r * r = 1, σ is involutive.
σ g = g iff g commutes with r. The fixed points of r are exactly the points of s, so if g
commutes with r then g maps s onto s. Conversely, if g maps s onto s then
`EuclideanGeometry.reflection_map` gives r (g p) = g (r p).
-/

theorem OMA.solution : type_of% @OMA.S_mo_390751.main := by
  intro n s _
  have helper : ∀ (s1 s2 : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty s1]
      [Nonempty s2], s1 = s2 → ∀ q, EuclideanGeometry.reflection s1 q =
        EuclideanGeometry.reflection s2 q := by
    intro s1 s2 _ _ e q
    subst e
    rfl
  set r := EuclideanGeometry.reflection s with hr_def
  have hrr : r * r = 1 :=
    AffineIsometryEquiv.ext fun p => EuclideanGeometry.reflection_reflection s p
  have hfix : ∀ p, r p = p ↔ p ∈ s := fun p => EuclideanGeometry.reflection_eq_self_iff p
  refine ⟨MulAut.conj r, ?_, ?_⟩
  · intro g
    rw [← MulAut.mul_apply, ← map_mul, hrr, map_one, MulAut.one_apply]
  · intro g
    have hcomm : MulAut.conj r g = g ↔ ∀ p, r (g p) = g (r p) := by
      rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul, DFunLike.ext_iff]
      rfl
    rw [hcomm]
    constructor
    · intro hc
      ext q
      rw [AffineSubspace.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [← hfix] at hx ⊢
        change r (g x) = g x
        rw [hc, hx]
      · intro hq
        refine ⟨g.symm q, ?_, g.apply_symm_apply q⟩
        rw [← hfix] at hq ⊢
        apply g.injective
        rw [← hc, g.apply_symm_apply, hq]
    · intro hmap p
      have h1 := EuclideanGeometry.reflection_map s g.toAffineIsometry p
      have h2 : s.map g.toAffineIsometry.toAffineMap = s := hmap
      rw [helper _ _ h2] at h1
      exact h1
