import OMAStatements.S_mo_488767
import Mathlib
open OMA.S_mo_488767
theorem OMA.solution : type_of% @OMA.S_mo_488767.main := by
  intro G _ D k l hk hl
  have onto i (y : image D i) : ∃ x, tau D i x = y := by
    obtain ⟨_,x,h,rfl⟩ := y
    exact ⟨⟨x,h⟩,rfl⟩
  choose s hs using onto
  let n := k+l-1
  let C (x : D.F k) (y : D.F l) := tau D n ⟨x.val*y.val*x.val⁻¹*y.val⁻¹,D.estimate k l hk hl _ x.property _ y.property⟩
  have stable (x a : D.F k) (y b : D.F l) (hx : tau D k x = tau D k a) (hy : tau D l y = tau D l b) : C x y = C a b := by
    let q := QuotientGroup.mk' (D.F (n+1))
    have X : x.val⁻¹*a.val ∈ D.F (k+1) := QuotientGroup.eq.mp (congrArg Subtype.val hx)
    have Y : y.val⁻¹*b.val ∈ D.F (l+1) := QuotientGroup.eq.mp (congrArg Subtype.val hy)
    have c1 := D.estimate (k+1) l (by omega) hl _ X _ y.property
    have c2 := D.estimate k (l+1) (by omega) (by omega) _ a.property _ Y
    rw [show k+1+l-1=n+1 by omega] at c1
    rw [show k+(l+1)-1=n+1 by omega] at c2
    have h1 : q _ = 1 := (QuotientGroup.eq_one_iff _).2 c1
    have h2 : q _ = 1 := (QuotientGroup.eq_one_iff _).2 c2
    simp only [map_mul,map_inv] at h1 h2
    apply Subtype.ext
    change q (x.val*y.val*x.val⁻¹*y.val⁻¹) = q (a.val*b.val*a.val⁻¹*b.val⁻¹)
    simp only [map_mul,map_inv]
    have e := congrArg (fun t => q x.val*t*q y.val*(q x.val)⁻¹*(q y.val)⁻¹) h1
    have f := congrArg (fun t => q a.val*q y.val*(q a.val)⁻¹*t*(q y.val)⁻¹) h2
    group at e f ⊢
    exact e.symm.trans f.symm
  refine ⟨fun v w => C (s k v) (s l w), fun x y => stable _ _ _ _ (hs _ _) (hs _ _), fun B h => ?_⟩
  funext v w
  simpa only [hs k v, hs l w] using h (s k v) (s l w)
