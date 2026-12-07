import OMAStatements.S_mo_488767
import Mathlib
open OMA.S_mo_488767
private theorem onto {G} [Group G] (D : Filtration G) (i) : Function.Surjective (tau D i) := by
  rintro ⟨_,x,h,rfl⟩
  exact ⟨⟨x,h⟩,rfl⟩
theorem OMA.solution : type_of% @OMA.S_mo_488767.main := by
  classical
  intro G _ D k l hk hl
  let n := k+l-1
  let C (x : D.F k) (y : D.F l) := tau D n ⟨x.1*y.1*x.1⁻¹*y.1⁻¹,D.estimate k l hk hl _ x.2 _ y.2⟩
  have stable (x a : D.F k) (y b : D.F l) (hx : tau D k x = tau D k a) (hy : tau D l y = tau D l b) : C x y = C a b := by
    let q := QuotientGroup.mk' (D.F (n+1))
    have X : x.1⁻¹*a.1 ∈ D.F (k+1) := QuotientGroup.eq.1 (congrArg Subtype.val hx)
    have Y : y.1⁻¹*b.1 ∈ D.F (l+1) := QuotientGroup.eq.1 (congrArg Subtype.val hy)
    have c1 := D.estimate (k+1) l (by omega) hl _ X _ y.2
    have c2 := D.estimate k (l+1) (by omega) (by omega) _ a.2 _ Y
    have E1 : k+1+l-1=n+1 := by dsimp [n]; omega
    have E2 : k+(l+1)-1=n+1 := by dsimp [n]; omega
    rw [E1] at c1
    rw [E2] at c2
    have h1 : q _ = 1 := (QuotientGroup.eq_one_iff _).2 c1
    have h2 : q _ = 1 := (QuotientGroup.eq_one_iff _).2 c2
    simp only [map_mul,map_inv] at h1 h2
    apply Subtype.ext
    change q (x.1*y.1*x.1⁻¹*y.1⁻¹) = q (a.1*b.1*a.1⁻¹*b.1⁻¹)
    simp only [map_mul,map_inv]
    have e := congrArg (fun t => q x.1*t*q y.1*(q x.1)⁻¹*(q y.1)⁻¹) h1
    have f := congrArg (fun t => q a.1*q y.1*(q a.1)⁻¹*t*(q y.1)⁻¹) h2
    group at e f ⊢
    exact e.symm.trans f.symm
  let s := fun i => (onto D i).hasRightInverse.choose
  have hs (i) : Function.RightInverse (s i) (tau D i) := (onto D i).hasRightInverse.choose_spec
  refine ⟨fun v w => C (s k v) (s l w), ?_, ?_⟩
  · intro x y
    exact stable _ _ _ _ (hs _ _) (hs _ _)
  · intro B h
    funext v w
    simpa only [hs k v, hs l w] using h (s k v) (s l w)
