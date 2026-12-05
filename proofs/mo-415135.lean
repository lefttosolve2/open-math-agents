import OMAStatements.S_mo_415135

/-!
# Chain-level representability of simplicial cohomology (mo-415135)

The simplicial set `K G n` has as `a`-simplices the normalized `n`-cocycles on the
standard simplex `Δ[a]`. It carries a universal cocycle `ucoc`, which sends an
`n`-simplex `y` (a cocycle on `Δ[n]`) to `y (𝟙 ⦋n⦌)`.

* A normalized cocycle `c` on `X` gives the map `toK c : X ⟶ K G n` sending an
  `a`-simplex `x` to the pullback of `c` along the Yoneda map `Δ[a] ⟶ X` classifying `x`.
  Its inverse sends `f : X ⟶ K G n` to `pull f ucoc`; the two composites are the
  identity by functoriality of `X` and by naturality of `f`.
* For a cohomology operation `T` natural on representatives, pick a representative `v`
  of `T (K G n) [ucoc]`. Since `c = pull (E X c) ucoc`, naturality along `E X c` gives
  `T X [c] = [pull (E X c) v]`, so `u := v` works.
-/

open CategoryTheory Simplicial Opposite OMA.S_mo_415135

namespace OMA.Sol415135

/-- The classifying map of a normalized cocycle. -/
def toK {G : Type} [AddCommGroup G] {n : ℕ} {X : SSet.{0}} (c : Z X G n) : X ⟶ K G n where
  app a := ↾fun x => (⟨fun t => c.val (X.map (Quiver.Hom.op t) x), by
    constructor
    · intro k hk g y
      change c.val (X.map (g ≫ y).op x) = 0
      rw [op_comp, Functor.map_comp_apply]
      exact c.property.1 k hk g _
    · intro y
      have h := c.property.2 (X.map y.op x)
      unfold d at h ⊢
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl (fun i _ => ?_)
      change _ • c.val (X.map (SimplexCategory.δ i ≫ y).op x) = _
      rw [op_comp, Functor.map_comp_apply]⟩ : Z _ G n)
  naturality a b f := by
    ext x
    apply Subtype.ext
    funext t
    change c.val (X.map t.op (X.map f x)) = c.val (X.map (t ≫ f.unop).op x)
    rw [op_comp, Functor.map_comp_apply]
    rfl

/-- The universal cocycle on `K G n`. -/
def ucoc (G : Type) [AddCommGroup G] (n : ℕ) : Z (K G n) G n :=
  ⟨fun y => y.val (𝟙 ⦋n⦌), by
    constructor
    · intro k hk g y
      change y.val (g ≫ 𝟙 ⦋k⦌) = 0
      exact y.property.1 k hk g (𝟙 ⦋k⦌)
    · intro y
      have h := y.property.2 (𝟙 ⦋n+1⦌)
      unfold d at h ⊢
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl (fun i _ => ?_)
      change _ • y.val (𝟙 _ ≫ SimplexCategory.δ i) = _ • y.val (SimplexCategory.δ i ≫ 𝟙 _)
      rw [Category.id_comp, Category.comp_id]⟩

/-- Cocycles on `X` correspond to maps `X ⟶ K G n`. -/
def E (G : Type) [AddCommGroup G] (n : ℕ) (X : SSet.{0}) : Z X G n ≃ (X ⟶ K G n) where
  toFun := toK
  invFun f := pull f (ucoc G n)
  left_inv c := by
    apply Subtype.ext
    funext x
    change c.val (X.map (𝟙 ⦋n⦌).op x) = c.val x
    rw [op_id, Functor.map_id_apply]
  right_inv f := by
    apply NatTrans.ext
    funext a
    ext x
    apply Subtype.ext
    funext t
    change (f.app _ (X.map (Quiver.Hom.op t) x)).val (𝟙 _) = (f.app a x).val t
    rw [NatTrans.naturality_apply]
    change (f.app a x).val (𝟙 _ ≫ t) = (f.app a x).val t
    rw [Category.id_comp]

end OMA.Sol415135

open OMA.Sol415135 in
theorem OMA.solution : type_of% @OMA.S_mo_415135.main := by
  intro G inst n
  refine ⟨E G n, fun X c a x t => rfl, ?_⟩
  intro B instB j T hT
  obtain ⟨v, hv⟩ := Quot.exists_rep (T (K G n) (Quot.mk _ (ucoc G n)))
  refine ⟨v, fun X c => ?_⟩
  have hc : pull (E G n X c) (ucoc G n) = c := (E G n X).left_inv c
  have h := hT X (K G n) (E G n X c) (ucoc G n) v hv.symm
  rw [hc] at h
  exact h
