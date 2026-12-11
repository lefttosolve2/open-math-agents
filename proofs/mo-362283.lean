import OMAStatements.S_mo_362283

namespace OMA.P_mo_362283

open OMA.S_mo_362283

section Helpers

variable (C : PreAbelianCat)

/-! ## Basic additive and biproduct algebra -/

private theorem add_zero {X Y : C.Obj} (f : C.Hom X Y) : C.add f C.zero = f := by
  rw [C.add_comm, C.zero_add]

private theorem neg_add {X Y : C.Obj} (f : C.Hom X Y) : C.add (C.neg f) f = C.zero := by
  rw [C.add_comm, C.add_neg]

private theorem neg_zero {X Y : C.Obj} : C.neg (C.zero (X := X) (Y := Y)) = C.zero := by
  have h := C.zero_add (C.neg (C.zero (X := X) (Y := Y)))
  rw [C.add_neg] at h
  exact h.symm

private def sub {X Y : C.Obj} (f g : C.Hom X Y) : C.Hom X Y :=
  C.add f (C.neg g)

private theorem sub_self {X Y : C.Obj} (f : C.Hom X Y) : sub C f f = C.zero :=
  C.add_neg f

private theorem sub_zero {X Y : C.Obj} (f : C.Hom X Y) : sub C f C.zero = f := by
  show C.add f (C.neg C.zero) = f
  rw [neg_zero, add_zero]

private theorem eq_of_sub_eq_zero {X Y : C.Obj} {f g : C.Hom X Y}
    (h : sub C f g = C.zero) : f = g := by
  calc
    f = C.add f C.zero := (add_zero C f).symm
    _ = C.add f (C.add (C.neg g) g) := by rw [neg_add]
    _ = C.add (sub C f g) g := (C.add_assoc f (C.neg g) g).symm
    _ = C.add C.zero g := by rw [h]
    _ = g := C.zero_add g

private theorem sub_eq_zero_of_eq {X Y : C.Obj} {f g : C.Hom X Y}
    (h : f = g) : sub C f g = C.zero := by
  rw [h, sub_self]

private theorem neg_add_dist {X Y : C.Obj} (f g : C.Hom X Y) :
    C.neg (C.add f g) = C.add (C.neg f) (C.neg g) := by
  have hsum : C.add (C.add f g) (C.add (C.neg f) (C.neg g)) = C.zero := by
    calc
      C.add (C.add f g) (C.add (C.neg f) (C.neg g))
          = C.add f (C.add g (C.add (C.neg f) (C.neg g))) := C.add_assoc _ _ _
      _ = C.add f (C.add (C.neg f) (C.add g (C.neg g))) := by
            rw [← C.add_assoc g (C.neg f) (C.neg g),
                C.add_comm g (C.neg f), C.add_assoc]
      _ = C.add f (C.add (C.neg f) C.zero) := by rw [C.add_neg]
      _ = C.add f (C.neg f) := by rw [add_zero]
      _ = C.zero := C.add_neg f
  calc
    C.neg (C.add f g) = C.add (C.neg (C.add f g)) C.zero := (add_zero C _).symm
    _ = C.add (C.neg (C.add f g)) (C.add (C.add f g) (C.add (C.neg f) (C.neg g))) := by
          rw [hsum]
    _ = C.add (C.add (C.neg (C.add f g)) (C.add f g)) (C.add (C.neg f) (C.neg g)) :=
          (C.add_assoc _ _ _).symm
    _ = C.add C.zero (C.add (C.neg f) (C.neg g)) := by rw [neg_add]
    _ = C.add (C.neg f) (C.neg g) := C.zero_add _

private theorem comp_neg {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp g (C.neg f) = C.neg (C.comp g f) := by
  have h : C.add (C.comp g f) (C.comp g (C.neg f)) = C.zero := by
    rw [← C.comp_add, C.add_neg, C.comp_zero]
  calc
    C.comp g (C.neg f) = C.add C.zero (C.comp g (C.neg f)) := (C.zero_add _).symm
    _ = C.add (C.add (C.neg (C.comp g f)) (C.comp g f)) (C.comp g (C.neg f)) := by rw [neg_add]
    _ = C.add (C.neg (C.comp g f)) (C.add (C.comp g f) (C.comp g (C.neg f))) := C.add_assoc _ _ _
    _ = C.add (C.neg (C.comp g f)) C.zero := by rw [h]
    _ = C.neg (C.comp g f) := add_zero C _

private theorem neg_comp {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (C.neg g) f = C.neg (C.comp g f) := by
  have h : C.add (C.comp g f) (C.comp (C.neg g) f) = C.zero := by
    rw [← C.add_comp, C.add_neg, C.zero_comp]
  calc
    C.comp (C.neg g) f = C.add C.zero (C.comp (C.neg g) f) := (C.zero_add _).symm
    _ = C.add (C.add (C.neg (C.comp g f)) (C.comp g f)) (C.comp (C.neg g) f) := by rw [neg_add]
    _ = C.add (C.neg (C.comp g f)) (C.add (C.comp g f) (C.comp (C.neg g) f)) := C.add_assoc _ _ _
    _ = C.add (C.neg (C.comp g f)) C.zero := by rw [h]
    _ = C.neg (C.comp g f) := add_zero C _

private theorem comp_sub {X Y Z : C.Obj} (g : C.Hom Y Z) (f1 f2 : C.Hom X Y) :
    C.comp g (sub C f1 f2) = sub C (C.comp g f1) (C.comp g f2) := by
  show C.comp g (C.add f1 (C.neg f2)) = C.add (C.comp g f1) (C.neg (C.comp g f2))
  rw [C.comp_add, comp_neg]

private theorem sub_comp {X Y Z : C.Obj} (g1 g2 : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (sub C g1 g2) f = sub C (C.comp g1 f) (C.comp g2 f) := by
  show C.comp (C.add g1 (C.neg g2)) f = C.add (C.comp g1 f) (C.neg (C.comp g2 f))
  rw [C.add_comp, neg_comp]

private theorem hom_from_zeroObj {X Y : C.Obj} (hX : IsZeroObj C X) (f : C.Hom X Y) :
    f = C.zero := by
  calc
    f = C.comp f (C.id X) := (C.comp_id f).symm
    _ = C.comp f C.zero := by rw [hX]
    _ = C.zero := C.comp_zero f

private theorem reduced_map_zero {F : EndoFunctor C} (hF : IsReduced F)
    {X Y : C.Obj} : F.map (C.zero (X := X) (Y := Y)) = C.zero := by
  have hfac : C.zero (X := X) (Y := Y) =
      C.comp (C.zero (X := C.zeroObj) (Y := Y)) (C.zero (X := X) (Y := C.zeroObj)) :=
    (C.zero_comp _).symm
  rw [hfac, F.map_comp, hom_from_zeroObj C hF (F.map _), C.zero_comp]

private theorem additive_map_zero {H : EndoFunctor C} (hH : IsAdditive H)
    {X Y : C.Obj} : H.map (C.zero (X := X) (Y := Y)) = C.zero := by
  have h : H.map (C.zero (X := X) (Y := Y)) =
      C.add (H.map (C.zero (X := X) (Y := Y))) (H.map (C.zero (X := X) (Y := Y))) := by
    conv => lhs; rw [← C.zero_add (C.zero (X := X) (Y := Y))]
    exact hH C.zero C.zero
  apply eq_of_sub_eq_zero C
  rw [sub_zero]
  calc
    H.map C.zero = C.add (H.map C.zero) C.zero := (add_zero C _).symm
    _ = C.add (H.map C.zero) (C.add (H.map C.zero) (C.neg (H.map C.zero))) := by rw [C.add_neg]
    _ = C.add (C.add (H.map C.zero) (H.map C.zero)) (C.neg (H.map C.zero)) := (C.add_assoc _ _ _).symm
    _ = C.add (H.map C.zero) (C.neg (H.map C.zero)) := by rw [← h]
    _ = C.zero := C.add_neg _

private def coprodDesc {X Y Z : C.Obj} (f : C.Hom X Z) (g : C.Hom Y Z) :
    C.Hom (C.biprod X Y) Z :=
  C.add (C.comp f C.fst) (C.comp g C.snd)

private theorem coprodDesc_inl {X Y Z : C.Obj} (f : C.Hom X Z) (g : C.Hom Y Z) :
    C.comp (coprodDesc C f g) C.inl = f := by
  show C.comp (C.add (C.comp f C.fst) (C.comp g C.snd)) C.inl = f
  rw [C.add_comp, C.comp_assoc, C.fst_inl, C.comp_id,
      C.comp_assoc, C.snd_inl, C.comp_zero, add_zero]

private theorem coprodDesc_inr {X Y Z : C.Obj} (f : C.Hom X Z) (g : C.Hom Y Z) :
    C.comp (coprodDesc C f g) C.inr = g := by
  show C.comp (C.add (C.comp f C.fst) (C.comp g C.snd)) C.inr = g
  rw [C.add_comp, C.comp_assoc, C.fst_inr, C.comp_zero, C.zero_add,
      C.comp_assoc, C.snd_inr, C.comp_id]

private theorem coprodDesc_ext {X Y Z : C.Obj} {u v : C.Hom (C.biprod X Y) Z}
    (h1 : C.comp u C.inl = C.comp v C.inl) (h2 : C.comp u C.inr = C.comp v C.inr) :
    u = v := by
  calc
    u = C.comp u (C.id (C.biprod X Y)) := (C.comp_id u).symm
    _ = C.comp u (C.add (C.comp C.inl C.fst) (C.comp C.inr C.snd)) := by rw [C.biprod_id]
    _ = C.add (C.comp (C.comp u C.inl) C.fst) (C.comp (C.comp u C.inr) C.snd) := by
          rw [C.comp_add, ← C.comp_assoc, ← C.comp_assoc]
    _ = C.add (C.comp (C.comp v C.inl) C.fst) (C.comp (C.comp v C.inr) C.snd) := by rw [h1, h2]
    _ = C.comp v (C.add (C.comp C.inl C.fst) (C.comp C.inr C.snd)) := by
          rw [C.comp_add, ← C.comp_assoc, ← C.comp_assoc]
    _ = C.comp v (C.id (C.biprod X Y)) := by rw [C.biprod_id]
    _ = v := C.comp_id v

private theorem fst_prodLift {X Y Z : C.Obj} (f : C.Hom Z X) (g : C.Hom Z Y) :
    C.comp C.fst (prodLift C f g) = f := by
  show C.comp C.fst (C.add (C.comp C.inl f) (C.comp C.inr g)) = f
  rw [C.comp_add, ← C.comp_assoc, C.fst_inl, C.id_comp,
      ← C.comp_assoc, C.fst_inr, C.zero_comp, add_zero]

private theorem snd_prodLift {X Y Z : C.Obj} (f : C.Hom Z X) (g : C.Hom Z Y) :
    C.comp C.snd (prodLift C f g) = g := by
  show C.comp C.snd (C.add (C.comp C.inl f) (C.comp C.inr g)) = g
  rw [C.comp_add, ← C.comp_assoc, C.snd_inl, C.zero_comp, C.zero_add,
      ← C.comp_assoc, C.snd_inr, C.id_comp]

private theorem prodLift_ext {X Y Z : C.Obj} {u v : C.Hom Z (C.biprod X Y)}
    (h1 : C.comp C.fst u = C.comp C.fst v) (h2 : C.comp C.snd u = C.comp C.snd v) :
    u = v := by
  calc
    u = C.comp (C.id (C.biprod X Y)) u := (C.id_comp u).symm
    _ = C.comp (C.add (C.comp C.inl C.fst) (C.comp C.inr C.snd)) u := by rw [C.biprod_id]
    _ = C.add (C.comp C.inl (C.comp C.fst u)) (C.comp C.inr (C.comp C.snd u)) := by
          rw [C.add_comp, C.comp_assoc, C.comp_assoc]
    _ = C.add (C.comp C.inl (C.comp C.fst v)) (C.comp C.inr (C.comp C.snd v)) := by rw [h1, h2]
    _ = C.comp (C.add (C.comp C.inl C.fst) (C.comp C.inr C.snd)) v := by
          rw [C.add_comp, C.comp_assoc, C.comp_assoc]
    _ = C.comp (C.id (C.biprod X Y)) v := by rw [C.biprod_id]
    _ = v := C.id_comp v

private def bimap {X1 X2 Y1 Y2 : C.Obj} (f : C.Hom X1 Y1) (g : C.Hom X2 Y2) :
    C.Hom (C.biprod X1 X2) (C.biprod Y1 Y2) :=
  prodLift C (C.comp f C.fst) (C.comp g C.snd)

private theorem fst_bimap {X1 X2 Y1 Y2 : C.Obj} (f : C.Hom X1 Y1) (g : C.Hom X2 Y2) :
    C.comp C.fst (bimap C f g) = C.comp f C.fst :=
  fst_prodLift C _ _

private theorem snd_bimap {X1 X2 Y1 Y2 : C.Obj} (f : C.Hom X1 Y1) (g : C.Hom X2 Y2) :
    C.comp C.snd (bimap C f g) = C.comp g C.snd :=
  snd_prodLift C _ _

private theorem nabla_inl (X : C.Obj) : C.comp (nabla C X) C.inl = C.id X := by
  show C.comp (C.add C.fst C.snd) C.inl = C.id X
  rw [C.add_comp, C.fst_inl, C.snd_inl, add_zero]

private theorem nabla_inr (X : C.Obj) : C.comp (nabla C X) C.inr = C.id X := by
  show C.comp (C.add C.fst C.snd) C.inr = C.id X
  rw [C.add_comp, C.fst_inr, C.snd_inr, C.zero_add]

private theorem nabla_prodLift {X Y : C.Obj} (f g : C.Hom X Y) :
    C.comp (nabla C Y) (prodLift C f g) = C.add f g := by
  show C.comp (C.add C.fst C.snd) (prodLift C f g) = C.add f g
  rw [C.add_comp, fst_prodLift, snd_prodLift]

private theorem comp_nabla {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp f (nabla C X) = C.comp (nabla C Y) (bimap C f f) := by
  show C.comp f (C.add C.fst C.snd) = C.comp (C.add C.fst C.snd) (bimap C f f)
  rw [C.comp_add, C.add_comp, fst_bimap, snd_bimap]

private theorem isCoker_cokerMap {A B : C.Obj} (u : C.Hom A B) :
    IsCoker C u (C.cokerMap u) := by
  refine ⟨C.cokerMap_comp u, ?_⟩
  intro Z v hv
  refine ⟨C.cokerDesc u v hv, C.cokerDesc_cokerMap u v hv, ?_⟩
  intro w' hw'
  apply C.cokerMap_epi u
  rw [hw', C.cokerDesc_cokerMap]

private theorem isCoker_epi {A B Q Z : C.Obj} {u : C.Hom A B} {q : C.Hom B Q}
    (hq : IsCoker C u q) {w1 w2 : C.Hom Q Z} (h : C.comp w1 q = C.comp w2 q) :
    w1 = w2 := by
  have hv : C.comp (C.comp w2 q) u = C.zero := by
    rw [C.comp_assoc, hq.1, C.comp_zero]
  rcases hq.2 (C.comp w2 q) hv with ⟨w, _, huniq⟩
  rw [huniq w1 h, huniq w2 rfl]

private theorem isCoequalizer_epi {A B Q Z : C.Obj} {d0 d1 : C.Hom A B} {q : C.Hom B Q}
    (hq : IsCoequalizer C d0 d1 q) {w1 w2 : C.Hom Q Z} (h : C.comp w1 q = C.comp w2 q) :
    w1 = w2 := by
  have hv : C.comp (C.comp w2 q) d0 = C.comp (C.comp w2 q) d1 := by
    rw [C.comp_assoc, C.comp_assoc, hq.1]
  rcases hq.2 (C.comp w2 q) hv with ⟨w, _, huniq⟩
  rw [huniq w1 h, huniq w2 rfl]

private theorem natTrans_ext {F G : EndoFunctor C} {α β : NatTrans F G}
    (h : ∀ X : C.Obj, α.app X = β.app X) : α = β := by
  cases α with
  | mk a na =>
    cases β with
    | mk b nb =>
      have hab : a = b := funext h
      subst hab
      rfl

/-! ## Part 1: Cross-effect splitting, additivization, and universal property -/

private theorem fst_crossEffectInc (F : EndoFunctor C) (A B : C.Obj) :
    C.comp (F.map C.fst) (crossEffectInc F A B) = C.zero := by
  calc
    C.comp (F.map C.fst) (crossEffectInc F A B)
        = C.comp (C.comp C.fst (crossProj F A B)) (crossEffectInc F A B) := by
            rw [crossProj, fst_prodLift]
    _ = C.comp C.fst (C.comp (crossProj F A B) (crossEffectInc F A B)) := C.comp_assoc _ _ _
    _ = C.comp C.fst C.zero := congrArg (C.comp C.fst) (C.comp_kerMap (crossProj F A B))
    _ = C.zero := C.comp_zero _

private theorem snd_crossEffectInc (F : EndoFunctor C) (A B : C.Obj) :
    C.comp (F.map C.snd) (crossEffectInc F A B) = C.zero := by
  calc
    C.comp (F.map C.snd) (crossEffectInc F A B)
        = C.comp (C.comp C.snd (crossProj F A B)) (crossEffectInc F A B) := by
            rw [crossProj, snd_prodLift]
    _ = C.comp C.snd (C.comp (crossProj F A B) (crossEffectInc F A B)) := C.comp_assoc _ _ _
    _ = C.comp C.snd C.zero := congrArg (C.comp C.snd) (C.comp_kerMap (crossProj F A B))
    _ = C.zero := C.comp_zero _

/-- Splitting of `F(A + B)` into `F(A) + F(B) + F(A|B)` for any reduced `F`. -/
private theorem crossEffect_split {F : EndoFunctor C} (hF : IsReduced F) (A B : C.Obj) :
    ∃ r : C.Hom (F.obj (C.biprod A B)) (crossEffectObj F A B),
      C.comp (crossEffectInc F A B) r =
        sub C (sub C (C.id (F.obj (C.biprod A B)))
          (C.comp (F.map C.inl) (F.map C.fst)))
          (C.comp (F.map C.inr) (F.map C.snd)) := by
  let s : C.Hom (F.obj (C.biprod A B)) (F.obj (C.biprod A B)) :=
    sub C (sub C (C.id (F.obj (C.biprod A B)))
      (C.comp (F.map C.inl) (F.map C.fst)))
      (C.comp (F.map C.inr) (F.map C.snd))
  have hs1 : C.comp (F.map C.fst) s = C.zero := by
    show C.comp (F.map C.fst) (sub C (sub C _ _) _) = C.zero
    rw [comp_sub, comp_sub, C.comp_id,
        ← C.comp_assoc, ← F.map_comp, C.fst_inl, F.map_id, C.id_comp, sub_self,
        ← C.comp_assoc, ← F.map_comp, C.fst_inr, reduced_map_zero C hF, C.zero_comp,
        sub_self]
  have hs2 : C.comp (F.map C.snd) s = C.zero := by
    show C.comp (F.map C.snd) (sub C (sub C _ _) _) = C.zero
    rw [comp_sub, comp_sub, C.comp_id,
        ← C.comp_assoc, ← F.map_comp, C.snd_inl, reduced_map_zero C hF, C.zero_comp,
        sub_zero,
        ← C.comp_assoc, ← F.map_comp, C.snd_inr, F.map_id, C.id_comp, sub_self]
  have hs : C.comp (crossProj F A B) s = C.zero := by
    apply prodLift_ext C
    · rw [← C.comp_assoc, crossProj, fst_prodLift, hs1, C.comp_zero]
    · rw [← C.comp_assoc, crossProj, snd_prodLift, hs2, C.comp_zero]
  exact ⟨C.kerLift (crossProj F A B) s hs, C.kerMap_kerLift (crossProj F A B) s hs⟩

/-- Functoriality of the second cross-effect on diagonal maps `(f, f)`. -/
private theorem crossEffect_map_diag (F : EndoFunctor C) {A B : C.Obj} (f : C.Hom A B) :
    ∃ fm : C.Hom (crossEffectObj F A A) (crossEffectObj F B B),
      C.comp (crossEffectInc F B B) fm =
        C.comp (F.map (bimap C f f)) (crossEffectInc F A A) := by
  have hz : C.comp (crossProj F B B) (C.comp (F.map (bimap C f f)) (crossEffectInc F A A)) =
      C.zero := by
    apply prodLift_ext C
    · rw [← C.comp_assoc, crossProj, fst_prodLift, ← C.comp_assoc, ← F.map_comp,
          fst_bimap, F.map_comp, C.comp_assoc, fst_crossEffectInc, C.comp_zero, C.comp_zero]
    · rw [← C.comp_assoc, crossProj, snd_prodLift, ← C.comp_assoc, ← F.map_comp,
          snd_bimap, F.map_comp, C.comp_assoc, snd_crossEffectInc, C.comp_zero, C.comp_zero]
  exact ⟨C.kerLift _ _ hz, C.kerMap_kerLift _ _ hz⟩

/-- Action of `F^add` on morphisms via `cokerDesc`. -/
private theorem additivization_map_rel_zero (F : EndoFunctor C) {A B : C.Obj} (f : C.Hom A B) :
    C.comp (C.comp (C.cokerMap (additivizationRel F B)) (F.map f)) (additivizationRel F A) =
      C.zero := by
  rcases crossEffect_map_diag C F f with ⟨fm, hfm⟩
  calc
    C.comp (C.comp (C.cokerMap (additivizationRel F B)) (F.map f)) (additivizationRel F A)
        = C.comp (C.cokerMap (additivizationRel F B))
            (C.comp (F.map (C.comp f (nabla C A))) (crossEffectInc F A A)) := by
              change C.comp (C.comp (C.cokerMap (additivizationRel F B)) (F.map f))
                (C.comp (F.map (nabla C A)) (crossEffectInc F A A)) = _
              rw [C.comp_assoc, ← C.comp_assoc (F.map f), ← F.map_comp]
    _ = C.comp (C.cokerMap (additivizationRel F B))
            (C.comp (F.map (nabla C B))
              (C.comp (F.map (bimap C f f)) (crossEffectInc F A A))) := by
              rw [comp_nabla, F.map_comp, C.comp_assoc]
    _ = C.comp (C.cokerMap (additivizationRel F B))
            (C.comp (additivizationRel F B) fm) := by
              rw [← hfm, ← C.comp_assoc (F.map (nabla C B))]
              rfl
    _ = C.comp (C.comp (C.cokerMap (additivizationRel F B)) (additivizationRel F B)) fm := by
              rw [← C.comp_assoc]
    _ = C.zero := by rw [C.cokerMap_comp, C.zero_comp]

/-- The additivization endofunctor `F^add`. -/
private def additivizationFunctor (F : EndoFunctor C) : EndoFunctor C where
  obj A := C.cokerObj (additivizationRel F A)
  map f := C.cokerDesc (additivizationRel F _)
    (C.comp (C.cokerMap (additivizationRel F _)) (F.map f))
    (additivization_map_rel_zero C F f)
  map_id A := by
    apply C.cokerMap_epi (additivizationRel F A)
    rw [C.cokerDesc_cokerMap, F.map_id, C.comp_id, C.id_comp]
  map_comp g f := by
    apply C.cokerMap_epi (additivizationRel F _)
    rw [C.cokerDesc_cokerMap, C.comp_assoc, C.cokerDesc_cokerMap,
        ← C.comp_assoc, C.cokerDesc_cokerMap, C.comp_assoc, F.map_comp]

/-- The canonical quotient natural transformation `q : F => F^add`. -/
private def additivizationQuot (F : EndoFunctor C) :
    NatTrans F (additivizationFunctor C F) where
  app A := C.cokerMap (additivizationRel F A)
  naturality _ := C.cokerDesc_cokerMap _ _ _

/-- Key identity: on `F^add(B)`, `q_B ∘ F(nabla_B) = q_B ∘ F(fst) + q_B ∘ F(snd)`. -/
private theorem quot_comp_nabla {F : EndoFunctor C} (hF : IsReduced F)
    {B Q : C.Obj} {q : C.Hom (F.obj B) Q} (hq : C.comp q (additivizationRel F B) = C.zero) :
    C.comp q (F.map (nabla C B)) =
      C.add (C.comp q (F.map C.fst)) (C.comp q (F.map C.snd)) := by
  rcases crossEffect_split C hF B B with ⟨r, hr⟩
  apply eq_of_sub_eq_zero C
  have h1 : C.comp (C.comp q (F.map (nabla C B))) (C.comp (crossEffectInc F B B) r) = C.zero := by
    rw [← C.comp_assoc, C.comp_assoc q, ← additivizationRel, hq, C.zero_comp]
  rw [hr, comp_sub, comp_sub, C.comp_id] at h1
  have h2 : C.comp (C.comp q (F.map (nabla C B))) (C.comp (F.map (C.inl (X := B) (Y := B))) (F.map C.fst)) =
      C.comp q (F.map (C.fst (X := B) (Y := B))) := by
    rw [← C.comp_assoc, C.comp_assoc q, ← F.map_comp, nabla_inl, F.map_id, C.comp_id]
  have h3 : C.comp (C.comp q (F.map (nabla C B))) (C.comp (F.map (C.inr (X := B) (Y := B))) (F.map C.snd)) =
      C.comp q (F.map (C.snd (X := B) (Y := B))) := by
    rw [← C.comp_assoc, C.comp_assoc q, ← F.map_comp, nabla_inr, F.map_id, C.comp_id]
  rw [h2, h3] at h1
  show C.add (C.comp q (F.map (nabla C B)))
      (C.neg (C.add (C.comp q (F.map C.fst)) (C.comp q (F.map C.snd)))) = C.zero
  rw [neg_add_dist, ← C.add_assoc]
  exact h1

/-- `F^add` is genuinely additive for every reduced `F`. -/
private theorem additivization_isAdditive {F : EndoFunctor C} (hF : IsReduced F) :
    IsAdditive (additivizationFunctor C F) := by
  intro A B f g
  apply C.cokerMap_epi (additivizationRel F A)
  change C.comp ((additivizationFunctor C F).map (C.add f g)) ((additivizationQuot C F).app A) =
    C.comp (C.add ((additivizationFunctor C F).map f) ((additivizationFunctor C F).map g))
      ((additivizationQuot C F).app A)
  rw [C.add_comp,
      (additivizationQuot C F).naturality (C.add f g),
      (additivizationQuot C F).naturality f,
      (additivizationQuot C F).naturality g]
  change C.comp (C.cokerMap (additivizationRel F B)) (F.map (C.add f g)) =
    C.add (C.comp (C.cokerMap (additivizationRel F B)) (F.map f))
      (C.comp (C.cokerMap (additivizationRel F B)) (F.map g))
  have hfg : C.add f g = C.comp (nabla C B) (prodLift C f g) := (nabla_prodLift C f g).symm
  rw [hfg, F.map_comp, ← C.comp_assoc,
      quot_comp_nabla C hF (C.cokerMap_comp (additivizationRel F B)),
      C.add_comp, C.comp_assoc, C.comp_assoc,
      ← F.map_comp, ← F.map_comp, fst_prodLift, snd_prodLift]

/-- Any natural transformation `F => H` into an additive functor `H` vanishes on
    `additivizationRel F A`. -/
private theorem natTrans_to_additive_vanishes {F H : EndoFunctor C} (hH : IsAdditive H)
    (α : NatTrans F H) (A : C.Obj) :
    C.comp (α.app A) (additivizationRel F A) = C.zero := by
  calc
    C.comp (α.app A) (additivizationRel F A)
        = C.comp (C.comp (α.app A) (F.map (nabla C A))) (crossEffectInc F A A) := by
            rw [additivizationRel, C.comp_assoc]
    _ = C.comp (C.comp (H.map (nabla C A)) (α.app (C.biprod A A))) (crossEffectInc F A A) := by
            rw [α.naturality]
    _ = C.comp (C.comp (C.add (H.map C.fst) (H.map C.snd)) (α.app (C.biprod A A)))
          (crossEffectInc F A A) := by
            rw [nabla, hH]
    _ = C.add (C.comp (C.comp (H.map C.fst) (α.app (C.biprod A A))) (crossEffectInc F A A))
              (C.comp (C.comp (H.map C.snd) (α.app (C.biprod A A))) (crossEffectInc F A A)) := by
            rw [C.add_comp, C.add_comp]
    _ = C.add (C.comp (α.app A) (C.comp (F.map C.fst) (crossEffectInc F A A)))
              (C.comp (α.app A) (C.comp (F.map C.snd) (crossEffectInc F A A))) := by
            rw [α.naturality, α.naturality, C.comp_assoc, C.comp_assoc]
    _ = C.add (C.comp (α.app A) C.zero) (C.comp (α.app A) C.zero) := by
            rw [fst_crossEffectInc, snd_crossEffectInc]
    _ = C.zero := by rw [C.comp_zero, C.zero_add]

/-- Part 1: Existence and universal property of `F^add` for reduced `F`. -/
private theorem part1 (F : EndoFunctor C) (hF : IsReduced F) :
    ∃ (Fadd : EndoFunctor C) (q : NatTrans F Fadd),
      (∀ A : C.Obj, IsCoker C (additivizationRel F A) (q.app A)) ∧
      IsUniversalAdditivization F Fadd q := by
  refine ⟨additivizationFunctor C F, additivizationQuot C F,
    fun A => isCoker_cokerMap C (additivizationRel F A), ?_⟩
  refine ⟨additivization_isAdditive C hF, ?_⟩
  intro H hH α
  let βApp : ∀ A : C.Obj, C.Hom (C.cokerObj (additivizationRel F A)) (H.obj A) :=
    fun A => C.cokerDesc (additivizationRel F A) (α.app A)
      (natTrans_to_additive_vanishes C hH α A)
  let β : NatTrans (additivizationFunctor C F) H := {
    app := βApp
    naturality := fun {X Y} f => by
      apply C.cokerMap_epi (additivizationRel F X)
      show C.comp (C.comp (H.map f) (βApp X)) (C.cokerMap (additivizationRel F X)) =
        C.comp (C.comp (βApp Y) (C.cokerDesc (additivizationRel F X)
          (C.comp (C.cokerMap (additivizationRel F Y)) (F.map f))
          (additivization_map_rel_zero C F f)))
          (C.cokerMap (additivizationRel F X))
      rw [C.comp_assoc, C.cokerDesc_cokerMap, α.naturality,
          C.comp_assoc, C.cokerDesc_cokerMap,
          ← C.comp_assoc, C.cokerDesc_cokerMap]
  }
  refine ⟨β, ?_, ?_⟩
  · apply natTrans_ext C
    intro A
    exact C.cokerDesc_cokerMap (additivizationRel F A) (α.app A) _
  · intro β' hβ'
    apply natTrans_ext C
    intro A
    let β'A : C.Hom (C.cokerObj (additivizationRel F A)) (H.obj A) := β'.app A
    have hA : C.comp β'A (C.cokerMap (additivizationRel F A)) = α.app A :=
      congrArg (fun τ => τ.app A) hβ'
    change β'A = βApp A
    apply C.cokerMap_epi (additivizationRel F A)
    rw [hA]
    exact (C.cokerDesc_cokerMap (additivizationRel F A) (α.app A) _).symm

/-! ## Part 2: Composition theorem for additivization (BJT Lemma 2.9) -/

/-- Every cokernel `q` of `u : K -> A` is the coequalizer of the reflexive pair
    `d0 = fst, d1 = [id_A, u] : A + K -> A` with common section `inl : A -> A + K`. -/
private theorem coker_is_reflCoequalizer {K A Q : C.Obj} (u : C.Hom K A) (q : C.Hom A Q)
    (hq : IsCoker C u q) :
    C.comp (C.fst (X := A) (Y := K)) C.inl = C.id A ∧
    C.comp (coprodDesc C (C.id A) u) C.inl = C.id A ∧
    IsCoequalizer C (C.fst (X := A) (Y := K)) (coprodDesc C (C.id A) u) q := by
  refine ⟨C.fst_inl, coprodDesc_inl C (C.id A) u, ?_, ?_⟩
  · apply coprodDesc_ext C
    · rw [C.comp_assoc, C.fst_inl, C.comp_assoc, coprodDesc_inl]
    · rw [C.comp_assoc, C.fst_inr, C.comp_zero, C.comp_assoc, coprodDesc_inr, hq.1]
  · intro Z v hv
    have hvu : C.comp v u = C.zero := by
      have h2 := congrArg (fun m => C.comp m C.inr) hv
      rw [C.comp_assoc, C.fst_inr, C.comp_zero, C.comp_assoc, coprodDesc_inr] at h2
      exact h2.symm
    exact hq.2 v hvu

/-- Part 2: If `G1, G2` are reduced and `G1` preserves reflexive coequalizers,
    then `G1^add o G2^add` is the universal additivization of `G1 o G2`. -/
private theorem part2 (G1 G2 G1a G2a : EndoFunctor C)
    (q1 : NatTrans G1 G1a) (q2 : NatTrans G2 G2a)
    (hG1 : IsReduced G1) (hG2 : IsReduced G2) (hRefl : PreservesReflCoequalizers G1)
    (hq1 : ∀ A : C.Obj, IsCoker C (additivizationRel G1 A) (q1.app A))
    (hq2 : ∀ A : C.Obj, IsCoker C (additivizationRel G2 A) (q2.app A))
    (hG1a : IsAdditive G1a) (hG2a : IsAdditive G2a) :
    IsUniversalAdditivization (EndoFunctor.comp G1 G2) (EndoFunctor.comp G1a G2a)
      (NatTrans.comp (NatTrans.whiskerRight q1 G2a) (NatTrans.whiskerLeft G1 q2)) := by
  have hCompAdd : IsAdditive (EndoFunctor.comp G1a G2a) := by
    intro X Y f g
    show G1a.map (G2a.map (C.add f g)) = C.add (G1a.map (G2a.map f)) (G1a.map (G2a.map g))
    rw [hG2a, hG1a]
  refine ⟨hCompAdd, ?_⟩
  intro H hH α
  let αApp : ∀ Z : C.Obj, C.Hom (G1.obj (G2.obj Z)) (H.obj Z) := fun Z => α.app Z
  have hα_nat : ∀ {A B : C.Obj} (f : C.Hom A B),
      C.comp (H.map f) (αApp A) = C.comp (αApp B) (G1.map (G2.map f)) :=
    fun f => α.naturality f
  have hcoeq : ∀ X : C.Obj,
      IsCoequalizer C
        (G1.map (C.fst (X := G2.obj X) (Y := crossEffectObj G2 X X)))
        (G1.map (coprodDesc C (C.id (G2.obj X)) (additivizationRel G2 X)))
        (G1.map (q2.app X)) := by
    intro X
    rcases coker_is_reflCoequalizer C (additivizationRel G2 X) (q2.app X) (hq2 X) with
      ⟨hs0, hs1, hcq⟩
    exact hRefl _ _ C.inl (q2.app X) hs0 hs1 hcq
  have hα_eq : ∀ X : C.Obj,
      C.comp (αApp X) (G1.map (C.fst (X := G2.obj X) (Y := crossEffectObj G2 X X))) =
      C.comp (αApp X) (G1.map (coprodDesc C (C.id (G2.obj X)) (additivizationRel G2 X))) := by
    intro X
    let m : C.Hom (C.biprod (G2.obj X) (crossEffectObj G2 X X)) (G2.obj (C.biprod X X)) :=
      coprodDesc C (G2.map C.inl) (crossEffectInc G2 X X)
    have hm_fst : C.comp (G2.map C.fst) m = C.fst := by
      apply coprodDesc_ext C
      · rw [C.comp_assoc, coprodDesc_inl, ← G2.map_comp, C.fst_inl, G2.map_id, C.fst_inl]
      · rw [C.comp_assoc, coprodDesc_inr, fst_crossEffectInc, C.fst_inr]
    have hm_snd : C.comp (G2.map C.snd) m = C.zero := by
      apply coprodDesc_ext C
      · rw [C.comp_assoc, coprodDesc_inl, ← G2.map_comp, C.snd_inl,
            reduced_map_zero C hG2, C.zero_comp]
      · rw [C.comp_assoc, coprodDesc_inr, snd_crossEffectInc, C.zero_comp]
    have hm_nab : C.comp (G2.map (nabla C X)) m =
        coprodDesc C (C.id (G2.obj X)) (additivizationRel G2 X) := by
      apply coprodDesc_ext C
      · rw [C.comp_assoc, coprodDesc_inl, ← G2.map_comp, nabla_inl, G2.map_id, coprodDesc_inl]
      · rw [C.comp_assoc, coprodDesc_inr, coprodDesc_inr, additivizationRel]
    calc
      C.comp (αApp X) (G1.map (C.fst (X := G2.obj X) (Y := crossEffectObj G2 X X)))
          = C.add (C.comp (αApp X) (G1.map (C.comp (G2.map C.fst) m)))
                  (C.comp (αApp X) (G1.map (C.comp (G2.map C.snd) m))) := by
              rw [hm_fst, hm_snd, reduced_map_zero C hG1, C.comp_zero, add_zero]
      _ = C.add (C.comp (C.comp (αApp X) (G1.map (G2.map C.fst))) (G1.map m))
                (C.comp (C.comp (αApp X) (G1.map (G2.map C.snd))) (G1.map m)) := by
              rw [G1.map_comp, G1.map_comp, C.comp_assoc, C.comp_assoc]
      _ = C.add (C.comp (C.comp (H.map C.fst) (αApp (C.biprod X X))) (G1.map m))
                (C.comp (C.comp (H.map C.snd) (αApp (C.biprod X X))) (G1.map m)) := by
              rw [← hα_nat C.fst, ← hα_nat C.snd]
      _ = C.comp (C.comp (C.add (H.map C.fst) (H.map C.snd)) (αApp (C.biprod X X)))
            (G1.map m) := by
              rw [← C.add_comp, ← C.add_comp]
      _ = C.comp (C.comp (H.map (nabla C X)) (αApp (C.biprod X X))) (G1.map m) := by
              rw [← hH, ← nabla]
      _ = C.comp (C.comp (αApp X) (G1.map (G2.map (nabla C X)))) (G1.map m) := by
              rw [hα_nat (nabla C X)]
      _ = C.comp (αApp X) (G1.map (C.comp (G2.map (nabla C X)) m)) := by
              rw [C.comp_assoc, ← G1.map_comp]
      _ = C.comp (αApp X) (G1.map (coprodDesc C (C.id (G2.obj X)) (additivizationRel G2 X))) := by
              rw [hm_nab]
  have hβ_ex : ∀ X : C.Obj,
      ∃ w : C.Hom (G1.obj (G2a.obj X)) (H.obj X),
        C.comp w (G1.map (q2.app X)) = αApp X := by
    intro X
    rcases (hcoeq X).2 (αApp X) (hα_eq X) with ⟨w, hw, _⟩
    exact ⟨w, hw⟩
  let βApp : ∀ X : C.Obj, C.Hom (G1.obj (G2a.obj X)) (H.obj X) :=
    fun X => Classical.choose (hβ_ex X)
  have hβ_spec : ∀ X : C.Obj, C.comp (βApp X) (G1.map (q2.app X)) = αApp X :=
    fun X => Classical.choose_spec (hβ_ex X)
  have hβ_nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
      C.comp (H.map f) (βApp X) = C.comp (βApp Y) (G1.map (G2a.map f)) := by
    intro X Y f
    apply isCoequalizer_epi C (hcoeq X)
    calc
      C.comp (C.comp (H.map f) (βApp X)) (G1.map (q2.app X))
          = C.comp (H.map f) (αApp X) := by rw [C.comp_assoc, hβ_spec X]
      _ = C.comp (αApp Y) (G1.map (G2.map f)) := hα_nat f
      _ = C.comp (βApp Y) (C.comp (G1.map (q2.app Y)) (G1.map (G2.map f))) := by
            rw [← hβ_spec Y, C.comp_assoc]
      _ = C.comp (βApp Y) (C.comp (G1.map (G2a.map f)) (G1.map (q2.app X))) := by
            rw [← G1.map_comp, ← q2.naturality f, G1.map_comp]
      _ = C.comp (C.comp (βApp Y) (G1.map (G2a.map f))) (G1.map (q2.app X)) :=
            (C.comp_assoc _ _ _).symm
  have hβ_vanish : ∀ X : C.Obj,
      C.comp (βApp X) (additivizationRel G1 (G2a.obj X)) = C.zero := by
    intro X
    let Y := G2a.obj X
    let inv : C.Hom (C.biprod Y Y) (G2a.obj (C.biprod X X)) :=
      coprodDesc C (G2a.map C.inl) (G2a.map C.inr)
    have hinv_fst : C.comp (G2a.map C.fst) inv = C.fst := by
      apply coprodDesc_ext C
      · rw [C.comp_assoc, coprodDesc_inl, ← G2a.map_comp, C.fst_inl, G2a.map_id, C.fst_inl]
      · rw [C.comp_assoc, coprodDesc_inr, ← G2a.map_comp, C.fst_inr,
            additive_map_zero C hG2a, C.fst_inr]
    have hinv_snd : C.comp (G2a.map C.snd) inv = C.snd := by
      apply coprodDesc_ext C
      · rw [C.comp_assoc, coprodDesc_inl, ← G2a.map_comp, C.snd_inl,
            additive_map_zero C hG2a, C.snd_inl]
      · rw [C.comp_assoc, coprodDesc_inr, ← G2a.map_comp, C.snd_inr, G2a.map_id, C.snd_inr]
    have hinv_nab : C.comp (G2a.map (nabla C X)) inv = nabla C Y := by
      apply coprodDesc_ext C
      · rw [C.comp_assoc, coprodDesc_inl, ← G2a.map_comp, nabla_inl, G2a.map_id, nabla_inl]
      · rw [C.comp_assoc, coprodDesc_inr, ← G2a.map_comp, nabla_inr, G2a.map_id, nabla_inr]
    calc
      C.comp (βApp X) (additivizationRel G1 Y)
          = C.comp (C.comp (βApp X) (G1.map (C.comp (G2a.map (nabla C X)) inv)))
              (crossEffectInc G1 Y Y) := by
                rw [additivizationRel, hinv_nab, C.comp_assoc]
      _ = C.comp (C.comp (C.comp (βApp X) (G1.map (G2a.map (nabla C X)))) (G1.map inv))
              (crossEffectInc G1 Y Y) := by
                rw [G1.map_comp, ← C.comp_assoc]
      _ = C.comp (C.comp (C.comp (H.map (nabla C X)) (βApp (C.biprod X X))) (G1.map inv))
              (crossEffectInc G1 Y Y) := by
                rw [← hβ_nat (nabla C X)]
      _ = C.add
            (C.comp (C.comp (C.comp (H.map C.fst) (βApp (C.biprod X X))) (G1.map inv))
              (crossEffectInc G1 Y Y))
            (C.comp (C.comp (C.comp (H.map C.snd) (βApp (C.biprod X X))) (G1.map inv))
              (crossEffectInc G1 Y Y)) := by
                rw [nabla, hH, C.add_comp, C.add_comp, C.add_comp]
      _ = C.add
            (C.comp (βApp X) (C.comp (G1.map (C.comp (G2a.map C.fst) inv))
              (crossEffectInc G1 Y Y)))
            (C.comp (βApp X) (C.comp (G1.map (C.comp (G2a.map C.snd) inv))
              (crossEffectInc G1 Y Y))) := by
                rw [hβ_nat C.fst, hβ_nat C.snd,
                    C.comp_assoc (βApp X), C.comp_assoc (βApp X),
                    C.comp_assoc (βApp X), C.comp_assoc (βApp X),
                    ← G1.map_comp, ← G1.map_comp]
      _ = C.add (C.comp (βApp X) C.zero) (C.comp (βApp X) C.zero) := by
                rw [hinv_fst, hinv_snd, fst_crossEffectInc, snd_crossEffectInc]
      _ = C.zero := by rw [C.comp_zero, C.zero_add]
  have hγ_ex : ∀ X : C.Obj,
      ∃ w : C.Hom (G1a.obj (G2a.obj X)) (H.obj X),
        C.comp w (q1.app (G2a.obj X)) = βApp X := by
    intro X
    rcases (hq1 (G2a.obj X)).2 (βApp X) (hβ_vanish X) with ⟨w, hw, _⟩
    exact ⟨w, hw⟩
  let γApp : ∀ X : C.Obj, C.Hom (G1a.obj (G2a.obj X)) (H.obj X) :=
    fun X => Classical.choose (hγ_ex X)
  have hγ_spec : ∀ X : C.Obj, C.comp (γApp X) (q1.app (G2a.obj X)) = βApp X :=
    fun X => Classical.choose_spec (hγ_ex X)
  let γ : NatTrans (EndoFunctor.comp G1a G2a) H := {
    app := γApp
    naturality := fun {X Y} f => by
      apply isCoker_epi C (hq1 (G2a.obj X))
      calc
        C.comp (C.comp (H.map f) (γApp X)) (q1.app (G2a.obj X))
            = C.comp (H.map f) (βApp X) := by rw [C.comp_assoc, hγ_spec X]
        _ = C.comp (βApp Y) (G1.map (G2a.map f)) := hβ_nat f
        _ = C.comp (γApp Y) (C.comp (q1.app (G2a.obj Y)) (G1.map (G2a.map f))) := by
              rw [← hγ_spec Y, C.comp_assoc]
        _ = C.comp (γApp Y) (C.comp (G1a.map (G2a.map f)) (q1.app (G2a.obj X))) := by
              rw [← q1.naturality (G2a.map f)]
        _ = C.comp (C.comp (γApp Y) (G1a.map (G2a.map f))) (q1.app (G2a.obj X)) :=
              (C.comp_assoc _ _ _).symm
  }
  refine ⟨γ, ?_, ?_⟩
  · apply natTrans_ext C
    intro X
    show C.comp (γApp X) (C.comp (q1.app (G2a.obj X)) (G1.map (q2.app X))) = αApp X
    rw [← C.comp_assoc, hγ_spec X, hβ_spec X]
  · intro γ' hγ'
    apply natTrans_ext C
    intro X
    let γ'X : C.Hom (G1a.obj (G2a.obj X)) (H.obj X) := γ'.app X
    have hX : C.comp γ'X (C.comp (q1.app (G2a.obj X)) (G1.map (q2.app X))) = αApp X :=
      congrArg (fun τ => τ.app X) hγ'
    change γ'X = γApp X
    apply isCoker_epi C (hq1 (G2a.obj X))
    apply isCoequalizer_epi C (hcoeq X)
    calc
      C.comp (C.comp γ'X (q1.app (G2a.obj X))) (G1.map (q2.app X))
          = C.comp γ'X (C.comp (q1.app (G2a.obj X)) (G1.map (q2.app X))) :=
            C.comp_assoc _ _ _
      _ = αApp X := hX
      _ = C.comp (βApp X) (G1.map (q2.app X)) := (hβ_spec X).symm
      _ = C.comp (C.comp (γApp X) (q1.app (G2a.obj X))) (G1.map (q2.app X)) := by
            rw [hγ_spec X]

/-! ## Part 3: Resolution of Remark 2 (cokernel preservation forces additivity) -/

private theorem isCoker_id_zeroObj :
    IsCoker C (C.id C.zeroObj) (C.id C.zeroObj) := by
  refine ⟨by rw [C.id_comp, C.zeroObj_id], ?_⟩
  intro Z v _
  refine ⟨v, C.comp_id v, ?_⟩
  intro w' hw'
  rw [← hw', C.comp_id]

private theorem isCoker_inl_snd (A B : C.Obj) :
    IsCoker C (C.inl (X := A) (Y := B)) (C.snd (X := A) (Y := B)) := by
  refine ⟨C.snd_inl, ?_⟩
  intro Z v hv
  refine ⟨C.comp v C.inr, ?_, ?_⟩
  · apply coprodDesc_ext C
    · rw [C.comp_assoc, C.snd_inl, C.comp_zero, hv]
    · rw [C.comp_assoc, C.snd_inr, C.comp_id]
  · intro w' hw'
    rw [← hw', C.comp_assoc, C.snd_inr, C.comp_id]

/-- Part 3: Any endofunctor preserving all cokernels is reduced and additive. -/
private theorem part3 (G : EndoFunctor C) (hG : PreservesCokernels G) :
    IsReduced G ∧ IsAdditive G := by
  have hRed : IsReduced G := by
    have h0 := hG (C.id C.zeroObj) (C.id C.zeroObj) (isCoker_id_zeroObj C)
    have hid := h0.1
    rw [G.map_id, C.id_comp] at hid
    exact hid
  refine ⟨hRed, ?_⟩
  have hBiprod : ∀ A B : C.Obj,
      C.add (C.comp (G.map (C.inl (X := A) (Y := B))) (G.map C.fst))
            (C.comp (G.map (C.inr (X := A) (Y := B))) (G.map C.snd)) =
        C.id (G.obj (C.biprod A B)) := by
    intro A B
    have hcok := hG (C.inl (X := A) (Y := B)) (C.snd (X := A) (Y := B)) (isCoker_inl_snd C A B)
    let e : C.Hom (G.obj (C.biprod A B)) (G.obj (C.biprod A B)) :=
      sub C (C.id (G.obj (C.biprod A B)))
        (C.add (C.comp (G.map C.inl) (G.map C.fst))
               (C.comp (G.map C.inr) (G.map C.snd)))
    have he1 : C.comp e (G.map C.inl) = C.zero := by
      show C.comp (sub C _ _) (G.map C.inl) = C.zero
      rw [sub_comp, C.id_comp, C.add_comp,
          C.comp_assoc, ← G.map_comp, C.fst_inl, G.map_id, C.comp_id,
          C.comp_assoc, ← G.map_comp, C.snd_inl, reduced_map_zero C hRed,
          C.comp_zero, add_zero, sub_self]
    have he2 : C.comp e (G.map C.inr) = C.zero := by
      show C.comp (sub C _ _) (G.map C.inr) = C.zero
      rw [sub_comp, C.id_comp, C.add_comp,
          C.comp_assoc, ← G.map_comp, C.fst_inr, reduced_map_zero C hRed,
          C.comp_zero, C.zero_add,
          C.comp_assoc, ← G.map_comp, C.snd_inr, G.map_id, C.comp_id, sub_self]
    rcases hcok.2 e he1 with ⟨h, hh, _⟩
    have hh0 : h = C.zero := by
      calc
        h = C.comp h (C.id (G.obj B)) := (C.comp_id h).symm
        _ = C.comp h (G.map (C.comp (C.snd (X := A) (Y := B)) C.inr)) := by rw [C.snd_inr, G.map_id]
        _ = C.comp (C.comp h (G.map C.snd)) (G.map C.inr) := by rw [G.map_comp, C.comp_assoc]
        _ = C.comp e (G.map C.inr) := by rw [hh]
        _ = C.zero := he2
    have he0 : e = C.zero := by rw [← hh, hh0, C.zero_comp]
    exact (eq_of_sub_eq_zero C he0).symm
  intro X Y f g
  have hfg : C.add f g = C.comp (nabla C Y) (prodLift C f g) := (nabla_prodLift C f g).symm
  calc
    G.map (C.add f g) = C.comp (G.map (nabla C Y)) (G.map (prodLift C f g)) := by
          rw [hfg, G.map_comp]
    _ = C.comp (G.map (nabla C Y))
          (C.comp (C.id (G.obj (C.biprod Y Y))) (G.map (prodLift C f g))) := by
          rw [C.id_comp]
    _ = C.comp (G.map (nabla C Y))
          (C.comp (C.add (C.comp (G.map C.inl) (G.map C.fst))
                         (C.comp (G.map C.inr) (G.map C.snd)))
                  (G.map (prodLift C f g))) := by
          rw [← hBiprod Y Y]
    _ = C.add
          (C.comp (C.comp (G.map (nabla C Y)) (G.map C.inl))
                  (C.comp (G.map C.fst) (G.map (prodLift C f g))))
          (C.comp (C.comp (G.map (nabla C Y)) (G.map C.inr))
                  (C.comp (G.map C.snd) (G.map (prodLift C f g)))) := by
          rw [C.add_comp, C.comp_add,
              C.comp_assoc, C.comp_assoc,
              ← C.comp_assoc (G.map (nabla C Y)), ← C.comp_assoc (G.map (nabla C Y))]
    _ = C.add (G.map f) (G.map g) := by
          rw [← G.map_comp (nabla C Y) C.inl, nabla_inl, G.map_id, C.id_comp,
              ← G.map_comp (nabla C Y) C.inr, nabla_inr, G.map_id, C.id_comp,
              ← G.map_comp C.fst, fst_prodLift,
              ← G.map_comp C.snd, snd_prodLift]

/-! ## Part 4: Resolution of Remark 1 (non-reduced functors and reduction) -/

private theorem biprod_zeroObj_isZeroObj :
    IsZeroObj C (C.biprod C.zeroObj C.zeroObj) := by
  show C.id (C.biprod C.zeroObj C.zeroObj) = C.zero
  rw [← C.biprod_id,
      hom_from_zeroObj C C.zeroObj_id (C.inl (X := C.zeroObj) (Y := C.zeroObj)),
      hom_from_zeroObj C C.zeroObj_id (C.inr (X := C.zeroObj) (Y := C.zeroObj)),
      C.zero_comp, C.zero_comp, C.zero_add]

private theorem part4 (F : EndoFunctor C) :
    IsZeroObj C (crossEffectObj F C.zeroObj C.zeroObj) ∧
    IsIso C (C.cokerMap (additivizationRel F C.zeroObj)) ∧
    ∃ (Fbar : EndoFunctor C) (p : NatTrans F Fbar),
      IsReduced Fbar ∧
      ∀ A : C.Obj,
        IsCoker C (F.map (C.zero (X := C.zeroObj) (Y := A))) (p.app A) ∧
        IsIso C (prodLift C (F.map (C.zero (X := A) (Y := C.zeroObj))) (p.app A)) := by
  have h00 : IsZeroObj C (C.biprod C.zeroObj C.zeroObj) := biprod_zeroObj_isZeroObj C
  have hIncZero : crossEffectInc F C.zeroObj C.zeroObj = C.zero := by
    have hcomp : C.comp (C.inl (X := C.zeroObj) (Y := C.zeroObj)) C.fst =
        C.id (C.biprod C.zeroObj C.zeroObj) := by
      rw [h00, hom_from_zeroObj C C.zeroObj_id C.inl, C.zero_comp]
    calc
      crossEffectInc F C.zeroObj C.zeroObj
          = C.comp (C.id (F.obj (C.biprod C.zeroObj C.zeroObj)))
              (crossEffectInc F C.zeroObj C.zeroObj) := (C.id_comp _).symm
      _ = C.comp (F.map (C.comp C.inl C.fst)) (crossEffectInc F C.zeroObj C.zeroObj) := by
            rw [hcomp, F.map_id]
      _ = C.comp (F.map C.inl) (C.comp (F.map C.fst) (crossEffectInc F C.zeroObj C.zeroObj)) := by
            rw [F.map_comp, C.comp_assoc]
      _ = C.comp (F.map C.inl) C.zero := by rw [fst_crossEffectInc]
      _ = C.zero := C.comp_zero _
  have hCrossZero : IsZeroObj C (crossEffectObj F C.zeroObj C.zeroObj) := by
    apply C.kerMap_mono (crossProj F C.zeroObj C.zeroObj)
    change C.comp (crossEffectInc F C.zeroObj C.zeroObj) (C.id _) =
      C.comp (crossEffectInc F C.zeroObj C.zeroObj) C.zero
    rw [C.comp_id, C.comp_zero, hIncZero]
  have hRelZero : additivizationRel F C.zeroObj = C.zero := by
    rw [additivizationRel, hIncZero, C.comp_zero]
  have hCokerIso : IsIso C (C.cokerMap (additivizationRel F C.zeroObj)) := by
    have hzero : C.comp (C.id (F.obj C.zeroObj)) (additivizationRel F C.zeroObj) = C.zero := by
      rw [hRelZero, C.comp_zero]
    refine ⟨C.cokerDesc (additivizationRel F C.zeroObj) (C.id (F.obj C.zeroObj)) hzero, ?_, ?_⟩
    · exact C.cokerDesc_cokerMap _ _ _
    · apply C.cokerMap_epi (additivizationRel F C.zeroObj)
      rw [C.comp_assoc, C.cokerDesc_cokerMap, C.comp_id, C.id_comp]
  -- Reduction Fbar(A) = coker(F(0 -> A))
  have hmap_zero : ∀ {A B : C.Obj} (f : C.Hom A B),
      C.comp (C.comp (C.cokerMap (F.map (C.zero (X := C.zeroObj) (Y := B)))) (F.map f))
        (F.map (C.zero (X := C.zeroObj) (Y := A))) = C.zero := by
    intro A B f
    rw [C.comp_assoc, ← F.map_comp, C.comp_zero, C.cokerMap_comp]
  let Fbar : EndoFunctor C := {
    obj := fun A => C.cokerObj (F.map (C.zero (X := C.zeroObj) (Y := A)))
    map := fun f => C.cokerDesc _
      (C.comp (C.cokerMap (F.map (C.zero (X := C.zeroObj) (Y := _)))) (F.map f))
      (hmap_zero f)
    map_id := fun A => by
      apply C.cokerMap_epi (F.map (C.zero (X := C.zeroObj) (Y := A)))
      rw [C.cokerDesc_cokerMap, F.map_id, C.comp_id, C.id_comp]
    map_comp := fun g f => by
      apply C.cokerMap_epi (F.map (C.zero (X := C.zeroObj) (Y := _)))
      rw [C.cokerDesc_cokerMap, C.comp_assoc, C.cokerDesc_cokerMap,
          ← C.comp_assoc, C.cokerDesc_cokerMap, C.comp_assoc, F.map_comp]
  }
  let p : NatTrans F Fbar := {
    app := fun A => C.cokerMap (F.map (C.zero (X := C.zeroObj) (Y := A)))
    naturality := fun _ => C.cokerDesc_cokerMap _ _ _
  }
  have hFbarRed : IsReduced Fbar := by
    apply C.cokerMap_epi (F.map (C.zero (X := C.zeroObj) (Y := C.zeroObj)))
    rw [C.id_comp, C.zero_comp]
    have h0id : F.map (C.zero (X := C.zeroObj) (Y := C.zeroObj)) = C.id (F.obj C.zeroObj) := by
      rw [← C.zeroObj_id, F.map_id]
    calc
      C.cokerMap (F.map (C.zero (X := C.zeroObj) (Y := C.zeroObj)))
          = C.comp (C.cokerMap (F.map (C.zero (X := C.zeroObj) (Y := C.zeroObj))))
              (C.id (F.obj C.zeroObj)) := (C.comp_id _).symm
      _ = C.comp (C.cokerMap (F.map (C.zero (X := C.zeroObj) (Y := C.zeroObj))))
              (F.map (C.zero (X := C.zeroObj) (Y := C.zeroObj))) := by rw [← h0id]
      _ = C.zero := C.cokerMap_comp _
  refine ⟨hCrossZero, hCokerIso, Fbar, p, hFbarRed, ?_⟩
  intro A
  refine ⟨isCoker_cokerMap C _, ?_⟩
  let i0A : C.Hom (F.obj C.zeroObj) (F.obj A) := F.map (C.zero (X := C.zeroObj) (Y := A))
  let pA0 : C.Hom (F.obj A) (F.obj C.zeroObj) := F.map (C.zero (X := A) (Y := C.zeroObj))
  have hpA0_i0A : C.comp pA0 i0A = C.id (F.obj C.zeroObj) := by
    show C.comp (F.map (C.zero (X := A) (Y := C.zeroObj)))
      (F.map (C.zero (X := C.zeroObj) (Y := A))) = C.id (F.obj C.zeroObj)
    rw [← F.map_comp, C.zero_comp, ← C.zeroObj_id, F.map_id]
  let rem : C.Hom (F.obj A) (F.obj A) := sub C (C.id (F.obj A)) (C.comp i0A pA0)
  have hrem : C.comp rem i0A = C.zero := by
    show C.comp (sub C (C.id (F.obj A)) (C.comp i0A pA0)) i0A = C.zero
    rw [sub_comp, C.id_comp, C.comp_assoc, hpA0_i0A, C.comp_id, sub_self]
  let sec : C.Hom (Fbar.obj A) (F.obj A) := C.cokerDesc i0A rem hrem
  have hsec : C.comp sec (p.app A) = rem := C.cokerDesc_cokerMap i0A rem hrem
  let inv : C.Hom (C.biprod (F.obj C.zeroObj) (Fbar.obj A)) (F.obj A) :=
    coprodDesc C i0A sec
  refine ⟨inv, ?_, ?_⟩
  · show C.comp (coprodDesc C i0A sec) (prodLift C pA0 (p.app A)) = C.id (F.obj A)
    show C.comp (C.add (C.comp i0A C.fst) (C.comp sec C.snd)) (prodLift C pA0 (p.app A)) =
      C.id (F.obj A)
    rw [C.add_comp, C.comp_assoc, fst_prodLift, C.comp_assoc, snd_prodLift, hsec]
    show C.add (C.comp i0A pA0) (C.add (C.id (F.obj A)) (C.neg (C.comp i0A pA0))) = C.id (F.obj A)
    rw [C.add_comm (C.id (F.obj A)), ← C.add_assoc, C.add_neg, C.zero_add]
  · apply coprodDesc_ext C
    · apply prodLift_ext C
      · rw [C.comp_assoc, coprodDesc_inl, ← C.comp_assoc, fst_prodLift, hpA0_i0A,
            C.id_comp, C.fst_inl]
      · rw [C.comp_assoc, coprodDesc_inl, ← C.comp_assoc, snd_prodLift,
            C.cokerMap_comp, C.id_comp, C.snd_inl]
    · apply prodLift_ext C
      · rw [C.comp_assoc, coprodDesc_inr, ← C.comp_assoc, fst_prodLift, C.id_comp, C.fst_inr]
        apply C.cokerMap_epi i0A
        rw [C.comp_assoc, hsec, C.zero_comp]
        show C.comp pA0 (sub C (C.id (F.obj A)) (C.comp i0A pA0)) = C.zero
        rw [comp_sub, C.comp_id, ← C.comp_assoc, hpA0_i0A, C.id_comp, sub_self]
      · rw [C.comp_assoc, coprodDesc_inr, ← C.comp_assoc, snd_prodLift, C.id_comp, C.snd_inr]
        apply C.cokerMap_epi i0A
        rw [C.comp_assoc, hsec, C.id_comp]
        show C.comp (p.app A) (sub C (C.id (F.obj A)) (C.comp i0A pA0)) = p.app A
        rw [comp_sub, C.comp_id, ← C.comp_assoc, C.cokerMap_comp, C.zero_comp, sub_zero]

end Helpers

private theorem main_proof : type_of% @OMA.S_mo_362283.main := by
  intro C
  exact ⟨part1 C, part2 C, part3 C, part4 C⟩

end OMA.P_mo_362283

theorem OMA.solution : type_of% @OMA.S_mo_362283.main :=
  OMA.P_mo_362283.main_proof
