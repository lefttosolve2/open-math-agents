import OMAStatements.S_mo_389628
import Mathlib

/-!
Write `f ; g` for `m M f g`.  Precomposition with the unit `a c` and postcomposition with the
counit `b d` are invertible functors, with inverses `ip`, `iq`.  The left action sends `f` to the
unique `f'` with `a ; f' = f ; a`, the right action sends `g` to the unique `g'` with
`g' ; b = b ; g`, and the hom isomorphism sends `h` to the unique `h'` with `h' ; b = a ; h`.
All the laws follow from associativity and unit laws after cancelling `a ; -` or `- ; b`.
-/

open CategoryTheory in
open OMA.S_mo_389628 in
theorem OMA.solution : type_of% @OMA.S_mo_389628.main := by
  intro X M q hL _ C D L R a b hpre hpost
  have hP : ∀ (c : C) (d : D), ∃ G : M.H c.val d.val ⥤ M.H (L c).val d.val,
      G ⋙ pre M (a c) = 𝟭 _ ∧ pre M (a c) ⋙ G = 𝟭 _ := by
    intro c d
    have hi := hpre c d
    exact ⟨(inv (pre M (z := d.val) (a c)).toCatHom).toFunctor,
      congrArg Cat.Hom.toFunctor (IsIso.inv_hom_id (pre M (z := d.val) (a c)).toCatHom),
      congrArg Cat.Hom.toFunctor (IsIso.hom_inv_id (pre M (z := d.val) (a c)).toCatHom)⟩
  have hQ : ∀ (c : C) (d : D), ∃ G : M.H c.val d.val ⥤ M.H c.val (R d).val,
      G ⋙ post M (b d) = 𝟭 _ ∧ post M (b d) ⋙ G = 𝟭 _ := by
    intro c d
    have hi := hpost c d
    exact ⟨(inv (post M (x := c.val) (b d)).toCatHom).toFunctor,
      congrArg Cat.Hom.toFunctor (IsIso.inv_hom_id (post M (x := c.val) (b d)).toCatHom),
      congrArg Cat.Hom.toFunctor (IsIso.hom_inv_id (post M (x := c.val) (b d)).toCatHom)⟩
  choose ip hip1 hip2 using hP
  choose iq hiq1 hiq2 using hQ
  have injpre : ∀ {P : Cat} (c : C) (d : D) (f g : P ⥤ M.H (L c).val d.val),
      m M (K (a c)) f = m M (K (a c)) g → f = g := by
    intro P c d f g h
    have h2 : (f ⋙ pre M (a c)) ⋙ ip c d = (g ⋙ pre M (a c)) ⋙ ip c d :=
      congrArg (fun t => t ⋙ ip c d) h
    rw [Functor.assoc, Functor.assoc, hip2, Functor.comp_id, Functor.comp_id] at h2
    exact h2
  have injpost : ∀ {P : Cat} (c : C) (d : D) (f g : P ⥤ M.H c.val (R d).val),
      m M f (K (b d)) = m M g (K (b d)) → f = g := by
    intro P c d f g h
    have h2 : (f ⋙ post M (b d)) ⋙ iq c d = (g ⋙ post M (b d)) ⋙ iq c d :=
      congrArg (fun t => t ⋙ iq c d) h
    rw [Functor.assoc, Functor.assoc, hiq2, Functor.comp_id, Functor.comp_id] at h2
    exact h2
  have preip : ∀ {P : Cat} (c : C) (d : D) (g : P ⥤ M.H c.val d.val),
      m M (K (a c)) (g ⋙ ip c d) = g := by
    intro P c d g
    have h : (g ⋙ ip c d) ⋙ pre M (a c) = g := by
      rw [Functor.assoc, hip1, Functor.comp_id]
    exact h
  have postiq : ∀ {P : Cat} (c : C) (d : D) (g : P ⥤ M.H c.val d.val),
      m M (g ⋙ iq c d) (K (b d)) = g := by
    intro P c d g
    have h : (g ⋙ iq c d) ⋙ post M (b d) = g := by
      rw [Functor.assoc, hiq1, Functor.comp_id]
    exact h
  obtain ⟨Fm, hF⟩ : ∃ Fm : ∀ x y : C, M.H x.val y.val ⥤ M.H (L x).val (L y).val,
      ∀ {P : Cat} (x y : C) (f : P ⥤ M.H x.val y.val),
        m M (K (a x)) (f ⋙ Fm x y) = m M f (K (a y)) :=
    ⟨fun x y => post M (a y) ⋙ ip x (L y), fun x y f => preip x (L y) (f ⋙ post M (a y))⟩
  obtain ⟨Gm, hG⟩ : ∃ Gm : ∀ x y : D, M.H x.val y.val ⥤ M.H (R x).val (R y).val,
      ∀ {P : Cat} (x y : D) (g : P ⥤ M.H x.val y.val),
        m M (g ⋙ Gm x y) (K (b y)) = m M (K (b x)) g :=
    ⟨fun x y => pre M (b x) ⋙ iq (R x) y, fun x y g => postiq (R x) y (g ⋙ pre M (b x))⟩
  obtain ⟨em, hE⟩ : ∃ em : ∀ (c : C) (d : D), M.H (L c).val d.val ≅ M.H c.val (R d).val,
      ∀ {P : Cat} (c : C) (d : D) (h : P ⥤ M.H (L c).val d.val),
        m M (h ⋙ (em c d).hom.toFunctor) (K (b d)) = m M (K (a c)) h :=
    ⟨fun c d =>
      { hom := (pre M (a c) ⋙ iq c d).toCatHom
        inv := (post M (b d) ⋙ ip c d).toCatHom
        hom_inv_id := Cat.Hom.ext (by
          show pre M (a c) ⋙ ((iq c d ⋙ post M (b d)) ⋙ ip c d) = 𝟭 _
          rw [hiq1, Functor.id_comp, hip2])
        inv_hom_id := Cat.Hom.ext (by
          show post M (b d) ⋙ ((ip c d ⋙ pre M (a c)) ⋙ iq c d) = 𝟭 _
          rw [hip1, Functor.id_comp, hiq2]) },
      fun c d h => postiq c d (h ⋙ pre M (a c))⟩
  refine ⟨{ F := ⟨Fm, ?_, ?_⟩, G := ⟨Gm, ?_, ?_⟩, e := em, left := ?_, right := ?_ }⟩
  · intro P x
    apply injpre x (L x)
    rw [hF x x (K (M.id x.val)), hL.l, hL.r]
  · intro P x y z f g
    apply injpre x (L z)
    rw [hF x z (m M f g), ← hL.assoc (K (a x)) (f ⋙ Fm x y) (g ⋙ Fm y z), hF x y f,
      hL.assoc f (K (a y)) (g ⋙ Fm y z), hF y z g, hL.assoc f g (K (a z))]
  · intro P d
    apply injpost (R d) d
    rw [hG d d (K (M.id d.val)), hL.r, hL.l]
  · intro P x y z f g
    apply injpost (R x) z
    rw [hG x z (m M f g), hL.assoc (f ⋙ Gm x y) (g ⋙ Gm y z) (K (b z)), hG y z g,
      ← hL.assoc (f ⋙ Gm x y) (K (b y)) g, hG x y f, hL.assoc (K (b x)) f g]
  · intro P x y d f h
    apply injpost x d
    rw [hE x d (m M (f ⋙ Fm x y) h), ← hL.assoc (K (a x)) (f ⋙ Fm x y) h, hF x y f,
      hL.assoc f (K (a y)) h, hL.assoc f (h ⋙ (em y d).hom.toFunctor) (K (b d)), hE y d h]
  · intro P c d e' h g
    apply injpost c e'
    rw [hE c e' (m M h g), hL.assoc (h ⋙ (em c d).hom.toFunctor) (g ⋙ Gm d e') (K (b e')),
      hG d e' g, ← hL.assoc (h ⋙ (em c d).hom.toFunctor) (K (b d)) g, hE c d h,
      hL.assoc (K (a c)) h g]
