import OMAStatements.S_mo_304958

/-!
The two terminal-fiber tests separate the arities of free arrows
from purity and substitution. The order argument below also works
when binary meets do not generally exist.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits OMA.S_mo_304958

namespace OMA.PolyLift

universe v w u t

variable {C : Type u} [Category.{v} C] {D : Type t} [Category.{w} D]
  {L : C ⥤ D} {R : D ⥤ C}

theorem codes [HasPullbacks C] (j : L ⊣ R) : Polynomial (L ⋙ R) ↔ FreeArities L := by
  constructor
  · rintro ⟨E, B, p, e, eg, ef⟩
    refine ⟨E, B, p, fun Y X => (j.homEquiv Y (L.obj X)).trans (e Y X), ?_, ?_⟩
    · intro Y X Z a g
      simp only [Equiv.trans_apply, j.homEquiv_naturality_right]
      exact eg _ g
    · intro W Y X f a
      simp only [Equiv.trans_apply, j.homEquiv_naturality_left]
      exact ef f _
  · rintro ⟨E, B, p, e, eg, ef⟩
    refine ⟨E, B, p, fun Y X => (j.homEquiv Y (L.obj X)).symm.trans (e Y X), ?_, ?_⟩
    · intro Y X Z a g
      simp only [Equiv.trans_apply, Functor.comp_map, j.homEquiv_naturality_right_symm]
      exact eg _ g
    · intro W Y X f a
      simp only [Equiv.trans_apply, j.homEquiv_naturality_left_symm]
      exact ef f _

variable [HasTerminal C]

/-- Cancel the right pullback over the terminal object. -/
theorem atOne {F G : C ⥤ C} (α : F ⟶ G) :
    Cart α ↔ ∀ (Y X : C) (a : Y ⟶ F.obj (⊤_ C)) (b : Y ⟶ G.obj X),
      a ≫ α.app (⊤_ C) = b ≫ G.map (terminal.from X) →
      ∃! u : Y ⟶ F.obj X, u ≫ F.map (terminal.from X) = a ∧ u ≫ α.app X = b := by
  constructor
  · intro h Y X a b he
    have p := h (terminal.from X)
    exact ⟨p.lift a b he, ⟨p.lift_fst a b he, p.lift_snd a b he⟩,
      fun _ hc => p.hom_ext (hc.1.trans (p.lift_fst a b he).symm)
        (hc.2.trans (p.lift_snd a b he).symm)⟩
  intro h X Z f
  have ht : ∀ W : C, IsPullback (F.map (terminal.from W)) (α.app W)
      (α.app (⊤_ C)) (G.map (terminal.from W)) := by
    intro W
    refine IsPullback.mk' (α.naturality _) ?_ ?_
    · intro Y k l ha hb
      exact (h Y W (k ≫ F.map (terminal.from W)) (k ≫ α.app W)
        (by rw [Category.assoc, α.naturality, Category.assoc])).unique
          ⟨rfl, rfl⟩ ⟨ha.symm, hb.symm⟩
    · intro Y a b he
      exact (h Y W a b he).exists
  refine IsPullback.of_right ?_ (α.naturality f) (ht Z)
  rw [← F.map_comp, ← G.map_comp, terminal.comp_from]
  exact ht X

omit [HasTerminal C] in
theorem pure_image (j : L ⊣ R) {Y X : C} (f : Y ⟶ X) :
    j.homEquiv Y (L.obj X) (L.map f) = f ≫ j.unit.app X := by
  simpa only [Category.comp_id, j.homEquiv_id] using
    j.homEquiv_naturality_left f (𝟙 (L.obj X))

theorem purity (j : L ⊣ R) : Cart j.unit ↔ PureMaps L := by
  rw [atOne]
  have lc (Y X : C) (v : L.obj Y ⟶ L.obj X) :
      (∃! f : Y ⟶ X, L.map f = v) ↔
      ∃! f : Y ⟶ X, f ≫ terminal.from X = terminal.from Y ∧
        f ≫ j.unit.app X = (j.homEquiv Y (L.obj X)) v := by
    apply existsUnique_congr
    intro f
    rw [terminal.comp_from, eq_self, true_and, ← pure_image j,
        (j.homEquiv Y (L.obj X)).injective.eq_iff]
  constructor
  · intro h Y X v hv
    apply (lc Y X v).mpr
    apply h Y X (terminal.from Y) _
    change terminal.from Y ≫ j.unit.app (⊤_ C) =
      j.homEquiv _ _ v ≫ R.map (L.map (terminal.from X))
    rw [← pure_image, ← j.homEquiv_naturality_right, hv]
  · intro h Y X a b he
    change Y ⟶ (⊤_ C) at a
    obtain ⟨v, rfl⟩ := (j.homEquiv Y (L.obj X)).surjective b
    rw [terminal.hom_ext a (terminal.from Y)] at he ⊢
    apply (lc Y X v).mp
    apply h Y X v
    apply (j.homEquiv _ _).injective
    rw [j.homEquiv_naturality_right, pure_image]
    exact he.symm

theorem faithful (j : L ⊣ R) (h : Cart j.unit) : L.Faithful := by
  constructor
  intro X Y f g he
  have hp := (purity j).mp h X Y (L.map g) (by rw [← L.map_comp, terminal.comp_from])
  exact hp.unique he rfl

theorem subst_test (j : L ⊣ R) : Cart j.toMonad.μ ↔ Substitution j := by
  rw [atOne]
  have lc (Y X : C) (b : L.obj Y ⟶ L.obj (R.obj (L.obj (⊤_ C))))
      (v : L.obj Y ⟶ L.obj X) :
      (∃! h : L.obj Y ⟶ L.obj (R.obj (L.obj X)),
        h ≫ L.map (R.map (L.map (terminal.from X))) = b ∧
        h ≫ j.counit.app (L.obj X) = v) ↔
      ∃! u : Y ⟶ R.obj (L.obj (R.obj (L.obj X))),
        u ≫ R.map (L.map (R.map (L.map (terminal.from X)))) = j.homEquiv _ _ b ∧
        u ≫ R.map (j.counit.app (L.obj X)) = j.homEquiv _ _ v := by
    apply (j.homEquiv Y (L.obj (R.obj (L.obj X)))).existsUnique_congr
    intro h
    rw [← j.homEquiv_naturality_right, ← j.homEquiv_naturality_right,
      (j.homEquiv _ _).injective.eq_iff]
    exact and_congr Iff.rfl (j.homEquiv Y (L.obj X)).injective.eq_iff.symm
  constructor
  · intro h Y X b v he
    apply (lc Y X b v).mpr
    apply h Y X (j.homEquiv _ _ b) (j.homEquiv _ _ v)
    change j.homEquiv _ _ b ≫ R.map (j.counit.app _) =
      j.homEquiv _ _ v ≫ R.map (L.map (terminal.from X))
    rw [← j.homEquiv_naturality_right, he, j.homEquiv_naturality_right]
  · intro h Y X a w he
    obtain ⟨b, rfl⟩ := (j.homEquiv Y (L.obj (R.obj (L.obj (⊤_ C))))).surjective a
    obtain ⟨v, rfl⟩ := (j.homEquiv Y (L.obj X)).surjective w
    apply (lc Y X b v).mp
    apply h
    apply (j.homEquiv _ _).injective
    rw [j.homEquiv_naturality_right, j.homEquiv_naturality_right]
    exact he

variable {A : Type u} [PartialOrder A] {f g : A → A}

theorem reflected (gc : GaloisConnection f g) :
    Reflects f ↔ ∀ x, g (f x) = x := by
  constructor
  · intro h x
    exact le_antisymm ((h _ _).mp (gc.l_u_le _)) (gc.le_u_l x)
  · intro h x y
    rw [gc x (f y), h y]

theorem unit_cut (gc : GaloisConnection f g) : CartUnit (g ∘ f) ↔ Reflects f := by
  rw [reflected gc]
  constructor
  · intro h x
    exact le_antisymm (h x (g (f x)) (gc.le_u_l x) _ le_rfl le_rfl) (gc.le_u_l x)
  · intro h x y _ z _ hz
    exact hz.trans (h x).le

theorem cutoff [OrderTop A] (gc : GaloisConnection f g) :
    ThinPolynomial (g ∘ f) ↔ Cut f := by
  constructor
  · rintro ⟨a, b, _, ex, ar⟩
    refine ⟨b, ?_, ?_⟩
    · intro y
      have hy := ((ar y y).mp (gc.le_u_l y)).1
      obtain ⟨r, hr⟩ := ex y hy
      refine ⟨r, hr, le_antisymm ?_ (gc.monotone_l hr.1)⟩
      exact (gc y (f r)).mpr ((ar r y).mpr ⟨hy, r, hr, le_rfl⟩)
    · intro r s hr _ he
      obtain ⟨_, x, hx, hxs⟩ := (ar s r).mp ((gc r (f s)).mp he)
      exact (hx.2.2 r le_rfl hr).trans hxs
  · rintro ⟨b, ex, ref⟩
    refine ⟨⊤, b, le_top, fun y _ => ?_, ?_⟩
    · obtain ⟨r, hr, _⟩ := ex y
      exact ⟨r, hr⟩
    · intro x y
      change y ≤ g (f x) ↔ _
      rw [← gc y (f x)]
      constructor
      · intro he
        obtain ⟨r, hr, er⟩ := ex y
        obtain ⟨s, hs, es⟩ := ex x
        rw [er, es] at he
        exact ⟨le_top, r, hr, (ref _ _ hr.2.1 hs.2.1 he).trans hs.1⟩
      · rintro ⟨_, r, hr, h⟩
        obtain ⟨s, hs, es⟩ := ex y
        rw [es]
        exact gc.monotone_l ((hr.2.2 s hs.1 hs.2.1).trans h)

theorem identity_cut [OrderTop A] (h : Reflects f) : Cut f :=
  ⟨⊤, fun y => ⟨y, ⟨le_rfl, le_top, fun _ l _ => l⟩, rfl⟩,
    fun _ _ _ _ he => (h _ _).mp he⟩

end OMA.PolyLift

open OMA.PolyLift

theorem OMA.solution : type_of% @OMA.S_mo_304958.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C _ _ _ D _ L R j
    refine ⟨codes j, ?_, faithful j⟩
    change (Polynomial (L ⋙ R) ∧ Cart j.unit ∧ Cart j.toMonad.μ) ↔ _
    rw [codes j, purity j, subst_test j]
  · intro A _ f g gc
    exact ⟨unit_cut gc, reflected gc⟩
  · intro A _ _ f g gc
    refine ⟨cutoff gc, fun h => (unit_cut gc).mp h.2.1, fun h => ?_⟩
    refine ⟨(cutoff gc).mpr (identity_cut h), (unit_cut gc).mpr h, ?_⟩
    intro x y _ z _ hz
    exact hz.trans (gc.le_u_l _)
  · intro A _ b
    let f := fun x => x ⊓ b
    let g := fun x => b ⇨ x
    have gc : GaloisConnection f g := fun _ _ => le_himp_iff.symm
    refine ⟨gc, ?_, ?_, (cutoff gc).mpr ?_, (unit_cut gc).trans ?_⟩
    · intro x y
      simp [inf_left_comm, inf_comm]
    · intro x y
      exact inf_sup_right x y b
    · refine ⟨b, fun y => ⟨f y, ⟨inf_le_left, inf_le_right, fun _ => le_inf⟩, ?_⟩, ?_⟩
      · simp [f]
      · intro r s hr hs he
        simpa only [f, inf_eq_left.mpr hr, inf_eq_left.mpr hs] using he
    · constructor
      · intro h
        exact top_unique ((h ⊤ b).mp (by simp [f]))
      · rintro rfl x y
        simp [f]

end
