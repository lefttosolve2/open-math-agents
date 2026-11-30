import OMAStatements.S_mo_292344

-- Problem: is a retract of a contractible augmented simplicial set contractible? (MathOverflow 292344)
-- Upstream: formal-conjectures statements/mo-292344.lean (declaration OMA.S_mo_292344.main)
-- Credit: @yhay81
-- Disproof: M = {1, e} with e e = e (one object), Y = M with a freely added initial object z.
-- The nerve of Y has the contraction "put z in front" (all identities follow from the simplicial
-- identities and uniqueness of arrows out of z); the nerve of M is a retract of it (u maps to e),
-- but has no contraction: t t = s^0 t forces t(vertex) = 1, while d^1 t(e) = t d^0 (e) forces e.

namespace OMA.P292344

/-! The monoid `{1, e}` with `e e = e` as a one-object category (`false` is `1`, `true` is `e`). -/

inductive MO | pt

/-! `M` with a freely added initial object `z`. -/

inductive YO | z | s

def YH : YO → YO → Type
  | YO.z, _ => Unit
  | YO.s, YO.z => Empty
  | YO.s, YO.s => Bool

def yid : ∀ a : YO, YH a a
  | YO.z => ()
  | YO.s => false

def ycomp : ∀ {a b c : YO}, YH a b → YH b c → YH a c
  | YO.z, _, _, _, _ => ()
  | YO.s, YO.s, YO.s, f, g => (f : Bool) || (g : Bool)
  | YO.s, YO.z, _, f, _ => nomatch (f : Empty)
  | YO.s, YO.s, YO.z, _, g => nomatch (g : Empty)

def rmap : ∀ {a b : YO}, YH a b → Bool
  | YO.z, YO.z, _ => false
  | YO.z, YO.s, _ => true
  | YO.s, YO.s, f => f
  | YO.s, YO.z, f => nomatch (f : Empty)

open CategoryTheory

instance catM : Category MO where
  Hom _ _ := Bool
  id _ := false
  comp f g := f || g
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

instance catY : Category YO where
  Hom := YH
  id := yid
  comp := ycomp
  id_comp {a b} f := by
    cases a <;> cases b
    · rfl
    · rfl
    · change Empty at f; exact f.elim
    · change Bool at f; cases f <;> rfl
  comp_id {a b} f := by
    cases a <;> cases b
    · rfl
    · rfl
    · change Empty at f; exact f.elim
    · change Bool at f; cases f <;> rfl
  assoc {a b c d} f g h := by
    cases a <;> cases b <;> cases c <;> cases d
    all_goals first
      | rfl
      | (change Empty at f; exact f.elim)
      | (change Empty at g; exact g.elim)
      | (change Empty at h; exact h.elim)
      | (change Bool at f g h; cases f <;> cases g <;> cases h <;> rfl)

instance subZ (b : YO) : Subsingleton (YO.z ⟶ b) := ⟨fun _ _ => rfl⟩

def incl : MO ⥤ YO where
  obj _ := YO.s
  map {X Y} f := show YH YO.s YO.s from (show Bool from f)
  map_id _ := rfl
  map_comp _ _ := rfl

def retr : YO ⥤ MO where
  obj _ := MO.pt
  map f := rmap f
  map_id a := by cases a <;> rfl
  map_comp {a b c} f g := by
    cases a <;> cases b <;> cases c
    all_goals first
      | rfl
      | (change Empty at f; exact f.elim)
      | (change Empty at g; exact g.elim)
      | (change Bool at f g; cases f <;> cases g <;> rfl)

theorem incl_retr : incl ⋙ retr = 𝟭 MO := rfl

open Opposite Simplicial

theorem homz {a b : YO} (ha : a = YO.z) (f g : a ⟶ b) : f = g := by
  subst ha; exact Subsingleton.elim _ _

/-- A category viewed as an augmented simplicial set (augmented to a point). -/
def augN (C : Type) [Category.{0} C] : SSet.Augmented.{0} where
  left := nerve C
  right := PUnit
  hom := { app := fun _ => TypeCat.ofHom (fun _ => PUnit.unit) }

/-- Put the initial object in front. -/
def tY (n : ℕ) (x : ComposableArrows YO n) : ComposableArrows YO (n + 1) :=
  x.precomp (show YH YO.z (x.obj 0) from ())

theorem dd (X : SSet.{0}) {n : ℕ} (j : Fin (n + 2)) (y : X _⦋n + 2⦌) :
    X.δ 0 (X.δ j.succ y) = X.δ j (X.δ 0 y) := by
  have := SimplicialObject.δ_comp_δ X (i := 0) (j := j) (Fin.zero_le _)
  exact ConcreteCategory.congr_hom this y

theorem ds (X : SSet.{0}) {n : ℕ} (j : Fin (n + 1)) (y : X _⦋n + 1⦌) :
    X.δ 0 (X.σ j.succ y) = X.σ j (X.δ 0 y) := by
  have := SimplicialObject.δ_comp_σ_of_le X (i := 0) (j := j) (Fin.zero_le _)
  exact ConcreteCategory.congr_hom this y

theorem dself (X : SSet.{0}) {n : ℕ} (y : X _⦋n⦌) : X.δ 0 (X.σ 0 y) = y := by
  have := SimplicialObject.δ_comp_σ_self X (i := (0 : Fin (n + 1)))
  exact ConcreteCategory.congr_hom this y

/-- Elements of the nerve with initial vertex `z` are equal when their faces `δ₀` are. -/
theorem extz {n : ℕ} (F G : ComposableArrows YO (n + 1)) (hF : F.obj' 0 = YO.z)
    (hG : G.obj' 0 = YO.z) (h : F.δ₀ = G.δ₀) : F = G := by
  apply ComposableArrows.ext_succ (hF.trans hG.symm) h
  exact homz hF _ _

theorem pa0 {m : ℕ} (p : Fin (m + 1)) : p.predAbove (0 : Fin (m + 2)) = 0 := by
  rw [Fin.predAbove_of_le_castSucc _ _ (Fin.zero_le _)]
  rfl

def contrY : OMA.S_mo_292344.Contraction (augN YO) where
  t' _ := ComposableArrows.mk₀ YO.z
  t n x := tY n x
  d0_t' _ := rfl
  d0_t _ _ := rfl
  d1_t x := ComposableArrows.ext₀ rfl
  di_t n i x := by
    apply extz
    · show (tY (n + 1) x).obj ((i.succ).succAbove 0) = YO.z
      rw [Fin.succ_succAbove_zero]; rfl
    · rfl
    · have := dd (nerve YO) i (tY (n + 1) x)
      exact this
  si_t n i x := by
    apply extz
    · show (tY n x).obj ((i.succ).predAbove 0) = YO.z
      rw [pa0]; rfl
    · rfl
    · have := ds (nerve YO) i (tY n x)
      exact this
  t_t' _ := by
    apply extz
    · rfl
    · show (ComposableArrows.mk₀ YO.z).obj ((0 : Fin 1).predAbove 0) = YO.z
      rfl
    · exact (dself (nerve YO) (ComposableArrows.mk₀ YO.z)).symm
  t_t n x := by
    apply extz
    · rfl
    · show (tY n x).obj ((0 : Fin (n + 2)).predAbove 0) = YO.z
      rw [pa0]; rfl
    · exact (dself (nerve YO) (tY n x)).symm

theorem mk1_inj {f g : MO.pt ⟶ MO.pt}
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) : f = g := by
  have := congrArg (fun F : ComposableArrows MO 1 => (F.map' 0 1 : Bool)) h
  exact this

theorem noContr (c : OMA.S_mo_292344.Contraction (augN MO)) : False := by
  have vtx : ∀ u v : ComposableArrows MO 0, u = v := fun u v => ComposableArrows.ext₀ rfl
  let E : ComposableArrows MO 1 := ComposableArrows.mk₁ (show MO.pt ⟶ MO.pt from true)
  let a : ComposableArrows MO 1 := c.t 0 (c.t' PUnit.unit)
  have h1 : (nerve MO).δ 2 ((nerve MO).σ 0 a) = a := by
    have e1 := c.t_t 0 (c.t' PUnit.unit)
    have e2 := c.di_t 0 1 a
    have e3 : c.t 1 a = (nerve MO).σ 0 a := e1
    rw [e3] at e2
    refine e2.trans ?_
    exact congrArg (c.t 0) (vtx _ _)
  have h2 : (nerve MO).δ 2 ((nerve MO).σ 0 a) = (nerve MO).σ 0 ((nerve MO).δ 1 a) :=
    ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_σ_of_gt (nerve MO) (i := (1 : Fin 2)) (j := (0 : Fin 1))
        (by decide)) a
  have ha : a = ComposableArrows.mk₁ (𝟙 MO.pt) := by
    rw [← h1, h2, vtx ((nerve MO).δ 1 a) (ComposableArrows.mk₀ MO.pt), nerve.σ₀_mk₀_eq]
  obtain ⟨x0, x1, x2, g, h, hw⟩ := ComposableArrows.mk₂_surjective (c.t 1 E)
  cases x0; cases x1; cases x2
  have e3 : (nerve MO).δ 0 (c.t 1 E) = E := c.d0_t 1 E
  have e4 : (nerve MO).δ 1 (c.t 1 E) = c.t 0 ((nerve MO).δ 0 E) := c.di_t 0 0 E
  rw [hw, nerve.δ₀_mk₂_eq] at e3
  rw [hw, nerve.δ₁_mk₂_eq, vtx ((nerve MO).δ 0 E) (c.t' PUnit.unit)] at e4
  have hh : (h : Bool) = true := mk1_inj e3
  have e5 := e4.trans ha
  have hg := mk1_inj e5
  change ((g : Bool) || (h : Bool)) = false at hg
  rw [hh, Bool.or_true] at hg
  exact Bool.noConfusion hg

def iA : augN MO ⟶ augN YO where
  left := nerveMap incl
  right := 𝟙 _

def rA : augN YO ⟶ augN MO where
  left := nerveMap retr
  right := 𝟙 _

theorem iA_rA : iA ≫ rA = 𝟙 (augN MO) := by
  apply Comma.hom_ext
  · rfl
  · rfl

end OMA.P292344

open OMA.S_mo_292344 OMA.P292344 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292344.main) := by
  intro h
  obtain ⟨c⟩ := h (augN MO) (augN YO) ⟨iA, rA, iA_rA⟩ ⟨contrY⟩
  exact noContr c
