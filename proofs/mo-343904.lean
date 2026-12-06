import OMAStatements.S_mo_343904

/-!
# MathOverflow 343904: π₀ does not commute with homotopy limits (disproof)

Counterexample: `J = WalkingCospan`, every `X_j = nerve (SingleObj G)` with `G = ℤ/2`
(a Kan complex with one vertex), both maps induced by the trivial homomorphism.
Then `lim π₀ X` is a point, while the vertices of `holim X` carry the edge invariant
`inv α = e₁ * e₂ ∈ G` (the group elements of the two `1`-simplices `left → one`,
`right → one` of the weight at `one`); along an edge both get multiplied by the same
element `h`, and `h * h = 1`. Two vertices with different invariants have the same image
under the comparison map, so it is not injective.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite

section KanSec

open SSet

namespace KanNerveGroupoid

universe v u

lemma arrow_mk_conj {C : Type u} [Category.{v} C] {X Y X' Y' : C} (h : X' = X) (h' : Y = Y')
    (f : X ⟶ Y) : Arrow.mk (eqToHom h ≫ f ≫ eqToHom h') = Arrow.mk f := by
  subst h h'
  simp

lemma arrow_L1 {C : Type u} [Groupoid.{v} C] {xa xb xi : C} (ua : xi ⟶ xa) (ub : xi ⟶ xb)
    {y0 y1 y2 : C} (f : y0 ⟶ y1) (f' : y1 ⟶ y2)
    (h1 : Arrow.mk ua = Arrow.mk f) (h2 : Arrow.mk ub = Arrow.mk (f ≫ f')) :
    Arrow.mk (inv ua ≫ ub) = Arrow.mk f' := by
  obtain ⟨hX, hY, hp⟩ := (Arrow.mk_eq_mk_iff _ _).1 h1
  subst hX hY hp
  obtain ⟨hX, hY, hp⟩ := (Arrow.mk_eq_mk_iff _ _).1 h2
  subst hY hp
  simp

lemma arrow_L2 {C : Type u} [Category.{v} C] {xa xb xi : C} (p : xa ⟶ xi) (q : xi ⟶ xb)
    {y0 y1 y2 : C} (f : y0 ⟶ y1) (f' : y1 ⟶ y2)
    (h1 : Arrow.mk p = Arrow.mk f) (h2 : Arrow.mk q = Arrow.mk f') :
    Arrow.mk (p ≫ q) = Arrow.mk (f ≫ f') := by
  obtain ⟨hX, hY, hp⟩ := (Arrow.mk_eq_mk_iff _ _).1 h1
  subst hX hY hp
  obtain ⟨hX, hY, hp⟩ := (Arrow.mk_eq_mk_iff _ _).1 h2
  subst hY hp
  simp

lemma arrow_L3 {C : Type u} [Groupoid.{v} C] {xa xb xi : C} (p : xa ⟶ xi) (q : xb ⟶ xi)
    {y0 y1 y2 : C} (f : y0 ⟶ y1) (f' : y1 ⟶ y2)
    (h1 : Arrow.mk p = Arrow.mk (f ≫ f')) (h2 : Arrow.mk q = Arrow.mk f') :
    Arrow.mk (p ≫ inv q) = Arrow.mk f := by
  obtain ⟨hX, hY, hp⟩ := (Arrow.mk_eq_mk_iff _ _).1 h1
  subst hX hY hp
  obtain ⟨hX, hY, hp⟩ := (Arrow.mk_eq_mk_iff _ _).1 h2
  subst hX hp
  simp

lemma nerve_hom_ext {C : Type u} [Category.{v} C] {K : SSet.{max u v}} {φ ψ : K ⟶ nerve C}
    (h : ∀ s : K _⦋1⦌, φ.app _ s = ψ.app _ s) : φ = ψ := by
  ext ⟨m⟩ x
  induction m using SimplexCategory.rec with | _ m
  obtain _ | m := m
  · have fac := SimplexCategory.δ_comp_σ_self (n := 0) (i := (0 : Fin 1))
    dsimp at fac
    simpa [← NatTrans.naturality_apply, ← Functor.map_comp_apply, ← op_comp, fac] using
      congr_arg ((nerve C).map (SimplexCategory.δ 0).op) (h (K.map (SimplexCategory.σ 0).op x))
  · apply (IsStrictSegal.segal (X := nerve C) (m + 1)).injective
    apply Path.ext'
    intro k
    simp only [spine_arrow]
    simp [← NatTrans.naturality_apply, h]

lemma card_le_of_ne {n : ℕ} {i a b j : Fin (n + 3)} (hji : j ≠ i) (hja : j ≠ a) (hjb : j ≠ b) :
    Finset.card ({i, a, b} : Finset (Fin (n + 3))) ≤ n + 2 := by
  have := Finset.card_lt_univ_of_notMem (s := ({i, a, b} : Finset (Fin (n + 3)))) (x := j)
    (by simp [hji, hja, hjb])
  simp only [Fintype.card_fin] at this
  omega

lemma card_iia {n : ℕ} (i a : Fin (n + 3)) :
    Finset.card ({i, i, a} : Finset (Fin (n + 3))) ≤ n + 2 := by
  rw [Finset.insert_eq_of_mem (by simp)]
  exact Finset.card_le_two.trans (by omega)

lemma card_iai {n : ℕ} (i a : Fin (n + 3)) :
    Finset.card ({i, a, i} : Finset (Fin (n + 3))) ≤ n + 2 := by
  rw [Finset.insert_eq_of_mem (by simp)]
  exact Finset.card_le_two.trans (by omega)

section

variable {C : Type u} [Groupoid.{u} C] {n : ℕ} {i : Fin (n + 3)}
  (g : (Λ[n + 2, i] : SSet.{u}) ⟶ nerve C)

/-- vertices -/
def vx (a : Fin (n + 3)) : C :=
  nerveEquiv (g.app (op ⦋0⦌) (horn.const n i a (op ⦋0⦌)))

/-- edges -/
def E (a b : Fin (n + 3)) (hab : a ≤ b) (H : Finset.card ({i, a, b} : Finset (Fin (n + 3))) ≤ n + 2) :
    ComposableArrows C 1 :=
  g.app (op ⦋1⦌) (horn.edge (n + 2) i a b hab H)

lemma E_left (a b : Fin (n + 3)) (hab : a ≤ b)
    (H : Finset.card ({i, a, b} : Finset (Fin (n + 3))) ≤ n + 2) :
    (E g a b hab H).left = vx g a := by
  have h1 : (Λ[n + 2, i] : SSet.{u}).δ 1 (horn.edge (n + 2) i a b hab H) =
      horn.const n i a (op ⦋0⦌) := by
    apply Subtype.ext
    apply SSet.stdSimplex.ext
    intro k
    fin_cases k
    rfl
  have h2 := congrArg (fun y => nerveEquiv (g.app (op ⦋0⦌) y)) h1
  simp only at h2
  rw [vx, ← h2, SimplicialObject.δ, NatTrans.naturality_apply]
  rfl

lemma E_right (a b : Fin (n + 3)) (hab : a ≤ b)
    (H : Finset.card ({i, a, b} : Finset (Fin (n + 3))) ≤ n + 2) :
    (E g a b hab H).right = vx g b := by
  have h1 : (Λ[n + 2, i] : SSet.{u}).δ 0 (horn.edge (n + 2) i a b hab H) =
      horn.const n i b (op ⦋0⦌) := by
    apply Subtype.ext
    apply SSet.stdSimplex.ext
    intro k
    fin_cases k
    rfl
  have h2 := congrArg (fun y => nerveEquiv (g.app (op ⦋0⦌) y)) h1
  simp only at h2
  rw [vx, ← h2, SimplicialObject.δ, NatTrans.naturality_apply]
  rfl

/-- arrows between vertices -/
def arr (a b : Fin (n + 3)) (hab : a ≤ b)
    (H : Finset.card ({i, a, b} : Finset (Fin (n + 3))) ≤ n + 2) : vx g a ⟶ vx g b :=
  eqToHom (E_left g a b hab H).symm ≫ (E g a b hab H).hom ≫ eqToHom (E_right g a b hab H)

lemma arr_arrow (a b : Fin (n + 3)) (hab : a ≤ b)
    (H : Finset.card ({i, a, b} : Finset (Fin (n + 3))) ≤ n + 2) :
    Arrow.mk (arr g a b hab H) = Arrow.mk (E g a b hab H).hom :=
  arrow_mk_conj _ _ _

/-- triangles in the horn -/
def triS (a b c : Fin (n + 3)) (hab : a ≤ b) (hbc : b ≤ c) (j : Fin (n + 3))
    (hji : j ≠ i) (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c) :
    (Λ[n + 2, i] : SSet.{u}) _⦋2⦌ :=
  ⟨SSet.stdSimplex.triangle a b c hab hbc, by
    rw [mem_horn_iff_notMem_range]
    refine ⟨j, hji, ?_⟩
    rintro ⟨k, hk⟩
    fin_cases k
    exacts [hja hk.symm, hjb hk.symm, hjc hk.symm]⟩

lemma tri_rel (a b c : Fin (n + 3)) (hab : a ≤ b) (hbc : b ≤ c) (j : Fin (n + 3))
    (hji : j ≠ i) (hja : j ≠ a) (hjb : j ≠ b) (hjc : j ≠ c) :
    ∃ (y0 y1 y2 : C) (f : y0 ⟶ y1) (f' : y1 ⟶ y2),
      Arrow.mk (E g a b hab (card_le_of_ne hji hja hjb)).hom = Arrow.mk f ∧
      Arrow.mk (E g b c hbc (card_le_of_ne hji hjb hjc)).hom = Arrow.mk f' ∧
      Arrow.mk (E g a c (hab.trans hbc) (card_le_of_ne hji hja hjc)).hom =
        Arrow.mk (f ≫ f') := by
  let S : ComposableArrows C 2 := g.app _ (triS a b c hab hbc j hji hja hjb hjc)
  refine ⟨_, _, _, S.map' 0 1, S.map' 1 2, ?_, ?_, ?_⟩
  · have h1 : (Λ[n + 2, i] : SSet.{u}).δ 2 (triS a b c hab hbc j hji hja hjb hjc) =
        horn.edge (n + 2) i a b hab (card_le_of_ne hji hja hjb) := by
      apply Subtype.ext
      apply SSet.stdSimplex.ext
      intro k
      fin_cases k <;> rfl
    have : E g a b hab (card_le_of_ne hji hja hjb) = (nerve C).δ 2 S := by
      rw [E, ← h1, SimplicialObject.δ, NatTrans.naturality_apply]
      rfl
    rw [this]
    rfl
  · have h1 : (Λ[n + 2, i] : SSet.{u}).δ 0 (triS a b c hab hbc j hji hja hjb hjc) =
        horn.edge (n + 2) i b c hbc (card_le_of_ne hji hjb hjc) := by
      apply Subtype.ext
      apply SSet.stdSimplex.ext
      intro k
      fin_cases k <;> rfl
    have : E g b c hbc (card_le_of_ne hji hjb hjc) = (nerve C).δ 0 S := by
      rw [E, ← h1, SimplicialObject.δ, NatTrans.naturality_apply]
      rfl
    rw [this]
    rfl
  · have h1 : (Λ[n + 2, i] : SSet.{u}).δ 1 (triS a b c hab hbc j hji hja hjb hjc) =
        horn.edge (n + 2) i a c (hab.trans hbc) (card_le_of_ne hji hja hjc) := by
      apply Subtype.ext
      apply SSet.stdSimplex.ext
      intro k
      fin_cases k <;> rfl
    have : E g a c (hab.trans hbc) (card_le_of_ne hji hja hjc) = (nerve C).δ 1 S := by
      rw [E, ← h1, SimplicialObject.δ, NatTrans.naturality_apply]
      rfl
    rw [this, ← S.map'_comp 0 1 2]
    rfl

/-- the arrow from vertex `i` to vertex `a` -/
noncomputable def uu (a : Fin (n + 3)) : vx g i ⟶ vx g a :=
  if h : i ≤ a then arr g i a h (card_iia i a)
  else inv (arr g a i (le_of_lt (not_le.1 h)) (card_iai i a))

lemma uu_of_le {a : Fin (n + 3)} (h : i ≤ a) : uu g a = arr g i a h (card_iia i a) := dif_pos h

lemma uu_of_lt {a : Fin (n + 3)} (h : a < i) :
    uu g a = inv (arr g a i h.le (card_iai i a)) := dif_neg (not_le.2 h)

/-- the filler -/
noncomputable def FF : ComposableArrows C (n + 2) where
  obj := vx g
  map {a b} _ := inv (uu g a) ≫ uu g b
  map_id _ := by simp
  map_comp _ _ := by simp

/-- the filler as a map of simplicial sets -/
noncomputable def phi : (Δ[n + 2] : SSet.{u}) ⟶ nerve C := SSet.yonedaEquiv.symm (FF g)

lemma edge_eq (a b : Fin (n + 3)) (hab : a ≤ b) (j : Fin (n + 3))
    (hji : j ≠ i) (hja : j ≠ a) (hjb : j ≠ b) :
    (phi g).app (op ⦋1⦌) (SSet.stdSimplex.edge (n + 2) a b hab) =
      E g a b hab (card_le_of_ne hji hja hjb) := by
  apply ComposableArrows.arrowEquiv.injective
  change Arrow.mk (inv (uu g a) ≫ uu g b) =
    Arrow.mk (E g a b hab (card_le_of_ne hji hja hjb)).hom
  rcases le_or_gt i a with hia | hai
  · obtain ⟨y0, y1, y2, f, f', h1, h2, h3⟩ := tri_rel g i a b hia hab j hji hji hja hjb
    rw [h2]
    apply arrow_L1 _ _ f f'
    · rw [uu_of_le g hia, arr_arrow]; exact h1
    · rw [uu_of_le g (hia.trans hab), arr_arrow]; exact h3
  · rcases le_or_gt i b with hib | hbi
    · obtain ⟨y0, y1, y2, f, f', h1, h2, h3⟩ := tri_rel g a i b hai.le hib j hji hja hji hjb
      rw [h3, uu_of_lt g hai, IsIso.inv_inv, uu_of_le g hib]
      apply arrow_L2 _ _ f f'
      · rw [arr_arrow]; exact h1
      · rw [arr_arrow]; exact h2
    · obtain ⟨y0, y1, y2, f, f', h1, h2, h3⟩ := tri_rel g a b i hab hbi.le j hji hja hjb hji
      rw [h1, uu_of_lt g hai, IsIso.inv_inv, uu_of_lt g hbi]
      apply arrow_L3 _ _ f f'
      · rw [arr_arrow]; exact h3
      · rw [arr_arrow]; exact h2

lemma app_val (t : (Λ[n + 2, i] : SSet.{u}) _⦋1⦌) :
    (phi g).app _ t.1 = g.app _ t := by
  obtain ⟨j, hji, hj⟩ := (mem_horn_iff_notMem_range t.1 i).1 t.2
  have hab : t.1 0 ≤ t.1 1 := SSet.stdSimplex.monotone_apply t.1 (by decide)
  have hja : j ≠ t.1 0 := fun h => hj ⟨0, h.symm⟩
  have hjb : j ≠ t.1 1 := fun h => hj ⟨1, h.symm⟩
  have ht : t = horn.edge (n + 2) i (t.1 0) (t.1 1) hab (card_le_of_ne hji hja hjb) := by
    apply Subtype.ext
    apply SSet.stdSimplex.ext
    intro k
    fin_cases k <;> rfl
  have e1 : (phi g).app _ t.1 =
      (phi g).app _ (SSet.stdSimplex.edge (n + 2) (t.1 0) (t.1 1) hab) :=
    congrArg (fun y => (phi g).app _ y) (congrArg Subtype.val ht)
  rw [e1, edge_eq g _ _ hab j hji hja hjb]
  exact (congrArg (fun y => g.app _ y) ht).symm

end

theorem kan_nerve_of_groupoid (C : Type u) [Groupoid.{u} C] : KanComplex (nerve C) := by
  rw [KanComplex.iff]
  intro n i f hf
  obtain _ | n := n
  · have hi : i.rev ≠ i := by fin_cases i <;> decide
    refine ⟨SSet.stdSimplex.map (SimplexCategory.σ 0) ≫ f i.rev hi, fun j hj => ?_⟩
    obtain rfl : j = i.rev := by fin_cases i <;> fin_cases j <;> simp_all
    have h : SimplexCategory.δ i.rev ≫ SimplexCategory.σ 0 = 𝟙 _ := Subsingleton.elim _ _
    have h' : SSet.stdSimplex.δ i.rev ≫ SSet.stdSimplex.map (SimplexCategory.σ 0) = 𝟙 _ := by
      have := CategoryTheory.Functor.map_comp SSet.stdSimplex (SimplexCategory.δ i.rev)
        (SimplexCategory.σ 0)
      rw [h] at this
      exact this.symm.trans (CategoryTheory.Functor.map_id SSet.stdSimplex ⦋0⦌)
    rw [← Category.assoc, h', Category.id_comp]
  · refine ⟨phi hf.desc, fun j hj => ?_⟩
    rw [← hf.ι_desc j hj]
    apply nerve_hom_ext
    intro s
    have h1 := app_val hf.desc ((horn.ι i j hj).app _ s)
    have h2 : ((horn.ι i j hj).app _ s).1 = (SSet.stdSimplex.δ j).app _ s := by
      rw [← horn.ι_ι i j hj]
      rfl
    rw [h2] at h1
    exact h1

end KanNerveGroupoid

end KanSec

/-! ## Counterexample data -/

namespace OMA.CE343904

open OMA.S_mo_343904

/-- The group `ℤ/2`, written multiplicatively. -/
abbrev G : Type := Multiplicative (ZMod 2)

/-- The one-object groupoid `BG`. -/
abbrev BG : Type := SingleObj G

/-- The nerve of `BG`. -/
noncomputable abbrev N : SSet.{0} := nerve BG

/-- The trivial functor `BG ⥤ BG` (every morphism goes to `1`). -/
def triv : BG ⥤ BG := SingleObj.mapHom G G 1

/-- The induced map on nerves. -/
noncomputable def fN : N ⟶ N := nerveMap triv

/-- The map of the diagram on a morphism of `WalkingCospan`. -/
noncomputable def XdMap {x y : WalkingCospan} (h : WidePullbackShape.Hom x y) : N ⟶ N :=
  match h with
  | WidePullbackShape.Hom.id _ => 𝟙 N
  | WidePullbackShape.Hom.term _ => fN

/-- The diagram: the cospan `N → N ← N` with both maps `fN` (objects constantly `N`). -/
noncomputable def Xd : WalkingCospan ⥤ SSet.{0} where
  obj _ := N
  map h := XdMap h
  map_id _ := rfl
  map_comp {x y z} h₁ h₂ := by
    change WidePullbackShape.Hom x y at h₁
    change WidePullbackShape.Hom y z at h₂
    cases h₁ <;> cases h₂ <;> rfl

/-- (Lemma 1) The nerve of a one-object groupoid is a Kan complex. -/
lemma kan_nerve_singleObj (H : Type) [Group H] : SSet.KanComplex (nerve (SingleObj H)) :=
  KanNerveGroupoid.kan_nerve_of_groupoid (SingleObj H)

lemma kan_Xd : ∀ j : WalkingCospan, SSet.KanComplex (Xd.obj j) := fun _ =>
  show SSet.KanComplex N from kan_nerve_singleObj G

/-- The group element of a `1`-simplex of `N`. -/
def getG (x : N _⦋1⦌) : G := x.hom

/-- Weights on pairs of objects of `WalkingCospan`: `left → one` gets `a`, `right → one` gets `b`. -/
def wt (a b : G) (x y : WalkingCospan) : G :=
  match x, y with
  | some WalkingPair.left, none => a
  | some WalkingPair.right, none => b
  | _, _ => 1

lemma wt_self (a b : G) (x : WalkingCospan) : wt a b x x = 1 := by
  rcases x with _ | _ | _ <;> simp [wt]

lemma wt_comp (a b : G) (x y z : WalkingCospan) (h₁ : x ⟶ y) (h₂ : y ⟶ z) :
    wt a b x z = wt a b y z * wt a b x y := by
  change WidePullbackShape.Hom x y at h₁
  change WidePullbackShape.Hom y z at h₂
  cases h₁ <;> cases h₂ <;> simp [wt_self]

/-- The functor `Over j ⥤ BG` assigning `wt a b` to morphisms. -/
def Fo (a b : G) (j : WalkingCospan) : Over j ⥤ BG where
  obj _ := SingleObj.star G
  map {U V} _ := wt a b U.left V.left
  map_id U := wt_self a b U.left
  map_comp {U V W} u v := by
    rw [SingleObj.comp_as_mul]
    exact wt_comp a b _ _ _ u.left v.left

lemma left_eq_of_hom {j : WalkingPair} {x : WalkingCospan} (h : x ⟶ some j) : x = some j := by
  change WidePullbackShape.Hom x (some j) at h
  cases h
  rfl

lemma Fo_term (a b : G) (j : WalkingPair) :
    @Over.map WalkingCospan _ (some j) none (WidePullbackShape.Hom.term j) ⋙ Fo a b none =
      Fo a b (some j) ⋙ triv := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro U V f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change wt a b U.left V.left = 1
  rw [left_eq_of_hom U.hom, left_eq_of_hom V.hom]
  exact wt_self a b _

/-- A `0`-simplex of `holim Xd`. -/
noncomputable def vertex (a b : G) : (holim Xd) _⦋0⦌ :=
  show holimWeight WalkingCospan ⦋0⦌ ⟶ Xd from
  { app := fun j =>
      { app := fun k => TypeCat.ofHom fun p => (nerveMap (Fo a b j)).app k p.1
        naturality := by
          intro k k' f
          apply ConcreteCategory.hom_ext
          rintro ⟨x, y⟩
          exact ConcreteCategory.congr_hom ((nerveMap (Fo a b j)).naturality f) x }
    naturality := by
      intro j j' g
      change WidePullbackShape.Hom j j' at g
      apply NatTrans.ext
      funext k
      apply ConcreteCategory.hom_ext
      rintro ⟨x, y⟩
      cases g with
      | id => rfl
      | term j₀ =>
        change x ⋙ (@Over.map WalkingCospan _ (some j₀) none (WidePullbackShape.Hom.term j₀) ⋙
          Fo a b none) = x ⋙ (Fo a b (some j₀) ⋙ triv)
        exact congrArg (fun F => x ⋙ F) (Fo_term a b j₀) }

/-- The unique `1`-simplex of `Δ[0]`. -/
noncomputable def pt1 : (SSet.stdSimplex.obj ⦋0⦌) _⦋1⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)

/-- The object `left → one` of `Over one`. -/
abbrev oL : Over (WalkingCospan.one) := Over.mk WalkingCospan.Hom.inl
/-- The object `right → one` of `Over one`. -/
abbrev oR : Over (WalkingCospan.one) := Over.mk WalkingCospan.Hom.inr
/-- The object `one → one` of `Over one`. -/
abbrev oI : Over (WalkingCospan.one) := Over.mk (𝟙 WalkingCospan.one)

/-- The arrow `oL ⟶ oI`. -/
def uL : oL ⟶ oI := Over.homMk WalkingCospan.Hom.inl (by rfl)
/-- The arrow `oR ⟶ oI`. -/
def uR : oR ⟶ oI := Over.homMk WalkingCospan.Hom.inr (by rfl)

/-- The `1`-simplex `(uL, pt1)` of the weight at `one`. -/
noncomputable def σL : ((holimWeight WalkingCospan ⦋0⦌).obj WalkingCospan.one) _⦋1⦌ :=
  (ComposableArrows.mk₁ uL, pt1)
/-- The `1`-simplex `(uR, pt1)` of the weight at `one`. -/
noncomputable def σR : ((holimWeight WalkingCospan ⦋0⦌).obj WalkingCospan.one) _⦋1⦌ :=
  (ComposableArrows.mk₁ uR, pt1)

/-- The edge invariant of a vertex of `holim Xd`. -/
noncomputable def inv (α : (holim Xd) _⦋0⦌) : G :=
  getG (((show holimWeight WalkingCospan ⦋0⦌ ⟶ Xd from α).app WalkingCospan.one).app _ σL) *
  getG (((show holimWeight WalkingCospan ⦋0⦌ ⟶ Xd from α).app WalkingCospan.one).app _ σR)

lemma inv_vertex (a b : G) : inv (vertex a b) = a * b := rfl

instance (j : WalkingCospan) : Quiver.IsThin (Over j) := fun _ _ =>
  ⟨fun _ _ => Over.OverMorphism.ext (Subsingleton.elim _ _)⟩

/-- In a `2`-simplex of `N`, the long edge is the product of the two short ones. -/
lemma tri (y : N _⦋2⦌) : getG (N.δ 1 y) = getG (N.δ 2 y) * getG (N.δ 0 y) := by
  obtain ⟨x₀, x₁, x₂, f, f', rfl⟩ := ComposableArrows.mk₂_surjective y
  rw [nerve.δ₁_mk₂_eq, nerve.δ₂_mk₂_eq, nerve.δ₀_mk₂_eq]
  exact mul_comm (show G from f') (show G from f)

/-- The identity `1`-simplex of `Δ[1]`. -/
noncomputable def id01 : (SSet.stdSimplex.obj ⦋1⦌) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
/-- The constant `1`-simplex of `Δ[1]` at `i`. -/
noncomputable def cst (i : Fin 2) : (SSet.stdSimplex.obj ⦋1⦌) _⦋1⦌ :=
  SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋1⦌ i)

lemma alg2 (D V e1 e0 h : G) (h1 : D = e0 * h) (h2 : D = V * e1) (hV : V = 1) :
    e1 = e0 * h := by
  rw [← h1, h2, hV, one_mul]

section Side

variable (Φ : (holimWeight WalkingCospan ⦋1⦌).obj WalkingCospan.one ⟶ N)

/-- One side of the edge computation. -/
lemma side {U : Over WalkingCospan.one} (u : U ⟶ oI)
    (hV : getG (Φ.app _ (ComposableArrows.mk₁ (𝟙 U), id01)) = 1) :
    getG (Φ.app _ (ComposableArrows.mk₁ u, cst 1)) =
      getG (Φ.app _ (ComposableArrows.mk₁ u, cst 0)) *
        getG (Φ.app _ (ComposableArrows.mk₁ (𝟙 oI), id01)) := by
  -- the two prisms' 2-simplices
  let T1 : ((holimWeight WalkingCospan ⦋1⦌).obj WalkingCospan.one) _⦋2⦌ :=
    (ComposableArrows.mk₂ u (𝟙 oI), SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 0))
  let T2 : ((holimWeight WalkingCospan ⦋1⦌).obj WalkingCospan.one) _⦋2⦌ :=
    (ComposableArrows.mk₂ (𝟙 U) u, SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 1))
  have hT : Quiver.IsThin (Over WalkingCospan.one) := inferInstance
  have nat : ∀ (i : Fin 3) (z : ((holimWeight WalkingCospan ⦋1⦌).obj WalkingCospan.one) _⦋2⦌),
      N.δ i (Φ.app _ z) = Φ.app _ (((holimWeight WalkingCospan ⦋1⦌).obj WalkingCospan.one).δ i z) :=
    fun i z => (NatTrans.naturality_apply Φ (SimplexCategory.δ i).op z).symm
  have f12 : ((holimWeight WalkingCospan ⦋1⦌).obj WalkingCospan.one).δ 2 T1 =
      (ComposableArrows.mk₁ u, cst 0) := by
    refine Prod.ext (nerve.δ₂_mk₂_eq _ _) ?_
    apply SSet.stdSimplex.ext
    intro k
    fin_cases k <;> rfl
  have f10 : ((holimWeight WalkingCospan ⦋1⦌).obj WalkingCospan.one).δ 0 T1 =
      (ComposableArrows.mk₁ (𝟙 oI), id01) := by
    refine Prod.ext (nerve.δ₀_mk₂_eq _ _) ?_
    apply SSet.stdSimplex.ext
    intro k
    fin_cases k <;> rfl
  have f11 : ((holimWeight WalkingCospan ⦋1⦌).obj WalkingCospan.one).δ 1 T1 =
      (ComposableArrows.mk₁ u, id01) := by
    refine Prod.ext ((nerve.δ₁_mk₂_eq _ _).trans
      (ComposableArrows.ext₁ rfl rfl (@Subsingleton.elim _ (hT _ _) _ _))) ?_
    apply SSet.stdSimplex.ext
    intro k
    fin_cases k <;> rfl
  have f22 : ((holimWeight WalkingCospan ⦋1⦌).obj WalkingCospan.one).δ 2 T2 =
      (ComposableArrows.mk₁ (𝟙 U), id01) := by
    refine Prod.ext (nerve.δ₂_mk₂_eq _ _) ?_
    apply SSet.stdSimplex.ext
    intro k
    fin_cases k <;> rfl
  have f20 : ((holimWeight WalkingCospan ⦋1⦌).obj WalkingCospan.one).δ 0 T2 =
      (ComposableArrows.mk₁ u, cst 1) := by
    refine Prod.ext (nerve.δ₀_mk₂_eq _ _) ?_
    apply SSet.stdSimplex.ext
    intro k
    fin_cases k <;> rfl
  have f21 : ((holimWeight WalkingCospan ⦋1⦌).obj WalkingCospan.one).δ 1 T2 =
      (ComposableArrows.mk₁ u, id01) := by
    refine Prod.ext ((nerve.δ₁_mk₂_eq _ _).trans
      (ComposableArrows.ext₁ rfl rfl (@Subsingleton.elim _ (hT _ _) _ _))) ?_
    apply SSet.stdSimplex.ext
    intro k
    fin_cases k <;> rfl
  have h1 := tri (Φ.app _ T1)
  have h2 := tri (Φ.app _ T2)
  rw [nat, nat, nat, f12, f10, f11] at h1
  rw [nat, nat, nat, f22, f20, f21] at h2
  exact alg2 _ _ _ _ _ h1 h2 hV

end Side

lemma vert_L (E : holimWeight WalkingCospan ⦋1⦌ ⟶ Xd) :
    getG ((E.app WalkingCospan.one).app _ (ComposableArrows.mk₁ (𝟙 oL), id01)) = 1 := by
  let z : ((holimWeight WalkingCospan ⦋1⦌).obj WalkingCospan.left) _⦋1⦌ :=
    (ComposableArrows.mk₁ (𝟙 (Over.mk (𝟙 WalkingCospan.left))), id01)
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (E.naturality WalkingCospan.Hom.inl) (op ⦋1⦌)) z
  have e1 : ((holimWeight WalkingCospan ⦋1⦌).map WalkingCospan.Hom.inl).app (op ⦋1⦌) z =
      (ComposableArrows.mk₁ (𝟙 oL), id01) := by
    apply Prod.ext
    · have hT : Quiver.IsThin (Over WalkingCospan.one) := inferInstance
      exact ComposableArrows.ext₁ rfl rfl (@Subsingleton.elim _ (hT _ _) _ _)
    · rfl
  have h2 : (E.app WalkingCospan.one).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 oL), id01) =
      fN.app (op ⦋1⦌) ((E.app WalkingCospan.left).app (op ⦋1⦌) z) :=
    (congrArg (fun p => (E.app WalkingCospan.one).app (op ⦋1⦌) p) e1.symm).trans h
  rw [h2]
  rfl

lemma vert_R (E : holimWeight WalkingCospan ⦋1⦌ ⟶ Xd) :
    getG ((E.app WalkingCospan.one).app _ (ComposableArrows.mk₁ (𝟙 oR), id01)) = 1 := by
  let z : ((holimWeight WalkingCospan ⦋1⦌).obj WalkingCospan.right) _⦋1⦌ :=
    (ComposableArrows.mk₁ (𝟙 (Over.mk (𝟙 WalkingCospan.right))), id01)
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (E.naturality WalkingCospan.Hom.inr) (op ⦋1⦌)) z
  have e1 : ((holimWeight WalkingCospan ⦋1⦌).map WalkingCospan.Hom.inr).app (op ⦋1⦌) z =
      (ComposableArrows.mk₁ (𝟙 oR), id01) := by
    apply Prod.ext
    · have hT : Quiver.IsThin (Over WalkingCospan.one) := inferInstance
      exact ComposableArrows.ext₁ rfl rfl (@Subsingleton.elim _ (hT _ _) _ _)
    · rfl
  have h2 : (E.app WalkingCospan.one).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 oR), id01) =
      fN.app (op ⦋1⦌) ((E.app WalkingCospan.right).app (op ⦋1⦌) z) :=
    (congrArg (fun p => (E.app WalkingCospan.one).app (op ⦋1⦌) p) e1.symm).trans h
  rw [h2]
  rfl

lemma src_L (E : holimWeight WalkingCospan ⦋1⦌ ⟶ Xd) (U : Over WalkingCospan.one) (u : U ⟶ oI)
    (i : Fin 2) :
    (((show holimWeight WalkingCospan ⦋0⦌ ⟶ Xd from
      (holim Xd).δ i E).app WalkingCospan.one).app (op ⦋1⦌) (ComposableArrows.mk₁ u, pt1)) =
      (E.app WalkingCospan.one).app (op ⦋1⦌) (ComposableArrows.mk₁ u, cst (1 - i)) := by
  change (E.app WalkingCospan.one).app (op ⦋1⦌)
    (ComposableArrows.mk₁ u, SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ i)) = _
  congr 2
  unfold cst
  congr 1
  ext k : 3
  fin_cases i <;> fin_cases k <;> rfl

lemma sq_one (h : G) : h * h = 1 := by
  revert h; decide

lemma alg (a0 b0 a1 b1 h : G) (hL : a1 = a0 * h) (hR : b1 = b0 * h) : a0 * b0 = a1 * b1 := by
  rw [hL, hR, mul_mul_mul_comm, sq_one, mul_one]

/-- (Lemma 3) The invariant is constant along edges of `holim Xd`. -/
lemma inv_edge ⦃α₀ α₁ : (holim Xd) _⦋0⦌⦄ (e : (holim Xd).Edge α₀ α₁) : inv α₀ = inv α₁ := by
  have h0 := e.src_eq
  have h1 := e.tgt_eq
  generalize e.edge = E at h0 h1
  subst h0 h1
  clear e
  revert E
  rintro (E : holimWeight WalkingCospan ⦋1⦌ ⟶ Xd)
  unfold inv
  rw [σL, σR, src_L E _ uL 1, src_L E _ uR 1, src_L E _ uL 0, src_L E _ uR 0]
  simp only [sub_self, sub_zero]
  exact alg _ _ _ _ _ (side _ uL (vert_L E)) (side _ uR (vert_R E))

/-- (Lemma 4) The comparison map identifies all vertices. -/
lemma comparison_eq (α β : (holim Xd) _⦋0⦌) :
    holimPiZeroComparison Xd (SSet.π₀.mk α) = holimPiZeroComparison Xd (SSet.π₀.mk β) := by
  apply Types.limit_ext
  intro j
  have key : ∀ γ : (holim Xd) _⦋0⦌, limit.π (Xd ⋙ SSet.π₀Functor) j
      (holimPiZeroComparison Xd (SSet.π₀.mk γ)) = SSet.π₀.mk (holimProj₀ Xd j γ) := fun γ =>
    ConcreteCategory.congr_hom (limit.lift_π (holimPiZeroCone Xd) j)
      (SSet.π₀.mk γ)
  rw [key, key]
  congr 1
  apply ComposableArrows.ext₀
  rfl

theorem not_main : ¬ (∀ (J : Type) [SmallCategory J] (X : J ⥤ SSet.{0}),
      (∀ (j : J), SSet.KanComplex (X.obj j)) →
      Function.Bijective (holimPiZeroComparison X)) := by
  intro h
  have hinj := (h WalkingCospan Xd kan_Xd).1
  have h2 := hinj (comparison_eq (vertex 1 1) (vertex 1 (Multiplicative.ofAdd 1)))
  have h3 := congrArg (SSet.π₀.lift inv inv_edge) h2
  simp only [SSet.π₀.lift_mk, inv_vertex] at h3
  revert h3
  decide

end OMA.CE343904

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343904.main) := OMA.CE343904.not_main
