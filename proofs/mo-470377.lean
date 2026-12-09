import OMAStatements.S_mo_470377

open OMA.S_mo_470377
open CategoryTheory Simplicial SSet

namespace Col

/-- `n`-simplices of `Δ²` with the edge `{1,2}` collapsed: monotone maps `[n] → [2]` hitting `0`,
plus one point for all simplices of the collapsed edge. -/
abbrev XO (n : ℕ) : Type := Option {α : Fin (n + 1) →o Fin 3 // α 0 = 0}

/-- the simplicial operators -/
def XM {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (s : XO n) : XO m :=
  s.bind fun α => if h : α.1 (θ 0) = 0 then some ⟨α.1.comp θ, h⟩ else none

lemma XM_none {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) : XM θ none = none := rfl

lemma XM_some {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (α : Fin (n + 1) →o Fin 3)
    (hα : α 0 = 0) :
    XM θ (some ⟨α, hα⟩) = if h : α (θ 0) = 0 then some ⟨α.comp θ, h⟩ else none := rfl

lemma XM_pos {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (α : Fin (n + 1) →o Fin 3)
    (hα : α 0 = 0) (h : α (θ 0) = 0) : XM θ (some ⟨α, hα⟩) = some ⟨α.comp θ, h⟩ := by
  rw [XM_some, dif_pos h]

lemma XM_neg {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (α : Fin (n + 1) →o Fin 3)
    (hα : α 0 = 0) (h : ¬ α (θ 0) = 0) : XM θ (some ⟨α, hα⟩) = none := by
  rw [XM_some, dif_neg h]

lemma XM_id (n : ℕ) (x : XO n) : XM (OrderHom.id) x = x := by
  rcases x with _ | ⟨α, hα⟩
  · rfl
  · rw [XM_some, dif_pos (show α (OrderHom.id 0) = 0 from hα)]
    rfl

lemma XM_comp {k m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (θ' : Fin (k + 1) →o Fin (m + 1))
    (x : XO n) : XM (θ.comp θ') x = XM θ' (XM θ x) := by
  rcases x with _ | ⟨α, hα⟩
  · rfl
  · show (if h : α (θ (θ' 0)) = 0 then
        some (⟨α.comp (θ.comp θ'), h⟩ : {β : Fin (k + 1) →o Fin 3 // β 0 = 0}) else none) =
        XM θ' (if h : α (θ 0) = 0 then
          some (⟨α.comp θ, h⟩ : {β : Fin (m + 1) →o Fin 3 // β 0 = 0}) else none)
    by_cases h1 : α (θ 0) = 0
    · rw [dif_pos h1]
      show _ = (if h : α (θ (θ' 0)) = 0 then
        some (⟨(α.comp θ).comp θ', h⟩ : {β : Fin (k + 1) →o Fin 3 // β 0 = 0}) else none)
      by_cases h2 : α (θ (θ' 0)) = 0
      · rw [dif_pos h2, dif_pos h2]
        rfl
      · rw [dif_neg h2, dif_neg h2]
    · have h2 : ¬ α (θ (θ' 0)) = 0 := by
        intro h2
        apply h1
        have := α.monotone (θ.monotone (Fin.zero_le (θ' 0)))
        rw [h2] at this
        exact Fin.le_zero_iff.1 this
      rw [dif_neg h1, dif_neg h2]
      rfl

/-- `Δ²/Δ^{1,2}` -/
def X : SSet.{0} where
  obj n := XO n.unop.len
  map f := TypeCat.ofHom (XM f.unop.toOrderHom)
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    show XM (SimplexCategory.Hom.toOrderHom (𝟙 n.unop)) x = x
    rw [SimplexCategory.id_toOrderHom]
    exact XM_id _ x
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    show XM (SimplexCategory.Hom.toOrderHom (g.unop ≫ f.unop)) x =
      XM (SimplexCategory.Hom.toOrderHom g.unop) (XM (SimplexCategory.Hom.toOrderHom f.unop) x)
    rw [SimplexCategory.comp_toOrderHom]
    exact XM_comp _ _ x

lemma X_δ {n : ℕ} (i : Fin (n + 2)) (s : X _⦋n + 1⦌) :
    X.δ i s = XM (Fin.succAboveOrderEmb i).toOrderHom s := rfl

lemma e21 : (Fin.succAboveOrderEmb (2 : Fin 3)).toOrderHom 1 = 1 := by decide
lemma e10 : (Fin.succAboveOrderEmb (1 : Fin 3)).toOrderHom 0 = 0 := by decide
lemma e11 : (Fin.succAboveOrderEmb (1 : Fin 3)).toOrderHom 1 = 2 := by decide
lemma e00 : (Fin.succAboveOrderEmb (0 : Fin 3)).toOrderHom 0 = 1 := by decide
lemma e01 : (Fin.succAboveOrderEmb (0 : Fin 3)).toOrderHom 1 = 2 := by decide

lemma p2 : (OrderHom.id.comp (Fin.succAboveOrderEmb (2 : Fin 3)).toOrderHom) 0 = 0 := by decide
lemma p1 : (OrderHom.id.comp (Fin.succAboveOrderEmb (1 : Fin 3)).toOrderHom) 0 = 0 := by decide

/-- the vertex `0` -/
def x : X _⦋0⦌ := (some ⟨OrderHom.const _ 0, rfl⟩ : XO 0)

/-- the collapsed vertex -/
def y : X _⦋0⦌ := (none : XO 0)

lemma vert_some (α : Fin 1 →o Fin 3) (h : α 0 = 0) : ((some ⟨α, h⟩ : XO 0) : X _⦋0⦌) = x := by
  unfold x
  congr 2
  apply OrderHom.ext
  funext j
  fin_cases j
  exact h

/-- the non-degenerate `2`-simplex -/
def σ0 : X _⦋2⦌ := (some ⟨OrderHom.id, rfl⟩ : XO 2)

/-- the edge `0 → 1` -/
def fE : X _⦋1⦌ := (some ⟨OrderHom.id.comp (Fin.succAboveOrderEmb (2 : Fin 3)).toOrderHom, p2⟩ : XO 1)

/-- the edge `0 → 2` -/
def gE : X _⦋1⦌ := (some ⟨OrderHom.id.comp (Fin.succAboveOrderEmb (1 : Fin 3)).toOrderHom, p1⟩ : XO 1)

lemma fE_eq : X.δ 2 σ0 = fE :=
  XM_pos (Fin.succAboveOrderEmb (2 : Fin 3)).toOrderHom OrderHom.id rfl p2

lemma gE_eq : X.δ 1 σ0 = gE :=
  XM_pos (Fin.succAboveOrderEmb (1 : Fin 3)).toOrderHom OrderHom.id rfl p1

lemma c_fsrc : (OrderHom.id.comp (Fin.succAboveOrderEmb (2 : Fin 3)).toOrderHom)
    ((Fin.succAboveOrderEmb (1 : Fin 2)).toOrderHom 0) = 0 := by decide
lemma c_ftgt : ¬ (OrderHom.id.comp (Fin.succAboveOrderEmb (2 : Fin 3)).toOrderHom)
    ((Fin.succAboveOrderEmb (0 : Fin 2)).toOrderHom 0) = 0 := by decide
lemma c_gsrc : (OrderHom.id.comp (Fin.succAboveOrderEmb (1 : Fin 3)).toOrderHom)
    ((Fin.succAboveOrderEmb (1 : Fin 2)).toOrderHom 0) = 0 := by decide
lemma c_gtgt : ¬ (OrderHom.id.comp (Fin.succAboveOrderEmb (1 : Fin 3)).toOrderHom)
    ((Fin.succAboveOrderEmb (0 : Fin 2)).toOrderHom 0) = 0 := by decide
lemma c_σ0 : ¬ (OrderHom.id : Fin 3 →o Fin 3) ((Fin.succAboveOrderEmb (0 : Fin 3)).toOrderHom 0) = 0 :=
  by decide

lemma f_src : X.δ 1 fE = x :=
  (XM_pos (Fin.succAboveOrderEmb (1 : Fin 2)).toOrderHom
    (OrderHom.id.comp (Fin.succAboveOrderEmb (2 : Fin 3)).toOrderHom) p2 c_fsrc).trans
    (vert_some _ _)

lemma f_tgt : X.δ 0 fE = y :=
  XM_neg (Fin.succAboveOrderEmb (0 : Fin 2)).toOrderHom
    (OrderHom.id.comp (Fin.succAboveOrderEmb (2 : Fin 3)).toOrderHom) p2 c_ftgt

lemma g_src : X.δ 1 gE = x :=
  (XM_pos (Fin.succAboveOrderEmb (1 : Fin 2)).toOrderHom
    (OrderHom.id.comp (Fin.succAboveOrderEmb (1 : Fin 3)).toOrderHom) p1 c_gsrc).trans
    (vert_some _ _)

lemma g_tgt : X.δ 0 gE = y :=
  XM_neg (Fin.succAboveOrderEmb (0 : Fin 2)).toOrderHom
    (OrderHom.id.comp (Fin.succAboveOrderEmb (1 : Fin 3)).toOrderHom) p1 c_gtgt

/-- the edge `f : x → y` -/
def f : Edge x y := Edge.mk fE f_src f_tgt

/-- the edge `g : x → y` -/
def g : Edge x y := Edge.mk gE g_src g_tgt

lemma δ0σ0 : X.δ 0 σ0 = (Edge.id y).edge :=
  (XM_neg (Fin.succAboveOrderEmb (0 : Fin 3)).toOrderHom OrderHom.id rfl c_σ0).trans rfl

/-- the left homotopy `f ⇒ g` given by the `2`-simplex -/
def left : Edge.CompStruct f (Edge.id y) g := Edge.CompStruct.mk σ0 fE_eq δ0σ0 gE_eq

lemma right_eq (a b : Edge x y) (h : Edge.CompStruct (Edge.id x) b a) : a = b := by
  apply Edge.ext
  rw [← h.d₁, ← h.d₀]
  have h2 := h.d₂
  generalize h.simplex = τ at h2 ⊢
  rcases τ with _ | ⟨β, hβ⟩
  · rfl
  · have c1 : β ((Fin.succAboveOrderEmb (2 : Fin 3)).toOrderHom 0) = 0 := hβ
    have c2 : β ((Fin.succAboveOrderEmb (1 : Fin 3)).toOrderHom 0) = 0 := hβ
    have hx : X.σ 0 x = (some ⟨(OrderHom.const (Fin 1) (0 : Fin 3)).comp
        (0 : Fin 1).predAboveOrderHom, rfl⟩ : XO 1) :=
      XM_pos (0 : Fin 1).predAboveOrderHom (OrderHom.const (Fin 1) (0 : Fin 3)) rfl rfl
    have h2' := ((XM_pos _ β hβ c1).symm.trans h2).trans ((Edge.id_edge x).trans hx)
    have h5 : β ((Fin.succAboveOrderEmb (2 : Fin 3)).toOrderHom 1) = 0 :=
      Option.some.inj (congrArg (fun s : XO 1 => Option.map
        (fun t : {α : Fin (1 + 1) →o Fin 3 // α 0 = 0} => (t.1 : Fin (1 + 1) → Fin 3) 1) s) h2')
    rw [e21] at h5
    have c3 : β ((Fin.succAboveOrderEmb (0 : Fin 3)).toOrderHom 0) = 0 := by rw [e00]; exact h5
    have hfun : β.comp (Fin.succAboveOrderEmb (1 : Fin 3)).toOrderHom =
        β.comp (Fin.succAboveOrderEmb (0 : Fin 3)).toOrderHom := by
      apply OrderHom.ext
      funext j
      fin_cases j
      · show β ((Fin.succAboveOrderEmb (1 : Fin 3)).toOrderHom 0) =
          β ((Fin.succAboveOrderEmb (0 : Fin 3)).toOrderHom 0)
        rw [e10, e00, hβ, h5]
      · show β ((Fin.succAboveOrderEmb (1 : Fin 3)).toOrderHom 1) =
          β ((Fin.succAboveOrderEmb (0 : Fin 3)).toOrderHom 1)
        rw [e11, e01]
    exact (XM_pos _ β hβ c2).trans ((congrArg some (Subtype.ext hfun)).trans (XM_pos _ β hβ c3).symm)

lemma eqv_right (a b : Edge x y) (h : Relation.EqvGen RightStep a b) : a = b := by
  induction h with
  | rel a b hab =>
    obtain ⟨c⟩ := hab
    exact right_eq a b c
  | refl => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

lemma f_ne_g : f ≠ g := by
  intro h
  have h1 : fE = gE := congrArg Edge.edge h
  have h3 := congrArg (fun s : XO 1 => Option.map
    (fun t : {α : Fin (1 + 1) →o Fin 3 // α 0 = 0} => (t.1 : Fin (1 + 1) → Fin 3) 1) s) h1
  exact absurd (Option.some.inj h3) (by decide)

end Col

theorem OMA.solution : type_of% @OMA.S_mo_470377.main := by
  refine ⟨Col.X, Col.x, Col.y, Col.f, Col.g, ?_, ?_, ?_⟩
  · exact Relation.EqvGen.rel _ _ ⟨Col.left⟩
  · exact Relation.EqvGen.rel _ _ ⟨Col.g, ⟨Col.left⟩, ⟨Edge.CompStruct.idComp Col.g⟩⟩
  · intro h
    exact Col.f_ne_g (Col.eqv_right _ _ h)
