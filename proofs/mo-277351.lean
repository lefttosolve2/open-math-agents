import OMAStatements.S_mo_277351
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Topology.MetricSpace.Bounded

namespace OMA.S_mo_277351

section BasicSheaf

lemma abSheafHom_ext {X : Type} [TopologicalSpace X] {F G : AbSheaf X}
    {φ ψ : AbSheafHom F G}
    (h : ∀ (U : Set X) (hU : IsOpen U) (s : F.sec U hU), φ.app U hU s = ψ.app U hU s) :
    φ = ψ := by
  cases φ
  cases ψ
  congr
  funext U hU
  ext s
  exact h U hU s

def abSheafHomId {X : Type} [TopologicalSpace X] (F : AbSheaf X) : AbSheafHom F F where
  app _ _ := AddMonoidHom.id _
  naturality _ _ _ _ := rfl

def abSheafHomZero {X : Type} [TopologicalSpace X] (F G : AbSheaf X) : AbSheafHom F G where
  app _ _ := 0
  naturality _ _ _ _ := map_zero _

lemma germ_res {X : Type} [TopologicalSpace X] (G : AbSheaf X)
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    {x : X} (hx : x ∈ V) (s : G.sec U hU) :
    germ G hV hx (G.res hU hV hVU s) = germ G hU (hVU hx) s := by
  refine Quotient.sound (s := germSetoid G x) ⟨V, hV, hx, subset_rfl, hVU, ?_⟩
  change G.res hV hV subset_rfl (G.res hU hV hVU s) = G.res hU hV hVU s
  rw [G.res_id]

lemma germ_zero {X : Type} [TopologicalSpace X] (G : AbSheaf X)
    {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    germ G hU hx 0 = 0 := by
  refine Quotient.sound (s := germSetoid G x) ⟨U, hU, hx, subset_rfl, Set.subset_univ _, ?_⟩
  change G.res hU hU subset_rfl 0 = G.res isOpen_univ hU (Set.subset_univ _) 0
  rw [map_zero, map_zero]

lemma germ_add {X : Type} [TopologicalSpace X] (G : AbSheaf X)
    {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) (s t : G.sec U hU) :
    germ G hU hx (s + t) = germ G hU hx s + germ G hU hx t := by
  show germ G hU hx (s + t) = stalkAdd (germ G hU hx s) (germ G hU hx t)
  have hsub : U ⊆ U ∩ U := fun _ h => ⟨h, h⟩
  refine Quotient.sound (s := germSetoid G x) ⟨U, hU, hx, subset_rfl, hsub, ?_⟩
  change G.res hU hU subset_rfl (s + t) =
    G.res (hU.inter hU) hU hsub
      (G.res hU (hU.inter hU) Set.inter_subset_left s +
       G.res hU (hU.inter hU) Set.inter_subset_right t)
  rw [G.res_id, map_add,
      G.res_comp hU (hU.inter hU) hU, G.res_comp hU (hU.inter hU) hU, G.res_id, G.res_id]

lemma germ_neg {X : Type} [TopologicalSpace X] (G : AbSheaf X)
    {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) (s : G.sec U hU) :
    germ G hU hx (-s) = -germ G hU hx s :=
  rfl

lemma germ_zsmul {X : Type} [TopologicalSpace X] (G : AbSheaf X)
    {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) (n : ℤ) (s : G.sec U hU) :
    germ G hU hx (n • s) = n • germ G hU hx s := by
  let hom : G.sec U hU →+ Stalk G x :=
    { toFun := germ G hU hx
      map_zero' := germ_zero G hU hx
      map_add' := germ_add G hU hx }
  exact map_zsmul hom n s

lemma stalkMap_germ {X : Type} [TopologicalSpace X] {G₁ G₂ : AbSheaf X}
    (φ : AbSheafHom G₁ G₂) {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) (s : G₁.sec U hU) :
    stalkMap φ x (germ G₁ hU hx s) = germ G₂ hU hx (φ.app U hU s) :=
  rfl

/-- Two sections of a sheaf on `U` that agree on all stalks in `U` are equal. -/
lemma AbSheaf.eq_of_germ_eq {X : Type} [TopologicalSpace X] (G : AbSheaf X)
    {U : Set X} (hU : IsOpen U) {s t : G.sec U hU}
    (h : ∀ (x : X) (hx : x ∈ U), germ G hU hx s = germ G hU hx t) : s = t := by
  classical
  have hex : ∀ x : U, ∃ (W : Set X) (hW : IsOpen W) (_ : x.1 ∈ W) (hWU : W ⊆ U),
      G.res hU hW hWU s = G.res hU hW hWU t := fun x => by
    rcases Quotient.exact (h x.1 x.2) with ⟨W, hW, hxW, hWU, _, heq⟩
    exact ⟨W, hW, hxW, hWU, heq⟩
  let W : U → Set X := fun x => Classical.choose (hex x)
  have hW : ∀ x : U, IsOpen (W x) := fun x => (Classical.choose_spec (hex x)).1
  have hxW : ∀ x : U, x.1 ∈ W x := fun x => (Classical.choose_spec (hex x)).2.1
  have hWU : ∀ x : U, W x ⊆ U := fun x => (Classical.choose_spec (hex x)).2.2.1
  have heq : ∀ x : U, G.res hU (hW x) (hWU x) s = G.res hU (hW x) (hWU x) t :=
    fun x => (Classical.choose_spec (hex x)).2.2.2
  have hcov : U ⊆ ⋃ x : U, W x := fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxW ⟨y, hy⟩⟩
  exact G.locality hU U W hW hWU hcov s t heq

/-- A locally represented family of germs on `U` comes from a unique section on `U`. -/
lemma AbSheaf.exists_unique_of_compatible_germs {X : Type} [TopologicalSpace X] (G : AbSheaf X)
    {U : Set X} (hU : IsOpen U) (a : (x : U) → Stalk G x.1)
    (hloc : ∀ x : U, ∃ (V : Set X) (hV : IsOpen V) (_ : x.1 ∈ V) (_ : V ⊆ U) (t : G.sec V hV),
      ∀ (y : U) (hy : y.1 ∈ V), a y = germ G hV hy t) :
    ∃! s : G.sec U hU, ∀ x : U, germ G hU x.2 s = a x := by
  classical
  let V : U → Set X := fun x => Classical.choose (hloc x)
  have hV : ∀ x : U, IsOpen (V x) := fun x => (Classical.choose_spec (hloc x)).1
  have hxV : ∀ x : U, x.1 ∈ V x := fun x => (Classical.choose_spec (hloc x)).2.1
  have hVU : ∀ x : U, V x ⊆ U := fun x => (Classical.choose_spec (hloc x)).2.2.1
  let t : ∀ x : U, G.sec (V x) (hV x) :=
    fun x => Classical.choose (Classical.choose_spec (hloc x)).2.2.2
  have ht : ∀ (x : U) (y : U) (hy : y.1 ∈ V x), a y = germ G (hV x) hy (t x) :=
    fun x => Classical.choose_spec (Classical.choose_spec (hloc x)).2.2.2
  have hcov : U ⊆ ⋃ x : U, V x := fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩
  have hcompat : ∀ x₁ x₂ : U,
      G.res (hV x₁) ((hV x₁).inter (hV x₂)) Set.inter_subset_left (t x₁) =
      G.res (hV x₂) ((hV x₁).inter (hV x₂)) Set.inter_subset_right (t x₂) := by
    intro x₁ x₂
    apply G.eq_of_germ_eq
    intro z hz
    rw [germ_res, germ_res]
    have hzU : z ∈ U := hVU x₁ hz.1
    rw [← ht x₁ ⟨z, hzU⟩ hz.1, ← ht x₂ ⟨z, hzU⟩ hz.2]
  rcases G.gluing hU U V hV hVU hcov t hcompat with ⟨s, hs⟩
  refine ⟨s, fun x => ?_, fun s' hs' => G.eq_of_germ_eq hU fun y hy => ?_⟩
  · rw [ht x x (hxV x), ← hs x, germ_res]
  · rw [hs' ⟨y, hy⟩, ht ⟨y, hy⟩ ⟨y, hy⟩ (hxV ⟨y, hy⟩), ← hs ⟨y, hy⟩, germ_res]

/-- A locally constant function on a preconnected subspace is constant. -/
lemma eq_on_preconnected_of_locally_constant {Y α : Type*} [TopologicalSpace Y]
    {S : Set Y} (hS : IsPreconnected S) (g : Y → α)
    (hloc : ∀ y ∈ S, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∀ y' ∈ S ∩ U, g y' = g y)
    {y₁ y₂ : Y} (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) : g y₁ = g y₂ := by
  classical
  let A : Set Y := ⋃ (y : Y) (hy : y ∈ S) (_ : g y = g y₁),
    Classical.choose (hloc y hy)
  let B : Set Y := ⋃ (y : Y) (hy : y ∈ S) (_ : g y ≠ g y₁),
    Classical.choose (hloc y hy)
  have hA : IsOpen A := isOpen_iUnion fun y => isOpen_iUnion fun hy =>
    isOpen_iUnion fun _ => (Classical.choose_spec (hloc y hy)).1
  have hB : IsOpen B := isOpen_iUnion fun y => isOpen_iUnion fun hy =>
    isOpen_iUnion fun _ => (Classical.choose_spec (hloc y hy)).1
  have hcov : S ⊆ A ∪ B := by
    intro y hy
    by_cases h : g y = g y₁
    · left
      exact Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hy, Set.mem_iUnion.mpr ⟨h,
        (Classical.choose_spec (hloc y hy)).2.1⟩⟩⟩
    · right
      exact Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hy, Set.mem_iUnion.mpr ⟨h,
        (Classical.choose_spec (hloc y hy)).2.1⟩⟩⟩
  have hA_val : ∀ z ∈ S ∩ A, g z = g y₁ := by
    rintro z ⟨hzS, hzA⟩
    rcases Set.mem_iUnion.mp hzA with ⟨y, hzA⟩
    rcases Set.mem_iUnion.mp hzA with ⟨hyS, hzA⟩
    rcases Set.mem_iUnion.mp hzA with ⟨hy_eq, hzU⟩
    exact ((Classical.choose_spec (hloc y hyS)).2.2 z ⟨hzS, hzU⟩).trans hy_eq
  have hB_val : ∀ z ∈ S ∩ B, g z ≠ g y₁ := by
    rintro z ⟨hzS, hzB⟩
    rcases Set.mem_iUnion.mp hzB with ⟨y, hzB⟩
    rcases Set.mem_iUnion.mp hzB with ⟨hyS, hzB⟩
    rcases Set.mem_iUnion.mp hzB with ⟨hy_ne, hzU⟩
    rw [(Classical.choose_spec (hloc y hyS)).2.2 z ⟨hzS, hzU⟩]
    exact hy_ne
  by_contra hne
  have hneA : (S ∩ A).Nonempty :=
    ⟨y₁, hy₁, Set.mem_iUnion.mpr ⟨y₁, Set.mem_iUnion.mpr ⟨hy₁, Set.mem_iUnion.mpr ⟨rfl,
      (Classical.choose_spec (hloc y₁ hy₁)).2.1⟩⟩⟩⟩
  have hneB : (S ∩ B).Nonempty :=
    ⟨y₂, hy₂, Set.mem_iUnion.mpr ⟨y₂, Set.mem_iUnion.mpr ⟨hy₂, Set.mem_iUnion.mpr ⟨Ne.symm hne,
      (Classical.choose_spec (hloc y₂ hy₂)).2.1⟩⟩⟩⟩
  rcases hS A B hA hB hcov hneA hneB with ⟨z, hzS, hzA, hzB⟩
  exact hB_val z ⟨hzS, hzB⟩ (hA_val z ⟨hzS, hzA⟩)

/-- Product sheaf `∏ i, G i` on `X`. -/
def abSheafProd {X : Type} [TopologicalSpace X] (ι : Type) (G : ι → AbSheaf X) : AbSheaf X where
  sec U hU := ∀ i, (G i).sec U hU
  instAddCommGroup _ _ := inferInstance
  res hU hV hVU :=
    { toFun := fun s i => (G i).res hU hV hVU (s i)
      map_zero' := funext fun i => map_zero ((G i).res hU hV hVU)
      map_add' := fun s t => funext fun i => map_add ((G i).res hU hV hVU) (s i) (t i) }
  res_id hU s := funext fun i => (G i).res_id hU (s i)
  res_comp hU hV hW hVU hWV s := funext fun i => (G i).res_comp hU hV hW hVU hWV (s i)
  locality hU κ V hV hsub hcov s t hst :=
    funext fun i => (G i).locality hU κ V hV hsub hcov (s i) (t i) fun k => congr_fun (hst k) i
  gluing {U} hU κ V hV hsub hcov s hcompat := by
    classical
    have hex : ∀ i, ∃ g : (G i).sec U hU, ∀ k, (G i).res hU (hV k) (hsub k) g = s k i :=
      fun i => (G i).gluing hU κ V hV hsub hcov (fun k => s k i)
        fun k₁ k₂ => congr_fun (hcompat k₁ k₂) i
    exact ⟨fun i => Classical.choose (hex i), fun k => funext fun i => Classical.choose_spec (hex i) k⟩

/-- Canonical projection morphism `∏ i, G i → G i`. -/
def abSheafProdProj {X : Type} [TopologicalSpace X] {ι : Type} (G : ι → AbSheaf X) (i : ι) :
    AbSheafHom (abSheafProd ι G) (G i) where
  app _ _ :=
    { toFun := fun s => s i
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  naturality _ _ _ _ := rfl

/-- Universal pairing morphism `F → ∏ i, G i`. -/
def abSheafProdLift {X : Type} [TopologicalSpace X] {ι : Type} {F : AbSheaf X}
    {G : ι → AbSheaf X} (φ : ∀ i, AbSheafHom F (G i)) :
    AbSheafHom F (abSheafProd ι G) where
  app U hU :=
    { toFun := fun s i => (φ i).app U hU s
      map_zero' := funext fun i => map_zero ((φ i).app U hU)
      map_add' := fun s t => funext fun i => map_add ((φ i).app U hU) s t }
  naturality hU hV hVU s := funext fun i => (φ i).naturality hU hV hVU s

/-- Stalk of `ptSheaf A` at `PUnit.unit` is canonically `A`. -/
def ptSheafStalkEval (A : Type) [AddCommGroup A] :
    Stalk (ptSheaf A) PUnit.unit →+ A where
  toFun := Quotient.lift (fun a => a.s ⟨a.hx⟩)
    (fun a₁ a₂ h => by
      rcases h with ⟨W, _, hxW, _, _, heq⟩
      exact congr_fun heq ⟨hxW⟩)
  map_zero' := rfl
  map_add' a b := by
    induction a using Quotient.ind with | _ a =>
    induction b using Quotient.ind with | _ b =>
    rfl

lemma ptSheafStalkEval_germ (A : Type) [AddCommGroup A] {U : Set PUnit} (hU : IsOpen U)
    (hx : PUnit.unit ∈ U) (s : (ptSheaf A).sec U hU) :
    ptSheafStalkEval A (germ (ptSheaf A) hU hx s) = s ⟨hx⟩ :=
  rfl

end BasicSheaf

section RepresentableAndProducts

/-- Subgroup of locally constant `ℤ`-valued functions on `U` that vanish outside `W`. -/
def extByZeroSubgroup {Y : Type} [TopologicalSpace Y] (W U : Set Y) (hU : IsOpen U) :
    AddSubgroup ((y : U) → ℤ) where
  carrier := { a |
    (∀ y : U, ∃ (V : Set Y) (_ : IsOpen V) (_ : y.1 ∈ V) (_ : V ⊆ U),
      ∀ y' : U, y'.1 ∈ V → a y' = a y) ∧
    (∀ y : U, y.1 ∉ W → a y = 0) }
  zero_mem' := ⟨fun y => ⟨U, hU, y.2, subset_rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  add_mem' {a b} ha hb :=
    ⟨fun y => by
      rcases ha.1 y with ⟨V₁, hV₁, hy₁, hV₁U, h₁⟩
      rcases hb.1 y with ⟨V₂, hV₂, hy₂, hV₂U, h₂⟩
      exact ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨hy₁, hy₂⟩, Set.inter_subset_left.trans hV₁U,
        fun y' hy' => by
          change a y' + b y' = a y + b y
          rw [h₁ y' hy'.1, h₂ y' hy'.2]⟩,
     fun y hy => by
      change a y + b y = 0
      rw [ha.2 y hy, hb.2 y hy, add_zero]⟩
  neg_mem' {a} ha :=
    ⟨fun y => by
      rcases ha.1 y with ⟨V, hV, hy, hVU, h⟩
      exact ⟨V, hV, hy, hVU, fun y' hy' => by change -a y' = -a y; rw [h y' hy']⟩,
     fun y hy => by change -a y = 0; rw [ha.2 y hy, neg_zero]⟩

/-- The representable sheaf `j_! ℤ` for an open subset `W ⊆ Y`. -/
def extByZeroZ {Y : Type} [TopologicalSpace Y] (W : Set Y) : AbSheaf Y where
  sec U hU := extByZeroSubgroup W U hU
  instAddCommGroup _ _ := inferInstance
  res {_ V} _ hV hVU :=
    { toFun := fun a =>
        ⟨fun y => a.1 ⟨y.1, hVU y.2⟩,
         ⟨fun y => by
           rcases a.2.1 ⟨y.1, hVU y.2⟩ with ⟨V₀, hV₀, hyV₀, _, h⟩
           exact ⟨V₀ ∩ V, hV₀.inter hV, ⟨hyV₀, y.2⟩, Set.inter_subset_right,
             fun y' hy' => h ⟨y'.1, hVU y'.2⟩ hy'.1⟩,
          fun y hy => a.2.2 ⟨y.1, hVU y.2⟩ hy⟩⟩
      map_zero' := Subtype.ext (funext fun _ => rfl)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => rfl) }
  res_id _ _ := Subtype.ext (funext fun _ => rfl)
  res_comp _ _ _ _ _ _ := Subtype.ext (funext fun _ => rfl)
  locality _ _ V _ hsub hcov a b hab := by
    apply Subtype.ext
    funext y
    rcases Set.mem_iUnion.mp (hcov y.2) with ⟨i, hyi⟩
    exact congr_fun (congr_arg Subtype.val (hab i)) ⟨y.1, hyi⟩
  gluing _ _ V hV hsub hcov a hcompat := by
    classical
    refine ⟨⟨fun y =>
      let i := Classical.choose (Set.mem_iUnion.mp (hcov y.2))
      (a i).1 ⟨y.1, Classical.choose_spec (Set.mem_iUnion.mp (hcov y.2))⟩,
      ⟨fun y => by
        let i := Classical.choose (Set.mem_iUnion.mp (hcov y.2))
        have hyi : y.1 ∈ V i := Classical.choose_spec (Set.mem_iUnion.mp (hcov y.2))
        rcases (a i).2.1 ⟨y.1, hyi⟩ with ⟨V₀, hV₀, hyV₀, hV₀Vi, h⟩
        refine ⟨V₀, hV₀, hyV₀, hV₀Vi.trans (hsub i), fun y' hy' => ?_⟩
        let j := Classical.choose (Set.mem_iUnion.mp (hcov y'.2))
        have hyj : y'.1 ∈ V j := Classical.choose_spec (Set.mem_iUnion.mp (hcov y'.2))
        have hc := congr_fun (congr_arg Subtype.val (hcompat j i)) ⟨y'.1, ⟨hyj, hV₀Vi hy'⟩⟩
        exact hc.trans (h ⟨y'.1, hV₀Vi hy'⟩ hy'),
       fun y hy =>
        let i := Classical.choose (Set.mem_iUnion.mp (hcov y.2))
        have hyi : y.1 ∈ V i := Classical.choose_spec (Set.mem_iUnion.mp (hcov y.2))
        (a i).2.2 ⟨y.1, hyi⟩ hy⟩⟩,
      fun i => by
        apply Subtype.ext
        funext y
        let j := Classical.choose (Set.mem_iUnion.mp (hcov (hsub i y.2)))
        have hyj : y.1 ∈ V j := Classical.choose_spec (Set.mem_iUnion.mp (hcov (hsub i y.2)))
        exact congr_fun (congr_arg Subtype.val (hcompat j i)) ⟨y.1, ⟨hyj, y.2⟩⟩⟩

/-- The canonical unit section `1_W ∈ (j_! ℤ)(W)`. -/
def extByZeroOne {Y : Type} [TopologicalSpace Y] {W : Set Y} (hW : IsOpen W) :
    (extByZeroZ W).sec W hW :=
  ⟨fun _ => 1, ⟨fun y => ⟨W, hW, y.2, subset_rfl, fun _ _ => rfl⟩, fun y hy => (hy y.2).elim⟩⟩

lemma extByZero_exists_unique_sec {Y : Type} [TopologicalSpace Y] {W : Set Y} (hW : IsOpen W)
    {F : AbSheaf Y} (s : F.sec W hW) (U : Set Y) (hU : IsOpen U) (a : (extByZeroZ W).sec U hU) :
    ∃! t : F.sec U hU, ∀ y : U,
      germ F hU y.2 t =
        @dite _ (y.1 ∈ W) (Classical.propDecidable _)
          (fun hyW => (a.1 y) • germ F hW hyW s) (fun _ => 0) := by
  apply F.exists_unique_of_compatible_germs hU
  intro y
  rcases a.2.1 y with ⟨V, hV, hyV, hVU, hconst⟩
  by_cases hyW : y.1 ∈ W
  · refine ⟨V ∩ W, hV.inter hW, ⟨hyV, hyW⟩, Set.inter_subset_left.trans hVU,
      (a.1 y) • F.res hW (hV.inter hW) Set.inter_subset_right s, fun y' hy' => ?_⟩
    simp only [hy'.2, ↓reduceDIte]
    rw [hconst y' hy'.1, germ_zsmul, germ_res]
  · refine ⟨V, hV, hyV, hVU, 0, fun y' hy' => ?_⟩
    have ha0 : a.1 y' = 0 := (hconst y' hy').trans (a.2.2 y hyW)
    rw [germ_zero]
    split_ifs
    · rw [ha0, zero_zsmul]
    · rfl

/-- Yoneda morphism `j_! ℤ → F` corresponding to a section `s ∈ F(W)`. -/
noncomputable def extByZeroHom {Y : Type} [TopologicalSpace Y] {W : Set Y} (hW : IsOpen W)
    {F : AbSheaf Y} (s : F.sec W hW) : AbSheafHom (extByZeroZ W) F where
  app U hU :=
    { toFun := fun a => Classical.choose (extByZero_exists_unique_sec hW s U hU a)
      map_zero' := by
        apply F.eq_of_germ_eq hU
        intro y hy
        rw [(Classical.choose_spec (extByZero_exists_unique_sec hW s U hU 0)).1 ⟨y, hy⟩, germ_zero]
        change (@dite _ (y ∈ W) (Classical.propDecidable _)
          (fun hyW => (0 : ℤ) • germ F hW hyW s) (fun _ => 0)) = 0
        split_ifs <;> simp
      map_add' := fun a b => by
        apply F.eq_of_germ_eq hU
        intro y hy
        rw [(Classical.choose_spec (extByZero_exists_unique_sec hW s U hU (a + b))).1 ⟨y, hy⟩,
            germ_add,
            (Classical.choose_spec (extByZero_exists_unique_sec hW s U hU a)).1 ⟨y, hy⟩,
            (Classical.choose_spec (extByZero_exists_unique_sec hW s U hU b)).1 ⟨y, hy⟩]
        change (@dite _ (y ∈ W) (Classical.propDecidable _)
          (fun hyW => (a.1 ⟨y, hy⟩ + b.1 ⟨y, hy⟩) • germ F hW hyW s) (fun _ => 0)) = _
        split_ifs
        · rw [add_zsmul]
        · simp }
  naturality {U V} hU hV hVU a := by
    apply F.eq_of_germ_eq hV
    intro y hy
    rw [germ_res]
    change germ F hU (hVU hy) (Classical.choose (extByZero_exists_unique_sec hW s U hU a)) =
      germ F hV hy (Classical.choose
        (extByZero_exists_unique_sec hW s V hV ((extByZeroZ W).res hU hV hVU a)))
    rw [(Classical.choose_spec (extByZero_exists_unique_sec hW s U hU a)).1 ⟨y, hVU hy⟩,
        (Classical.choose_spec
          (extByZero_exists_unique_sec hW s V hV ((extByZeroZ W).res hU hV hVU a))).1 ⟨y, hy⟩]
    rfl

lemma extByZeroHom_one {Y : Type} [TopologicalSpace Y] {W : Set Y} (hW : IsOpen W)
    {F : AbSheaf Y} (s : F.sec W hW) :
    (extByZeroHom hW s).app W hW (extByZeroOne hW) = s := by
  apply F.eq_of_germ_eq hW
  intro y hy
  change germ F hW hy (Classical.choose (extByZero_exists_unique_sec hW s W hW (extByZeroOne hW))) =
    germ F hW hy s
  rw [(Classical.choose_spec (extByZero_exists_unique_sec hW s W hW (extByZeroOne hW))).1 ⟨y, hy⟩]
  simp only [hy, ↓reduceDIte]
  change (1 : ℤ) • germ F hW hy s = germ F hW hy s
  rw [one_zsmul]

/-- If `f⁻¹` has a left adjoint, then `f⁻¹` preserves arbitrary small products of sheaves. -/
lemma invImage_preserves_prod_of_hasLeftAdjoint
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : Y → X}
    (hadj : HasLeftAdjoint f) (ι : Type) (G : ι → AbSheaf X)
    {W : Set Y} (hW : IsOpen W) (s : ∀ i, (invImage f (G i)).sec W hW) :
    ∃ t : (invImage f (abSheafProd ι G)).sec W hW,
      ∀ i, (invImageMap f (abSheafProdProj G i)).app W hW t = s i := by
  rcases hadj with ⟨L, adj, hnat⟩
  let α : ∀ i, AbSheafHom (extByZeroZ W) (invImage f (G i)) := fun i => extByZeroHom hW (s i)
  let β : ∀ i, AbSheafHom (L (extByZeroZ W)) (G i) := fun i => (adj (extByZeroZ W) (G i)).symm (α i)
  let γ : AbSheafHom (L (extByZeroZ W)) (abSheafProd ι G) := abSheafProdLift β
  let δ : AbSheafHom (extByZeroZ W) (invImage f (abSheafProd ι G)) :=
    adj (extByZeroZ W) (abSheafProd ι G) γ
  refine ⟨δ.app W hW (extByZeroOne hW), fun i => ?_⟩
  have hcomp : AbSheafHom.comp γ (abSheafProdProj G i) = β i := abSheafHom_ext fun _ _ _ => rfl
  have hδi : AbSheafHom.comp δ (invImageMap f (abSheafProdProj G i)) = α i := by
    rw [← hnat (extByZeroZ W) (abSheafProd ι G) (G i) (abSheafProdProj G i) γ, hcomp]
    exact (adj (extByZeroZ W) (G i)).apply_symm_apply (α i)
  have happ := congr_arg (fun φ : AbSheafHom (extByZeroZ W) (invImage f (G i)) =>
    φ.app W hW (extByZeroOne hW)) hδi
  exact happ.trans (extByZeroHom_one hW (s i))

end RepresentableAndProducts

section TerminalAndCounterexamples

/-- Part 2 (→): If `t⁻¹` for `t : Y → PUnit` has a left adjoint, then `Y` is locally connected. -/
lemma locallyConnectedSpace_of_hasLeftAdjoint_terminal (Y : Type) [TopologicalSpace Y]
    (hadj : HasLeftAdjoint (fun _ : Y => PUnit.unit)) : LocallyConnectedSpace Y := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro y U₀ hU₀
  rcases mem_nhds_iff.mp hU₀ with ⟨U, hUU₀, hU, hyU⟩
  let I : Type := { W : Set Y // IsOpen W ∧ IsOpen (U \ W) ∧ W ⊆ U }
  let s_ind : ∀ W : I, (invImage (fun _ : Y => PUnit.unit) (ptSheaf ℤ)).sec U hU := fun W =>
    ⟨fun x =>
      @ite _ (x.1 ∈ W.1) (Classical.propDecidable _)
        (germ (ptSheaf ℤ) isOpen_univ (Set.mem_univ PUnit.unit) (fun _ => 1))
        (germ (ptSheaf ℤ) isOpen_univ (Set.mem_univ PUnit.unit) (fun _ => 0)),
     show IsLocallyPulledBack (fun _ : Y => PUnit.unit) (ptSheaf ℤ) U _ from fun x => by
       by_cases hxW : x.1 ∈ W.1
       · refine ⟨Set.univ, isOpen_univ, W.1, W.2.1, hxW, W.2.2.2,
           fun _ _ => Set.mem_univ _, fun _ => 1, fun y' hy' => ?_⟩
         simp only [hy', ↓reduceIte]
       · refine ⟨Set.univ, isOpen_univ, U \ W.1, W.2.2.1, ⟨x.2, hxW⟩, Set.sdiff_subset,
           fun _ _ => Set.mem_univ _, fun _ => 0, fun y' hy' => ?_⟩
         simp only [hy'.2, ↓reduceIte]⟩
  rcases invImage_preserves_prod_of_hasLeftAdjoint hadj I (fun _ => ptSheaf ℤ) hU s_ind with
    ⟨t, ht⟩
  let C : Set Y := { x | ∃ hx : x ∈ U, t.1 ⟨x, hx⟩ = t.1 ⟨y, hyU⟩ }
  have hyC : y ∈ C := ⟨hyU, rfl⟩
  have hCU : C ⊆ U := fun _ hx => hx.1
  have hC_open : IsOpen C := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨hxU, hxeq⟩
    rcases (show IsLocallyPulledBack (fun _ : Y => PUnit.unit)
      (abSheafProd I (fun _ => ptSheaf ℤ)) U t.1 from t.2) ⟨x, hxU⟩ with
      ⟨V, hV, U₁, hU₁, hxU₁, hU₁U, hU₁V, secV, hsec⟩
    refine ⟨U₁, fun z hz => ⟨hU₁U hz, ?_⟩, hU₁, hxU₁⟩
    rw [hsec ⟨z, hU₁U hz⟩ hz, ← hsec ⟨x, hxU⟩ hxU₁, hxeq]
  have hUC_open : IsOpen (U \ C) := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨hxU, hxnotC⟩
    rcases (show IsLocallyPulledBack (fun _ : Y => PUnit.unit)
      (abSheafProd I (fun _ => ptSheaf ℤ)) U t.1 from t.2) ⟨x, hxU⟩ with
      ⟨V, hV, U₁, hU₁, hxU₁, hU₁U, hU₁V, secV, hsec⟩
    refine ⟨U₁, fun z hz => ⟨hU₁U hz, fun ⟨_, hzeq⟩ => hxnotC ⟨hxU, ?_⟩⟩, hU₁, hxU₁⟩
    rw [hsec ⟨x, hxU⟩ hxU₁, ← hsec ⟨z, hU₁U hz⟩ hz, hzeq]
  have hC_preconn : IsPreconnected C := by
    intro A B hA hB hcov hneA hneB
    by_contra hdisj
    have hdisj' : ∀ z ∈ C, ¬ (z ∈ A ∧ z ∈ B) := by
      intro z hz ⟨hzA, hzB⟩
      exact hdisj ⟨z, hz, hzA, hzB⟩
    have hyAB : y ∈ A ∨ y ∈ B := hcov hyC
    have hcontra : ∀ (P Q : Set Y), IsOpen P → IsOpen Q → C ⊆ P ∪ Q →
        (∀ z ∈ C, ¬ (z ∈ P ∧ z ∈ Q)) → y ∈ P → (C ∩ Q).Nonempty → False := by
      intro P Q hP hQ hPQ hPQdisj hyP ⟨z, hzC, hzQ⟩
      let W : I :=
        ⟨C ∩ P, hC_open.inter hP,
         by
           have hdiff : U \ (C ∩ P) = (U \ C) ∪ (C ∩ Q) := by
             ext w
             constructor
             · intro ⟨hwU, hwCP⟩
               by_cases hwC : w ∈ C
               · right
                 rcases hPQ hwC with hwP | hwQ
                 · exact (hwCP ⟨hwC, hwP⟩).elim
                 · exact ⟨hwC, hwQ⟩
               · exact Or.inl ⟨hwU, hwC⟩
             · rintro (⟨hwU, hwC⟩ | ⟨hwC, hwQ⟩)
               · exact ⟨hwU, fun h => hwC h.1⟩
               · exact ⟨hCU hwC, fun h => hPQdisj w hwC ⟨h.2, hwQ⟩⟩
           rw [hdiff]
           exact hUC_open.union (hC_open.inter hQ),
         Set.inter_subset_left.trans hCU⟩
      have hproj := ht W
      have hy_val := congr_fun (congr_arg Subtype.val hproj) ⟨y, hyU⟩
      have hz_val := congr_fun (congr_arg Subtype.val hproj) ⟨z, hzC.1⟩
      have htyz : t.1 ⟨z, hzC.1⟩ = t.1 ⟨y, hyU⟩ := hzC.2
      have hst_eq : (s_ind W).1 ⟨z, hzC.1⟩ = (s_ind W).1 ⟨y, hyU⟩ := by
        rw [← hz_val, ← hy_val]
        change stalkMap (abSheafProdProj (fun _ : I => ptSheaf ℤ) W) PUnit.unit (t.1 ⟨z, hzC.1⟩) =
          stalkMap (abSheafProdProj (fun _ : I => ptSheaf ℤ) W) PUnit.unit (t.1 ⟨y, hyU⟩)
        rw [htyz]
      have heval := congr_arg (ptSheafStalkEval ℤ) hst_eq
      have hyW : y ∈ W.1 := ⟨hyC, hyP⟩
      have hznotW : z ∉ W.1 := fun h => hPQdisj z hzC ⟨h.2, hzQ⟩
      simp only [s_ind, hyW, hznotW, ↓reduceIte] at heval
      exact zero_ne_one heval
    rcases hyAB with hyA | hyB
    · exact hcontra A B hA hB hcov hdisj' hyA hneB
    · exact hcontra B A hB hA (fun z hz => (hcov hz).symm)
        (fun z hz ⟨hzB, hzA⟩ => hdisj' z hz ⟨hzA, hzB⟩) hyB hneA
  exact ⟨C, hCU.trans hUU₀, hC_open, hyC, ⟨⟨y, hyC⟩, hC_preconn⟩⟩

/-- Part 1: `OnePoint ℕ → PUnit` is continuous and open, yet has no left adjoint to `t⁻¹`. -/
lemma onePointNat_counterexample :
    Continuous (fun _ : OnePoint ℕ => PUnit.unit) ∧
    IsOpenMap (fun _ : OnePoint ℕ => PUnit.unit) ∧
    ¬ HasLeftAdjoint (fun _ : OnePoint ℕ => PUnit.unit) := by
  refine ⟨continuous_const, ?_, ?_⟩
  · intro U _
    by_cases hne : U.Nonempty
    · have himg : (fun _ : OnePoint ℕ => PUnit.unit) '' U = Set.univ := by
        ext x
        rcases hne with ⟨u, hu⟩
        exact ⟨fun _ => Set.mem_univ _, fun _ => ⟨u, hu, rfl⟩⟩
      rw [himg]
      exact isOpen_univ
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty]
      exact isOpen_empty
  · intro hadj
    have hlc : LocallyConnectedSpace (OnePoint ℕ) :=
      locallyConnectedSpace_of_hasLeftAdjoint_terminal (OnePoint ℕ) hadj
    rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected] at hlc
    rcases hlc (OnePoint.infty : OnePoint ℕ) Set.univ Filter.univ_mem with
      ⟨V, _, hVopen, hinfV, hVconn⟩
    have hVc_fin : ((OnePoint.some : ℕ → OnePoint ℕ) ⁻¹' Vᶜ).Finite := by
      have hcomp := (OnePoint.isOpen_iff_of_mem' hinfV).mp hVopen
      exact hcomp.1.finite_of_discrete
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : OnePoint ℕ) ∈ V := by
      by_contra hall
      have hsub : (Set.univ : Set ℕ) ⊆ (OnePoint.some : ℕ → OnePoint ℕ) ⁻¹' Vᶜ := by
        intro n _
        exact fun h => hall ⟨n, h⟩
      exact Set.infinite_univ (hVc_fin.subset hsub)
    let A : Set (OnePoint ℕ) := {(n : OnePoint ℕ)}
    let B : Set (OnePoint ℕ) := Aᶜ
    have hAopen : IsOpen A := by
      rw [OnePoint.isOpen_iff_of_notMem (by simp [A])]
      exact isOpen_discrete _
    have hBopen : IsOpen B := by
      have hinfB : (OnePoint.infty : OnePoint ℕ) ∈ B := by simp [B, A]
      rw [OnePoint.isOpen_iff_of_mem' hinfB]
      refine ⟨?_, isOpen_discrete _⟩
      have hpre : ((OnePoint.some : ℕ → OnePoint ℕ) ⁻¹' B)ᶜ = {n} := by
        ext k
        simp [B, A]
      rw [hpre]
      exact isCompact_singleton
    have hcov : V ⊆ A ∪ B := fun x _ => em (x ∈ A)
    have hneA : (V ∩ A).Nonempty := ⟨(n : OnePoint ℕ), hn, rfl⟩
    have hneB : (V ∩ B).Nonempty := ⟨OnePoint.infty, hinfV, by simp [B, A]⟩
    rcases hVconn.2 A B hAopen hBopen hcov hneA hneB with ⟨z, _, hzA, hzB⟩
    exact hzB hzA

/-- Part 3: On `ℝ`, the left adjoint applied to the constant sheaf `ℤ` is nontrivial, whereas
compactly supported global sections `Γ_c(ℝ, ℤ)` are trivial. -/
lemma real_leftAdjoint_ne_compactSupport :
    ∀ (L : AbSheaf ℝ → AbSheaf PUnit)
      (adj : ∀ (F : AbSheaf ℝ) (G : AbSheaf PUnit),
        AbSheafHom (L F) G ≃ AbSheafHom F (invImage (fun _ : ℝ => PUnit.unit) G)),
      (∀ (F : AbSheaf ℝ) (G₁ G₂ : AbSheaf PUnit) (φ : AbSheafHom G₁ G₂) (α : AbSheafHom (L F) G₁),
        adj F G₂ (AbSheafHom.comp α φ) =
          AbSheafHom.comp (adj F G₁ α) (invImageMap (fun _ : ℝ => PUnit.unit) φ)) →
      ¬ Nonempty
        ((L (invImage (fun _ : ℝ => PUnit.unit) (ptSheaf ℤ))).sec Set.univ isOpen_univ ≃+
          compactSupportGlobalSec (invImage (fun _ : ℝ => PUnit.unit) (ptSheaf ℤ))) := by
  intro L adj _ ⟨e⟩
  let t : ℝ → PUnit := fun _ => PUnit.unit
  let Z : AbSheaf ℝ := invImage t (ptSheaf ℤ)
  have hsub_gc : Subsingleton (compactSupportGlobalSec Z) := by
    refine ⟨fun ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ => Subtype.ext ?_⟩
    have hzero : ∀ s : Z.sec Set.univ isOpen_univ, s ∈ compactSupportGlobalSec Z → s = 0 := by
      rintro s ⟨K, hKcomp, hKzero⟩
      have hnotuniv : ∃ x₀ : ℝ, x₀ ∉ K := by
        by_contra hall
        have hKu : K = Set.univ := Set.eq_univ_iff_forall.mpr fun x => by
          by_contra hx
          exact hall ⟨x, hx⟩
        rw [hKu] at hKcomp
        rcases hKcomp.isBounded.subset_closedBall (0 : ℝ) with ⟨R, hR⟩
        have hmem := hR (Set.mem_univ (|R| + 1))
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
        have h1 : |R| + 1 ≤ R := by rwa [abs_of_nonneg (by positivity)] at hmem
        have h2 : R ≤ |R| := le_abs_self R
        linarith
      rcases hnotuniv with ⟨x₀, hx₀⟩
      have hx₀_zero : s.1 ⟨x₀, Set.mem_univ x₀⟩ = 0 := by
        rcases Quotient.exact (hKzero x₀ hx₀) with ⟨W, hW, hx₀W, hWU, _, heq⟩
        exact congr_fun (congr_arg Subtype.val heq) ⟨x₀, hx₀W⟩
      apply Subtype.ext
      funext x
      let g : ℝ → Stalk (ptSheaf ℤ) PUnit.unit := fun r => s.1 ⟨r, Set.mem_univ r⟩
      have hg_loc : ∀ r ∈ (Set.univ : Set ℝ), ∃ U : Set ℝ, IsOpen U ∧ r ∈ U ∧
          ∀ r' ∈ (Set.univ : Set ℝ) ∩ U, g r' = g r := fun r _ => by
        rcases (show IsLocallyPulledBack t (ptSheaf ℤ) Set.univ s.1 from s.2)
          ⟨r, Set.mem_univ r⟩ with ⟨V, hV, U, hU, hrU, _, hUV, secV, hsec⟩
        refine ⟨U, hU, hrU, fun r' ⟨_, hr'U⟩ => ?_⟩
        exact (hsec ⟨r', Set.mem_univ r'⟩ hr'U).trans (hsec ⟨r, Set.mem_univ r⟩ hrU).symm
      have hconst : s.1 ⟨x.1, Set.mem_univ x.1⟩ = s.1 ⟨x₀, Set.mem_univ x₀⟩ :=
        eq_on_preconnected_of_locally_constant (isPreconnected_univ (α := ℝ)) g hg_loc
          (Set.mem_univ x.1) (Set.mem_univ x₀)
      exact hconst.trans hx₀_zero
    change s₁ = s₂
    rw [hzero s₁ hs₁, hzero s₂ hs₂]
  have hsub_L : Subsingleton ((L Z).sec Set.univ isOpen_univ) := e.toEquiv.subsingleton
  have hsub_hom : Subsingleton (AbSheafHom (L Z) (ptSheaf ℤ)) := by
    refine ⟨fun φ ψ => abSheafHom_ext fun U hU s => ?_⟩
    funext ⟨hu⟩
    have hUuniv : U = Set.univ := by
      ext p
      cases p
      exact ⟨fun _ => Set.mem_univ _, fun _ => hu⟩
    subst hUuniv
    have hs0 : s = 0 := Subsingleton.elim s 0
    rw [hs0, map_zero, map_zero]
  have hsub_ZZ : Subsingleton (AbSheafHom Z Z) := (adj Z (ptSheaf ℤ)).symm.subsingleton
  have hid_eq_zero : abSheafHomId Z = abSheafHomZero Z Z := Subsingleton.elim _ _
  let oneZ : Z.sec Set.univ isOpen_univ :=
    ⟨fun _ => germ (ptSheaf ℤ) isOpen_univ (Set.mem_univ PUnit.unit) (fun _ => 1),
     show IsLocallyPulledBack t (ptSheaf ℤ) Set.univ _ from fun y =>
       ⟨Set.univ, isOpen_univ, Set.univ, isOpen_univ, y.2, subset_rfl,
        fun _ _ => Set.mem_univ _, fun _ => 1, fun _ _ => rfl⟩⟩
  have h1 := congr_arg (fun φ : AbSheafHom Z Z =>
    ptSheafStalkEval ℤ ((φ.app Set.univ isOpen_univ oneZ).1 ⟨(0 : ℝ), Set.mem_univ _⟩)) hid_eq_zero
  exact one_ne_zero h1

end TerminalAndCounterexamples

section LeftAdjointConstruction

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A basis open for a locally connected map `f : Y → X`: `set` is open, `f '' set` is open,
and every nonempty fiber `set ∩ f ⁻¹' {x}` is preconnected. -/
structure BasisOpen (f : Y → X) : Type where
  set : Set Y
  isOpen : IsOpen set
  isOpen_image : IsOpen (f '' set)
  fiber_preconnected : ∀ x ∈ f '' set, IsPreconnected (set ∩ f ⁻¹' {x})

/-- Choose a basis open inside `W` containing `y` for a locally connected map `f`. -/
noncomputable def chooseBasisOpen {f : Y → X} (hf : IsLocallyConnectedMap f)
    (W : Set Y) (hW : IsOpen W) (y : Y) (hy : y ∈ W) : BasisOpen f where
  set := Classical.choose (hf.2 W hW y hy)
  isOpen := (Classical.choose_spec (hf.2 W hW y hy)).1
  isOpen_image := (Classical.choose_spec (hf.2 W hW y hy)).2.2.2.1
  fiber_preconnected := (Classical.choose_spec (hf.2 W hW y hy)).2.2.2.2

lemma chooseBasisOpen_mem {f : Y → X} (hf : IsLocallyConnectedMap f)
    (W : Set Y) (hW : IsOpen W) (y : Y) (hy : y ∈ W) :
    y ∈ (chooseBasisOpen hf W hW y hy).set :=
  (Classical.choose_spec (hf.2 W hW y hy)).2.1

lemma chooseBasisOpen_subset {f : Y → X} (hf : IsLocallyConnectedMap f)
    (W : Set Y) (hW : IsOpen W) (y : Y) (hy : y ∈ W) :
    (chooseBasisOpen hf W hW y hy).set ⊆ W :=
  (Classical.choose_spec (hf.2 W hW y hy)).2.2.1

/-- The canonical pullback homomorphism `G(f(U)) →+ (f⁻¹ G)(U)` for a basis open `U`. -/
def thetaHom (f : Y → X) (G : AbSheaf X) (U : BasisOpen f) :
    G.sec (f '' U.set) U.isOpen_image →+ (invImage f G).sec U.set U.isOpen where
  toFun t :=
    ⟨fun y => germ G U.isOpen_image ⟨y.1, y.2, rfl⟩ t,
     show IsLocallyPulledBack f G U.set _ from fun y =>
       ⟨f '' U.set, U.isOpen_image, U.set, U.isOpen, y.2, subset_rfl, subset_rfl, t,
        fun _ _ => rfl⟩⟩
  map_zero' := Subtype.ext (funext fun y => germ_zero G U.isOpen_image ⟨y.1, y.2, rfl⟩)
  map_add' t₁ t₂ := Subtype.ext (funext fun y => germ_add G U.isOpen_image ⟨y.1, y.2, rfl⟩ t₁ t₂)

lemma thetaHom_bijective {f : Y → X} (hf : IsLocallyConnectedMap f) (G : AbSheaf X)
    (U : BasisOpen f) : Function.Bijective (thetaHom f G U) := by
  constructor
  · intro t₁ t₂ h
    apply G.eq_of_germ_eq U.isOpen_image
    rintro x ⟨y, hyU, rfl⟩
    exact congr_fun (congr_arg Subtype.val h) ⟨y, hyU⟩
  · intro s
    classical
    have hfiber : ∀ x ∈ f '' U.set, ∀ (y₁ y₂ : U.set) (h₁ : f y₁.1 = x) (h₂ : f y₂.1 = x),
        h₁ ▸ s.1 y₁ = h₂ ▸ s.1 y₂ := by
      intro x hx y₁ y₂ h₁ h₂
      let a0 : Stalk G x := 0
      let g : Y → Stalk G x := fun y =>
        @dite _ (y ∈ U.set ∧ f y = x) (Classical.propDecidable _)
          (fun h => h.2 ▸ s.1 ⟨y, h.1⟩) (fun _ => a0)
      have hg_loc : ∀ y ∈ U.set ∩ f ⁻¹' {x}, ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧
          ∀ y' ∈ (U.set ∩ f ⁻¹' {x}) ∩ W, g y' = g y := by
        rintro y ⟨hyU, hyfx⟩
        rcases (show IsLocallyPulledBack f G U.set s.1 from s.2) ⟨y, hyU⟩ with
          ⟨V, hV, U₀, hU₀, hyU₀, hU₀U, hU₀V, t, hsec⟩
        refine ⟨U₀, hU₀, hyU₀, fun y' ⟨⟨hy'U, hy'fx⟩, hy'U₀⟩ => ?_⟩
        have h1 : g y' = hy'fx ▸ s.1 ⟨y', hy'U⟩ := dif_pos ⟨hy'U, hy'fx⟩
        have h2 : g y = hyfx ▸ s.1 ⟨y, hyU⟩ := dif_pos ⟨hyU, hyfx⟩
        rw [h1, h2, hsec ⟨y', hy'U⟩ hy'U₀, hsec ⟨y, hyU⟩ hyU₀]
        have h_cast : ∀ {a b : X} (ha : a = x) (hb : b = x) (haV : a ∈ V) (hbV : b ∈ V),
            ha ▸ germ G hV haV t = hb ▸ germ G hV hbV t := by
          rintro a b rfl rfl _ _
          rfl
        exact h_cast hy'fx hyfx _ _
      have hge := eq_on_preconnected_of_locally_constant (U.fiber_preconnected x hx) g hg_loc
        ⟨y₁.2, h₁⟩ ⟨y₂.2, h₂⟩
      have hg1 : g y₁.1 = h₁ ▸ s.1 y₁ := dif_pos ⟨y₁.2, h₁⟩
      have hg2 : g y₂.1 = h₂ ▸ s.1 y₂ := dif_pos ⟨y₂.2, h₂⟩
      rw [hg1, hg2] at hge
      exact hge
    let a : (x : f '' U.set) → Stalk G x.1 := fun x =>
      let y := Classical.choose x.2
      let hy := Classical.choose_spec x.2
      hy.2 ▸ s.1 ⟨y, hy.1⟩
    have ha_eq : ∀ (y : U.set), a ⟨f y.1, ⟨y.1, y.2, rfl⟩⟩ = s.1 y := by
      intro y
      dsimp only [a]
      let y₀ := Classical.choose (show f y.1 ∈ f '' U.set from ⟨y.1, y.2, rfl⟩)
      have hy₀ := Classical.choose_spec (show f y.1 ∈ f '' U.set from ⟨y.1, y.2, rfl⟩)
      exact hfiber (f y.1) ⟨y.1, y.2, rfl⟩ ⟨y₀, hy₀.1⟩ y hy₀.2 rfl
    have hloc : ∀ x : f '' U.set, ∃ (V : Set X) (hV : IsOpen V) (_ : x.1 ∈ V)
        (_ : V ⊆ f '' U.set) (t : G.sec V hV),
        ∀ (z : f '' U.set) (hz : z.1 ∈ V), a z = germ G hV hz t := by
      intro x
      rcases x.2 with ⟨y, hyU, hyx⟩
      rcases (show IsLocallyPulledBack f G U.set s.1 from s.2) ⟨y, hyU⟩ with
        ⟨V₀, hV₀, U₀, hU₀, hyU₀, hU₀U, hU₀V₀, t₀, hsec⟩
      rcases hf.2 U₀ hU₀ y hyU₀ with ⟨U₁, hU₁, hyU₁, hU₁U₀, hfU₁open, _⟩
      have hsub1 : f '' U₁ ⊆ f '' U.set := Set.image_mono (hU₁U₀.trans hU₀U)
      have hsub2 : f '' U₁ ⊆ V₀ := (Set.image_mono hU₁U₀).trans hU₀V₀
      refine ⟨f '' U₁, hfU₁open, ⟨y, hyU₁, hyx⟩, hsub1, G.res hV₀ hfU₁open hsub2 t₀,
        fun z hz => ?_⟩
      rcases z with ⟨zval, hzU⟩
      rcases hz with ⟨y', hy'U₁, hy'z⟩
      dsimp only at hy'z
      subst hy'z
      exact (ha_eq ⟨y', hU₀U (hU₁U₀ hy'U₁)⟩).trans
        ((hsec ⟨y', hU₀U (hU₁U₀ hy'U₁)⟩ (hU₁U₀ hy'U₁)).trans
          (germ_res G hV₀ hfU₁open hsub2 ⟨y', hy'U₁, rfl⟩ t₀).symm)
    rcases G.exists_unique_of_compatible_germs U.isOpen_image a hloc with ⟨t, ht, _⟩
    refine ⟨t, Subtype.ext (funext fun y => ?_)⟩
    exact (ht ⟨f y.1, ⟨y.1, y.2, rfl⟩⟩).trans (ha_eq y)

/-- Inverse of `thetaHom` for a locally connected map `f`. -/
noncomputable def thetaInv {f : Y → X} (hf : IsLocallyConnectedMap f) (G : AbSheaf X)
    (U : BasisOpen f) : (invImage f G).sec U.set U.isOpen →+ G.sec (f '' U.set) U.isOpen_image :=
  (AddEquiv.ofBijective (thetaHom f G U) (thetaHom_bijective hf G U)).symm.toAddMonoidHom

lemma thetaHom_thetaInv {f : Y → X} (hf : IsLocallyConnectedMap f) (G : AbSheaf X)
    (U : BasisOpen f) (s : (invImage f G).sec U.set U.isOpen) :
    thetaHom f G U (thetaInv hf G U s) = s :=
  (AddEquiv.ofBijective (thetaHom f G U) (thetaHom_bijective hf G U)).apply_symm_apply s

lemma thetaInv_res {f : Y → X} (hf : IsLocallyConnectedMap f) (G : AbSheaf X)
    (U U' : BasisOpen f) (hsub : U'.set ⊆ U.set) (s : (invImage f G).sec U.set U.isOpen) :
    thetaInv hf G U' ((invImage f G).res U.isOpen U'.isOpen hsub s) =
      G.res U.isOpen_image U'.isOpen_image (Set.image_mono hsub) (thetaInv hf G U s) := by
  apply (thetaHom_bijective hf G U').1
  rw [thetaHom_thetaInv]
  apply Subtype.ext
  funext y
  change s.1 ⟨y.1, hsub y.2⟩ =
    germ G U'.isOpen_image ⟨y.1, y.2, rfl⟩
      (G.res U.isOpen_image U'.isOpen_image (Set.image_mono hsub) (thetaInv hf G U s))
  rw [germ_res G U.isOpen_image U'.isOpen_image (Set.image_mono hsub) ⟨y.1, y.2, rfl⟩]
  exact (congr_fun (congr_arg Subtype.val (thetaHom_thetaInv hf G U s)) ⟨y.1, hsub y.2⟩).symm

/-- Basis opens covering a point `x : X`. -/
def BasisAt (f : Y → X) (x : X) : Type :=
  { U : BasisOpen f // x ∈ f '' U.set }

noncomputable local instance instDecidableEqBasisAt (f : Y → X) (x : X) :
    DecidableEq (BasisAt f x) :=
  Classical.decEq _

/-- Relation subgroup for the fiber colimit at `x : X`. -/
noncomputable def fibreRel (f : Y → X) (F : AbSheaf Y) (x : X) :
    AddSubgroup (DirectSum (BasisAt f x) (fun U => F.sec U.1.set U.1.isOpen)) :=
  AddSubgroup.closure
    { d | ∃ (U U' : BasisAt f x) (hsub : U'.1.set ⊆ U.1.set) (s : F.sec U.1.set U.1.isOpen),
        d = DirectSum.of (fun V : BasisAt f x => F.sec V.1.set V.1.isOpen) U s -
            DirectSum.of (fun V : BasisAt f x => F.sec V.1.set V.1.isOpen) U'
              (F.res U.1.isOpen U'.1.isOpen hsub s) }

/-- The fiber colimit abelian group `S(F)_x` at `x : X`. -/
def FibreColim (f : Y → X) (F : AbSheaf Y) (x : X) : Type :=
  DirectSum (BasisAt f x) (fun U => F.sec U.1.set U.1.isOpen) ⧸ fibreRel f F x

noncomputable instance fibreColimAddCommGroup (f : Y → X) (F : AbSheaf Y) (x : X) :
    AddCommGroup (FibreColim f F x) :=
  QuotientAddGroup.Quotient.addCommGroup (fibreRel f F x)

/-- Canonical map `F(U) →+ FibreColim f F x` for `U : BasisOpen f` with `x ∈ f '' U.set`. -/
noncomputable def fibreIn (f : Y → X) (F : AbSheaf Y) (x : X) (U : BasisOpen f)
    (hx : x ∈ f '' U.set) : F.sec U.set U.isOpen →+ FibreColim f F x :=
  (QuotientAddGroup.mk' (fibreRel f F x)).comp
    (DirectSum.of (fun V : BasisAt f x => F.sec V.1.set V.1.isOpen) ⟨U, hx⟩)

lemma fibreIn_res (f : Y → X) (F : AbSheaf Y) (x : X) (U U' : BasisOpen f)
    (hx : x ∈ f '' U.set) (hx' : x ∈ f '' U'.set) (hsub : U'.set ⊆ U.set)
    (s : F.sec U.set U.isOpen) :
    fibreIn f F x U' hx' (F.res U.isOpen U'.isOpen hsub s) = fibreIn f F x U hx s := by
  symm
  change QuotientAddGroup.mk _ = QuotientAddGroup.mk _
  rw [QuotientAddGroup.eq]
  have hmem :
      DirectSum.of (fun V : BasisAt f x => F.sec V.1.set V.1.isOpen) ⟨U, hx⟩ s -
      DirectSum.of (fun V : BasisAt f x => F.sec V.1.set V.1.isOpen) ⟨U', hx'⟩
        (F.res U.isOpen U'.isOpen hsub s) ∈ fibreRel f F x :=
    AddSubgroup.subset_closure ⟨⟨U, hx⟩, ⟨U', hx'⟩, hsub, s, rfl⟩
  have hneg := (fibreRel f F x).neg_mem hmem
  simpa [sub_eq_add_neg, add_comm] using hneg

/-- Universal property of `FibreColim f F x`. -/
noncomputable def fibreColimLift (f : Y → X) (F : AbSheaf Y) (x : X) {A : Type} [AddCommGroup A]
    (ψ : ∀ (U : BasisOpen f), x ∈ f '' U.set → F.sec U.set U.isOpen →+ A)
    (hcompat : ∀ (U U' : BasisOpen f) (hx : x ∈ f '' U.set) (hx' : x ∈ f '' U'.set)
      (hsub : U'.set ⊆ U.set) (s : F.sec U.set U.isOpen),
      ψ U' hx' (F.res U.isOpen U'.isOpen hsub s) = ψ U hx s) :
    FibreColim f F x →+ A :=
  QuotientAddGroup.lift (fibreRel f F x)
    (DirectSum.toAddMonoid fun U : BasisAt f x => ψ U.1 U.2)
    (by
      intro d hd
      let φ : DirectSum (BasisAt f x) (fun U => F.sec U.1.set U.1.isOpen) →+ A :=
        DirectSum.toAddMonoid fun U : BasisAt f x => ψ U.1 U.2
      change d ∈ φ.ker
      refine AddSubgroup.closure_induction ?_ φ.ker.zero_mem
        (fun _ _ _ _ hx hy => φ.ker.add_mem hx hy) (fun _ _ hx => φ.ker.neg_mem hx) hd
      rintro _ ⟨U, U', hsub, s, rfl⟩
      change φ (DirectSum.of (fun V : BasisAt f x => F.sec V.1.set V.1.isOpen) U s -
        DirectSum.of (fun V : BasisAt f x => F.sec V.1.set V.1.isOpen) U'
          (F.res U.1.isOpen U'.1.isOpen hsub s)) = 0
      rw [map_sub, DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of,
          hcompat U.1 U'.1 U.2 U'.2 hsub s, sub_self])

lemma fibreColimLift_in (f : Y → X) (F : AbSheaf Y) (x : X) {A : Type} [AddCommGroup A]
    (ψ : ∀ (U : BasisOpen f), x ∈ f '' U.set → F.sec U.set U.isOpen →+ A)
    (hcompat : ∀ (U U' : BasisOpen f) (hx : x ∈ f '' U.set) (hx' : x ∈ f '' U'.set)
      (hsub : U'.set ⊆ U.set) (s : F.sec U.set U.isOpen),
      ψ U' hx' (F.res U.isOpen U'.isOpen hsub s) = ψ U hx s)
    (U : BasisOpen f) (hx : x ∈ f '' U.set) (s : F.sec U.set U.isOpen) :
    fibreColimLift f F x ψ hcompat (fibreIn f F x U hx s) = ψ U hx s := by
  change DirectSum.toAddMonoid (fun V : BasisAt f x => ψ V.1 V.2)
    (DirectSum.of (fun V : BasisAt f x => F.sec V.1.set V.1.isOpen) ⟨U, hx⟩ s) = ψ U hx s
  exact DirectSum.toAddMonoid_of _ _ _

/-- Local representability of a section `a : (x : V) → FibreColim f F x` as a finite sum
of `fibreIn` generators on an open neighborhood of each `x ∈ V`. -/
def IsLocallyFibreRep (f : Y → X) (F : AbSheaf Y) (V : Set X)
    (a : (x : V) → FibreColim f F x.1) : Prop :=
  ∀ x : V, ∃ (V₀ : Set X) (_ : IsOpen V₀) (_ : x.1 ∈ V₀) (_ : V₀ ⊆ V)
    (n : ℕ) (U : Fin n → BasisOpen f) (hsub : ∀ k, V₀ ⊆ f '' (U k).set)
    (s : ∀ k, F.sec (U k).set (U k).isOpen),
    ∀ (z : V) (hz : z.1 ∈ V₀),
      a z = ∑ k : Fin n, fibreIn f F z.1 (U k) (hsub k hz) (s k)

/-- Subgroup of locally representable sections on `V ⊆ X`. -/
noncomputable def leftAdjointSubgroup (f : Y → X) (F : AbSheaf Y) (V : Set X) (hV : IsOpen V) :
    AddSubgroup ((x : V) → FibreColim f F x.1) where
  carrier := { a | IsLocallyFibreRep f F V a }
  zero_mem' x :=
    ⟨V, hV, x.2, subset_rfl, 0, Fin.elim0, fun k => k.elim0, fun k => k.elim0,
      fun _ _ => by simp⟩
  add_mem' {a b} ha hb x := by
    rcases ha x with ⟨V₁, hV₁, hx₁, hV₁V, n₁, U₁, hsub₁, s₁, h₁⟩
    rcases hb x with ⟨V₂, hV₂, hx₂, hV₂V, n₂, U₂, hsub₂, s₂, h₂⟩
    have hcongr : ∀ (z : X) (U V : BasisOpen f) (hUV : U = V) (hzU : z ∈ f '' U.set)
        (hzV : z ∈ f '' V.set) (s : F.sec U.set U.isOpen),
        fibreIn f F z U hzU s = fibreIn f F z V hzV (hUV ▸ s) := by
      rintro z U _ rfl _ _ _
      rfl
    refine ⟨V₁ ∩ V₂, hV₁.inter hV₂, ⟨hx₁, hx₂⟩, Set.inter_subset_left.trans hV₁V,
      n₁ + n₂, Fin.append U₁ U₂,
      fun k => Fin.addCases (motive := fun k => V₁ ∩ V₂ ⊆ f '' (Fin.append U₁ U₂ k).set)
        (fun i => by rw [Fin.append_left]; exact Set.inter_subset_left.trans (hsub₁ i))
        (fun j => by rw [Fin.append_right]; exact Set.inter_subset_right.trans (hsub₂ j)) k,
      fun k => Fin.addCases (motive := fun k => F.sec (Fin.append U₁ U₂ k).set (Fin.append U₁ U₂ k).isOpen)
        (fun i => (Fin.append_left U₁ U₂ i).symm ▸ s₁ i)
        (fun j => (Fin.append_right U₁ U₂ j).symm ▸ s₂ j) k,
      fun z hz => ?_⟩
    change a z + b z = _
    rw [h₁ z hz.1, h₂ z hz.2, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simpa only [Fin.addCases_left] using
        hcongr z.1 (U₁ i) (Fin.append U₁ U₂ (Fin.castAdd n₂ i)) (Fin.append_left U₁ U₂ i).symm _ _ (s₁ i)
    · refine Finset.sum_congr rfl fun j _ => ?_
      simpa only [Fin.addCases_right] using
        hcongr z.1 (U₂ j) (Fin.append U₁ U₂ (Fin.natAdd n₁ j)) (Fin.append_right U₁ U₂ j).symm _ _ (s₂ j)
  neg_mem' {a} ha x := by
    rcases ha x with ⟨V₀, hV₀, hx₀, hV₀V, n, U, hsub, s, h⟩
    refine ⟨V₀, hV₀, hx₀, hV₀V, n, U, hsub, fun k => -(s k), fun z hz => ?_⟩
    change -a z = _
    rw [h z hz, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => (map_neg (fibreIn f F z.1 (U k) (hsub k hz)) (s k)).symm

/-- The left adjoint sheaf `f_! F` on `X`. -/
noncomputable def leftAdjointSheaf (f : Y → X) (F : AbSheaf Y) : AbSheaf X where
  sec V hV := leftAdjointSubgroup f F V hV
  instAddCommGroup _ _ := inferInstance
  res {_ V} _ hV hVU :=
    { toFun := fun a =>
        ⟨fun x => a.1 ⟨x.1, hVU x.2⟩,
         show IsLocallyFibreRep f F V _ from fun x => by
           rcases (show IsLocallyFibreRep f F _ a.1 from a.2) ⟨x.1, hVU x.2⟩ with
             ⟨V₀, hV₀, hx₀, _, n, U, hsub, s, h⟩
           exact ⟨V₀ ∩ V, hV₀.inter hV, ⟨hx₀, x.2⟩, Set.inter_subset_right,
             n, U, fun k => Set.inter_subset_left.trans (hsub k), s,
             fun z hz => h ⟨z.1, hVU z.2⟩ hz.1⟩⟩
      map_zero' := Subtype.ext (funext fun _ => rfl)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => rfl) }
  res_id _ _ := Subtype.ext (funext fun _ => rfl)
  res_comp _ _ _ _ _ _ := Subtype.ext (funext fun _ => rfl)
  locality _ _ V _ hsub hcov a b hab := by
    apply Subtype.ext
    funext x
    rcases Set.mem_iUnion.mp (hcov x.2) with ⟨i, hxi⟩
    exact congr_fun (congr_arg Subtype.val (hab i)) ⟨x.1, hxi⟩
  gluing _ _ V hV hsub hcov a hcompat := by
    classical
    refine ⟨⟨fun x =>
      let i := Classical.choose (Set.mem_iUnion.mp (hcov x.2))
      (a i).1 ⟨x.1, Classical.choose_spec (Set.mem_iUnion.mp (hcov x.2))⟩,
      show IsLocallyFibreRep f F _ _ from fun x => by
        let i := Classical.choose (Set.mem_iUnion.mp (hcov x.2))
        have hxi : x.1 ∈ V i := Classical.choose_spec (Set.mem_iUnion.mp (hcov x.2))
        rcases (show IsLocallyFibreRep f F (V i) (a i).1 from (a i).2) ⟨x.1, hxi⟩ with
          ⟨V₀, hV₀, hx₀, hV₀Vi, n, U, hsubU, s, h⟩
        refine ⟨V₀, hV₀, hx₀, hV₀Vi.trans (hsub i), n, U, hsubU, s, fun z hz => ?_⟩
        let j := Classical.choose (Set.mem_iUnion.mp (hcov z.2))
        have hzj : z.1 ∈ V j := Classical.choose_spec (Set.mem_iUnion.mp (hcov z.2))
        have hc := congr_fun (congr_arg Subtype.val (hcompat j i)) ⟨z.1, ⟨hzj, hV₀Vi hz⟩⟩
        exact hc.trans (h ⟨z.1, hV₀Vi hz⟩ hz)⟩,
      fun i => by
        apply Subtype.ext
        funext x
        let j := Classical.choose (Set.mem_iUnion.mp (hcov (hsub i x.2)))
        have hxj : x.1 ∈ V j := Classical.choose_spec (Set.mem_iUnion.mp (hcov (hsub i x.2)))
        exact congr_fun (congr_arg Subtype.val (hcompat j i)) ⟨x.1, ⟨hxj, x.2⟩⟩⟩

/-- Canonical generator section `η_U(s) ∈ (f_! F)(f(U))` for `U : BasisOpen f`. -/
noncomputable def leftAdjointUnitSec (f : Y → X) (F : AbSheaf Y) (U : BasisOpen f)
    (s : F.sec U.set U.isOpen) :
    (leftAdjointSheaf f F).sec (f '' U.set) U.isOpen_image :=
  ⟨fun x => fibreIn f F x.1 U x.2 s,
   show IsLocallyFibreRep f F (f '' U.set) _ from fun x =>
     ⟨f '' U.set, U.isOpen_image, x.2, subset_rfl, 1, fun _ => U, fun _ => subset_rfl, fun _ => s,
       fun z _ => by simp⟩⟩

lemma leftAdjointUnitSec_res (f : Y → X) (F : AbSheaf Y) (U U' : BasisOpen f)
    (hsub : U'.set ⊆ U.set) (s : F.sec U.set U.isOpen) :
    (leftAdjointSheaf f F).res U.isOpen_image U'.isOpen_image (Set.image_mono hsub)
      (leftAdjointUnitSec f F U s) =
    leftAdjointUnitSec f F U' (F.res U.isOpen U'.isOpen hsub s) := by
  apply Subtype.ext
  funext x
  exact (fibreIn_res f F x.1 U U' (Set.image_mono hsub x.2) x.2 hsub s).symm

/-- Key coherence lemma: for any two basis opens `U₁, U₂ ⊆ W` containing `y`, the germs of
`α(η_{U₁}(s|_{U₁}))` and `α(η_{U₂}(s|_{U₂}))` at `f(y)` coincide. -/
lemma adjToFun_germ_indep {f : Y → X} (hf : IsLocallyConnectedMap f) (F : AbSheaf Y)
    (G : AbSheaf X) (α : AbSheafHom (leftAdjointSheaf f F) G)
    {W : Set Y} (hW : IsOpen W) (s : F.sec W hW) (y : Y)
    (U₁ U₂ : BasisOpen f) (hy₁ : y ∈ U₁.set) (hy₂ : y ∈ U₂.set)
    (h₁ : U₁.set ⊆ W) (h₂ : U₂.set ⊆ W) :
    germ G U₁.isOpen_image ⟨y, hy₁, rfl⟩
      (α.app (f '' U₁.set) U₁.isOpen_image (leftAdjointUnitSec f F U₁ (F.res hW U₁.isOpen h₁ s))) =
    germ G U₂.isOpen_image ⟨y, hy₂, rfl⟩
      (α.app (f '' U₂.set) U₂.isOpen_image (leftAdjointUnitSec f F U₂ (F.res hW U₂.isOpen h₂ s))) := by
  let U₃ : BasisOpen f := chooseBasisOpen hf (U₁.set ∩ U₂.set) (U₁.isOpen.inter U₂.isOpen) y ⟨hy₁, hy₂⟩
  have hy₃ : y ∈ U₃.set := chooseBasisOpen_mem hf (U₁.set ∩ U₂.set) (U₁.isOpen.inter U₂.isOpen) y ⟨hy₁, hy₂⟩
  have h₃sub : U₃.set ⊆ U₁.set ∩ U₂.set :=
    chooseBasisOpen_subset hf (U₁.set ∩ U₂.set) (U₁.isOpen.inter U₂.isOpen) y ⟨hy₁, hy₂⟩
  have h31 : U₃.set ⊆ U₁.set := h₃sub.trans Set.inter_subset_left
  have h32 : U₃.set ⊆ U₂.set := h₃sub.trans Set.inter_subset_right
  have h1 :
      germ G U₁.isOpen_image ⟨y, hy₁, rfl⟩
        (α.app (f '' U₁.set) U₁.isOpen_image (leftAdjointUnitSec f F U₁ (F.res hW U₁.isOpen h₁ s))) =
      germ G U₃.isOpen_image ⟨y, hy₃, rfl⟩
        (α.app (f '' U₃.set) U₃.isOpen_image
          (leftAdjointUnitSec f F U₃ (F.res hW U₃.isOpen (h31.trans h₁) s))) := by
    rw [← F.res_comp hW U₁.isOpen U₃.isOpen h₁ h31 s,
        ← leftAdjointUnitSec_res f F U₁ U₃ h31,
        ← α.naturality U₁.isOpen_image U₃.isOpen_image (Set.image_mono h31),
        germ_res G U₁.isOpen_image U₃.isOpen_image (Set.image_mono h31) ⟨y, hy₃, rfl⟩]
  have h2 :
      germ G U₂.isOpen_image ⟨y, hy₂, rfl⟩
        (α.app (f '' U₂.set) U₂.isOpen_image (leftAdjointUnitSec f F U₂ (F.res hW U₂.isOpen h₂ s))) =
      germ G U₃.isOpen_image ⟨y, hy₃, rfl⟩
        (α.app (f '' U₃.set) U₃.isOpen_image
          (leftAdjointUnitSec f F U₃ (F.res hW U₃.isOpen (h32.trans h₂) s))) := by
    rw [← F.res_comp hW U₂.isOpen U₃.isOpen h₂ h32 s,
        ← leftAdjointUnitSec_res f F U₂ U₃ h32,
        ← α.naturality U₂.isOpen_image U₃.isOpen_image (Set.image_mono h32),
        germ_res G U₂.isOpen_image U₃.isOpen_image (Set.image_mono h32) ⟨y, hy₃, rfl⟩]
  exact h1.trans h2.symm

/-- Forward adjunction map `Hom(f_! F, G) → Hom(F, f⁻¹ G)`. -/
noncomputable def adjToFun {f : Y → X} (hf : IsLocallyConnectedMap f) (F : AbSheaf Y)
    (G : AbSheaf X) (α : AbSheafHom (leftAdjointSheaf f F) G) : AbSheafHom F (invImage f G) where
  app W hW :=
    { toFun := fun s =>
        ⟨fun y =>
          let U := chooseBasisOpen hf W hW y.1 y.2
          germ G U.isOpen_image ⟨y.1, chooseBasisOpen_mem hf W hW y.1 y.2, rfl⟩
            (α.app (f '' U.set) U.isOpen_image
              (leftAdjointUnitSec f F U (F.res hW U.isOpen (chooseBasisOpen_subset hf W hW y.1 y.2) s))),
         show IsLocallyPulledBack f G W _ from fun y => by
           let U₀ := chooseBasisOpen hf W hW y.1 y.2
           have hy₀ := chooseBasisOpen_mem hf W hW y.1 y.2
           have hU₀W := chooseBasisOpen_subset hf W hW y.1 y.2
           refine ⟨f '' U₀.set, U₀.isOpen_image, U₀.set, U₀.isOpen, hy₀, hU₀W, subset_rfl,
             α.app (f '' U₀.set) U₀.isOpen_image (leftAdjointUnitSec f F U₀ (F.res hW U₀.isOpen hU₀W s)),
             fun y' hy' => adjToFun_germ_indep hf F G α hW s y'.1
               (chooseBasisOpen hf W hW y'.1 y'.2) U₀
               (chooseBasisOpen_mem hf W hW y'.1 y'.2) hy'
               (chooseBasisOpen_subset hf W hW y'.1 y'.2) hU₀W⟩⟩
      map_zero' := by
        apply Subtype.ext
        funext y
        let U := chooseBasisOpen hf W hW y.1 y.2
        have hunit0 :
            leftAdjointUnitSec f F U (F.res hW U.isOpen (chooseBasisOpen_subset hf W hW y.1 y.2) 0) = 0 := by
          apply Subtype.ext
          funext x
          change fibreIn f F x.1 U x.2 (F.res hW U.isOpen (chooseBasisOpen_subset hf W hW y.1 y.2) 0) = 0
          rw [map_zero, map_zero]
        have hyU : f y.1 ∈ f '' U.set :=
          Set.mem_image_of_mem f (chooseBasisOpen_mem hf W hW y.1 y.2)
        change germ G U.isOpen_image hyU
            (α.app (f '' U.set) U.isOpen_image
              (leftAdjointUnitSec f F U (F.res hW U.isOpen (chooseBasisOpen_subset hf W hW y.1 y.2) 0))) = 0
        rw [hunit0, map_zero]
        exact germ_zero G U.isOpen_image hyU
      map_add' := fun s₁ s₂ => by
        apply Subtype.ext
        funext y
        let U := chooseBasisOpen hf W hW y.1 y.2
        have hunit_add :
            leftAdjointUnitSec f F U
              (F.res hW U.isOpen (chooseBasisOpen_subset hf W hW y.1 y.2) (s₁ + s₂)) =
            leftAdjointUnitSec f F U
              (F.res hW U.isOpen (chooseBasisOpen_subset hf W hW y.1 y.2) s₁) +
            leftAdjointUnitSec f F U
              (F.res hW U.isOpen (chooseBasisOpen_subset hf W hW y.1 y.2) s₂) := by
          apply Subtype.ext
          funext x
          change fibreIn f F x.1 U x.2
              (F.res hW U.isOpen (chooseBasisOpen_subset hf W hW y.1 y.2) (s₁ + s₂)) =
            fibreIn f F x.1 U x.2
              (F.res hW U.isOpen (chooseBasisOpen_subset hf W hW y.1 y.2) s₁) +
            fibreIn f F x.1 U x.2
              (F.res hW U.isOpen (chooseBasisOpen_subset hf W hW y.1 y.2) s₂)
          rw [map_add, map_add]
        have hyU : f y.1 ∈ f '' U.set :=
          Set.mem_image_of_mem f (chooseBasisOpen_mem hf W hW y.1 y.2)
        change germ G U.isOpen_image hyU
            (α.app (f '' U.set) U.isOpen_image
              (leftAdjointUnitSec f F U
                (F.res hW U.isOpen (chooseBasisOpen_subset hf W hW y.1 y.2) (s₁ + s₂)))) =
          germ G U.isOpen_image hyU
            (α.app (f '' U.set) U.isOpen_image
              (leftAdjointUnitSec f F U
                (F.res hW U.isOpen (chooseBasisOpen_subset hf W hW y.1 y.2) s₁))) +
          germ G U.isOpen_image hyU
            (α.app (f '' U.set) U.isOpen_image
              (leftAdjointUnitSec f F U
                (F.res hW U.isOpen (chooseBasisOpen_subset hf W hW y.1 y.2) s₂)))
        rw [hunit_add, map_add]
        exact germ_add G U.isOpen_image hyU _ _ }
  naturality {W₁ W₂} hW₁ hW₂ hW₂₁ s := by
    apply Subtype.ext
    funext y
    let U₁ := chooseBasisOpen hf W₁ hW₁ y.1 (hW₂₁ y.2)
    let U₂ := chooseBasisOpen hf W₂ hW₂ y.1 y.2
    have h1 := adjToFun_germ_indep hf F G α hW₁ s y.1 U₁ U₂
      (chooseBasisOpen_mem hf W₁ hW₁ y.1 (hW₂₁ y.2))
      (chooseBasisOpen_mem hf W₂ hW₂ y.1 y.2)
      (chooseBasisOpen_subset hf W₁ hW₁ y.1 (hW₂₁ y.2))
      ((chooseBasisOpen_subset hf W₂ hW₂ y.1 y.2).trans hW₂₁)
    change germ G U₁.isOpen_image ⟨y.1, chooseBasisOpen_mem hf W₁ hW₁ y.1 (hW₂₁ y.2), rfl⟩
        (α.app (f '' U₁.set) U₁.isOpen_image
          (leftAdjointUnitSec f F U₁ (F.res hW₁ U₁.isOpen (chooseBasisOpen_subset hf W₁ hW₁ y.1 (hW₂₁ y.2)) s))) =
      germ G U₂.isOpen_image ⟨y.1, chooseBasisOpen_mem hf W₂ hW₂ y.1 y.2, rfl⟩
        (α.app (f '' U₂.set) U₂.isOpen_image
          (leftAdjointUnitSec f F U₂ (F.res hW₂ U₂.isOpen (chooseBasisOpen_subset hf W₂ hW₂ y.1 y.2)
            (F.res hW₁ hW₂ hW₂₁ s))))
    rw [F.res_comp hW₁ hW₂ U₂.isOpen hW₂₁ (chooseBasisOpen_subset hf W₂ hW₂ y.1 y.2) s]
    exact h1

/-- Induced stalk map `FibreColim f F x →+ Stalk G x` from `β : Hom(F, f⁻¹ G)`. -/
noncomputable def adjStalkHom {f : Y → X} (hf : IsLocallyConnectedMap f) (F : AbSheaf Y)
    (G : AbSheaf X) (β : AbSheafHom F (invImage f G)) (x : X) :
    FibreColim f F x →+ Stalk G x :=
  fibreColimLift f F x
    (fun U hx =>
      { toFun := fun s => germ G U.isOpen_image hx (thetaInv hf G U (β.app U.set U.isOpen s))
        map_zero' := by rw [map_zero, map_zero, germ_zero]
        map_add' := fun s₁ s₂ => by rw [map_add, map_add, germ_add] })
    (fun U U' hx hx' hsub s => by
      change germ G U'.isOpen_image hx'
          (thetaInv hf G U' (β.app U'.set U'.isOpen (F.res U.isOpen U'.isOpen hsub s))) =
        germ G U.isOpen_image hx (thetaInv hf G U (β.app U.set U.isOpen s))
      rw [← β.naturality U.isOpen U'.isOpen hsub s, thetaInv_res hf G U U' hsub,
          germ_res G U.isOpen_image U'.isOpen_image (Set.image_mono hsub) hx'])

lemma adjInv_exists_unique {f : Y → X} (hf : IsLocallyConnectedMap f) (F : AbSheaf Y)
    (G : AbSheaf X) (β : AbSheafHom F (invImage f G))
    (V : Set X) (hV : IsOpen V) (a : (leftAdjointSheaf f F).sec V hV) :
    ∃! t : G.sec V hV, ∀ x : V, germ G hV x.2 t = adjStalkHom hf F G β x.1 (a.1 x) := by
  apply G.exists_unique_of_compatible_germs hV
  intro x
  rcases (show IsLocallyFibreRep f F V a.1 from a.2) x with
    ⟨V₀, hV₀, hx₀, hV₀V, n, U, hsub, s, ha⟩
  refine ⟨V₀, hV₀, hx₀, hV₀V,
    ∑ k : Fin n,
      G.res (U k).isOpen_image hV₀ (hsub k) (thetaInv hf G (U k) (β.app (U k).set (U k).isOpen (s k))),
    fun z hz => ?_⟩
  rw [ha z hz, map_sum]
  let ghom : G.sec V₀ hV₀ →+ Stalk G z.1 :=
    { toFun := germ G hV₀ hz
      map_zero' := germ_zero G hV₀ hz
      map_add' := germ_add G hV₀ hz }
  change ∑ k : Fin n, adjStalkHom hf F G β z.1 (fibreIn f F z.1 (U k) (hsub k hz) (s k)) =
    ghom (∑ k : Fin n,
      G.res (U k).isOpen_image hV₀ (hsub k) (thetaInv hf G (U k) (β.app (U k).set (U k).isOpen (s k))))
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change adjStalkHom hf F G β z.1 (fibreIn f F z.1 (U k) (hsub k hz) (s k)) =
    germ G hV₀ hz
      (G.res (U k).isOpen_image hV₀ (hsub k)
        (thetaInv hf G (U k) (β.app (U k).set (U k).isOpen (s k))))
  rw [germ_res G (U k).isOpen_image hV₀ (hsub k) hz]
  exact fibreColimLift_in f F z.1 _ _ (U k) (hsub k hz) (s k)

/-- Backward adjunction map `Hom(F, f⁻¹ G) → Hom(f_! F, G)`. -/
noncomputable def adjInvFun {f : Y → X} (hf : IsLocallyConnectedMap f) (F : AbSheaf Y)
    (G : AbSheaf X) (β : AbSheafHom F (invImage f G)) :
    AbSheafHom (leftAdjointSheaf f F) G where
  app V hV :=
    { toFun := fun a => Classical.choose (adjInv_exists_unique hf F G β V hV a)
      map_zero' := by
        apply G.eq_of_germ_eq hV
        intro x hx
        rw [(Classical.choose_spec (adjInv_exists_unique hf F G β V hV 0)).1 ⟨x, hx⟩, germ_zero]
        exact map_zero (adjStalkHom hf F G β x)
      map_add' := fun a b => by
        apply G.eq_of_germ_eq hV
        intro x hx
        rw [(Classical.choose_spec (adjInv_exists_unique hf F G β V hV (a + b))).1 ⟨x, hx⟩,
            germ_add,
            (Classical.choose_spec (adjInv_exists_unique hf F G β V hV a)).1 ⟨x, hx⟩,
            (Classical.choose_spec (adjInv_exists_unique hf F G β V hV b)).1 ⟨x, hx⟩]
        exact map_add (adjStalkHom hf F G β x) (a.1 ⟨x, hx⟩) (b.1 ⟨x, hx⟩) }
  naturality {V₁ V₂} hV₁ hV₂ hV₂₁ a := by
    apply G.eq_of_germ_eq hV₂
    intro x hx
    rw [germ_res]
    change germ G hV₁ (hV₂₁ hx) (Classical.choose (adjInv_exists_unique hf F G β V₁ hV₁ a)) =
      germ G hV₂ hx (Classical.choose
        (adjInv_exists_unique hf F G β V₂ hV₂ ((leftAdjointSheaf f F).res hV₁ hV₂ hV₂₁ a)))
    rw [(Classical.choose_spec (adjInv_exists_unique hf F G β V₁ hV₁ a)).1 ⟨x, hV₂₁ hx⟩,
        (Classical.choose_spec
          (adjInv_exists_unique hf F G β V₂ hV₂ ((leftAdjointSheaf f F).res hV₁ hV₂ hV₂₁ a))).1
          ⟨x, hx⟩]
    rfl

/-- Part 4: Every locally connected map `f : Y → X` admits a left adjoint `f_! ⊣ f⁻¹`. -/
lemma hasLeftAdjoint_of_isLocallyConnectedMap {f : Y → X} (hf : IsLocallyConnectedMap f) :
    HasLeftAdjoint f := by
  refine ⟨leftAdjointSheaf f, fun F G =>
    { toFun := adjToFun hf F G
      invFun := adjInvFun hf F G
      left_inv := fun α => by
        apply abSheafHom_ext
        intro V hV a
        apply G.eq_of_germ_eq hV
        intro x hx
        change germ G hV hx
            (Classical.choose (adjInv_exists_unique hf F G (adjToFun hf F G α) V hV a)) =
          germ G hV hx (α.app V hV a)
        rw [(Classical.choose_spec (adjInv_exists_unique hf F G (adjToFun hf F G α) V hV a)).1
          ⟨x, hx⟩]
        rcases (show IsLocallyFibreRep f F V a.1 from a.2) ⟨x, hx⟩ with
          ⟨V₀, hV₀, hx₀, hV₀V, n, U, hsub, s, ha⟩
        rw [ha ⟨x, hx⟩ hx₀, map_sum]
        have ha_eq : (leftAdjointSheaf f F).res hV hV₀ hV₀V a =
            ∑ k : Fin n, (leftAdjointSheaf f F).res (U k).isOpen_image hV₀ (hsub k)
              (leftAdjointUnitSec f F (U k) (s k)) := by
          apply Subtype.ext
          funext z
          let evalz : (leftAdjointSheaf f F).sec V₀ hV₀ →+ FibreColim f F z.1 :=
            { toFun := fun b => b.1 z
              map_zero' := rfl
              map_add' := fun _ _ => rfl }
          change a.1 ⟨z.1, hV₀V z.2⟩ =
            evalz (∑ k : Fin n, (leftAdjointSheaf f F).res (U k).isOpen_image hV₀ (hsub k)
              (leftAdjointUnitSec f F (U k) (s k)))
          rw [map_sum]
          exact ha ⟨z.1, hV₀V z.2⟩ z.2
        have hgerm_lhs : germ G hV hx (α.app V hV a) =
            ∑ k : Fin n, germ G (U k).isOpen_image (hsub k hx₀)
              (α.app (f '' (U k).set) (U k).isOpen_image (leftAdjointUnitSec f F (U k) (s k))) := by
          rw [← germ_res G hV hV₀ hV₀V hx₀ (α.app V hV a), α.naturality, ha_eq, map_sum]
          let ghom : G.sec V₀ hV₀ →+ Stalk G x :=
            { toFun := germ G hV₀ hx₀
              map_zero' := germ_zero G hV₀ hx₀
              map_add' := germ_add G hV₀ hx₀ }
          change ghom (∑ k : Fin n, α.app V₀ hV₀
              ((leftAdjointSheaf f F).res (U k).isOpen_image hV₀ (hsub k)
                (leftAdjointUnitSec f F (U k) (s k)))) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          change germ G hV₀ hx₀ (α.app V₀ hV₀
              ((leftAdjointSheaf f F).res (U k).isOpen_image hV₀ (hsub k)
                (leftAdjointUnitSec f F (U k) (s k)))) = _
          rw [← α.naturality, germ_res]
        rw [hgerm_lhs]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [adjStalkHom, fibreColimLift_in]
        dsimp only
        have hth : thetaInv hf G (U k) ((adjToFun hf F G α).app (U k).set (U k).isOpen (s k)) =
            α.app (f '' (U k).set) (U k).isOpen_image (leftAdjointUnitSec f F (U k) (s k)) := by
          apply (thetaHom_bijective hf G (U k)).1
          rw [thetaHom_thetaInv]
          apply Subtype.ext
          funext y
          let U₁ := chooseBasisOpen hf (U k).set (U k).isOpen y.1 y.2
          have hyU₁ : f y.1 ∈ f '' U₁.set :=
            Set.mem_image_of_mem f (chooseBasisOpen_mem hf (U k).set (U k).isOpen y.1 y.2)
          have hU₁Uk : U₁.set ⊆ (U k).set :=
            chooseBasisOpen_subset hf (U k).set (U k).isOpen y.1 y.2
          change germ G U₁.isOpen_image hyU₁
              (α.app (f '' U₁.set) U₁.isOpen_image (leftAdjointUnitSec f F U₁
                (F.res (U k).isOpen U₁.isOpen hU₁Uk (s k)))) =
            germ G (U k).isOpen_image (Set.mem_image_of_mem f y.2)
              (α.app (f '' (U k).set) (U k).isOpen_image (leftAdjointUnitSec f F (U k) (s k)))
          rw [← leftAdjointUnitSec_res f F (U k) U₁ hU₁Uk (s k),
              ← α.naturality (U k).isOpen_image U₁.isOpen_image (Set.image_mono hU₁Uk)]
          exact germ_res G (U k).isOpen_image U₁.isOpen_image (Set.image_mono hU₁Uk) hyU₁ _
        change germ G (U k).isOpen_image (hsub k hx₀)
            (thetaInv hf G (U k) ((adjToFun hf F G α).app (U k).set (U k).isOpen (s k))) =
          germ G (U k).isOpen_image (hsub k hx₀)
            (α.app (f '' (U k).set) (U k).isOpen_image (leftAdjointUnitSec f F (U k) (s k)))
        rw [hth]
      right_inv := fun β => by
        apply abSheafHom_ext
        intro W hW s
        apply Subtype.ext
        funext y
        let U := chooseBasisOpen hf W hW y.1 y.2
        have hyU := chooseBasisOpen_mem hf W hW y.1 y.2
        have hUW := chooseBasisOpen_subset hf W hW y.1 y.2
        have hfyU : f y.1 ∈ f '' U.set := Set.mem_image_of_mem f hyU
        change germ G U.isOpen_image hfyU
            (Classical.choose (adjInv_exists_unique hf F G β (f '' U.set) U.isOpen_image
              (leftAdjointUnitSec f F U (F.res hW U.isOpen hUW s)))) = (β.app W hW s).1 y
        rw [(Classical.choose_spec (adjInv_exists_unique hf F G β (f '' U.set) U.isOpen_image
          (leftAdjointUnitSec f F U (F.res hW U.isOpen hUW s)))).1 ⟨f y.1, hfyU⟩]
        change adjStalkHom hf F G β (f y.1)
          (fibreIn f F (f y.1) U hfyU (F.res hW U.isOpen hUW s)) = (β.app W hW s).1 y
        rw [adjStalkHom, fibreColimLift_in]
        change germ G U.isOpen_image hfyU
          (thetaInv hf G U (β.app U.set U.isOpen (F.res hW U.isOpen hUW s))) = (β.app W hW s).1 y
        have hth := congr_fun (congr_arg Subtype.val
          (thetaHom_thetaInv hf G U (β.app U.set U.isOpen (F.res hW U.isOpen hUW s)))) ⟨y.1, hyU⟩
        change germ G U.isOpen_image hfyU
          (thetaInv hf G U (β.app U.set U.isOpen (F.res hW U.isOpen hUW s))) =
          (β.app U.set U.isOpen (F.res hW U.isOpen hUW s)).1 ⟨y.1, hyU⟩ at hth
        rw [hth, ← β.naturality hW U.isOpen hUW s]
        rfl },
    fun F G₁ G₂ φ α => by
      apply abSheafHom_ext
      intro W hW s
      apply Subtype.ext
      funext y
      rfl⟩

end LeftAdjointConstruction

section ExamplesAndMain

/-- `ℝ` is locally connected (every neighborhood contains an open connected interval). -/
local instance instLocallyConnectedSpaceReal : LocallyConnectedSpace ℝ := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro x U hU
  rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hball⟩
  refine ⟨Set.Ioo (x - ε) (x + ε), ?_, isOpen_Ioo, ⟨by linarith, by linarith⟩,
    isConnected_Ioo (by linarith)⟩
  rw [← Real.ball_eq_Ioo]
  exact hball

/-- Part 2 (←): A terminal map from a locally connected space is a locally connected map. -/
lemma isLocallyConnectedMap_terminal_of_locallyConnectedSpace (Y : Type) [TopologicalSpace Y]
    [LocallyConnectedSpace Y] : IsLocallyConnectedMap (fun _ : Y => PUnit.unit) := by
  refine ⟨continuous_const, fun W hW y hy => ?_⟩
  rcases (locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance) y W (hW.mem_nhds hy) with
    ⟨U, hUW, hUopen, hyU, hUconn⟩
  refine ⟨U, hUopen, hyU, hUW, ?_, ?_⟩
  · have himg : (fun _ : Y => PUnit.unit) '' U = Set.univ := by
      ext p
      exact ⟨fun _ => Set.mem_univ _, fun _ => ⟨y, hyU, rfl⟩⟩
    rw [himg]
    exact isOpen_univ
  · intro x _
    have hfib : U ∩ (fun _ : Y => PUnit.unit) ⁻¹' {x} = U := by
      ext z
      cases x
      simp
    rw [hfib]
    exact hUconn.2

/-- Part 5a: Every local homeomorphism is a locally connected map. -/
lemma isLocallyConnectedMap_of_isLocalHomeomorph {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : Y → X) (hf : IsLocalHomeomorph f) :
    IsLocallyConnectedMap f := by
  refine ⟨hf.continuous, fun W hW y hy => ?_⟩
  rcases hf y with ⟨e, hye, hef⟩
  let U : Set Y := W ∩ e.source
  have hUopen : IsOpen U := hW.inter e.open_source
  have hyU : y ∈ U := ⟨hy, hye⟩
  have hUW : U ⊆ W := Set.inter_subset_left
  have hUe : U ⊆ e.source := Set.inter_subset_right
  have himg_eq : f '' U = e '' U := by
    rw [hef]
  refine ⟨U, hUopen, hyU, hUW, ?_, ?_⟩
  · rw [himg_eq]
    exact e.isOpen_image_of_subset_source hUopen hUe
  · intro x _
    have hsub : (U ∩ f ⁻¹' {x}).Subsingleton := by
      rintro z₁ ⟨hz₁U, hz₁f⟩ z₂ ⟨hz₂U, hz₂f⟩
      have he1 : e z₁ = e z₂ := by
        rw [← congr_fun hef z₁, ← congr_fun hef z₂]
        exact hz₁f.trans hz₂f.symm
      exact e.injOn (hUe hz₁U) (hUe hz₂U) he1
    exact hsub.isPreconnected

/-- Part 5b: Product projection along any locally connected fiber is a locally connected map. -/
lemma isLocallyConnectedMap_prod_snd {F X : Type} [TopologicalSpace F] [TopologicalSpace X]
    [LocallyConnectedSpace F] : IsLocallyConnectedMap (Prod.snd : F × X → X) := by
  refine ⟨continuous_snd, fun W hW p hp => ?_⟩
  rcases isOpen_prod_iff.mp hW p.1 p.2 hp with ⟨U₀, V₀, hU₀, hV₀, hpU₀, hpV₀, hsub⟩
  rcases (locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance) p.1 U₀
      (hU₀.mem_nhds hpU₀) with ⟨U, hUU₀, hUopen, hpU, hUconn⟩
  refine ⟨U ×ˢ V₀, hUopen.prod hV₀, ⟨hpU, hpV₀⟩,
    (Set.prod_mono hUU₀ subset_rfl).trans hsub, ?_, ?_⟩
  · have himg : Prod.snd '' (U ×ˢ V₀) = V₀ := by
      ext x
      constructor
      · rintro ⟨q, ⟨_, hqV⟩, rfl⟩
        exact hqV
      · intro hx
        exact ⟨(p.1, x), ⟨hpU, hx⟩, rfl⟩
    rw [himg]
    exact hV₀
  · intro x hx
    have hfib : (U ×ˢ V₀) ∩ Prod.snd ⁻¹' {x} = (fun u : F => (u, x)) '' U := by
      ext q
      constructor
      · rintro ⟨⟨hqU, _⟩, hqx⟩
        exact ⟨q.1, hqU, Prod.ext rfl hqx.symm⟩
      · rintro ⟨u, huU, rfl⟩
        have hxV₀ : x ∈ V₀ := by
          rcases hx with ⟨q, ⟨_, hqV⟩, rfl⟩
          exact hqV
        exact ⟨⟨huU, hxV₀⟩, rfl⟩
    rw [hfib]
    exact hUconn.2.image (fun u : F => (u, x))
      (Continuous.continuousOn (continuous_id.prodMk continuous_const))

/-- Part 5c (positive half): `Prod.snd : ℝ × ℝ → ℝ` is a locally connected map. -/
lemma isLocallyConnectedMap_prod_snd_real :
    IsLocallyConnectedMap (Prod.snd : ℝ × ℝ → ℝ) :=
  isLocallyConnectedMap_prod_snd

/-- Part 5c: `Prod.snd : ℝ × ℝ → ℝ` is not a local homeomorphism. -/
lemma not_isLocalHomeomorph_prod_snd_real :
    ¬ IsLocalHomeomorph (Prod.snd : ℝ × ℝ → ℝ) := by
  intro hf
  rcases hf ((0 : ℝ), (0 : ℝ)) with ⟨e, h0e, hef⟩
  rcases isOpen_prod_iff.mp e.open_source (0 : ℝ) (0 : ℝ) h0e with
    ⟨U, V, hU, _, h0U, h0V, hUV⟩
  rcases Metric.isOpen_iff.mp hU 0 h0U with ⟨ε, hε, hball⟩
  have hhalf : ε / 2 ∈ U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have h1 : ((0 : ℝ), (0 : ℝ)) ∈ e.source := h0e
  have h2 : (ε / 2, (0 : ℝ)) ∈ e.source := hUV ⟨hhalf, h0V⟩
  have heq : e (0, 0) = e (ε / 2, 0) := by
    rw [← congr_fun hef (0, 0), ← congr_fun hef (ε / 2, 0)]
  have hp := e.injOn h1 h2 heq
  have h0_eq : (0 : ℝ) = ε / 2 := congr_arg Prod.fst hp
  linarith

end ExamplesAndMain

end OMA.S_mo_277351

theorem OMA.solution : type_of% @OMA.S_mo_277351.main :=
  ⟨OMA.S_mo_277351.onePointNat_counterexample,
   fun Y _ =>
     ⟨OMA.S_mo_277351.locallyConnectedSpace_of_hasLeftAdjoint_terminal Y,
      fun _ => OMA.S_mo_277351.hasLeftAdjoint_of_isLocallyConnectedMap
        (OMA.S_mo_277351.isLocallyConnectedMap_terminal_of_locallyConnectedSpace Y)⟩,
   OMA.S_mo_277351.real_leftAdjoint_ne_compactSupport,
   fun _ hf => OMA.S_mo_277351.hasLeftAdjoint_of_isLocallyConnectedMap hf,
   ⟨OMA.S_mo_277351.isLocallyConnectedMap_of_isLocalHomeomorph,
    fun {_ _ _ _ _} => OMA.S_mo_277351.isLocallyConnectedMap_prod_snd,
    ⟨OMA.S_mo_277351.isLocallyConnectedMap_prod_snd_real,
     OMA.S_mo_277351.not_isLocalHomeomorph_prod_snd_real⟩⟩⟩
