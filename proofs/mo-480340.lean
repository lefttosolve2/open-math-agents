import OMAStatements.S_mo_480340
import Mathlib

/-
Graph ingredient adapted from Shuhao Song (@znssong), Frucht, Apache-2.0:
https://github.com/znssong/Frucht/tree/19fbfac2128ebff7fd0adb7891cc82644f177cb5 .
Changes: omit unrelated set-theory and choice-restriction machinery, use ordinary
classical Mathlib definitions, and add finite path-marker and finiteness lemmas.
The target-specific bounded-diameter/cone argument is separate original work.
-/
noncomputable section
open Function Relation
local instance d8PropDecidable (p : Prop) : Decidable p := Classical.propDecidable p
universe u v

namespace SimpleGraph

theorem pathGraph_rigid
    {n : ℕ} [NeZero n] (f : pathGraph n ≃g pathGraph n) (hf : f 0 = 0) : f = .refl := by
  ext ⟨i, hi⟩
  simp only [RelIso.refl_apply]
  induction' i using Nat.strongRec with i ih
  by_cases i_zero : i = 0
  · cases i_zero
    rw [Fin.ext_iff] at hf
    exact hf
  · obtain ⟨j, ⟨_⟩⟩ := Nat.exists_eq_add_one_of_ne_zero i_zero
    clear i_zero
    set p : Fin n := ⟨j, by omega⟩
    set q : Fin n := ⟨j + 1, hi⟩
    have adj : (pathGraph n).Adj p q := by simp [pathGraph_adj, p, q]
    replace adj := f.map_rel_iff.mpr adj
    simp only [pathGraph_adj] at adj
    cases' adj with adj adj
    · rw [← adj, ih j (by simp)]
    · rw [ih j (by simp) (by omega)] at adj
      have := ih (f q) (by omega) (by omega)
      rw [← Fin.ext_iff, f.injective.eq_iff, Fin.ext_iff] at this
      conv_rhs at this => simp only [q]
      simp only at this
      omega

def IsLeaf {α} (G : SimpleGraph α) (x : α) := ∃! y, G.Adj x y

variable {α : Type u} {β : Type v} {G : SimpleGraph α} {H : SimpleGraph β} (f : G ≃g H)

lemma connected_exists_edge [Nontrivial α] (hconn : G.Connected) :
    ∀ x, ∃ y, G.Adj x y := by
  by_contra h
  simp only [not_forall, not_exists] at h
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, ne⟩ := exists_ne x
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_edist x y
  cases p with
  | nil => simp at ne
  | @cons _ _ _ hz => exact hx _ hz

lemma Iso.map_leaf (u : α) : G.IsLeaf u ↔ H.IsLeaf (f u) := by
  simp only [IsLeaf]
  apply Equiv.existsUnique_congr f.toEquiv
  simp [Iso.map_adj_iff]

lemma Iso.map_neighborSet (u : α) :
    Set.BijOn f (G.neighborSet u) (H.neighborSet (f u)) := by
  rw [← RelIso.coe_fn_toEquiv, ← Equiv.image_eq_iff_bijOn,
    neighborSet, neighborSet, ← Equiv.setOf_apply_symm_eq_image_setOf,
    show (f.toEquiv.symm : _ → _) = f.symm from rfl, RelIso.coe_fn_toEquiv]
  congr 1 with y'
  conv_lhs => rw [show u = f.symm (f u) by simp, map_adj_iff]

end SimpleGraph


def Exists.chooseUnique {α} {p : α → Prop} (h : ∃ a, p a)
    (_unique : ∀ {x y}, p x → p y → x = y) := Classical.choose h
lemma Exists.chooseUnique_spec {α} {p : α → Prop} (h : ∃ a, p a)
    (unique : ∀ {x y}, p x → p y → x = y) : p (h.chooseUnique unique) :=
  Classical.choose_spec h


namespace D8Frucht
open Cardinal

structure RCPG (α : Type*) extends SimpleGraph α where
  p : α
  is_rigid' : Subsingleton {f : toSimpleGraph ≃g toSimpleGraph // f p = p}
  is_connected : toSimpleGraph.Connected


structure RCPGIso {α β : Type*} (G : RCPG α) (H : RCPG β)
    extends G.toSimpleGraph ≃g H.toSimpleGraph where
  map_point' : toRelIso G.p = H.p


lemma RCPG.is_rigid {α} (G : RCPG α) : Subsingleton (RCPGIso G G) := by
  refine ⟨fun f g => ?_⟩
  have := G.is_rigid'.allEq ⟨f.toRelIso, f.map_point'⟩ ⟨g.toRelIso, g.map_point'⟩
  simp only [Subtype.ext_iff] at this
  cases f
  cases g
  simpa using this

namespace RCPGIso

variable {α β γ : Type*} {G : RCPG α} {H : RCPG β} {I : RCPG γ}

instance : EquivLike (RCPGIso G H) α β where
  coe f := f.toRelIso
  inv f := f.toRelIso.symm
  left_inv := by simp [Function.LeftInverse]
  right_inv := by simp [Function.RightInverse, Function.LeftInverse]
  coe_injective' := fun
    | ⟨e₁, _⟩, ⟨e₂, _⟩, h, _ => by simpa using h

@[simp] lemma coe_fn_toEquiv (f : RCPGIso G H) : (f.toRelIso : α → β) = f := rfl

def Simps.apply (h : RCPGIso G H) : α → β := h

def refl : RCPGIso G G := ⟨.refl _, by simp⟩
def symm (f : RCPGIso G H) : RCPGIso H G :=
  ⟨f.toRelIso.symm, by apply_fun f.toRelIso; simpa using f.map_point'.symm⟩

def trans (f : RCPGIso G H) (g : RCPGIso H I) : RCPGIso G I :=
  ⟨f.toRelIso.trans g.toRelIso, by simp [f.map_point', g.map_point']⟩

@[simp] lemma refl_apply (x : α) : (refl (G := G)) x = x := rfl
@[simp] lemma trans_apply (f : RCPGIso G H) (g : RCPGIso H I) (x : α) :
    (f.trans g) x = g (f x) := rfl

instance : Trans (@RCPGIso α β) (@RCPGIso β γ) RCPGIso where
  trans := trans

lemma map_point (f : RCPGIso G H) : f G.p = H.p := f.map_point'
lemma ext ⦃f g : RCPGIso G H⦄ (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

lemma ext_iff {f g : RCPGIso G H} : f = g ↔ ∀ x, f x = g x :=
  ⟨fun h => h ▸ fun _ => rfl, fun h => ext h⟩

@[simp] lemma symm_apply_apply (f : RCPGIso G H) (x : α) : f.symm (f x) = x :=
  f.toEquiv.symm_apply_apply x

@[simp] lemma apply_symm_apply (f : RCPGIso G H) (x : β) : f (f.symm x) = x :=
  f.toEquiv.apply_symm_apply x

lemma is_subsingleton : Subsingleton (RCPGIso G H) := by
  refine ⟨fun f g => ?_⟩
  have := congr_arg (trans · g) (G.is_rigid.allEq (f.trans g.symm) refl)
  simpa [RCPGIso.ext_iff] using this

end RCPGIso

abbrev ColoredGraph α C := α → α → C

structure ColoredGraphIso {α β C : Type*} (G : ColoredGraph α C) (H : ColoredGraph β C)
    extends α ≃ β where
  map_color' : ∀ {a b}, H (toEquiv a) (toEquiv b) = G a b

namespace ColoredGraphIso

variable {α β γ C: Type*} {G : ColoredGraph α C} {H : ColoredGraph β C} {I : ColoredGraph γ C}

instance : EquivLike (ColoredGraphIso G H) α β where
  coe x := x.toEquiv
  inv x := x.toEquiv.symm
  left_inv := by simp [Function.LeftInverse]
  right_inv := by simp [Function.RightInverse, Function.LeftInverse]
  coe_injective' := fun
    | ⟨e₁, _⟩, ⟨e₂, _⟩, h, _ => by simpa using h

def refl : ColoredGraphIso G G := ⟨.refl α, by simp⟩
def symm (f : ColoredGraphIso G H) : ColoredGraphIso H G :=
  ⟨f.toEquiv.symm, fun {a b} => by
    simpa using f.map_color' (a := f.toEquiv.symm a) (b := f.toEquiv.symm b) |>.symm⟩
def trans (f : ColoredGraphIso G H) (g : ColoredGraphIso H I) : ColoredGraphIso G I :=
  ⟨f.toEquiv.trans g.toEquiv, by simp [f.map_color', g.map_color']⟩

lemma map_color (f : ColoredGraphIso G H) : ∀ {x y}, H (f x) (f y) = G x y :=
  f.map_color'

lemma ext ⦃f g : ColoredGraphIso G H⦄ (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp] lemma symm_apply_apply (f : ColoredGraphIso G H) (x : α) : f.symm (f x) = x :=
  f.toEquiv.symm_apply_apply x

@[simp] lemma apply_symm_apply (f : ColoredGraphIso G H) (x : β) : f (f.symm x) = x :=
  f.toEquiv.apply_symm_apply x

instance : Group (ColoredGraphIso G G) where
  one := refl
  mul f₁ f₂ := f₂.trans f₁
  inv := symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel f := ext f.symm_apply_apply

@[simp] lemma mul_apply (f g : ColoredGraphIso G G) (x : α) : (f * g) x = f (g x) := rfl

end ColoredGraphIso

def cayley (Γ : Type*) [Group Γ] : ColoredGraph Γ Γ := fun a b => a⁻¹ * b
def cayleyIso (Γ : Type*) [Group Γ] : (ColoredGraphIso (cayley Γ) (cayley Γ)) ≃* Γ where
  toFun := fun x => x 1
  invFun := fun x => {
    toFun := fun y => x * y
    invFun := fun y => x⁻¹ * y
    left_inv := by simp [LeftInverse]
    right_inv := by simp [Function.RightInverse, LeftInverse]
    map_color' := by intro a b; simp [cayley]
  }
  left_inv := by
    intro f
    apply ColoredGraphIso.ext
    intro x
    have := f.map_color (x := 1) (y := x)
    simp [cayley, inv_mul_eq_iff_eq_mul] at this
    exact this.symm
  right_inv := mul_one
  map_mul' := by
    intro x y
    have := x.map_color (x := 1) (y := y 1)
    simpa [cayley, inv_mul_eq_iff_eq_mul] using this

class HasEnoughRCPG (α : Type u) where
  S : Set (Sigma RCPG.{u})
  equiv : α ≃ S
  nontrivial : ∀ G ∈ S, Nontrivial G.1
  not_isomorphic : S.Pairwise fun G H => IsEmpty (RCPGIso G.2 H.2)

namespace RCPG

open SimpleGraph

variable (m n : ℕ) [NeZero m] [NeZero n]

def path : RCPG (Fin n) :=
  { pathGraph n with
    p := 0
    is_rigid' := @Unique.instSubsingleton _
      ⟨⟨⟨.refl, rfl⟩⟩, fun | ⟨f, hf⟩ => Subtype.val_inj.mp (pathGraph_rigid f hf)⟩
    is_connected := by
      obtain ⟨m, ⟨_⟩⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
      exact pathGraph_connected _ }

lemma path_not_isomorphic (ne : m ≠ n) : IsEmpty (RCPGIso (path m) (path n)) :=
  ⟨fun e => ne (Fin.equiv_iff_eq.mp ⟨e.toEquiv⟩)⟩

instance : HasEnoughRCPG Bool where
  S := _
  equiv := Equiv.ofInjective
    (fun | false => ⟨_, path 2⟩ | true => ⟨_, path 3⟩)
    (by simpa using fun h => absurd (Fin.equiv_iff_eq.mp ⟨Equiv.cast h⟩) (by simp))
  nontrivial := by simp; constructor <;> infer_instance
  not_isomorphic := by simp [Set.Pairwise, path_not_isomorphic]

end RCPG

namespace HasEnoughRCPG

variable {C} [HasEnoughRCPG C] (u v : C)

def type : Type u := (equiv u).1.1
def rcpgOfColor : RCPG (type u) := (equiv u).1.2
def graph : SimpleGraph (type u) := (rcpgOfColor u).toSimpleGraph
def point : type u := (rcpgOfColor u).p
lemma graph_connected : (graph u).Connected := (rcpgOfColor u).is_connected
instance : Nontrivial (type u) := nontrivial (equiv u).1 (equiv u).2

variable {u v}

lemma color_eq_of_iso (f : RCPGIso (rcpgOfColor u) (rcpgOfColor v)) : u = v := by
  by_contra ne
  exact not_isomorphic (equiv u).2 (equiv v).2
    (Subtype.val_inj.not.mpr (equiv.injective.ne ne)) |>.false f

end HasEnoughRCPG

open HasEnoughRCPG

namespace ColoredGraph

variable {α : Type u} {C : Type v} [HasEnoughRCPG C] (G : ColoredGraph α C)

 inductive RCPGPoints : Type _
  | o (x : α)
  | a (x y : α)
  | b (x y : α)
  | c (x y : α) (u : type (G x y))
  | l (x y : α) (u : type (G x y))

section ImplicitArgument

variable {G} (q : RCPGPoints G)

namespace RCPGPoints

 abbrev p (x y : α) := c x y (point (G x y))
instance instNontrivial [ne : Nonempty α] : Nontrivial G.RCPGPoints := by
  obtain ⟨x⟩ := ne
  refine ⟨a x x, .b x x, by simp⟩

def Is_o := ∃ x, o x = q
def Is_a := ∃ x y, a x y = q
def Is_b := ∃ x y, b x y = q
def Is_c := ∃ x y u, c x y u = q
def Is_l := ∃ x y u, l x y u = q
def Is_p := ∃ x y, p x y = q

end RCPGPoints

 inductive RCPGRelation : G.RCPGPoints → G.RCPGPoints → Prop
  | roa (x y) : RCPGRelation (.o x) (.a x y)
  | rao (x y) : RCPGRelation (.a x y) (.o x)
  | rab (x y) : RCPGRelation (.a x y) (.b x y)
  | rba (x y) : RCPGRelation (.b x y) (.a x y)
  | rap (x y) : RCPGRelation (.a x y) (.p x y)
  | rpa (x y) : RCPGRelation (.p x y) (.a x y)
  | rpo (x y) : RCPGRelation (.p x y) (.o y)
  | rop (x y) : RCPGRelation (.o y) (.p x y)
  | rcl (x y u) : RCPGRelation (.c x y u) (.l x y u)
  | rlc (x y u) : RCPGRelation (.l x y u) (.c x y u)
  | rcc (x y u v) (hzw : (graph (G x y)).Adj u v) : RCPGRelation (.c x y u) (.c x y v)

end ImplicitArgument

def elimColor : SimpleGraph G.RCPGPoints where
  Adj := RCPGRelation
  symm := by
    refine ⟨fun x y r => ?_⟩
    cases r <;> constructor
    rename_i x y a b hab
    exact hab.symm
  loopless := by
    refine ⟨fun x hx => ?_⟩
    cases hx
    rename_i x y a ha
    exact (graph (G _ _)).loopless.irrefl _ ha

end ColoredGraph

namespace ColoredGraphIso

open ColoredGraph

variable {α β C} [HasEnoughRCPG C] {G : ColoredGraph α C} {H : ColoredGraph β C} (f : ColoredGraphIso G H)

def toElimColorMap : G.RCPGPoints → H.RCPGPoints
  | .o x => .o (f x)
  | .a x y => .a (f x) (f y)
  | .b x y => .b (f x) (f y)
  | .c x y u => .c (f x) (f y) (congr_arg type f.map_color ▸ u)
  | .l x y u => .l (f x) (f y) (congr_arg type f.map_color ▸ u)

def toElimColorEquiv : G.RCPGPoints ≃ H.RCPGPoints where
  toFun := toElimColorMap f
  invFun := toElimColorMap f.symm
  left_inv := by rintro ⟨_⟩ <;> simp [toElimColorMap]
  right_inv := by rintro ⟨_⟩ <;> simp [toElimColorMap, apply_symm_apply]

lemma toElimColorMap_adj_iff {p q : G.RCPGPoints} (adj : G.elimColor.Adj p q) :
    H.elimColor.Adj (f.toElimColorMap p) (f.toElimColorMap q) := by
  simp only [ColoredGraph.elimColor]
  cases adj with
  | roa x y => constructor
  | rao x y => constructor
  | rab x y => constructor
  | rba x y => constructor
  | rap x y =>
    simp only [toElimColorMap]
    convert RCPGRelation.rap (f x) (f y) using 2
    rw [eqRec_eq_cast, cast_eq_iff_heq, ← f.map_color]
  | rpa x y =>
    simp only [toElimColorMap]
    convert RCPGRelation.rpa (f x) (f y) using 2
    rw [eqRec_eq_cast, cast_eq_iff_heq, ← f.map_color]
  | rpo x y =>
    simp only [toElimColorMap]
    convert RCPGRelation.rpo (f x) (f y) using 2
    rw [eqRec_eq_cast, cast_eq_iff_heq, ← f.map_color]
  | rop x y =>
    simp only [toElimColorMap]
    convert RCPGRelation.rop (f x) (f y) using 2
    rw [eqRec_eq_cast, cast_eq_iff_heq, ← f.map_color]
  | rcl x y u => constructor
  | rlc x y u => constructor
  | rcc x y u v adj =>
    constructor
    convert adj
    rw [← propext_iff]
    congr 1 <;> first | rw [← f.map_color] | simp

def toElimColorIso : G.elimColor ≃g H.elimColor :=
  { toElimColorEquiv f with
    map_rel_iff' := by
      refine fun {a b} => ⟨fun h => ?_, fun h => ?_⟩
      · convert f.symm.toElimColorMap_adj_iff h
        · exact (f.toElimColorEquiv.left_inv a).symm
        · exact (f.toElimColorEquiv.left_inv b).symm
      · exact f.toElimColorMap_adj_iff h }

end ColoredGraphIso

namespace ColoredGraph

open SimpleGraph

variable {α β γ : Type u} {C : Type v} [HasEnoughRCPG C]
    {G : ColoredGraph α C} {H : ColoredGraph β C} {I : ColoredGraph γ C}
    (f : G.elimColor ≃g H.elimColor) (g : H.elimColor ≃g I.elimColor)
    {p : G.RCPGPoints} (x₀ x y : α) (u : type (G x y))

lemma is_leaf_iff : G.elimColor.IsLeaf p ↔ p.Is_b ∨ p.Is_l := by
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · cases p with
    | o x => exact False.elim ((by simp : ¬_)
        (hp.unique (y₁ := .a x x) (y₂ := .p x x) (by constructor) (by constructor)))
    | a x y => exact False.elim ((by simp : ¬_)
        (hp.unique (y₁ := .b x y) (y₂ := .o x) (by constructor) (by constructor)))
    | b x y => repeat constructor
    | c x y u =>
      obtain ⟨v, hv⟩ := (graph (G x y)).connected_exists_edge (graph_connected _) u
      exact False.elim ((by simp : ¬_)
        (hp.unique (y₁ := .c x y v) (y₂ := .l x y u) (by constructor; exact hv) (by constructor)))
    | l x y u => right; repeat constructor
  · rcases hp with ⟨x, y, hp⟩ | ⟨x, y, u, hp⟩
    · cases hp
      refine ⟨.a x y, by constructor, fun q hq => ?_⟩
      cases hq
      rfl
    · cases hp
      refine ⟨.c x y u, by constructor, fun q hq => ?_⟩
      cases hq
      rfl

lemma is_o_iff :
    p.Is_o ↔ ¬G.elimColor.IsLeaf p ∧ ¬∃ x ∈ G.elimColor.neighborSet p, G.elimColor.IsLeaf x := by
  simp only [is_leaf_iff]
  refine ⟨fun hp => ⟨?_, ?_⟩, fun | ⟨hp, hp'⟩ => ?_⟩
  · obtain ⟨x, ⟨_⟩⟩ := hp
    rintro (⟨y, z, ⟨_⟩⟩ | ⟨y, z, u, ⟨_⟩⟩)
  · obtain ⟨x, ⟨_⟩⟩ := hp
    rintro ⟨p, ⟨_⟩, ⟨y, z, ⟨_⟩⟩ | ⟨y, z, u, ⟨_⟩⟩⟩
  · cases p with
    | o x => repeat constructor
    | a x y => exact (hp' ⟨.b x y, by constructor, by repeat constructor⟩).elim
    | b x y => refine (hp (by repeat constructor)).elim
    | c x y u => exact (hp' ⟨.l x y u, by constructor, by right; repeat constructor⟩).elim
    | l x y u => exact (hp (by right; repeat constructor)).elim

lemma is_neighbor_original_iff :
    (∃ q ∈ G.elimColor.neighborSet p, q.Is_o) ↔ p.Is_a ∨ p.Is_p := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with ⟨_, ⟨_⟩, ⟨_, ⟨_⟩⟩⟩
    · repeat constructor
    · right; repeat constructor
  · rcases h with ⟨x, y, ⟨_⟩⟩ | ⟨x, y, ⟨_⟩⟩
    · use .o x; repeat constructor
    · use .o y; repeat constructor

lemma card_neighborSet_a (hp : p.Is_a) : #(G.elimColor.neighborSet p) = 3 := by
  obtain ⟨x, y, hxy⟩ := hp
  transitivity #({.o x, .b x y, .p x y} : Set G.RCPGPoints)
  · congr 2
    ext q
    subst hxy
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h <;> simp
    · rcases h with ⟨⟨_⟩⟩ | ⟨⟨_⟩⟩ | ⟨⟨_⟩⟩ <;> constructor
  · repeat rw [mk_insert]
    rw [mk_singleton]
    · norm_num
    · simp
    · simp

lemma card_neighborSet_p (hp : p.Is_p) : 4 ≤ #(G.elimColor.neighborSet p) := by
  obtain ⟨x, y, hxy⟩ := hp
  obtain ⟨u, hu⟩ := (graph (G x y)).connected_exists_edge (graph_connected _) (point (G x y))
  transitivity #({.a x y, .o y, .l x y (point (G x y)), .c x y u} : Set G.RCPGPoints)
  · repeat rw [mk_insert]
    rw [mk_singleton]
    · norm_num
    · simp
    · simp
    · simp
  · apply mk_le_mk_of_subset
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    cases hxy
    rcases hq with ⟨⟨_⟩⟩ | ⟨⟨_⟩⟩ | ⟨⟨_⟩⟩ | ⟨⟨_⟩⟩ <;> constructor
    exact hu

lemma is_a_iff :
    p.Is_a ↔ (∃ q ∈ G.elimColor.neighborSet p, q.Is_o) ∧ #(G.elimColor.neighborSet p) = 3 := by
  rw [is_neighbor_original_iff]
  refine ⟨fun h => ⟨.inl h, ?_⟩, fun | ⟨or, h⟩ => or.resolve_right ?_⟩
  · exact card_neighborSet_a h
  · intro hp
    have := h ▸ card_neighborSet_p hp
    norm_num at this

lemma is_p_iff :
    p.Is_p ↔ (∃ q ∈ G.elimColor.neighborSet p, q.Is_o) ∧ #(G.elimColor.neighborSet p) ≠ 3 := by
  rw [is_neighbor_original_iff]
  refine ⟨fun h => ⟨.inr h, ?_⟩, fun | ⟨or, h⟩ => or.resolve_left ?_⟩
  · intro hp
    have := is_a_iff.mpr ⟨is_neighbor_original_iff.mpr (.inr h), hp⟩
    rcases h with ⟨x, y, ⟨_⟩⟩
    rcases this with ⟨x, y, ⟨_⟩⟩
  · contrapose! h
    exact card_neighborSet_a h

lemma iso_o : p.Is_o ↔ (f p).Is_o := by
  rw [is_o_iff, is_o_iff, ← propext_iff]
  congr 2
  · rw [f.map_leaf]
  · rw [eq_comm, propext_iff, Set.BijOn.exists (f.map_neighborSet p)]
    congr! 3 with q
    simp [f.map_leaf]

lemma iso_a : p.Is_a ↔ (f p).Is_a := by
  rw [is_a_iff, is_a_iff, ← propext_iff]
  congr 1
  · rw [Set.BijOn.exists (f.map_neighborSet p)]
    congr! 3 with q
    rw [iso_o]
  · congr 1
    rw [(f.mapNeighborSet _).cardinal_eq]

lemma iso_p : p.Is_p ↔ (f p).Is_p := by
  rw [is_p_iff, is_p_iff, ← propext_iff]
  congr 1
  · rw [Set.BijOn.exists (f.map_neighborSet p)]
    congr! 3 with q
    rw [iso_o]
  · congr 1
    rw [(f.mapNeighborSet _).cardinal_eq]

lemma is_b_iff :
    p.Is_b ↔ G.elimColor.IsLeaf p ∧ ∃ q ∈ G.elimColor.neighborSet p, q.Is_a := by
  rw [is_leaf_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine ⟨.inl h, ?_⟩
    rcases h with ⟨x, y, ⟨_⟩⟩
    refine ⟨.a x y, ?_⟩
    repeat constructor
  · refine h.1.resolve_right ?_
    rintro ⟨x, y, u, ⟨_⟩⟩
    rcases h with ⟨-, q, ⟨_⟩, ⟨x, y, ⟨_⟩⟩⟩

lemma iso_b : p.Is_b ↔ (f p).Is_b := by
  rw [is_b_iff, is_b_iff, ← propext_iff]
  congr 1
  · rw [f.map_leaf]
  · rw [Set.BijOn.exists (f.map_neighborSet p)]
    congr! 3 with q
    rw [iso_a]

lemma is_cl_iff : p.Is_c ∨ p.Is_l ↔ ¬p.Is_o ∧ ¬p.Is_a ∧ ¬p.Is_b := by
  cases p <;>
    simp [RCPGPoints.Is_o, RCPGPoints.Is_a, RCPGPoints.Is_b, RCPGPoints.Is_c, RCPGPoints.Is_l]

lemma is_c_iff : p.Is_c ↔ ¬G.elimColor.IsLeaf p ∧ ¬p.Is_o ∧ ¬p.Is_a ∧ ¬p.Is_b := by
  rw [← is_cl_iff, is_leaf_iff]
  cases p <;> simp [RCPGPoints.Is_b, RCPGPoints.Is_c, RCPGPoints.Is_l]

lemma is_l_iff : p.Is_l ↔ G.elimColor.IsLeaf p ∧ ¬p.Is_o ∧ ¬p.Is_a ∧ ¬p.Is_b := by
  rw [← is_cl_iff, is_leaf_iff]
  cases p <;> simp [RCPGPoints.Is_b, RCPGPoints.Is_c, RCPGPoints.Is_l]

lemma iso_c : p.Is_c ↔ (f p).Is_c := by
  rw [is_c_iff, is_c_iff]
  congr! 3
  · rw [f.map_leaf]
  · rw [iso_o]
  · rw [iso_a]
  · rw [iso_b]

lemma iso_l : p.Is_l ↔ (f p).Is_l := by
  rw [is_l_iff, is_l_iff]
  congr! 3
  · rw [f.map_leaf]
  · rw [iso_o]
  · rw [iso_a]
  · rw [iso_b]

def colorSet : Set G.RCPGPoints :=
  {q | ∃ w : G.elimColor.Walk q (.p x y), ∀ r ∈ w.support, r.Is_c}

def colorSet_p : G.colorSet x y := ⟨.p x y, .nil, by simp [RCPGPoints.Is_c]⟩

lemma colorSet_eq : G.colorSet x y = Set.range (.c x y) := by
  ext p
  refine ⟨?_, fun | ⟨u, hu⟩ => ?_⟩
  · simp only [colorSet, Set.mem_setOf_eq, forall_exists_index]
    set q := (.p x y : G.RCPGPoints) with hq
    clear_value q
    intro w hw
    induction w with
    | @nil u => simp [hq]
    | @cons r s t adj w ih =>
      cases hq
      simp only [Walk.support_cons, List.mem_cons, forall_eq_or_imp] at hw
      specialize ih rfl hw.2
      replace hw := hw.1
      rcases ih with ⟨u, ⟨_⟩⟩
      rcases hw with ⟨x', y', u', ⟨_⟩⟩
      cases adj
      simp
  · subst hu
    obtain ⟨w, -⟩ := (graph_connected (G x y)).exists_walk_length_eq_edist (point (G x y)) u
    replace w := w.reverse
    revert u
    set p := point (G x y) with hp
    clear_value p
    intro u w
    induction w with
    | @nil p =>
      cases hp
      exact (G.colorSet_p x y).2
    | @cons u v p adj w ih =>
      cases hp
      specialize ih rfl
      obtain ⟨w', hw'⟩ := ih
      refine ⟨.cons (.rcc _ _ _ _ adj) w', ?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with hr | hr
      · subst r
        exact ⟨x, y, u, rfl⟩
      · exact hw' r hr

def typeEquivColorSet : type (G x y) ≃ G.colorSet x y :=
  Equiv.ofBijective
    (fun u => ⟨.c x y u, by simp [colorSet_eq]⟩)
    ⟨by simp [Injective], by simp [Surjective, colorSet_eq]⟩

def graphIso : graph (G x y) ≃g G.elimColor.induce (G.colorSet x y) where
  __ := G.typeEquivColorSet x y
  map_rel_iff' := by
    intro u v
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h; assumption
    · constructor; assumption

lemma graphIso_map_point : G.graphIso x y (point (G x y)) = G.colorSet_p x y := rfl

def colorRCPG : RCPG (G.colorSet x y) :=
  { G.elimColor.induce (G.colorSet x y) with
    p := G.colorSet_p x y
    is_rigid' := by
      refine ⟨fun | ⟨f, hf⟩, ⟨g, hg⟩ => ?_⟩
      let φ := G.graphIso x y
      let f' := φ |>.trans f |>.trans φ.symm
      let g' := φ |>.trans g |>.trans φ.symm
      have := (rcpgOfColor (G x y)).is_rigid.allEq ⟨f', ?_⟩ ⟨g', ?_⟩
      on_goal 2 =>
        rw [← point]
        apply_fun φ
        erw [RelIso.apply_symm_apply]
        simp [hf, φ, graphIso_map_point]
      on_goal 2 =>
        rw [← point]
        apply_fun φ
        erw [RelIso.apply_symm_apply]
        simp [hg, φ, graphIso_map_point]
      replace this := congr_arg (fun e => φ.symm |>.trans e.toRelIso |>.trans φ) this
      simp only [f', g', RelIso.ext_iff, RelIso.trans_apply, RelIso.apply_symm_apply] at this
      ext p : 2
      exact this p
    is_connected := (G.graphIso x y).connected_iff.mp (graph_connected _) }

def rcpgOfColorIso : RCPGIso (rcpgOfColor (G x y)) (G.colorRCPG x y) :=
  { G.graphIso x y with
    map_point' := by
      erw [← point, graphIso_map_point]
      rfl }

lemma reachable_x : G.elimColor.Reachable (.o x₀) (.o x) := ⟨
  .cons (v := .a x₀ x) (by constructor) <|
  .cons (v := .p x₀ x) (by constructor) <|
  .cons (v := .o x) (by constructor) .nil
⟩

lemma reachable_a : G.elimColor.Reachable (.o x₀) (.a x y) :=
  .trans (reachable_x x₀ x) ⟨.cons (v := .a x y) (by constructor) .nil⟩

lemma reachable_b : G.elimColor.Reachable (.o x₀) (.b x y) :=
  .trans (reachable_a x₀ x y) ⟨.cons (v := .b x y) (by constructor) .nil⟩

lemma reachable_p : G.elimColor.Reachable (.o x₀) (.p x y) :=
  .trans (reachable_a x₀ x y) ⟨.cons (v := .p x y) (by constructor) .nil⟩

lemma reachable_c : G.elimColor.Reachable (.o x₀) (.c x y u) :=
  .trans (reachable_p x₀ x y) <| by
    let p : G.colorSet x y := ⟨.p x y, by simp [colorSet_eq]⟩
    let q : G.colorSet x y := ⟨.c x y u, by simp [colorSet_eq]⟩
    obtain ⟨w⟩ := (G.colorRCPG x y).is_connected p q
    exact ⟨w.map (Hom.comap _ _)⟩

lemma reachable_l : G.elimColor.Reachable (.o x₀) (.l x y u) :=
  .trans (reachable_c x₀ x y u) ⟨.cons (v := .l x y u) (by constructor) .nil⟩

lemma elimColor_connected [ne : Nonempty α] : G.elimColor.Connected := by
  rw [connected_iff_exists_forall_reachable]
  obtain ⟨x₀⟩ := ne
  refine ⟨.o x₀, fun p => ?_⟩
  cases p with
  | o x => exact reachable_x x₀ x
  | a x y => exact reachable_a x₀ x y
  | b x y => exact reachable_b x₀ x y
  | c x y u => exact reachable_c x₀ x y u
  | l x y u => exact reachable_l x₀ x y u

def extractOriginal {p : G.RCPGPoints} (hp : p.Is_o) :=
  hp.chooseUnique <| by rintro x y ⟨_⟩ ⟨_⟩; rfl

def mapOriginal := extractOriginal ((iso_o f (p := .o x)).mp ⟨_, rfl⟩)

lemma mapOriginal_spec : f (.o x) = .o (mapOriginal f x) := by
  simp only [mapOriginal, extractOriginal]
  generalize_proofs h h'
  exact (h.chooseUnique_spec h').symm

lemma mapOriginal_refl : mapOriginal (G := G) .refl x = x := by
  have h := mapOriginal_spec (G := G) .refl x
  simpa only [eq_comm, RelIso.refl_apply, RCPGPoints.o.injEq] using h

lemma mapOriginal_trans :
    mapOriginal (f.trans g) x = mapOriginal g (mapOriginal f x) := by
  have h₁ := mapOriginal_spec f x
  have h₂ := mapOriginal_spec g (mapOriginal f x)
  have h₃ := mapOriginal_spec (f.trans g) x
  simpa only [eq_comm, RelIso.trans_apply, h₁, h₂, RCPGPoints.o.injEq] using h₃

lemma eq_p_iff : p = .p x y ↔
    ∃ a, a.Is_a ∧ G.elimColor.Adj (.o x) a ∧ G.elimColor.Adj a p ∧ G.elimColor.Adj p (.o y) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases h
    use .a x y
    repeat constructor
  · rcases h with ⟨a, ⟨_, _, ⟨_⟩⟩, ⟨_⟩, ⟨_⟩, ⟨_⟩⟩
    rfl

lemma eq_a_iff : p = .a x y ↔ p.Is_a ∧ G.elimColor.Adj p (.p x y) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases h
    repeat constructor
  · rcases h with ⟨⟨_, _, ⟨_⟩⟩, ⟨_⟩⟩
    rfl

lemma eq_b_iff : p = .b x y ↔ p.Is_b ∧ G.elimColor.Adj p (.a x y) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases h
    repeat constructor
  · rcases h with ⟨⟨_, _, ⟨_⟩⟩, ⟨_⟩⟩
    rfl

lemma map_p : f (.p x y) = .p (mapOriginal f x) (mapOriginal f y) := by
  rw [eq_p_iff, ← mapOriginal_spec, ← mapOriginal_spec, ← f.exists_congr_right,
    RelIso.coe_fn_toEquiv]
  conv => enter [1, a]; simp only [f.map_adj_iff, ← iso_a]
  rw [← eq_p_iff]

lemma map_a : f (.a x y) = .a (mapOriginal f x) (mapOriginal f y) := by
  rw [eq_a_iff, ← iso_a, ← map_p, f.map_adj_iff, ← eq_a_iff]

lemma map_b : f (.b x y) = .b (mapOriginal f x) (mapOriginal f y) := by
  rw [eq_b_iff, ← iso_b, ← map_a, f.map_adj_iff, ← eq_b_iff]

lemma map_colorSet_forward {q : G.RCPGPoints} (hq : q ∈ G.colorSet x y) :
    f q ∈ H.colorSet (mapOriginal f x) (mapOriginal f y) := by
  obtain ⟨w, hw⟩ := hq
  change ∃ w' : H.elimColor.Walk (f q) (.p (mapOriginal f x) (mapOriginal f y)),
    ∀ r ∈ w'.support, r.Is_c
  rw [← map_p f x y]
  refine ⟨w.map f.toHom, ?_⟩
  intro r hr
  rw [Walk.support_map] at hr
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  exact (iso_c f).mp (hw t ht)

lemma mapOriginal_colorSet :
    Set.BijOn f (G.colorSet x y) (H.colorSet (mapOriginal f x) (mapOriginal f y)) := by
  refine ⟨fun q hq => map_colorSet_forward f x y hq,
    fun a _ b _ hab => f.injective hab, ?_⟩
  intro q hq
  refine ⟨f.symm q, ?_, by simp⟩
  have hq' := map_colorSet_forward f.symm (mapOriginal f x) (mapOriginal f y) hq
  simpa [mapOriginal_refl, ← mapOriginal_trans] using hq'

def mapOriginal_colorRCPG :
    RCPGIso (G.colorRCPG x y) (H.colorRCPG (mapOriginal f x) (mapOriginal f y)) where
  __ := (mapOriginal_colorSet f x y).equiv
  map_rel_iff' := f.map_adj_iff
  map_point' := Subtype.ext (map_p f x y)

theorem mapOriginal_preserve_color :
    G x y = H (mapOriginal f x) (mapOriginal f y) := by
  apply color_eq_of_iso
  calc
    RCPGIso _ _ := G.rcpgOfColorIso x y
    RCPGIso _ _ := mapOriginal_colorRCPG f x y
    RCPGIso _ _ := H.rcpgOfColorIso (mapOriginal f x) (mapOriginal f y) |>.symm

def mapOriginalEquiv : α ≃ β := {
  toFun := mapOriginal f
  invFun := mapOriginal f.symm
  left_inv := by simp [LeftInverse, mapOriginal_refl, ← mapOriginal_trans]
  right_inv := by simp [LeftInverse, RightInverse, mapOriginal_refl, ← mapOriginal_trans]
}

def toColoredGraphIso : ColoredGraphIso G H :=
  { mapOriginalEquiv f with
    map_color' := (mapOriginal_preserve_color _ _ _).symm }

lemma toColoredGraphIso_apply : toColoredGraphIso f x = mapOriginal f x := rfl

lemma map_c : f (.c x y u) =
    .c (mapOriginal f x) (mapOriginal f y) ((toColoredGraphIso f).map_color ▸ u) := by
  have hmap : mapOriginal (toColoredGraphIso f).toElimColorIso = mapOriginal f := by
    ext x
    rw [← RCPGPoints.o.injEq (C := C), ← mapOriginal_spec]
    rfl
  have := RCPGIso.is_subsingleton.allEq
    (mapOriginal_colorRCPG f x y)
    (hmap ▸ mapOriginal_colorRCPG (toColoredGraphIso f).toElimColorIso x y)
  let p : G.colorSet x y := ⟨.c x y u, by rw [G.colorSet_eq]; repeat constructor⟩
  apply_fun (fun f => (f p).1) at this
  have hfval : ((mapOriginal_colorRCPG f x y) p).val = f (.c x y u) := rfl
  rw [hfval] at this
  convert this using 1
  try simp only [eqRec_eq_cast]
  apply eq_of_heq
  apply HEq.trans (b := (mapOriginal_colorRCPG (toColoredGraphIso f).toElimColorIso x y p).1) .rfl
  congr 2 <;> try simp [hmap]
  all_goals rw [hmap]

lemma eq_l_iff : p = .l x y u ↔ p.Is_l ∧ G.elimColor.Adj p (.c x y u) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases h
    repeat constructor
  · rcases h with ⟨⟨_, _, _, ⟨_⟩⟩, ⟨_⟩⟩
    rfl

lemma map_l : f (.l x y u) =
    .l (mapOriginal f x) (mapOriginal f y) ((toColoredGraphIso f).map_color ▸ u) := by
  have hc := map_c f x y u
  have ha : H.elimColor.Adj (f (.l x y u)) (f (.c x y u)) :=
    f.map_rel_iff.mpr (.rlc x y u)
  exact (eq_l_iff (G := H) (p := f (.l x y u))
    (mapOriginal f x) (mapOriginal f y) ((toColoredGraphIso f).map_color ▸ u)).mpr
      ⟨(iso_l f).mp ⟨x, y, u, rfl⟩, hc ▸ ha⟩

lemma toColoredGraphIso_injective :
    Injective (toColoredGraphIso (G := G) (H := H)) := by
  intro f g eq
  ext p
  simp only [toColoredGraphIso, mapOriginalEquiv, ColoredGraphIso.mk.injEq, Equiv.mk.injEq] at eq
  replace eq := eq.1
  cases p with
  | o x => simp only [mapOriginal_spec, eq]
  | a x y => simp only [map_a, eq]
  | b x y => simp only [map_b, eq]
  | c x y u =>
    simp only [map_c]
    congr 1 <;> try simp [eq]
    erw [heq_eqRec_iff_heq, eqRec_heq_iff_heq]
  | l x y u =>
    simp only [map_l]
    congr 1 <;> try simp [eq]
    erw [heq_eqRec_iff_heq, eqRec_heq_iff_heq]

lemma toColoredGraphIso_surjective : Surjective (toColoredGraphIso (G := G) (H := H)) := by
  refine fun f => ⟨f.toElimColorIso, ?_⟩
  apply ColoredGraphIso.ext
  intro x
  rw [toColoredGraphIso_apply, ← RCPGPoints.o.injEq (C := C), ← mapOriginal_spec]
  rfl

def toColoredGraphIsoEquiv : (G.elimColor ≃g H.elimColor) ≃ (ColoredGraphIso G H) :=
  .ofBijective
    (fun _ => toColoredGraphIso _)
    ⟨toColoredGraphIso_injective, toColoredGraphIso_surjective⟩

lemma toColoredGraphIsoEquiv_apply {x} :
    toColoredGraphIsoEquiv f x = mapOriginal f x := rfl

def toColoredGraphIsoIso : (G.elimColor ≃g G.elimColor) ≃* (ColoredGraphIso G G) :=
  { toColoredGraphIsoEquiv with
    map_mul' := by
      intro f g
      apply ColoredGraphIso.ext
      intro x
      conv in f * g => change g.trans f
      simp [toColoredGraphIsoEquiv_apply, mapOriginal_trans] }

end ColoredGraph

end D8Frucht


namespace D8Frucht

noncomputable def finiteMarkers (C : Type) [Fintype C] : HasEnoughRCPG C := by
  classical
  let f (c : C) : Sigma RCPG :=
    ⟨Fin ((Fintype.equivFin C c).val + 2), RCPG.path ((Fintype.equivFin C c).val + 2)⟩
  have hf : Function.Injective f := by
    intro c d h
    have he : (Fintype.equivFin C c).val + 2 = (Fintype.equivFin C d).val + 2 := by
      simpa [f] using congrArg Nat.card (congrArg Sigma.fst h)
    apply (Fintype.equivFin C).injective
    apply Fin.ext
    omega
  refine ⟨Set.range f, Equiv.ofInjective f hf, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩
    dsimp [f]
    infer_instance
  · rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩ hne
    refine ⟨fun iso => ?_⟩
    have he : (Fintype.equivFin C c).val + 2 = (Fintype.equivFin C d).val + 2 :=
      Fin.equiv_iff_eq.mp ⟨iso.toEquiv⟩
    have hcd : c = d := (Fintype.equivFin C).injective (Fin.ext (by omega))
    exact hne (congrArg f hcd)

instance finite_marker_type (C : Type) [Fintype C] (c : C) :
    Finite (@HasEnoughRCPG.type C (finiteMarkers C) c) := by
  letI : HasEnoughRCPG C := finiteMarkers C
  change Finite (Fin ((Fintype.equivFin C c).val + 2))
  infer_instance

noncomputable instance pointsFintype {α C : Type} [Fintype α] [HasEnoughRCPG C]
    [hT : ∀ c : C, Fintype (HasEnoughRCPG.type c)] (G : ColoredGraph α C) :
    Fintype G.RCPGPoints := by
  let Code := α ⊕ ((α × α) ⊕ ((α × α) ⊕
    ((Σ x : α, Σ y : α, HasEnoughRCPG.type (G x y)) ⊕
      (Σ x : α, Σ y : α, HasEnoughRCPG.type (G x y)))))
  let f : Code → G.RCPGPoints
    | .inl x => .o x
    | .inr (.inl (x, y)) => .a x y
    | .inr (.inr (.inl (x, y))) => .b x y
    | .inr (.inr (.inr (.inl ⟨x, y, z⟩))) => .c x y z
    | .inr (.inr (.inr (.inr ⟨x, y, z⟩))) => .l x y z
  letI (x y : α) : Fintype (HasEnoughRCPG.type (G x y)) := hT (G x y)
  letI (x : α) : Fintype (Σ y : α, HasEnoughRCPG.type (G x y)) := inferInstance
  letI : Fintype Code := by dsimp [Code]; infer_instance
  exact Fintype.ofSurjective f (by
    intro v
    cases v with
    | o x => exact ⟨.inl x, rfl⟩
    | a x y => exact ⟨.inr (.inl (x, y)), rfl⟩
    | b x y => exact ⟨.inr (.inr (.inl (x, y))), rfl⟩
    | c x y z => exact ⟨.inr (.inr (.inr (.inl ⟨x, y, z⟩))), rfl⟩
    | l x y z => exact ⟨.inr (.inr (.inr (.inr ⟨x, y, z⟩))), rfl⟩)

theorem finite_frucht (H : Type) [Group H] [Finite H] :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Nonempty V ∧ Nonempty ((G ≃g G) ≃* H) ∧ (∀ v, ∃ w, w ≠ v ∧ ¬ G.Adj v w) := by
  classical
  letI : Fintype H := Fintype.ofFinite H
  letI : HasEnoughRCPG H := finiteMarkers H
  letI (c : H) : Fintype (HasEnoughRCPG.type c) := Fintype.ofFinite _
  let G := (cayley H).elimColor
  refine ⟨(cayley H).RCPGPoints, inferInstance, G, ⟨ColoredGraph.RCPGPoints.o 1⟩,
    ⟨ColoredGraph.toColoredGraphIsoIso.trans (cayleyIso H)⟩, ?_⟩
  intro v
  cases v with
  | o x => exact ⟨.b 1 1, by simp, by intro h; cases h⟩
  | a x y => exact ⟨.l 1 1 (HasEnoughRCPG.point (cayley H 1 1)), by simp, by intro h; cases h⟩
  | b x y => exact ⟨.o 1, by simp, by intro h; cases h⟩
  | c x y z => exact ⟨.b 1 1, by simp, by intro h; cases h⟩
  | l x y z => exact ⟨.o 1, by simp, by intro h; cases h⟩

end D8Frucht

namespace D8Apex
open Set

def HasApex {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a, ∀ b, b ≠ a → G.Adj a b

def cone {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some v, some w => G.Adj v w
  symm := ⟨by intro x y; cases x <;> cases y <;> simp_all [G.adj_comm]⟩
  loopless := ⟨by intro x; cases x <;> simp [G.loopless.irrefl]⟩

theorem cone_apex {V : Type*} (G : SimpleGraph V) : HasApex (cone G) := by
  refine ⟨none, ?_⟩
  intro b hb
  cases b with
  | none => exact (hb rfl).elim
  | some b => trivial

theorem unique_apex {V : Type*} (G : SimpleGraph V)
    (hn : ∀ v, ∃ w, w ≠ v ∧ ¬ G.Adj v w) {a : Option V}
    (ha : ∀ b, b ≠ a → (cone G).Adj a b) : a = none := by
  cases a with
  | none => rfl
  | some v =>
    obtain ⟨w, hw, hna⟩ := hn v
    exact (hna (ha (some w) (by simpa using hw))).elim

theorem fix_none {V : Type*} (G : SimpleGraph V)
    (hn : ∀ v, ∃ w, w ≠ v ∧ ¬ G.Adj v w) (f : cone G ≃g cone G) :
    f none = none := by
  apply unique_apex G hn
  intro b hb
  have hb' : f.symm b ≠ none := by
    intro he
    apply hb
    have := congrArg f he
    simpa using this
  have ha' : (cone G).Adj none (f.symm b) := by
    cases h : f.symm b with
    | none => exact (hb' h).elim
    | some w => trivial
  simpa using f.map_rel_iff.mpr ha'

def lift {V : Type*} (G : SimpleGraph V) (f : G ≃g G) : cone G ≃g cone G where
  __ := Equiv.optionCongr f.toEquiv
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp [cone, Equiv.optionCongr, f.map_rel_iff]

def liftHom {V : Type*} (G : SimpleGraph V) : (G ≃g G) →* Equiv.Perm (Option V) where
  toFun f := (lift G f).toEquiv
  map_one' := by ext x; cases x <;> rfl
  map_mul' := by intro f g; ext x; cases x <;> rfl

def under {V : Type*} [Inhabited V] (f : Equiv.Perm (Option V)) (v : V) : V :=
  (f (some v)).getD default

theorem under_spec {V : Type*} [Inhabited V] (f : Equiv.Perm (Option V))
    (hf : f none = none) (v : V) : some (under f v) = f (some v) := by
  have hn : f (some v) ≠ none := by
    intro he
    have := f.injective (he.trans hf.symm)
    simp at this
  cases h : f (some v) with
  | none => exact (hn h).elim
  | some w => simp [under, h]

theorem symm_fix_none {V : Type*} (f : Equiv.Perm (Option V))
    (hf : f none = none) : f.symm none = none := by
  apply f.injective
  simpa using hf.symm

def restrict {V : Type*} [Inhabited V] (G : SimpleGraph V) (f : cone G ≃g cone G)
    (hf : f none = none) : G ≃g G where
  toFun := under f.toEquiv
  invFun := under f.symm.toEquiv
  left_inv v := by
    apply Option.some_injective V
    rw [under_spec f.symm.toEquiv (symm_fix_none f.toEquiv hf),
      under_spec f.toEquiv hf]
    exact f.toEquiv.symm_apply_apply (some v)
  right_inv v := by
    apply Option.some_injective V
    rw [under_spec f.toEquiv hf, under_spec f.symm.toEquiv (symm_fix_none f.toEquiv hf)]
    exact f.toEquiv.apply_symm_apply (some v)
  map_rel_iff' := by
    intro v w
    change (cone G).Adj (some (under f.toEquiv v)) (some (under f.toEquiv w)) ↔ _
    rw [under_spec f.toEquiv hf, under_spec f.toEquiv hf]
    exact f.map_rel_iff

theorem cone_realizes {H V : Type} [Group H] [Inhabited V] (G : SimpleGraph V)
    (hn : ∀ v, ∃ w, w ≠ v ∧ ¬ G.Adj v w) (e : (G ≃g G) ≃* H) :
    ∃ φ : H →* Equiv.Perm (Option V), Function.Injective φ ∧
      ∀ σ : Equiv.Perm (Option V), (∃ h, φ h = σ) ↔
        ∀ x y, (cone G).Adj (σ x) (σ y) ↔ (cone G).Adj x y := by
  let φ := (liftHom G).comp e.symm.toMonoidHom
  refine ⟨φ, ?_, ?_⟩
  · intro a b hab
    apply e.symm.injective
    ext v
    have he := congrArg (fun σ : Equiv.Perm (Option V) => σ (some v)) hab
    exact Option.some.inj he
  · intro σ
    constructor
    · rintro ⟨h, rfl⟩
      intro x y
      exact (lift G (e.symm h)).map_rel_iff
    · intro hσ
      let f : cone G ≃g cone G := { σ with map_rel_iff' := fun {a b} => hσ a b }
      let g := restrict G f (fix_none G hn f)
      refine ⟨e g, ?_⟩
      apply Equiv.ext
      intro x
      cases x with
      | none => exact (fix_none G hn f).symm
      | some v =>
        change some (e.symm (e g) v) = σ (some v)
        rw [e.symm_apply_apply]
        exact under_spec f.toEquiv (fix_none G hn f) v

def relabelHom {A B : Type*} (e : A ≃ B) : Equiv.Perm A →* Equiv.Perm B where
  toFun := e.permCongr
  map_one' := by ext x; simp
  map_mul' := by intro f g; ext x; simp

theorem transport_realizes {H V : Type} [Group H] [Fintype V]
    (G : SimpleGraph V) (ha : HasApex G)
    (φ : H →* Equiv.Perm V) (hi : Function.Injective φ)
    (hφ : ∀ σ : Equiv.Perm V, (∃ h, φ h = σ) ↔
      ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y) :
    ∃ (n : ℕ) (G' : SimpleGraph (Fin n)), HasApex G' ∧
      ∃ ρ : H →* Equiv.Perm (Fin n), Function.Injective ρ ∧
        ∀ σ : Equiv.Perm (Fin n), (∃ h, ρ h = σ) ↔
          ∀ x y, G'.Adj (σ x) (σ y) ↔ G'.Adj x y := by
  classical
  let e := Fintype.equivFin V
  let G' := G.comap e.symm
  let ρ := (relabelHom e).comp φ
  refine ⟨Fintype.card V, G', ?_, ρ, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := ha
    refine ⟨e a, ?_⟩
    intro b hb
    change G.Adj (e.symm (e a)) (e.symm b)
    rw [e.symm_apply_apply]
    apply ha
    intro he
    apply hb
    simpa using congrArg e he
  · intro a b hab
    exact hi (e.permCongr.injective hab)
  · intro σ
    constructor
    · rintro ⟨h, rfl⟩
      intro x y
      simpa [ρ, relabelHom, G', Equiv.permCongr_apply] using
        (hφ (φ h)).mp ⟨h, rfl⟩ (e.symm x) (e.symm y)
    · intro hσ
      let σ' := e.symm.permCongr σ
      have hσ' : ∀ x y, G.Adj (σ' x) (σ' y) ↔ G.Adj x y := by
        intro x y
        simpa [σ', G', Equiv.permCongr_apply] using hσ (e x) (e y)
      obtain ⟨h, hh⟩ := (hφ σ').mpr hσ'
      refine ⟨h, ?_⟩
      change e.permCongr (φ h) = σ
      rw [hh]
      exact e.permCongr.apply_symm_apply σ

def C (n : ℕ) (G : SimpleGraph (Fin n)) : Prop := HasApex G

theorem contraction_closed : ∀ n m (G : SimpleGraph (Fin n)) (G' : SimpleGraph (Fin m)),
    C n G →
    (∃ a b : Fin n, G.Adj a b ∧ ∃ q : Fin n → Fin m, Function.Surjective q ∧
      (∀ x y, q x = q y ↔ x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧
      (∀ u v, G'.Adj u v ↔ u ≠ v ∧ ∃ x y, q x = u ∧ q y = v ∧ G.Adj x y)) →
    C m G' := by
  rintro n m G G' ⟨a, ha⟩ ⟨_, _, _, q, hq, _, hadj⟩
  refine ⟨q a, ?_⟩
  intro b hb
  obtain ⟨y, rfl⟩ := hq b
  apply (hadj _ _).mpr
  refine ⟨Ne.symm hb, a, y, rfl, rfl, ha y ?_⟩
  exact fun he => hb (congrArg q he)

theorem diameter_two {V : Type*} (G : SimpleGraph V) (hG : HasApex G) (x y : V) :
    G.edist x y ≤ 2 := by
  obtain ⟨a, ha⟩ := hG
  have h₁ : G.edist x a ≤ 1 := by
    apply SimpleGraph.edist_le_one_iff_adj_or_eq.mpr
    by_cases h : x = a
    · exact Or.inr h
    · exact Or.inl (ha x h).symm
  have h₂ : G.edist a y ≤ 1 := by
    apply SimpleGraph.edist_le_one_iff_adj_or_eq.mpr
    by_cases h : y = a
    · exact Or.inr h.symm
    · exact Or.inl (ha y h)
  calc G.edist x y ≤ G.edist x a + G.edist a y := G.edist_triangle
    _ ≤ 1 + 1 := add_le_add h₁ h₂
    _ = 2 := by norm_num

theorem asdim_zero : ∀ r : ℕ, 0 < r → ∃ D : ℕ,
    ∀ n (G : SimpleGraph (Fin n)), C n G →
      ∃ cover : Finset (Set (Fin n)),
        (∀ x, ∃ U ∈ cover, x ∈ U) ∧
        (∀ U ∈ cover, ∀ x ∈ U, ∀ y ∈ U, G.edist x y ≤ (D : ℕ∞)) ∧
        (∀ x, {U | U ∈ cover ∧ ∃ y ∈ U, G.edist x y ≤ (r : ℕ∞)}.ncard ≤ 0 + 1) := by
  classical
  intro r _
  refine ⟨2, ?_⟩
  intro n G hG
  refine ⟨{univ}, ?_, ?_, ?_⟩
  · intro x
    exact ⟨univ, Finset.mem_singleton_self _, mem_univ _⟩
  · intro U _ x _ y _
    exact diameter_two G hG x y
  · intro x
    have hs : {U | U ∈ ({univ} : Finset (Set (Fin n))) ∧
        ∃ y ∈ U, G.edist x y ≤ (r : ℕ∞)} ⊆ ({univ} : Set (Set (Fin n))) := by
      intro U hU
      simpa using hU.1
    simpa using Set.ncard_le_ncard hs (finite_singleton univ)

end D8Apex


namespace D8Apex

theorem all_groups (H : Type) [Group H] [Finite H] :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), C n G ∧
      ∃ φ : H →* Equiv.Perm (Fin n), Function.Injective φ ∧
        ∀ σ : Equiv.Perm (Fin n), (∃ h : H, φ h = σ) ↔
          ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y := by
  classical
  obtain ⟨V, hV, G, hne, ⟨e⟩, hn⟩ := D8Frucht.finite_frucht H
  letI : Fintype V := hV
  letI : Nonempty V := hne
  letI : Inhabited V := Classical.inhabited_of_nonempty hne
  obtain ⟨φ, hi, hφ⟩ := cone_realizes G hn e
  exact transport_realizes (cone G) (cone_apex G) φ hi hφ

end D8Apex

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480340.main) := by
  intro h
  exact h D8Apex.C D8Apex.contraction_closed D8Apex.all_groups 0 D8Apex.asdim_zero
