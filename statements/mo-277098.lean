import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Tactic.Linarith

open Set Topology

namespace OMA.S_mo_277098

abbrev I := Set.Icc (0 : ℝ) 1

noncomputable def joinLength (s t : I) : I := ⟨1 - (1 - s.val) * (1 - t.val), by
  have hs : 0 ≤ 1 - s.val := sub_nonneg.mpr s.property.2
  have ht : 0 ≤ 1 - t.val := sub_nonneg.mpr t.property.2
  have hprod : (1 - s.val) * (1 - t.val) ≤ 1 :=
    mul_le_one₀ (by linarith [s.property.1]) ht (by linarith [t.property.1])
  exact ⟨sub_nonneg.mpr hprod, sub_le_self _ (mul_nonneg hs ht)⟩⟩

universe u v

variable {L L' : Type u} {X X' : Type v}

mutual
inductive Tree (Length : Type u) (Label : Type v)
  | input : Label → Tree Length Label
  | node : Forest Length Label → Tree Length Label
inductive Forest (Length : Type u) (Label : Type v)
  | empty : Forest Length Label
  | cons : Length → Tree Length Label → Forest Length Label → Forest Length Label
end

def Forest.append : Forest L X → Forest L X → Forest L X
  | .empty, right => right
  | .cons s t rest, right => .cons s t (rest.append right)

instance : Append (Forest L X) := ⟨Forest.append⟩

mutual
def Tree.map (f : L → L') (g : X → X') : Tree L X → Tree L' X'
  | .input x => .input (g x)
  | .node ts => .node (ts.map f g)
def Forest.map (f : L → L') (g : X → X') : Forest L X → Forest L' X'
  | .empty => .empty
  | .cons s t ts => .cons (f s) (t.map f g) (ts.map f g)
end

inductive Context (L : Type*) (X : Type*)
  | hole
  | node (left : Forest L X) (length : L) (inner : Context L X) (right : Forest L X)

def Context.fill : Context L X → Tree L X → Tree L X
  | .hole, value => value
  | .node left length inner right, value => .node (left ++ .cons length (inner.fill value) right)

abbrev UnitVertex (length : I) (tree : Tree I X) : Tree I X :=
  .node (.cons length tree .empty)

def AtEdge (before : Forest I X) (length : I) (child : Tree I X) (after : Forest I X) :
    Tree I X := .node (before ++ .cons length child after)

/-- An algebra over planar metric trees for the unital associative operad.
The planar version is equivalent to adding free symmetric input labels. Internal
edges of length zero are contracted, unary vertices carry the operadic identity,
and cutting a length-one internal edge implements partial composition. -/
structure Action (X : Type) [TopologicalSpace X] (combine : I → I → I) where
  eval : Tree I X → X
  eval_input : ∀ x, eval (.input x) = x
  continuous_eval : ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (t : Tree C(Y, I) C(Y, X)), Continuous (fun y => eval (t.map (· y) (· y)))
  forget_external : ∀ (c : Context I X) before after s t x,
    eval (c.fill (AtEdge before s (.input x) after)) =
      eval (c.fill (AtEdge before t (.input x) after))
  contract_zero : ∀ (c : Context I X) before child after,
    eval (c.fill (AtEdge before 0 (.node child) after)) =
      eval (c.fill (.node ((before ++ child) ++ after)))
  remove_root_unit : ∀ t x, eval (UnitVertex t x) = eval x
  remove_inner_unit : ∀ (c : Context I X) before after s t child,
    eval (c.fill (AtEdge before s (UnitVertex t child) after)) =
      eval (c.fill (AtEdge before (combine s t) child after))
  cut_one : ∀ (c : Context I X) before after child,
    eval (c.fill (AtEdge before 1 (.node child) after)) =
      eval (c.fill (AtEdge before 1 (.input (eval (.node child))) after))

/-- The strictly unital cubical associahedra use maximum when suppressing an
identity vertex. Inserting the nullary operation prunes its branch regardless
of the length of that edge. -/
structure StrictAction (X : Type) [TopologicalSpace X] extends Action X max where
  prune_nullary : ∀ (c : Context I X) before after s,
    eval (c.fill (AtEdge before s (.node .empty) after)) =
      eval (c.fill (.node (before ++ after)))

def binaryTree (x y : X) : Tree I X := .node (.cons 0 (.input x) (.cons 0 (.input y) .empty))

/--
Izael do Nascimento, https://mathoverflow.net/questions/277098

The question compares the homotopy unit in a Boardman–Vogt WU-space with
Stasheff's strict unit and asks:

I would like to know an example of a WU-space which does not admit a
(strictly unital) A∞ space structure.

The rules for `Action` present the planar W-construction on the operad of
unital associative monoids (Boardman–Vogt, Chapter III), with their interval
operation `joinLength`. A leaf carries an input, a node with no incoming
edges is nullary, and a node with one incoming edge carries the operadic
identity. The fields encode the edge identifications, grafting, and
continuity on the cubes in the compactly generated topology.

`StrictAction` uses the cubical strictly unital associahedra of Muro and
Tonks, https://arxiv.org/abs/1110.1959, section 3. Pruning nullary vertices
leaves the positive-arity associahedra. The grafting rule at a nullary
vertex is exactly the strict-unit degeneracy. The existential asks for a
single space with the first structure and without the second structure for
any choice of operations or unit on that space.
-/
theorem main : ∃ (X : Type) (topology : TopologicalSpace X),
    @CompactlyGeneratedSpace X topology ∧ Nonempty (@Action X topology joinLength) ∧
      ¬ Nonempty (@StrictAction X topology) := by
  sorry

end OMA.S_mo_277098
