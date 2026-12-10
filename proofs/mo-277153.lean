import OMAStatements.S_mo_277153
import Mathlib

-- Problem: mo-277153
-- Upstream: https://mathoverflow.net/questions/277153
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_277153

open OMA.S_mo_277153 CherryTree
open scoped BigOperators

universe u

def edge (t : Interval) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + t.val * p.2, (1 - t.val) * p.2)

def proj (p : ℝ × ℝ) : ℝ := p.1 + p.2 - 1

def val : CherryTree (ULift.{u} ℝ) Interval → ℝ × ℝ
  | cherry x => (x.down + 1, 0)
  | .vertex ls cs =>
    (∑ i, (edge (ls i) (val (cs i))).1,
     ∏ i, (edge (ls i) (val (cs i))).2)

def eval (T : CherryTree (ULift.{u} ℝ) Interval) : ULift.{u} ℝ :=
  ULift.up (proj (val T))

def branch (b : Interval × CherryTree (ULift.{u} ℝ) Interval) : ℝ × ℝ :=
  edge b.1 (val b.2)

theorem val_node (bs : List (Interval × CherryTree (ULift.{u} ℝ) Interval)) :
    val (node bs) =
      ((bs.map fun b => (branch b).1).sum, (bs.map fun b => (branch b).2).prod) := by
  unfold node
  rw [val]
  apply Prod.ext
  · change (∑ i, (branch (bs.get i)).1) = _
    rw [← List.sum_ofFn]
    congr 1
    calc
      _ = List.map _ (List.ofFn bs.get) := (List.map_ofFn (f := bs.get) (g := fun b => (branch b).1)).symm
      _ = _ := by rw [List.ofFn_get]
  · change (∏ i, (branch (bs.get i)).2) = _
    rw [← List.prod_ofFn]
    congr 1
    calc
      _ = List.map _ (List.ofFn bs.get) := (List.map_ofFn (f := bs.get) (g := fun b => (branch b).2)).symm
      _ = _ := by rw [List.ofFn_get]

theorem edge_zero (p : ℝ × ℝ) : edge 0 p = p := by
  ext <;> simp [edge]

theorem edge_join (s t : Interval) (p : ℝ × ℝ) :
    edge s (edge t p) = edge (joinLength s t) p := by
  apply Prod.ext <;> simp [edge, joinLength] <;> ring

theorem val_one (T : CherryTree (ULift.{u} ℝ) Interval) (s : Interval) :
    val (node [(s,T)]) = edge s (val T) := by
  rw [val_node]
  simp [branch]

theorem eval_cherry (x : ULift.{u} ℝ) : eval (cherry x) = x := by
  apply ULift.ext
  simp [eval, proj, val]

theorem eval_unary (s : Interval) (T : CherryTree (ULift.{u} ℝ) Interval) :
    eval (node [(s,T)]) = eval T := by
  apply ULift.ext
  simp only [eval, val_one, proj, edge]
  ring

theorem val_move {T T' : CherryTree (ULift.{u} ℝ) Interval} (h : TreeMove eval T T') :
    val T = val T' := by
  induction h with
  | contract before after inputs =>
    simp only [val_node, List.map_append, List.sum_append, List.prod_append,
      List.map_cons, List.sum_cons, List.prod_cons, branch, edge_zero, Prod.mk.injEq]
    constructor <;> ring
  | removeUnary before after s t T =>
    simp only [val_node, List.map_append, List.sum_append, List.prod_append,
      List.map_cons, List.sum_cons, List.prod_cons, branch, List.map_nil, List.sum_nil,
      List.prod_nil, add_zero, mul_one, Prod.mk.eta, edge_join]
  | twig before after s x =>
    simp [val_node, branch, edge, val]
  | cut before after T =>
    simp [val_node, branch, edge, val, eval, proj]
  | withinBranch before after s h ih =>
    simp only [val_node, List.map_append, List.map_cons, branch, ih]

theorem cont_val {P : Type u} [TopologicalSpace P]
    (T : CherryTree C(P, ULift.{u} ℝ) C(P, Interval)) :
    Continuous (fun p : P => val (T.mapLabels (fun x => x p) (fun t => t p))) := by
  induction T with
  | cherry x =>
    exact ((continuous_uliftDown.comp x.continuous).add continuous_const).prodMk continuous_const
  | vertex ls cs ih =>
    simp only [CherryTree.mapLabels, val]
    apply Continuous.prodMk
    · apply continuous_finsetSum
      intro i hi
      exact (ih i).fst.add ((continuous_subtype_val.comp (ls i).continuous).mul (ih i).snd)
    · apply continuous_finsetProd
      intro i hi
      exact (continuous_const.sub (continuous_subtype_val.comp (ls i).continuous)).mul (ih i).snd

def counter : WUSpace (ULift.{u} ℝ) where
  eval := eval
  eval_cherry := eval_cherry
  eval_unary_root := eval_unary
  eval_move := fun h => congrArg (fun p => ULift.up (proj p)) (val_move h)
  continuous_eval := by
    intro P _ _ _ T
    exact continuous_uliftUp.comp (((cont_val T).fst.add (cont_val T).snd).sub continuous_const)

theorem counter_unit : unitPoint (counter.{u}) = ULift.up 0 := by
  apply ULift.ext
  simp [unitPoint, counter, eval, stump, val_node, proj]

theorem counter_left :
    (counter.{u}).eval (leftUnitTree 1 (unitPoint counter)) ≠ unitPoint counter := by
  rw [counter_unit]
  intro h
  have hh := congrArg ULift.down h
  norm_num [counter, eval, leftUnitTree, val_node, branch, edge, val, stump, proj] at hh

end OMA.Aux_mo_277153

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277153.main) := by
  intro h
  exact OMA.Aux_mo_277153.counter_left (h _ OMA.Aux_mo_277153.counter 1).1
