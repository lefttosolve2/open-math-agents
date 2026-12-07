import OMAStatements.S_mo_404764
import Mathlib

namespace OMA.P404764

open OMA.S_mo_404764

/-! ## From `S` to `M` -/

theorem M_rot {x : F} {l : List F} (h : M (x :: l)) : M (l ++ [x]) :=
  M.ex (List.perm_append_singleton x l).symm h

theorem M_unrot {x : F} {l : List F} (h : M (l ++ [x])) : M (x :: l) :=
  M.ex (List.perm_append_singleton x l) h

theorem M_swap {x y : F} (h : M [x, y]) : M [y, x] := M_rot h

theorem M_unpack : ∀ g : List F, M (neg (pack g) :: g)
  | [] => M.unit
  | a :: g => M.tensor (a := neg a) (b := neg (pack g)) (g := [a]) (d := g) M.id (M_unpack g)

theorem M_pack : ∀ (g d : List F), M (g ++ d) → M (pack g :: d)
  | [], d, h => M.bottom h
  | a :: g, d, h =>
    M.parr (M.ex (List.Perm.swap a (pack g) d)
      (M_pack g (a :: d) (M.ex List.perm_middle.symm h)))

theorem M_pack0 {l : List F} (h : M l) : M [pack l] :=
  M_pack l [] (by rw [List.append_nil]; exact h)

theorem M_to_pack {X : F} {h : List F} (H : M (X :: h)) : M [X, pack h] :=
  M_swap (M_pack h [X] (M_rot H))

theorem perm_c (x y : F) (g d : List F) :
    ((g ++ [x]) ++ (d ++ [y])).Perm (x :: y :: (g ++ d)) :=
  ((List.perm_append_singleton x g).append (List.perm_append_singleton y d)).trans
    (List.perm_middle.cons x)


theorem M_edge {a b : F} (h : Edge a b) : M [neg a, b] := by
  induction h with
  | id => exact M.bottom (M_pack0 M.id)
  | unit => exact M.bottom (M_pack0 M.unit)
  | truth => exact M.bottom (M_pack0 M.truth)
  | @bottom g =>
    exact M_to_pack <| M.ex (List.Perm.swap _ _ _) (M.bottom (M_unpack g))
  | @ex g d p =>
    exact M_to_pack <| M.ex (p.cons _) (M_unpack g)
  | @parr a b g =>
    exact M_to_pack <| M_unrot (M.parr (M_rot (M_unpack (a :: b :: g))))
  | @left a b g =>
    exact M_to_pack <| M_unrot (M.left (b := b) (M_rot (M_unpack (a :: g))))
  | @right a b g =>
    exact M_to_pack <| M_unrot (M.right (a := a) (M_rot (M_unpack (b :: g))))
  | @both a b g =>
    exact M_to_pack <| M_unrot (M.both (M_rot (M.left (M_unpack (a :: g))))
      (M_rot (M.right (M_unpack (b :: g)))))
  | @tensor a b g d =>
    exact M_to_pack <| M.parr <| M.ex
      (((perm_c (neg (pack (a :: g))) (neg (pack (b :: d))) g d).cons (F.ten a b)).trans
        (List.perm_middle (a := F.ten a b) (l₁ := [neg (pack (a :: g)), neg (pack (b :: d))]) (l₂ := g ++ d)).symm)
      (M.tensor (g := g ++ [neg (pack (a :: g))]) (d := d ++ [neg (pack (b :: d))])
        (M_rot (M_unpack (a :: g))) (M_rot (M_unpack (b :: d))))
  | @cut a g d =>
    exact M_to_pack <| M.parr <| M.ex (perm_c _ _ _ _)
      (M.cut (M_rot (M_unpack (a :: g))) (M_rot (M_unpack (neg a :: d))))
  | forkT => exact M.bottom (M.tensor (g := []) (d := []) M.unit M.unit)
  | forkW => exact M.bottom (M.both (g := []) M.unit M.unit)
  | @tl a b c _ ih =>
    apply M.parr
    exact M_rot (M.tensor (g := [neg a]) (d := [neg c]) (M_swap ih) (M_swap M.id))
  | @tr a b c _ ih =>
    apply M.parr
    exact M_rot (M.tensor (g := [neg c]) (d := [neg a]) (M_swap M.id) (M_swap ih))
  | @wl a b c _ ih =>
    exact M_swap (M.both (g := [F.plus (neg a) (neg c)])
      (M_swap (M.left (g := [b]) ih)) (M_swap (M.right (g := [c]) M.id)))
  | @wr a b c _ ih =>
    exact M_swap (M.both (g := [F.plus (neg c) (neg a)])
      (M_swap (M.left (g := [c]) M.id)) (M_swap (M.right (g := [b]) ih)))

theorem M_of_S {g : List F} (h : S g) : M g := by
  induction h with
  | id => exact M.id
  | seed => exact M.unit
  | edge h => exact M_edge h
  | unpack => exact M_unpack _
  | cut _ _ ih1 ih2 => exact M.cut ih1 ih2
  | ex p _ ih => exact M.ex p ih

/-! ## From `M` to `S` -/

abbrev R := Relation.ReflTransGen Edge

theorem S_of_chain {X : F} (h : R F.one X) : S [X] := by
  induction h with
  | refl => exact S.seed
  | tail _ hbc ih => exact S.cut (g := []) (d := [_]) ih (S.edge hbc)

theorem fork {f : F → F → F} (h : Edge F.one (f F.one F.one))
    (l : ∀ {a b c}, Edge a b → Edge (f a c) (f b c))
    (r : ∀ {a b c}, Edge a b → Edge (f c a) (f c b))
    {a b : F} (ha : R F.one a) (hb : R F.one b) : R F.one (f a b) :=
  (Relation.ReflTransGen.single h).trans
    ((ha.lift (f · F.one) (fun _ _ e => l e)).trans
      (hb.lift (f a) (fun _ _ e => r e)))

theorem chain_of_M {g : List F} (h : M g) : R F.one (pack g) := by
  induction h with
  | id => exact Relation.ReflTransGen.single Edge.id
  | cut _ _ ih1 ih2 => exact (fork Edge.forkT (@Edge.tl) (@Edge.tr) ih1 ih2).tail Edge.cut
  | ex p _ ih => exact ih.tail (Edge.ex p)
  | unit => exact Relation.ReflTransGen.single Edge.unit
  | bottom _ ih => exact ih.tail Edge.bottom
  | truth => exact Relation.ReflTransGen.single Edge.truth
  | tensor _ _ ih1 ih2 => exact (fork Edge.forkT (@Edge.tl) (@Edge.tr) ih1 ih2).tail Edge.tensor
  | parr _ ih => exact ih.tail Edge.parr
  | left _ ih => exact ih.tail Edge.left
  | right _ ih => exact ih.tail Edge.right
  | both _ _ ih1 ih2 => exact (fork Edge.forkW (@Edge.wl) (@Edge.wr) ih1 ih2).tail Edge.both

theorem S_of_M {g : List F} (h : M g) : S g :=
  S.cut (g := []) (d := g) (S_of_chain (chain_of_M h)) S.unpack

end OMA.P404764

open OMA.P404764 in
theorem OMA.solution : type_of% @OMA.S_mo_404764.main := fun _ => ⟨S_of_M, M_of_S⟩
