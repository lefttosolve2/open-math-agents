import OMAStatements.S_mo_404764
import Mathlib

namespace OMA.S_mo_404764
open F

/-! ## M to S -/

theorem path_S {a b : F} (h : Relation.ReflTransGen Edge a b) : S [neg a, b] := by
  induction h with
  | refl => exact S.id
  | tail _ hbc ih =>
    have h1 := S.ex (List.Perm.swap _ _ _) ih
    exact S.cut h1 (S.edge hbc)

theorem path_ten {a b : F} (h1 : Relation.ReflTransGen Edge one a)
    (h2 : Relation.ReflTransGen Edge one b) : Relation.ReflTransGen Edge one (ten a b) := by
  have e1 : Relation.ReflTransGen Edge (ten one one) (ten a one) :=
    Relation.ReflTransGen.lift (fun x => ten x one) (fun _ _ h => Edge.tl h) _ _ h1
  have e2 : Relation.ReflTransGen Edge (ten a one) (ten a b) :=
    Relation.ReflTransGen.lift (fun x => ten a x) (fun _ _ h => Edge.tr h) _ _ h2
  exact ((Relation.ReflTransGen.single Edge.forkT).trans e1).trans e2

theorem path_conj {a b : F} (h1 : Relation.ReflTransGen Edge one a)
    (h2 : Relation.ReflTransGen Edge one b) : Relation.ReflTransGen Edge one (conj a b) := by
  have e1 : Relation.ReflTransGen Edge (conj one one) (conj a one) :=
    Relation.ReflTransGen.lift (fun x => conj x one) (fun _ _ h => Edge.wl h) _ _ h1
  have e2 : Relation.ReflTransGen Edge (conj a one) (conj a b) :=
    Relation.ReflTransGen.lift (fun x => conj a x) (fun _ _ h => Edge.wr h) _ _ h2
  exact ((Relation.ReflTransGen.single Edge.forkW).trans e1).trans e2

theorem M_path {g : List F} (h : M g) : Relation.ReflTransGen Edge one (pack g) := by
  induction h with
  | id => exact Relation.ReflTransGen.single Edge.id
  | cut _ _ ih1 ih2 => exact (path_ten ih1 ih2).tail Edge.cut
  | ex hp _ ih => exact ih.tail (Edge.ex hp)
  | unit => exact Relation.ReflTransGen.single Edge.unit
  | bottom _ ih => exact ih.tail Edge.bottom
  | truth => exact Relation.ReflTransGen.single Edge.truth
  | tensor _ _ ih1 ih2 => exact (path_ten ih1 ih2).tail Edge.tensor
  | parr _ ih => exact ih.tail Edge.parr
  | left _ ih => exact ih.tail Edge.left
  | right _ ih => exact ih.tail Edge.right
  | both _ _ ih1 ih2 => exact (path_conj ih1 ih2).tail Edge.both

theorem M_to_S {g : List F} (h : M g) : S g := by
  have h1 : S [neg one, pack g] := path_S (M_path h)
  have h2 : S [pack g] := S.cut (a := one) (g := []) (d := [pack g]) S.seed h1
  exact S.cut (a := pack g) (g := []) (d := g) h2 S.unpack

/-! ## S to M -/

theorem M_swap {a b : F} (h : M [a, b]) : M [b, a] := M.ex (List.Perm.swap _ _ _) h

theorem M_rot {x : F} {g : List F} (h : M (x :: g)) : M (g ++ [x]) :=
  M.ex (List.perm_append_singleton x g).symm h

theorem M_unpack (g : List F) : M (neg (pack g) :: g) := by
  induction g with
  | nil => exact M.unit
  | cons a g ih => exact M.tensor (a := neg a) (b := neg (pack g)) (g := [a]) (d := g) M.id ih

theorem M_unpackR (g : List F) : M (g ++ [neg (pack g)]) := M_rot (M_unpack g)

theorem M_packL : ∀ (g d : List F), M (g ++ d) → M (pack g :: d)
  | [], d, h => M.bottom h
  | a :: g, d, h => by
    have h1 : M (g ++ a :: d) := M.ex List.perm_middle.symm h
    have h2 : M (pack g :: a :: d) := M_packL g (a :: d) h1
    exact M.parr (M.ex (List.Perm.swap _ _ _) h2)

theorem M_rule {x : F} {d : List F} (h : M (d ++ [x])) : M [x, pack d] :=
  M_swap (M_packL d [x] h)

theorem M_one_edge {g : List F} (h : M g) : M [neg one, pack g] :=
  M.bottom (M_packL g [] (by simpa using h))

theorem perm4 (g d : List F) (X Y : F) :
    ((g ++ [X]) ++ (d ++ [Y])).Perm ((g ++ d) ++ [X, Y]) := by
  rw [List.append_assoc, List.append_assoc]
  have h : (X :: (d ++ [Y])).Perm (d ++ X :: [Y]) := List.perm_middle.symm
  exact List.Perm.append_left g h

theorem M_edge {a b : F} (h : Edge a b) : M [neg a, b] := by
  induction h with
  | id => exact M_one_edge M.id
  | unit => exact M_one_edge M.unit
  | truth => exact M_one_edge M.truth
  | @bottom g => exact M_rule (M.bottom (M_unpackR g))
  | @ex g d hp => exact M_rule (M.ex (hp.append_right _) (M_unpackR g))
  | @parr a b g => exact M_rule (M.parr (M_unpackR (a :: b :: g)))
  | @left a b g => exact M_rule (M.left (M_unpackR (a :: g)))
  | @right a b g => exact M_rule (M.right (M_unpackR (b :: g)))
  | @both a b g =>
    have h1 : M (plus (neg (pack (a :: g))) (neg (pack (b :: g))) :: a :: g) :=
      M.left (M_unpack (a :: g))
    have h2 : M (plus (neg (pack (a :: g))) (neg (pack (b :: g))) :: b :: g) :=
      M.right (M_unpack (b :: g))
    exact M_rule (M.both (M_rot h1) (M_rot h2))
  | @tensor a b g d =>
    have h1 : M (a :: (g ++ [neg (pack (a :: g))])) := M_unpackR (a :: g)
    have h2 : M (b :: (d ++ [neg (pack (b :: d))])) := M_unpackR (b :: d)
    have h3 := M.tensor h1 h2
    have h4 : M ((ten a b :: (g ++ d)) ++ [neg (pack (a :: g)), neg (pack (b :: d))]) :=
      M.ex (List.Perm.cons _ (perm4 g d _ _)) h3
    have h5 := M_packL _ _ h4
    exact M.parr (M_rot h5)
  | @cut a g d =>
    have h1 : M (a :: (g ++ [neg (pack (a :: g))])) := M_unpackR (a :: g)
    have h2 : M (neg a :: (d ++ [neg (pack (neg a :: d))])) := M_unpackR (neg a :: d)
    have h3 := M.cut h1 h2
    have h4 : M ((g ++ d) ++ [neg (pack (a :: g)), neg (pack (neg a :: d))]) :=
      M.ex (perm4 g d _ _) h3
    have h5 := M_packL _ _ h4
    exact M.parr (M_rot h5)
  | forkT => exact M.bottom (M.tensor (g := []) (d := []) M.unit M.unit)
  | forkW => exact M.bottom (M.both M.unit M.unit)
  | @tl a b c _ ih =>
    have h3 : M (ten b c :: ([neg a] ++ [neg c])) := M.tensor (M_swap ih) (M_swap M.id)
    exact M.parr (M_rot h3)
  | @tr a b c _ ih =>
    have h3 : M (ten c b :: ([neg c] ++ [neg a])) := M.tensor (M_swap M.id) (M_swap ih)
    exact M.parr (M_rot h3)
  | @wl a b c _ ih =>
    have h1 : M [b, plus (neg a) (neg c)] := M_swap (M.left ih)
    have h2 : M [c, plus (neg a) (neg c)] := M_swap (M.right M.id)
    exact M_swap (M.both h1 h2)
  | @wr a b c _ ih =>
    have h1 : M [c, plus (neg c) (neg a)] := M_swap (M.left M.id)
    have h2 : M [b, plus (neg c) (neg a)] := M_swap (M.right ih)
    exact M_swap (M.both h1 h2)

theorem S_to_M {g : List F} (h : S g) : M g := by
  induction h with
  | id => exact M.id
  | seed => exact M.unit
  | edge h => exact M_edge h
  | unpack => exact M_unpack _
  | cut _ _ ih1 ih2 => exact M.cut ih1 ih2
  | ex hp _ ih => exact M.ex hp ih

end OMA.S_mo_404764

theorem OMA.solution : type_of% @OMA.S_mo_404764.main := by
  intro g
  exact ⟨OMA.S_mo_404764.M_to_S, OMA.S_mo_404764.S_to_M⟩
