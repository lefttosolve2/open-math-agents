import OMAStatements.S_mo_404764
import Mathlib
open OMA.S_mo_404764 OMA.S_mo_404764.F
namespace Work
private theorem rot {g d : List F} (h : M (g++d)) : M (d++g) := M.ex List.perm_append_comm h
private theorem pk {g d : List F} (h : M (g++d)) : M (pack g::d) := by
 induction g generalizing d with
 | nil => exact M.bottom h
 | cons a g ih =>
   apply M.parr
   apply M.ex (List.Perm.swap ..)
   apply ih
   exact M.ex List.perm_middle.symm h
private theorem un (g : List F) : M (neg (pack g)::g) := by
 induction g with
 | nil => exact M.unit
 | cons a g ih => exact M.tensor M.id ih
private theorem lift1 {g d : List F} (f : ∀ {t}, M (g++t) → M (d++t)) : M [neg (pack g),pack d] := by
 apply M.ex (List.Perm.swap ..)
 apply pk (d := [_])
 apply f
 exact rot (g := [_]) (d := g) (un g)
private theorem shuffle (p u v : F) (g d : List F) : (p::((u::g)++(v::d))).Perm (u::v::p::(g++d)) := by
 classical
 apply List.perm_iff_count.mpr
 intro x
 simp only [List.count_cons, List.count_append]
 omega
private theorem shuffle2 (u v : F) (g d : List F) : ((u::g)++(v::d)).Perm (u::v::(g++d)) := by
 classical
 apply List.perm_iff_count.mpr
 intro x
 simp only [List.count_cons, List.count_append]
 omega
private theorem sound {a b : F} (h : Edge a b) : M [neg a,b] := by
 induction h with
 | id => exact M.bottom (pk (d := []) M.id)
 | unit => exact M.bottom (pk (d := []) M.unit)
 | truth => exact M.bottom (pk (d := []) M.truth)
 | bottom => exact lift1 (fun h => M.bottom h)
 | ex p => exact lift1 (fun h => M.ex (p.append_right _) h)
 | parr => exact lift1 (fun h => M.parr h)
 | left => exact lift1 (fun h => M.left h)
 | right => exact lift1 (fun h => M.right h)
 | forkT => exact M.bottom (M.tensor M.unit M.unit)
 | forkW => exact M.bottom (M.both M.unit M.unit)
 | @both a b g =>
   apply M.ex (List.Perm.swap ..); apply pk (d := [_]); apply M.both
   · exact rot (g := [_]) (d := a::g) (M.left (un _))
   · exact rot (g := [_]) (d := b::g) (M.right (un _))
 | @tensor a b g d =>
   have h := M.tensor (M.ex (List.Perm.swap ..) (un (a::g))) (M.ex (List.Perm.swap ..) (un (b::d)))
   have h := M.parr (M.ex (shuffle _ _ _ _ _) h)
   exact M.ex (List.Perm.swap ..) (pk (d := [_]) (rot (g := [_]) h))
 | @cut a g d =>
   have h := M.cut (M.ex (List.Perm.swap ..) (un (a::g))) (M.ex (List.Perm.swap ..) (un (neg a::d)))
   have h := M.parr (M.ex (shuffle2 _ _ _ _) h)
   exact M.ex (List.Perm.swap ..) (pk (d := [_]) (rot (g := [_]) h))
 | @tl a b c _ ih =>
   have h := M.tensor (M.ex (List.Perm.swap ..) ih) (M.ex (List.Perm.swap ..) (M.id (a := c)))
   exact M.parr (M.ex (shuffle _ _ _ [] []) h)
 | @tr a b c _ ih =>
   have h := M.tensor (M.ex (List.Perm.swap ..) (M.id (a := c))) (M.ex (List.Perm.swap ..) ih)
   exact M.parr (M.ex (shuffle _ _ _ [] []) h)
 | wl _ ih =>
   apply M.ex (List.Perm.swap ..); apply M.both
   · exact M.ex (List.Perm.swap ..) (M.left ih)
   · exact M.ex (List.Perm.swap ..) (M.right M.id)
 | wr _ ih =>
   apply M.ex (List.Perm.swap ..); apply M.both
   · exact M.ex (List.Perm.swap ..) (M.left M.id)
   · exact M.ex (List.Perm.swap ..) (M.right ih)
private abbrev P := Relation.ReflTransGen Edge
private theorem fork {op : F → F → F} (f : Edge one (op one one)) (l : ∀ {a b c : F}, Edge a b → Edge (op a c) (op b c)) (r : ∀ {a b c : F}, Edge a b → Edge (op c a) (op c b)) {a b : F} (x : P one a) (y : P one b) : P one (op a b) := by
 exact ((Relation.ReflTransGen.single f).trans (x.lift (fun z => op z one) (fun _ _ => l))).trans (y.lift (op a) (fun _ _ => r))
private theorem complete {g : List F} (h : M g) : P one (pack g) := by
 induction h with
 | id => exact .single .id
 | unit => exact .single .unit
 | truth => exact .single .truth
 | bottom _ ih => exact ih.tail .bottom
 | parr _ ih => exact ih.tail .parr
 | left _ ih => exact ih.tail .left
 | right _ ih => exact ih.tail .right
 | ex p _ ih => exact ih.tail (.ex p)
 | tensor _ _ x y => exact (fork .forkT (fun h => .tl h) (fun h => .tr h) x y).tail .tensor
 | cut _ _ x y => exact (fork .forkT (fun h => .tl h) (fun h => .tr h) x y).tail .cut
 | both _ _ x y => exact (fork .forkW (fun h => .wl h) (fun h => .wr h) x y).tail .both
private theorem run {a : F} (h : P one a) : S [a] := by
 induction h with
 | refl => exact .seed
 | tail _ e ih => exact S.cut ih (S.edge e)
end Work
theorem OMA.solution : type_of% @OMA.S_mo_404764.main := by
 intro g; constructor
 · intro h; exact S.cut (Work.run (Work.complete h)) S.unpack
 · intro h; induction h with
   | id => exact .id
   | seed => exact .unit
   | unpack => exact Work.un _
   | edge e => exact Work.sound e
   | cut _ _ x y => exact M.cut x y
   | ex p _ ih => exact M.ex p ih
