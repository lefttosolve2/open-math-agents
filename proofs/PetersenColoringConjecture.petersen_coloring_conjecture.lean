import FormalConjectures.Wikipedia.PetersenColoringConjecture
import Mathlib

/-!
# A 52-vertex counterexample to the Petersen coloring conjecture

Constructs the 52-vertex cubic bridgeless counterexample of Goedgebeur et al.
(arXiv:2608.10028) from three 17-vertex 5-poles `F` (each built from two 8-vertex
Petersen 4-poles `W`) around a central vertex. Defining `G52` directly from its
edge list eliminates the redundant adjacency table and equivalence proofs.
-/

namespace OMA.PetersenDisproof

open SimpleGraph

abbrev V := Fin 52
abbrev C := Fin 15
abbrev q1 := C × C × C
abbrev CP := C × C

def q2 : Fin 10 → q1 :=
  ![(0, 4, 10), (0, 1, 11), (1, 2, 12), (2, 3, 13), (3, 4, 14),
    (5, 9, 10), (7, 8, 11), (5, 6, 12), (8, 9, 13), (6, 7, 14)]

def q3 (s : q1) : List q1 :=
  let (a, b, c) := s
  [(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)]

def q4 : List q1 := (List.ofFn q2).flatMap q3

def q5 : C → List CP :=
  ![[(4, 10), (10, 4), (1, 11), (11, 1)], [(0, 11), (11, 0), (2, 12), (12, 2)], [(1, 12), (12, 1), (3, 13), (13, 3)],
    [(2, 13), (13, 2), (4, 14), (14, 4)], [(0, 10), (10, 0), (3, 14), (14, 3)], [(9, 10), (10, 9), (6, 12), (12, 6)],
    [(5, 12), (12, 5), (7, 14), (14, 7)], [(8, 11), (11, 8), (6, 14), (14, 6)], [(7, 11), (11, 7), (9, 13), (13, 9)],
    [(5, 10), (10, 5), (8, 13), (13, 8)], [(0, 4), (4, 0), (5, 9), (9, 5)], [(0, 1), (1, 0), (7, 8), (8, 7)],
    [(1, 2), (2, 1), (5, 6), (6, 5)], [(2, 3), (3, 2), (8, 9), (9, 8)], [(3, 4), (4, 3), (6, 7), (7, 6)]]

lemma q6 : q4.all (fun (a, b, c) => (q5 a).contains (b, c)) = true := by decide +kernel

def q7 (a b : C) : List C := (q5 a).filterMap fun (y, z) => if y == b then some z else none

lemma q8 {a b c : C} (h : (a, b, c) ∈ q4) : (b, c) ∈ q5 a :=
  List.contains_iff_mem.1 (List.all_eq_true.1 q6 _ h)

lemma q9 {a b c : C} (h : (a, b, c) ∈ q4) : c ∈ q7 a b :=
  List.mem_filterMap.2 ⟨(b, c), q8 h, by simp⟩

structure WPins where
  i₁ : C
  o₁ : C
  i₂ : C
  o₂ : C
  deriving BEq, ReflBEq, LawfulBEq

def q10 : List WPins :=
  q4.flatMap fun (a, b, c) => (q5 b).flatMap fun (d, e) =>
  (q5 a).flatMap fun (f, i₁) => (q5 e).flatMap fun (h, o₂) =>
  (q7 f h).flatMap fun j => (q5 d).flatMap fun (k, o₁) =>
  (q7 j k).flatMap fun l => (q7 c l).map fun i₂ => ⟨i₁, o₁, i₂, o₂⟩

lemma q11 {a b c d e f h j k l i₁ o₁ i₂ o₂ : C}
    (v1 : (a, b, c) ∈ q4) (v2 : (b, d, e) ∈ q4) (v0 : (a, f, i₁) ∈ q4) (v6 : (e, h, o₂) ∈ q4)
    (v4 : (f, h, j) ∈ q4) (v3 : (d, k, o₁) ∈ q4) (v7 : (j, k, l) ∈ q4) (v5 : (c, l, i₂) ∈ q4) :
    ⟨i₁, o₁, i₂, o₂⟩ ∈ q10 :=
  List.mem_flatMap.2 ⟨(a, b, c), v1, List.mem_flatMap.2 ⟨(d, e), q8 v2,
  List.mem_flatMap.2 ⟨(f, i₁), q8 v0, List.mem_flatMap.2 ⟨(h, o₂), q8 v6,
  List.mem_flatMap.2 ⟨j, q9 v4, List.mem_flatMap.2 ⟨(k, o₁), q8 v3,
  List.mem_flatMap.2 ⟨l, q9 v7, List.mem_map.2 ⟨i₂, q9 v5, rfl⟩⟩⟩⟩⟩⟩⟩⟩

def q12 (i : C) : List WPins :=
  let opp := (q5 i).flatMap fun (o, x) => (q5 x).filterMap fun (b, c) =>
    if b != i && c != i then some ⟨i, o, b, c⟩ else none
  (([i] ++ (q5 i).map Prod.fst ++ opp.map WPins.i₂).map fun b => ⟨i, i, b, b⟩) ++ opp

set_option maxRecDepth 10000 in
lemma q13 : q10.all (fun p => (q12 p.i₁).contains p) = true := by decide +kernel

structure FRow where
  red : CP
  blue : CP
  green : C

def q14 : List FRow :=
  (List.ofFn q12).flatMap fun tops => tops.flatMap fun top =>
    (q12 top.o₂).flatMap fun bot => (q7 top.o₁ bot.i₂).map fun g =>
      ⟨(top.i₁, bot.o₂), (top.i₂, bot.o₁), g⟩

lemma q15 {r₁ r₂ b₁ b₂ g left top bot : C}
    (ht : ⟨r₁, top, b₁, left⟩ ∈ q10) (hb : ⟨left, b₂, bot, r₂⟩ ∈ q10) (hg : (top, bot, g) ∈ q4) :
    ⟨(r₁, r₂), (b₁, b₂), g⟩ ∈ q14 :=
  List.mem_flatMap.2 ⟨q12 r₁, List.mem_ofFn.2 ⟨r₁, rfl⟩,
    List.mem_flatMap.2 ⟨_, List.contains_iff_mem.1 (List.all_eq_true.1 q13 _ ht),
    List.mem_flatMap.2 ⟨_, List.contains_iff_mem.1 (List.all_eq_true.1 q13 _ hb),
    List.mem_map.2 ⟨g, q9 hg, rfl⟩⟩⟩⟩

def q16 (p : CP) : Nat := 15 * p.1.1 + p.2.1
def q17 (a b : CP) : Nat := 225 * q16 a + q16 b

def q18 (src dst : FRow → CP) : List FRow → Nat
  | [] => 0
  | r :: rs => (1 <<< q17 (src r) (dst r)) ||| q18 src dst rs

def q19 (m : Nat) (p : CP) : Nat := (m >>> (225 * q16 p)) % 2 ^ 225

lemma q20 (src dst : FRow → CP) {rows : List FRow} {r : FRow} (hr : r ∈ rows) :
    (q19 (q18 src dst rows) (src r)).testBit (q16 (dst r)) = true := by
  have hlt : q16 (dst r) < 225 := by unfold q16; omega
  simp only [q19, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hlt, Bool.true_and]
  induction rows with
  | nil => simp at hr
  | cons _ _ ih =>
    rcases List.mem_cons.1 hr with rfl | h
    · simp [q18, q17, Nat.shiftLeft_eq]
    · simp [q18, ih h]

def q21 (o i : Nat) (r : FRow) : Nat := q19 o r.blue &&& q19 i r.red

def q22 : Bool :=
  let o := q18 FRow.red FRow.blue q14
  let i := q18 FRow.blue FRow.red q14
  q14.all fun r => q21 o i r == 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma q23 : q22 = true := by decide +kernel

lemma q24 {a b c : CP} {g₁ g₂ g₃ : C}
    (h₁ : ⟨a, b, g₁⟩ ∈ q14) (h₂ : ⟨b, c, g₂⟩ ∈ q14) (h₃ : ⟨c, a, g₃⟩ ∈ q14) : False := by
  let out := q18 FRow.red FRow.blue q14
  let inn := q18 FRow.blue FRow.red q14
  have test : q14.all (fun r => q21 out inn r == 0) = true := q23
  have hz : q21 out inn ⟨a, b, g₁⟩ = 0 := beq_iff_eq.1 (List.all_eq_true.1 test _ h₁)
  have hb : (q19 out b).testBit (q16 c) = true := q20 FRow.red FRow.blue (rows := q14) (r := ⟨b, c, g₂⟩) h₂
  have ha : (q19 inn a).testBit (q16 c) = true := q20 FRow.blue FRow.red (rows := q14) (r := ⟨c, a, g₃⟩) h₃
  have hf := congrArg (fun n : Nat => n.testBit (q16 c)) hz
  change (q19 out b &&& q19 inn a).testBit (q16 c) = _ at hf
  rw [Nat.testBit_and, hb, ha] at hf; simp at hf

def q25 : List (V × V) := [(0, 1), (1, 2), (2, 3), (0, 4), (1, 5), (2, 6), (3, 7), (4, 6), (5, 7), (4, 7)]
def q26 (n : V) (es : List (V × V)) := es.map fun (a, b) => (a + n, b + n)
def q27 : List (V × V) := q25 ++ q26 8 q25 ++ [(6, 8), (3, 16), (13, 16)]
def q28 : List (V × V) :=
  q27 ++ q26 17 q27 ++ q26 34 q27 ++
    [(16, 51), (33, 51), (50, 51), (5, 17), (11, 31), (22, 34), (28, 48), (39, 0), (45, 14)]

def q29 (u : V) : List V :=
  q28.filterMap fun (a, b) => if a == u then some b else if b == u then some a else none

lemma q30 (u v : V) : v ∈ q29 u ↔ (u, v) ∈ q28 ∨ (v, u) ∈ q28 := by
  simp only [q29, List.mem_filterMap, Prod.exists, beq_iff_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, hab, h⟩
    split_ifs at h with h1 h2
    · exact Or.inl (h1 ▸ Option.some.inj h ▸ hab)
    · exact Or.inr (h2 ▸ Option.some.inj h ▸ hab)
  · rintro (h | h)
    · exact ⟨u, v, h, by simp⟩
    · by_cases huv : v = u
      · exact ⟨u, v, huv ▸ h, by simp [huv]⟩
      · exact ⟨v, u, h, by simp [huv]⟩

lemma q31 : ∀ u : V, (u, u) ∉ q28 := by decide +kernel

def q32 : SimpleGraph V where
  Adj u v := (u, v) ∈ q28 ∨ (v, u) ∈ q28
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun u h => q31 u (h.elim id id)⟩

instance : DecidableRel q32.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

set_option maxRecDepth 10000 in
lemma q33 : ∀ u : V, (q29 u).toFinset.card = 3 := by decide +kernel

lemma q34 (u : V) : q32.degree u = 3 := by
  have h : q32.neighborFinset u = (q29 u).toFinset := by
    ext v; rw [SimpleGraph.mem_neighborFinset, List.mem_toFinset, q30]; rfl
  exact (congrArg Finset.card h).trans (q33 u)

abbrev q35 := V × V × List V

def q36 : List q35 := [
  (0, 1, [4, 6, 2]), (1, 2, [0, 4, 6]), (2, 3, [1, 5, 7]), (0, 4, [1, 2, 6]), (1, 5, [0, 4, 7]),
  (2, 6, [1, 0, 4]), (3, 7, [2, 1, 5]), (4, 6, [0, 1, 2]), (5, 7, [1, 0, 4]), (4, 7, [0, 1, 5])]

def q37 (n : V) (ps : List q35) : List q35 := ps.map fun (u, v, xs) => (u + n, v + n, xs.map (· + n))

def q38 : List q35 :=
  q36 ++ q37 8 q36 ++ [(6, 8, [2, 3, 16, 13, 9]), (3, 16, [2, 6, 8, 9, 13]), (13, 16, [9, 8, 6, 2, 3])]

def q39 : List q35 :=
  q38 ++ q37 17 q38 ++ q37 34 q38 ++ [
    (16, 51, [3, 2, 1, 0, 39, 41, 37, 50]), (33, 51, [20, 19, 18, 17, 5, 7, 3, 16]),
    (50, 51, [37, 36, 35, 34, 22, 24, 20, 33]), (5, 17, [1, 0, 39, 35, 34, 22, 18]),
    (11, 31, [10, 14, 45, 44, 48, 28, 27]), (22, 34, [18, 17, 5, 1, 0, 39, 35]),
    (28, 48, [27, 31, 11, 10, 14, 45, 44]), (39, 0, [35, 34, 22, 18, 17, 5, 1]),
    (45, 14, [44, 48, 28, 27, 31, 11, 10])]

def q40 (e : Sym2 V) (u v : V) : List V → Bool
  | [] => decide ((q32.deleteEdges {e}).Adj u v)
  | x :: xs => decide ((q32.deleteEdges {e}).Adj u x) && q40 e x v xs

lemma q41 {e : Sym2 V} {u v : V} (xs : List V) (h : q40 e u v xs = true) :
    (q32.deleteEdges {e}).Reachable u v := by
  induction xs generalizing u with
  | nil => exact ⟨.cons (of_decide_eq_true h) .nil⟩
  | cons x xs ih =>
    simp only [q40, Bool.and_eq_true] at h
    obtain ⟨p⟩ := ih h.2
    exact ⟨.cons (of_decide_eq_true h.1) p⟩

lemma q42 : q39.map (fun d => (d.1, d.2.1)) = q28 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma q43 : q39.all (fun d => q40 s(d.1, d.2.1) d.1 d.2.1 d.2.2) = true := by decide +kernel

lemma q44 : q32.IsBridgeless := by
  intro edge; induction edge using Sym2.inductionOn with | _ u v =>
    have fwd {a b : V} (h : (a, b) ∈ q28) : ¬ q32.IsBridge s(a, b) := by
      obtain ⟨⟨a', b', xs⟩, hm, hab⟩ := List.mem_map.1 (q42.symm ▸ h)
      change (a', b') = (a, b) at hab; cases hab
      exact fun hb => isBridge_iff.1 hb (q41 xs (List.all_eq_true.1 q43 _ hm))
    intro he
    rcases q32.mem_edgeSet.1 he with h | h
    · exact fwd h
    · rw [Sym2.eq_swap]; exact fwd h

def q45 : Fin 10 → PetersenVertex :=
  ![⟨{0, 1}, by decide⟩, ⟨{2, 3}, by decide⟩, ⟨{0, 4}, by decide⟩, ⟨{1, 2}, by decide⟩, ⟨{3, 4}, by decide⟩,
    ⟨{2, 4}, by decide⟩, ⟨{1, 4}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{0, 3}, by decide⟩, ⟨{0, 2}, by decide⟩]

def q46 : C → Fin 10 × Fin 10 :=
  ![(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 7), (7, 9), (9, 6),
    (6, 8), (8, 5), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9)]

def q47 (c : C) : Sym2 PetersenVertex := s(q45 (q46 c).1, q45 (q46 c).2)

lemma q48 : ∀ w : PetersenVertex, ∃ i, q45 i = w := by decide +kernel
lemma q49 : Function.Injective q47 := by change ∀ a b : C, q47 a = q47 b → a = b; decide +kernel
def q50 (s : q1) : List C := [s.1, s.2.1, s.2.2]
lemma q51 : ∀ i : Fin 10, petersenGraph.incidenceFinset (q45 i) = (q50 (q2 i)).toFinset.image q47 := by
  decide +kernel

abbrev q52 := Sym2 V → Sym2 PetersenVertex
noncomputable def paint (φ : q52) (u v : V) : C := Function.invFun q47 (φ s(u, v))
lemma q53 (φ : q52) (u v : V) : paint φ u v = paint φ v u := congrArg (fun e => Function.invFun q47 (φ e)) Sym2.eq_swap

def VN (v a b c : V) : Prop := q32.Adj v a ∧ q32.Adj v b ∧ q32.Adj v c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c
instance (v a b c : V) : Decidable (VN v a b c) := by unfold VN; infer_instance

lemma q54 {φ : q52} (hφ : PetersenColoringConjecture.IsPetersenColoring q32 φ)
    {v a b c : V} (h : VN v a b c) : (paint φ v a, paint φ v b, paint φ v c) ∈ q4 := by
  obtain ⟨ha, hb, hc, hab, hac, hbc⟩ := h
  obtain ⟨w, hw, hInj⟩ := hφ v; obtain ⟨i, rfl⟩ := q48 w
  have inc (x : V) (hx : q32.Adj v x) : s(v, x) ∈ q32.incidenceFinset v :=
    (q32.mem_incidenceFinset v _).2 ((q32.mem_incidenceSet v x).2 hx)
  have code (x : V) (hx : q32.Adj v x) : paint φ v x ∈ q50 (q2 i) ∧ q47 (paint φ v x) = φ s(v, x) := by
    have he : φ s(v, x) ∈ (q32.incidenceFinset v).image φ := Finset.mem_image.2 ⟨_, inc x hx, rfl⟩
    rw [hw, q51 i] at he
    obtain ⟨d, hd, heq⟩ := Finset.mem_image.1 he
    have hp : paint φ v x = d := by unfold paint; rw [← heq]; exact Function.leftInverse_invFun q49 d
    exact ⟨hp ▸ List.mem_toFinset.1 hd, hp ▸ heq⟩
  have diff {x y : V} (hx : q32.Adj v x) (hy : q32.Adj v y) (hne : x ≠ y) : paint φ v x ≠ paint φ v y := fun heq => by
    have hs := hInj (inc x hx) (inc y hy) ((code x hx).2.symm.trans ((congrArg q47 heq).trans (code y hy).2))
    exact hne (Sym2.congr_left.1 (Sym2.eq_swap.trans (hs.trans Sym2.eq_swap)))
  refine List.mem_flatMap.2 ⟨q2 i, List.mem_ofFn.2 ⟨i, rfl⟩, ?_⟩
  rcases hst : q2 i with ⟨x, y, z⟩
  have h1 := (code a ha).1; have h2 := (code b hb).1; have h3 := (code c hc).1
  rw [hst] at h1 h2 h3
  have d1 := diff ha hb hab; have d2 := diff ha hc hac; have d3 := diff hb hc hbc
  simp only [q50, List.mem_cons, List.not_mem_nil, or_false] at h1 h2 h3
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 <;> simp_all [q3]

def WN (p : Fin 8 → V) (i₁ o₁ i₂ o₂ : V) : Prop :=
  VN (p 1) (p 0) (p 2) (p 5) ∧ VN (p 2) (p 1) (p 3) (p 6) ∧ VN (p 0) (p 1) (p 4) i₁ ∧
  VN (p 6) (p 2) (p 4) o₂ ∧ VN (p 4) (p 0) (p 6) (p 7) ∧ VN (p 3) (p 2) (p 7) o₁ ∧
  VN (p 7) (p 4) (p 3) (p 5) ∧ VN (p 5) (p 1) (p 7) i₂
instance (p : Fin 8 → V) (i₁ o₁ i₂ o₂ : V) : Decidable (WN p i₁ o₁ i₂ o₂) := by unfold WN; infer_instance

lemma q55 {φ : q52} (hφ : PetersenColoringConjecture.IsPetersenColoring q32 φ)
    {p : Fin 8 → V} {i₁ o₁ i₂ o₂ : V} (h : WN p i₁ o₁ i₂ o₂) :
    ⟨paint φ (p 0) i₁, paint φ (p 3) o₁, paint φ (p 5) i₂, paint φ (p 6) o₂⟩ ∈ q10 := by
  obtain ⟨h1, h2, h0, h6, h4, h3, h7, h5⟩ := h
  exact q11 (q54 hφ h1) (by simpa only [q53 φ (p 2) (p 1)] using q54 hφ h2)
    (by simpa only [q53 φ (p 0) (p 1)] using q54 hφ h0)
    (by simpa only [q53 φ (p 6) (p 2)] using q54 hφ h6)
    (by simpa only [q53 φ (p 4) (p 0), q53 φ (p 4) (p 6)] using q54 hφ h4)
    (by simpa only [q53 φ (p 3) (p 2)] using q54 hφ h3)
    (by simpa only [q53 φ (p 7) (p 4), q53 φ (p 7) (p 3)] using q54 hφ h7)
    (by simpa only [q53 φ (p 5) (p 1), q53 φ (p 5) (p 7)] using q54 hφ h5)

def up (k : Fin 3) (i : Fin 8) : V := ⟨17 * k.1 + i.1, by omega⟩
def lo (k : Fin 3) (i : Fin 8) : V := ⟨17 * k.1 + 8 + i.1, by omega⟩
def q56 (k : Fin 3) : V := ⟨17 * k.1 + 16, by omega⟩

set_option maxRecDepth 20000 in
lemma q57 : ∀ k : Fin 3, WN (up k) (up (k + 2) 5) (q56 k) (up (k + 1) 0) (lo k 0) := by decide +kernel
set_option maxRecDepth 20000 in
lemma q58 : ∀ k : Fin 3, WN (lo k) (up k 6) (lo (k + 1) 6) (q56 k) (lo (k + 2) 3) := by decide +kernel
lemma q59 : ∀ k : Fin 3, VN (q56 k) (up k 3) (lo k 5) 51 := by decide +kernel

end OMA.PetersenDisproof

open OMA.PetersenDisproof in
theorem OMA.disproof : ¬ (type_of% @PetersenColoringConjecture.petersen_coloring_conjecture) := by
  intro h; obtain ⟨φ, hφ⟩ := h q32 q34 q44
  let red (k : Fin 3) : CP := (paint φ (up k 0) (up (k + 2) 5), paint φ (lo k 6) (lo (k + 2) 3))
  have cf (k : Fin 3) : ⟨red k, red (k + 1), paint φ (q56 k) 51⟩ ∈ q14 := by
    have ht := q55 hφ (q57 k); have hb := q55 hφ (q58 k); have hg := q54 hφ (q59 k)
    rw [q53 φ (lo k 0) (up k 6)] at hb
    rw [q53 φ (q56 k) (up k 3), q53 φ (q56 k) (lo k 5)] at hg
    simpa only [red, (by decide : ∀ k : Fin 3, k + 1 + 2 = k),
      q53 φ (up k 5) (up (k + 1) 0), q53 φ (lo k 3) (lo (k + 1) 6)] using q15 ht hb hg
  exact q24 (cf 0) (cf 1) (cf 2)
