import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1

/-- Part 1 of the decision list. -/
def H1 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false →
  h 5 6 7 = true → h 8 9 10 = true →
  ¬ (h 12 13 14 = true ∧ h 10 11 12 = true) →
  ¬ (h 12 13 14 = true) →
  ¬ (h 6 9 11 = true) →
  h 9 11 12 = true ∧ h 2 3 4 = true →
  ¬ (h 6 11 12 = true ∧ h 5 7 8 = true) →
  h 6 11 12 = true →
  h 5 6 9 = true ∧ h 3 6 9 = true →
  cupCap6 h

/-- Part 2 of the decision list. -/
def H2 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false →
  h 5 6 7 = true → h 8 9 10 = true →
  ¬ (h 12 13 14 = true ∧ h 10 11 12 = true) →
  ¬ (h 12 13 14 = true) →
  ¬ (h 6 9 11 = true) →
  h 9 11 12 = true ∧ h 2 3 4 = true →
  ¬ (h 6 11 12 = true ∧ h 5 7 8 = true) →
  h 6 11 12 = true →
  ¬ (h 5 6 9 = true ∧ h 3 6 9 = true) →
  h 5 6 9 = true →
  cupCap6 h

/-- Part 3 of the decision list. -/
def H3 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false →
  h 5 6 7 = true → h 8 9 10 = true →
  ¬ (h 12 13 14 = true ∧ h 10 11 12 = true) →
  ¬ (h 12 13 14 = true) →
  ¬ (h 6 9 11 = true) →
  h 9 11 12 = true ∧ h 2 3 4 = true →
  ¬ (h 6 11 12 = true ∧ h 5 7 8 = true) →
  h 6 11 12 = true →
  ¬ (h 5 6 9 = true ∧ h 3 6 9 = true) →
  ¬ (h 5 6 9 = true) →
  h 3 5 6 = true →
  cupCap6 h

/-- Part 4 of the decision list. -/
def H4 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false →
  h 5 6 7 = true → h 8 9 10 = true →
  ¬ (h 12 13 14 = true ∧ h 10 11 12 = true) →
  ¬ (h 12 13 14 = true) →
  ¬ (h 6 9 11 = true) →
  h 9 11 12 = true ∧ h 2 3 4 = true →
  ¬ (h 6 11 12 = true ∧ h 5 7 8 = true) →
  h 6 11 12 = true →
  ¬ (h 5 6 9 = true ∧ h 3 6 9 = true) →
  ¬ (h 5 6 9 = true) →
  ¬ (h 3 5 6 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6
  by_cases c0 : g 5 6 9 = true ∧ g 3 6 9 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0
  by_cases c1 : g 5 6 9 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1
  by_cases c2 : g 3 5 6 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1


namespace OMACombCase1


/-!
# A packet case by compact linear resolution

We assume a packet table on sixteen labels with the fixed values listed in `pins`,
and that the table has no cup-cap witness. These assumptions give a set of clauses
over the variables `turn a b c` (the value `h a b c`): the packet stripes, no positive
five-chain, no negative six-chain, no (4,4) witness, no (3,5) witness, and the pins.

Every clause is named by a 28-bit code and rebuilt by `premise`; `premise_sat` proves
it once for all codes. Clauses are pairs of bit masks. The certificate is a stream of
references: each derived clause is the linear resolvent of the clauses it names, and is
computed by the kernel, not stored. Derived clauses live in a binary trie. The last
derived clause must be empty.
-/

namespace CC8

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def turn (a b c : P) : Nat := 256*a.val + 16*b.val + c.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool := g (digit (n/256)) (digit (n/16)) (digit n)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def pins : List Clause :=
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,true)],[(564,true)],[(1724,false),(1400,false)],[(1724,true)],[(1385,true)],[(873,true)]]

def premise (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 262144

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner f t s'
            | some c => inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise (Nat.land s' 268435455))
              inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner F t (blk j)
       cond (Nat.beq t'.n 0) (outer blk NB F f (j + 1) t') (outer blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) :
    ∀ f t s, St.ok g t → St.ok g (inner f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8

namespace CC8

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x405003b72141001b00372e101001a80372e081001a0032ea141002e0032a6101002d802ea6081002d002ea60010038002a61c4100400edc65040000005f0403b718c1004a403b2d8810049c0372d90100494032e9941003d403ee5941003cc03ae5941003c403ae58c1003bc03ae5841003b4036e5941003ac02ea59c1003a402ea580100900fb8650401c03ae19410050f100cb86504048032618410100bf00b98610403802a618410030e900cb7650403c2e402e5d841001b802a1d8410038802a1d4c10038002a1d4410020750034c0094002ec1b00261d5410020720026000b706800987530400b600cb6540400a900e96500400a700c96540400a500b96500400a300a96500400a1009865604007f00986510400a200d76540400a000c765404007e00a765404007c0097654040000003f0402a6108100d00987450402c0261d0c100000003c1008764504007500875450400690096542040000001f040261cdc1001bc032d8d8100a00a96300402002618cc100600976330401002590dc100000033c100964350407c0210c90101d00743240406c01d0c88101900743200405c0190c88101500643200404c0150c90101100543220403c0150c8010000001bc100b961304000000bf04025945010070043212040000002f0401d9408100000023c1004320404000000af04000027c1 0x11bb0da86380401b90ca86380401340cb95380402730cb65380402660c965380402640a965380402670c7653804012a0cb98280401a10dcb7280401260cb97280401750cb87280401220cb95280402610cb65280402340c965280402320a9652804017f0a865280400f80cb94280401670cb84280401b70a9842804016b0cb74280402310cb642804022907654280400ec0cb932804022b0cb63280401e60c963280401e40a963280401670d863280401650c863280401630a863280401f907653280401fa0a943280401f80d843280401f60c843280401f40a843280401f20c743280401f00a743280401ee09743280401ec08743280401ea09643280401e808643280401e607643280401e407543280401ba0c965180401b80a965180401e10cb63180401b907653180401b7076521804012207632180401b60a432180401b409432180401b208432180401b007432180401b10cb65080401af0cb630804016a0c963080401a507653080400f007632080401a40a432080401a209432080401a0084320804017e074320804017c043210804007300fedc504007100fedc104006f00edcb704006d00edcb504006b00edcb304006900edca704006700edca504006500edca304006300edc9704006100edc93040200372e50100600cba9704010032ea5410000001fc100cba900405803b721c1) (cond (Nat.blt j 3) 0x403a3eb964290402a5edcb32904033db9873290402a1fedcb1904027fedcba1904027dedc9619040377feb9619040375edb9619040277edcb5190402e8ec975190402e6eb975190402e4ba97519040378ba87519040376327b98751904026bedcb419040269edcb319040267edcb219040361eb962190402b2b98521904033db96421904023ffedcb0904023dedcba0904023bedc9609040335feb9609040333edb960904033e2efb987509040233edcb409040231edcb30904022fedcb20904022dedcb109040327fb96109040325eb961090401f00dcb9880402b10fea9880402af0eda9880402ad0fca9880402ab0eca9880402a90dca9880402a70eba9880402a50dba9880402a30cba9880401be0dcb9780402fd0fecb680402fb0fdcb680402f90ecb6580402f70dcb6580402ea0dc96580401b20cb98480402730da98480402710ca984804026f0ba98480401aa0cb97480401f90cb87480402e70dcb6480401a40cb95480401f30cb85480402e10cb65480402b40e965480402b20d965480402b00c965480402ae0a965480401fb0d865480401f90c865480401f70a865480402ab0c765480402a90a7654804016c0cb983804016a0cb97380402a90ecb6380402a70dcb6380402620fc96380402600ec963804023e0dc963804023c0da963804023a0ca96380401bd0dc8638040 0x1013921d6e86c1013891ce1d6586c10109a14e586c1012d1d2594681011ea1258c681011e1d258c681011d95258c681011d20a58c681011c9ca58c681012b509d94681012acc9d9468100fd909d8c681011fe586e82c1010ee1ce582c1011f8ca594281011910de1e58c28101189d258c281011808658c281010c61e584281011e4c9d94281011dc85d9428100dc7fb72ea4100dbffb72a64100db7fb725a4100dafb72a5a4100da7b729da4100fe9087fa61da4100d97fb72d64100d8fb72e964100d87b729d64100ecbfb25d64100ec0cf7b725d64100ebbb6e5d64100eb3b2a5d64100eabeea5d64100ea3aea5d641010f0ccfb721d641010ebb6e1d641010e3b6a1d641010dbaea1d641010d0f97fa61d641010c8f8fb661d641010c0f87ee61d641010b8effae61d64100c8fb729964100c87fb72d24100bffb72e924100bf7b725924100fdffae5924100fd7b6e5924100bdfb721924100bd7b71d524100d9aea5d524100feb6a1d524100fe2ea1d524100fd8e9ee61d524100baffb72ce4100ba7b72e8e4100b9fb7254e4100b97b7214e4100b8fb7194e4100b87b72d0e4100affb7250e4100af7b7150e4100aeffb72ca4100ae7b72e8a4100adfb7258a4100ec7fae58a4100ebfb6e58a4100d90daee61d8a4100ee3ee1d4a4100edbae1d4a4100ed0d96e61d4a4100d8ee61d0a41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x69f2d9681017dd7da1f2d9681017d21f299681017a2a32596810179a9f259681017917ba1f259681014c69f219681014d2a5ed96c1017a2a1ed96c1017995de61ed96c1017921eea56810178a1ee99681016d97821ea59681016fa1d72d2c1016f6a72d9281016eea32d9281016e69f2d9281016da1d6e92c1016d15961d6592c1016a158e1e5952810129fb73ecec10129772bacec10128f72fa8ec10128772398ec1014e661f98ec1011f772794ec10158a93658e810139693618e8101686a72d8e81015fea32d8e81015f65f2d8e81015ee972d8e81015e6572d8e81015de172d8e81015d6932d8e81015ce532d8e81015c6132d8e81015bd532d8e81014aa17258e81014a293258e8101499d3258e81012a693218e81011a4c753a0403e131d4e81013fa1ea58e81013f216a58e81013ea12a58e81013e1d2a58e81013d952a58e81011e5d2a18e81013c94d13961d658ec1013c138e1d258ec1013b91da15258ec1014912fe1e594e810148a12594e8101481d2594e81014a21d72cac10149ea32d8a81012d661eccac101482a6d0ca81014812c61d658ac1012be1d258ac1013c92b61e594a81013c212594a81012a61e590a810129e1e550a81012961e5cca81012c128e1e58ca81012ba1258ca81012b1d258ca81012a95258ca81011ee1e54ca81013991e61e50ca810139a1d72c6c1 0x40621dcae98b0405ffdceba8a0400b35fddcec98a0400b1daec98a0405f9dceb98a0406a35f7dcea98a0406f1eb9fe6b0406efdb9fe6b0406a4d87fe6b0405efedcfb6b0406e9eb9fb6b0406e7eb9fa6b04067c87feb6a0405e7dcaeb6b0405e5dc9eb6b0405e3dc8eb6b0405e1dc7eb6b040631d97eb6b04062fc97eb6b04066ed87eb6b04066cc87eb6b04066aa87eb6b04066866f987eb6b0405b3dc9ea6b0406addb9ea6b040621c97ea6b0405ffb97ea6b0406b5daecb6a0406b3d9ecb6a0406b1a9ecb6a0406afd8ecb6a0406ada8ecb6a0406abd7ecb6a0406a95f197ecb6a040630a87db6b04062e635987db6b0406a3a9dcb6a0406a1a8dcb6a04067f5e298dcb6a04067da7dcb6a04067b62487dcb6a0406795e1a97cb6b040677620a87cb6b0406755fe625987cb6b0405fc87cba6a0405fa621987ba6b040565edcfb5b04066cb87f65b0405b4d97eb5b0405b2c97eb5b04053ddc6eb5b0405aed97ea5b0405acc97ea5b040537dc8e95b040535dcae65b040533dc9e65b040531dc8e65b04052fdc7e65b0405a0b97e65b040634d87e65b040632b87e65b0406305e1987e65b040525dceba5a040523dceb95a04062a87dc95a04062887da95a04062687dc65a04062487db65a040622a87c65b0404e062087cb95a0405fe87ca95a0405fda9cb65a0405fba8cb65a0405f9) (cond (Nat.blt j 7) 0x11ee33c0ca7308043f29d201cafdb8a07b6e9ce410ca8748043f6ea2011f800a969d2d8ec10690fdba780401f660ee88a17d9b5f0edb643904ddd5d4ffc7941b93ed5a4aa4af58ed8a57a488c3f729e012159b6e7996c1e654319041c01d0c42012ede65310904321c8601729531a0401ed3cec47fd7b4a8d3c59d90c5585bfbb6e54e41532961b053b4c2432150a010c8532804b8d50a586c1edb85390419c03f6e1010650fd85480761798ec1005bc5a723f6d6817ce34af3a5508641060061007813e83f6e6201465832960b043a9390e887c16fba9950e412730fdb658046b1bb57503f20ca012af167c8da65a04ec87db698c8241edb63290570a853280571a36032d50a01edb54390552e98e8167647a1f2bf6d6810ca542804982952d8ec1edba969043f6e9601011a83f2a1e012ff1b3003f83f7262014ed00fc98404ec0da86f16a89803f215201353f52bc5e43f721e010fc8748043f21ca0100dc855044c48e49b49e4e9403994d415ea5b8e6532090798c8424127e074210804ddf9950864100fc954043f150a01012fccf46bd5f41d4bf43f25d201eb6543904025950011ae0fc9548055c4dbc025d0cc1234376eb6530907ad94c6410fc9418050654c281749531a0421d04201018b7b73eeac1018afb73ee6c1018a772bb26c10189f72bae6c101897b73ee2c10188f72bae2c1 0x1c8db95a042bfae550e410c9542804db11c85829531a049009e97d89a9881436e0ac00c8722040321c9010075210043f71ca01c7db65a0488fb6d8c64106c3a40c821080401e42a60e8089a90c85a8a903e19c801e33256a56b77f87fa2a50e70ea07232900b65350422c3c0d18000b6545058c98b10d05a10b99a83d0a83ad90c24107543080407757fa1539c5949f4766b0a232101dd02fd4d1ae1f20bf89f9fc5ac19fbb6d95241735243f6d8e010aa626260438eb6320906d8c842410bf6661600e62fc00c865406d950864107b006d54b5ac580b80b93e339af58ecd3ed23b0fdc8480727f6da8100c9842051edb6529051edb650904ca9898be8be14e8325d0a016a166f3bf3713a544210842010c97328043f65d201e5321090765f94ec1006a5485a954d4f8c1c8d7a8303fb262016b03ea0af0b000c87440510c8741805af588801d50081135eb654090559323f6da81edb651907b6d94e413372e952b0fd984804ec003f6e501016c96814c88b07f01c41b82950d8fc0eb84e1ad4bc88f94a18b01c1762452a20ee08c0db819dbb890fd8748053c46f53246e653219059cb994842410a75218047dbb6e9d64128e2c894d00ae08981a04c94b0fa88e18981a94908a9ba17f81acea14887d8321d0201367edb6309053a8c0cba74804ebd0b4ba52a401d4c8010a7532804321cca01))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x1a4c752a0481b91232fb87a953a041e81f003ad0c75328057e0ba85cc781a7e46d880186b0f60e8ea6540904bf5eed6fcbe5b66d72f5ad00651010470c7510805cdcda43f7292011b20fc5642fc0743002673a716b060fcea4ca4187c73b6e90a46692f52e5559c5716e7bf1bb594060a9cbdacc18a40af6d4acc9e9f2592816f41213aa5f82c5d01d41a4aa8a816a06c0018c4041532610b041801d4c42010c95328044a3aa54c641ba8531907ae14c64137506b0feb87807aea586412ed0018795202fc6ea3a05ee061cc3adbf94321610b045a15f4598c9de2752711a50754218044803294ca0154dbd760195ea6e9798ec15ac0cba548059eba96090552a4ca813002340712b213b1a80feb65805eac03aa59c1374061a4384b803fae620163b6336b16b36f372506198bcc182913547f5614ff6b92f13e36bf00a754404031d51013732ab5e10ea06400b6435059e19cba98c824140010c844113a0074212043a4c86582c16532109044d83a4ecc4d0bd6e5798ec1531960b049845c58e43214c6010ca854805486582c1a85b63b0616e98e810c8521804d77185a932a055d2ea798ec100d8a10a586c110039951412f99084241018e08f88d0590032151010be0ca8428059d02fea12d8ec184ba63a04cb83faea2017653f55690ca954806ea7996c100cdbf9950e410ae1201690af0b6 0x112f4fa00b8479499c9acfb41b0042077c7a07b6064ac31d4c2013f13ef441e0221b57f6610af427060cc7dc06f64384be66400af4ff418a21e100eb6510403ad94c100eb955049802a9bc1af8f995e8194bd81bd6b65321906d94842417ae00fdc1c598c18b66b966b3350a51be061161060bc8ac1884cc2981b4da4182762b5872fb2f32f100c7532041ac03214d810ad0c8321805dc0f901b47f85a0da0d8032ea0e010bf2c3841f909e0ea54a810af3803f133f63306b32f12b665062c1d4906542109043210860143363b1b622307d0609c1f84e44ac194d85ffd88c4a8f65a6e373d0bf654e63b044d102261bb45da81d4c8601465849521a0420653bc3ac0e60e700cd4ca44981e4ce5213f33f3374ab0b70ca974807aea58a41eba952904ff1d25886810ca95380431d48601eb621090654ed8ac11c03e2718b8c806a47d81c1fe81c58d818a112c0fe60cd1fc97d83f401d504813401d5088128b0fa32e0706226a272e776202c04946bf995042411f712d503c832104201c7db95a04be42de1254ca814340ae1370b7a95b63b072b6e62810a712e47a32e00ee4c9c1a58b418782f71230f5546210a055f8fb1db98905fc7b0199fc019ce32a7e85ec00c8742043f71d2010c8742805aa4ae4ac4acca63f5ff006532107ad8c86411c4ddcca586c1742961b0448029084201) (cond (Nat.blt j 11) 0x10715230dad42060dc18215394a922107f5791ae00d81fc819a826456e5240761b45600730b7001829061bc0372e94100ecba305595b9428003fae9414a41affea530905fecc85d42c106e1ae00ce51e48f559dacc3cc1938064d5efdf9df9419690a307d06500753220401d4c9010753208042a9eb03ac6a85d419250097431041d57849a49b49bad97a8ec1b65eb3b045ec032590017786ec0f00fdc64804ba7ad8c42415b80601018626b86a44b45b23c77e8ea321090596e8ca81012bc192c7bb2616e97730d2cca0a87428054b0df818c032b46b22f53917d4840752108045f42ed906da4c652a04388032846822c53647acc84241482a1c8601a97b32b04ddc1f1c52501299ea92aaea5d0e411851d38c800c89291ab9ea08994c19f0187252a3b4fea65390599c7ea974390529832a5ca010874218052f90854c2c1087210804043b6a516d427531a045b7a9484241217530a065ee94a810c972180402f5647e548d9bd117a005321305bf1be9be10f90e945e22ac67e00eb65507ad9486414a400ea65707ad4c8641ea53219045493bdcbc1990ddf844163a97b53b065ee94e816614f5012c071402eb47d1ef4f90a40fdca8804ba02a1cca014ad078eb65109069325ce81327510a05ed002e51e97a57a37a15711818b4147e7ad94ca416a042a42c66a4e407d00c9840069321ce81 0x1539c8eb65a07fad8ca414b37695610678d1d4186300feb6504793f98c8641065c94f4aad2bd0b4a7270648c32ac1e62ae37e98c864134cc801cc95ba63a0403a98cc1a6321090723a996812bba65421904067b50473b014d14d819b846a060e14b04c083e018a9c2103159e807391b648bb40954b63b049bb23ae56812b40c04e12a360601ad85ed17ec48052f066c518c18310dca878050da1e94ca81511ef23ae96810dca548049f4037e4be42c7667327a000dc98404bc773ee62812ee00feb970418f1063bdab59ad7acbc4f5bb16a832961b050e88a018283f64be1aa72c3b23b413923f0c85418048fffae54e4152c72813652023f534069ea63109045d818e76eb185ccb851b43729d20174a832a04a8c5b3d8c842417bceb9f63b0404a817014af804b16e9061b46d9929e95dcdc94ffcfbc9e0b94b8c18e706395985784b9c58148d0c5ffd2d4685c8ceac715c1ff1262371a63edfeb853905ee88afa98c86412b716e16b062fd2945b5b8ffaea5a412ba018f48c7d94c864176c1006214bf67d06184182d4ad0f50f63a70e7168f65210905df3ae7d96c100da12a09b0695fb82062f0bb82a1df9db0fb8193726f0fd2ba0b0628060f83902c403671a47ed26b5756e1feb651907fad94a41feb653907fad942410a90717f34bb060b52b52a419b02fbfeb530905bb06d00325d101)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x10ba3667550a986c100021d09017b37e90622883633620e2ba8e63b045066901964063066cbfaa58241ea9f63b048a42ea4ca0101e901988c93921ea4ca811fa22600cf4bd5c0ba954804194193d063007e86e92e87f01a696f04ec062e94c9ea803f72d417bf067a8c908f903cc9829419ec23b065effa550e413a277edcafe9b072b6e568106080c96ea7f9ac1325dcfba5a04006989ba539418b352b0063215046a9de019746f04c633234bf482ff543ba1b05953a8ec100a631304afffa8c4241001a3c6e34bf062b4cb01c87e255298ec17ae00bd837150a01dcfeb5a0773f99681b54e63b0419c0a954219041b1e9c1ac1a02a40538063a91d01a2f2a54a41e6068cdae92d818a453a068c47906907a5de1dd1fe01a39322547b82ac6cd0c01a8c91ce02a0af4ae87e81834653e8187400a8544052bccdcfebaa06ea3996c12019630648f72ffaac14a4602ea54e01fea6109046cc182cea9f65b0650a986c1b8ea94a0407601fa0cba878045f8073806946287a954a0404660fec878051d5da5fa41dc1a83721d2010dc87280549d5c559c19fa062e41867067cd29418731b65294610dc8548043fb29e0138da653219046e81d85fd62f0caeb98a07fad84241072068954cad86c11e30dc84280723ae5281942b61b0652e98e81064adcbea52d4ec10ca9428061ea50a812fc5c0 0x51dc1c8cb01b83c403b2594152eec63219047e5952d8ec13e406ada95318ec16392f8064a95cb3b04ef0198be419c07fb066fc1a2906b0dca638041a3600ca861041ae606aed5ac1dd7b4192d27c065fc1ae4517c58ac1aae56d06a8c01d50981064e0dec81cee0685257e2f200b6323049dde7eea7adac12f300feba405895fb6ea550e4146a78197b2cc824178180184006af4d5ea7f2066d89f0bb58b8b8c8a81840068b41abe06acd58c19315e7060d432a0ca010ea8328043ea0ca01468a8feb6a05e3b322d4fb4f90bd0ab060063f568c32a33ad2773ac37757db85e63b042ec30018bb0e0dcfeb8a07723f9ac1b84e63b043a000655bb065b41ab20087324056f97e01a7b06acc1aa853806498600954350402614c4162000a853406d94c82414ee0ab01f5b50659d4d57adf8419a506ab81aa3533064854ca582c100a953504e2bcfb6543906d950c6413a3652b31b06ea7edac132ba9feb6a072a7adac100feba60403ea55017af0fa5428050b07ecb3109043fb29601a54cb3b040069fc1a745244169818e62357b2065d819e0ba6321905efd3c48c52fc03fb2d412321f00a000eba91054dfb2a586410dca858042001a254b822c1ec5e853a4ec22e069edc893f818ec5644bc25eb03729960100dca84042ed4c03721c2014ef0bb358bfb2a58241534eca6109048c003729501) (cond (Nat.blt j 15) 0x1066e085b22f4060a99e96f0197c5f806cb15f0df403b2a441068c44f418b706ccd78c19b1667067a45804fd8844b80214c8813fa57c0a10e50619038caf98d8f804e0684efc4bc4c00067d418a3064ac1b3c06cc578419af665062cc698356553bdcfe98a04ca05065f05b829c28c193e3e62f82bd42e06180c9004ff1a306ce81b2f5bf066b50a90b10b4cb804fe63e066c8018c84415ab2ed0608d5ec18b1063fc196706ce01b2d5bd066ac6069d418a92a91381a10a253f32d3a200fe96507727f9ac13a90f306957f74a962a0469404f93380feb63804ba0b7f60dc9848043725d20163e5ee067a02a5cca0122a001b2f06c916d0a881a76069a0b883fae5e012e3068d85120061853bc4274b97421904cf43ea5d201062b4298006aa13c09f81a7206990b801a3300eba85041a43f373fae6810638929003fae5010fe983806e60c8641dcfeb6a051b0ae01881b2506be96a8197862e06c8c3e1d0a010f87328058a96a819bc07a3330063205058cac42c13a40a854280436150a012a000a86540403619501064d8feb6a04188b24281d33a654cb3b07b258424152d0fd8728043f61c6012a1ea58681062c83f6a1e01dafeb9a0407ff4a147d0fea878057b00a8dc63a052a98cb2c6c17f3012d01aef06b915d02817d819362a506bb5d5fa5760608819e606588032a58c11c9f81e8d7f9 (cond (Nat.blt j 16) 0x13400a9742805580192807c973cb1b065f2d4e8100eb5350466b397c653a04a915e94ea5f718e81283b65d201ed9fb6b040063f0ac003194d410dc6548041aad4e2d65eb3b043fb662010feda48043fb6a201a8d654a0443b42f22e6a4d952a07657acec1019f8994d8ad94c42410a842080509cc4281001b83e43fa5d2015250019a206dcccacc3793775fa066f9a882328060069ec1a7d5347760629859402cdd819a106dc8ca8de17e419bd6a10638418019ed00532110499418f0064883d4192477c4f4060b818b81e86b067e068a019b426b5f00feca8804706062d0617670628c589dac18a906a945902e99520174ba63a07fa994241fea6519041973321650b05bc8e8c073d54e8c5f6e5f98ec100197706da01b3d5ed066ed606a9418fb123063856ac9069b01925119bc18b91683b73e14a10b23a95b92fc56f2e3dcfba8a04cf16fb6ebf9ac1125061f40181878137065d01b6506ce97a819b866e069a4c981922063d83a56a05901a3f5b82fa062f81ae94c1aa2063e01b3f066c051671666286b61356b4243614ca016251250a8d8ea95a04bdc6e83ccbb3faa58641061ec4d8006ced6d0bd969018ba064a0f069f818f40fc065c02ac60019b9256ccbd4182b5a3062e41927381a7d063cc3ec196f2199d9ec20aa140524063c038c196e06cfcbdc7666066997805896881b3b3b3 0x1066a3b254ca41ba6532905d254c281202a1d020156c5e6064d82d05f80727426061e418f5653ba2b058cae82c12b001791c90197e355a90f55c83bda9819a456c1ff065e108c19a076a0d8742804ae16f57842bc5e419315670ca6548043298ca011cf10dfee994c641653ba1b0578418ab018c6e82c1ba631090418ea5be02e994c241653ba0b056ec18e701be16e0196c3f7065c81b2427500eb6330403ad8d414ef4ee2f31753742a132a42f2662a73fe096c819241e37ec06bdc192a063e8e981b261e50a32b657456e065804016d5bd41971183a02fdce435019838169dded0a0af8abc93b25f8cac130a01cd59d41a39067e7b25d0e417380dc972804ad1dc4ad4ad80732672068d8196a067d9fd819327340fae5d0e41735066f4ac9dbcaccad006ee7f4063c819387ddd1084adcaa02a5c8601b97e32b07f8c8424100fe6350772ff8ec10af97cb32a042cc0ca9db6b046ccbf5ef006e5069dc9c1bb4bb4006d856918cad46c1064fd5fc36a5d201574061d8fac018c84c1ca9621905bd09dc3aa5d20156332dda9eb6b043d81af2064e14902a54b0fdc197facc8641009754704372552010a506dd4193b5231b6064fd497ed8c8641db6321904192d067f42d3fb2c42417260e4952cb1b06a5b2c6c11908dce8ac5ccb2c6c112200c743505af019f2a8dc74a052061fd3bd9472c2c1))))) (cond (Nat.blt j 26) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x40664067e194ec82c144eac1b393ac1f006cc41b33fb653290594eccac10600718819fb0aa5e70e716b723068857a49f1b067f41baf06ea81ba85bd0649c29c197d00fec6507b594ca410fc07e317ad78fb2bedac1066b18e8aa94cb3b0480bc0a974180459c2fc3e83ee9365ce81603ee5cf2cac1417320a042a104201849621a04eb13540067caa5b2cac1070d819ef07e5bb0bb953cb2b040194c9410679cdec1b2937c1e006c841b250728f6d94ca416f42d8c18803b2a12010f084a953a042cea572cac10da941804956b004310005064c82810f0a93cb2b040254c4810da9318040628067a16c0037260010e46e9067a4928b3a1749521a04393f9884241a4d953a0765798ac1018881c23066f01ad6a02a1b9019e25aa23d06aa019e6362066d819be067901afa47b1715b012d33b254c241ec65309042ec1b6e1370667d690196e1b60ec5fe0da874804bd180a87418076a3adac1394e42ec6a8d9594ec86c106ba9d24c828106bc7fac84241a4dc93a0724facac1017dc19b14701666b9066dc1815fc8c819ab0d2ec6532904b0b15f806d9018a8017d5cd419a9434485b5adc1a7b066bde57b46e5a312052c16406fd81ec19b93352e0ec63209042b82bc4affacc8241c95eb3b07253acec1749532a0437250a010874208050a54c281017b019a6555c91955e83dc1bed0726ae 0x419ac064a802d4c0c1185985a01861635677642b007e819a909373068f139dda81aee072a560da97280449b2a54c2411f90678019a8632b30b0402d8c4c106098182a06190e9cea4ea007e367f10db83b1d941a3f069841ca4067e59f59d5f0e1527444899a478c7da5d2ccac10b000ecb330406a07e0072841a3a0e96261261aa762069818a0aec1a344bf068f08b4180fa1f241bc1b81b7006dd8fa59204ec1bee06f9d7f019660ba062067d1a882dc2fd89019ee0641d51448c4fc5801a418383f5081b419bc06690c0a543e002a54c201849531a041bc28819a1003941a3006b55b104dd7e0506fa82d819f022906db1c06589cf81a3c6242b767e0b30bb620067a8180367807b7c3b195201701c7c243e8a0665b7065fc280073c068d81c7b5b707d6681390fd201b495b5019e5ee52068b48981b690680065323058077068c83857f8689ce81a386202b30724b7068d01c79fec653905124193d0b1066cc197b0649c19eb67907c1340ae4356230ea6548058c6c82c100eca6704182c067819c18116c41dd9884cc3dc36a55201066ba95329056b407b118182b683c2a365d2810f312f019bdebc1b81a290b85f5179731068b419b36692c0361d1010d87418058cd05d4c281fecb2190436104201984b21b04006772a067f01a26185123653cb2b0419a3fecb209059818b03b61d201) (cond (Nat.blt j 20) 0x46c40060b1bb01aa0db6530904706a944d19c47d41b064703b46e71f706aad9cc395eb41aa7068cdaf41a291760c6a06a99ddae423e00fc01ba87d05ec7d45f01ec6b4a001a7dfb653090419f4664653cb0b0468806e60609819d0e8ec43941ce706a804bd9b05b07c01aa666e0e0069e9495ea01aa206406f981be45667c5a47653b10b0654f2c2c116d067c05bcb1a11a323b654c2416b1a8d954a04edc69440a84218044f81865001820069f04a59163069d1e06ef95801ce1069e99985982fc66bc4ff7a22c508ed5ab85fc19ec066a8747e20917a63c17b01afdffc1a7b128605882f9d06efc9f81810ccea8ea41ce0069e59945947a41a7f6670b9069cd3f81865237fb63209047e549c3b059ced48a85a451680075312045d806bc7fc6b8072f41a761256621620bbfec9539059069dd413e181a6f06ee54edc42f3a61e54fa77d16c13820183f1a025aa45e819e70669654f2c6c1478631cb0b07ed8c42410dc6328058cc06b67f6301a6a06ed14d9742a069c03fd8f07813d5de01a6e2b300653130418392059878109d4c2813bb17952700a874404ef1a8449c5c84b019bffb3210904c872c2c100fb63505dd05a25f70ca8116600183077006cd01af4974cb3b0418330ec972804ebc186c3b03b101aac1a3f06ea54ac1a650f46311b5069ad8cc2953a802d94cc176c0699819e4 0x41b7c0ad57517f6be6bc1303711350b73ff4aa5c1aa400dca9005ae45d0b507c9b85bdc365cca01fecb539046179153c481764360d9742804594bf8cbd0d86802950dc1a6c063c950acc2c10a697cb54a040170171731067ec0069c80372e901071b81c3d01cb0186c4334ea00a6535048d55a85c45b8ca018af062c55f81ab51aa2364340d97218045069fa5f2e8e81425ba321090508a5f28ca817ed0019a8fecba09065ee8ca81321ba0b04fd45f1fac0660fba653905c95c8c1a65063ec0720061802851d0fac1aba1696a622a06ad14fdf881abc6fc6d294919bc868c1bfe5a00c6c48ac5f41b5ab87941ac1b9bb86fc1a2c092f81a41a19f01a80060fdbfc1abb15bc45a06881ab306ff55fdf841ab96a52290a06929086fb086c01b07901b5bb46f819e910367b1ba001ab206ae846f006ff15f9be859c6841d0707f6418a806ae1a91f801ba406d904d84bc1c84dd0845b9bb10886f508c19e85bf653cb1b07ed94c6411b767800183b101f1606295ef41ba13e46f72273e706abd4e81b6107517a729530a044ac361c82013fc12c6f33fd12d3fe2c18b90bd076067ec0060e01e53009532205ee41b7d3e06f32233e306acc032a59410f513f06aa92653b30b072994c2410da65480481766b31720da9328045effb2cc241122a93cb1b042d0fcc48c36a50a01429531a050a4c4281)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x41c7a3390652a4063881c3a071b0183c3fe3b500dc982041b2d064f50d1c948d81aa50698c19274b4148a1bd437194e0101ddc1c773363fb060e4188a8418bf06fd4395dd4e070dc1c693b206ff418e106cac1b2f06ccc8b8c0ca6538043063064e90c5be81ae47721f51f9235069808b81924fb65109052c0077424183606fe9f062f818c8ac1c743333f827e062f01bf20e27722c1c660769c9fc1bea06ca01b2c06cc0186c97a653a047c875e6064e41935feb63190402d944c11f4fecb519048bc88c8a3ed4c824100fb65504076d060bc1bf36018b727806194fc49dc18b506fac2eddac4070b41be306ca465072201f0065cc8b0076c06c88182e06fc97062d888c03b659c1681c6b32a3ef275062cc1be90b976900dca80041c2a075f49d41be006c98906ae1d987a4036a594110192d064ad65bc06187d4c842413fadbd4ec11fa1ea065b4898000da65307b6994641fed6519048880762060901be83418ac449b4196e26c062a81c22070d0f98df41c6206bb81af66a4066a92e453c1926091f41a3c063c81ab6068b80ba6510905946e82c17616c073e249a018a606ff81d7106080f88de41be4062a09a41ae8062901bb4060da5f298e811421cc420117f064896be94c84241b532109051b91b4196206ab80ba97319065cee86c106aac1a2301cd818767f806ba81aee06bc01af6 0x419a260197852d6296fa00ca93304372a120184a932a0407b2061d01c3807d063f01c2806d99ad8af0af418fa072901c72358add801aa87be4e74e3101fc99725f94ec1dcbfe5b04d01ebc1b6307a2b9063dc1c6f061c41c35063e4ae8a62873d072841aa54e476b5c1ca726c07789acc1cad070941b6b249e14f45622625068626db6e53b04ae9ea81afc22806c881cfe3bd0ba632807a9bd4ec1001d637ab07607084ad418f3071ac186d070c418f52b619891edd2f01b3f739071f41aa14e00086542041c283b6074f9ab81ca806cd01b660c1afe2ca08196c698a41a7e22423d06be0ad9e98023a1de9419b306bdc07a80732b2063c01c6806ff8186a070b818f22b30d885ee92e9d91ab01cf8066c0edc9d4727806fa8196a01e9c1c8ac418ef0719c1bfd061a41c2d063c4ac826207b94b97b34b806cedcd41c79069f52f0f071fc9901dba06cc41b6d4650d1889117e97f819692b306fa5e8c606bd419af066a41afb1481c07a60712b0063b81c66071e01db9061a01c2c063c0ac4e072981b3006ff01c7006ce81b6c36540d2498dcc9ec1ed9193adbf96c14604644b7fe53219057ecac1e801af20669865f7065981be60ca742805d2e94e81a74b53b0419a900ba977041af4018270641be9001aaa066901978532cb0b041af10caa65f714e8122f7a2380777066bc1ae96b901de84) (cond (Nat.blt j 24) 0x6e5c84241066a0361c8601001941964076fc1ba206da01aa2072c8ed41d3006fe1ce03dc1b724a3062e0ee8bc019018207f60da971804a89625d7fd06de41cf9073955de5ecc86810d732180419631ef00d753404035d8d011bb00d874204361d02011b1566465d2c82c11f745f9924c6dd41ee1aa01fedc06de41b3f069e41ca93ac72f543b81b6906aec1af906cc41d270dc9838041bee7f4070981e316a706b8802dcc8415611e774d873a04361cc2010d87318040361cd010ed8738041cea00753000401d4c40153b1b02b60d7521804360c4201076f60e5486812018a37ed7e13a5ca9fb6b04aebb7f2a281343fb5d2017b6d7ec95a07fb2cca411a5954cb3b046ec5dc0241b2c06aa01a66071d801950d416741b506d954bc1cbd53066e076e1efdbec1d2006abc3721ce01778077fc1aa8377073c81bba1e800a8742043b69d2010fda74805ccf6bfb2281ec9fb6b04009f8018a20ab0c1cec7ba2ea173064a01c3a001cb946f001b78341aac065c1d902a41b7206de83081926076cc1b6406d8019be06890b2f17bc47c47947a066881936072d12e419b6001caf071f53c8006dc01b762f727edac100fb65304b8003f995c177173f4ff4e94e7061ec1c3f0a40648c19e762b06d8c18ff070bc21cc86010873208053bd8ad3a13a547b54eb06296e5f94ec1066f8ba41b2a4744714e9 (cond (Nat.blt j 25) 0x4183f4230a01e73390ad06a5b5066078e819d590c17500d8722040361c9010ed872805ca50c281972b10b065cacc2c10d82108041e83fb5ca01060bc1ec5d4bb81f4bbc8a47cc5dcee0025508015e96af0084212040077e828c1ba60768c4d538418f606bf1c30d06b801cf0066981838060f01be068b0cbfc1dd706090182874d962a04e81dbcdf9ab00061802841ba406af81cee06192e9950e411324be063cc183106e9c87ff00da654041d6a070c81bac00ca96705a066ff298c864154da63a0419ab075f01af5545181bb93652b73ec06e075f81d78060d41bfb7f2ea811f6fcb32090419af7676a428b3f5300060e01e5006ed81d6436254ad01c26066e8dcc1b7c066a04ad2dc1ab6073981c96812e019e2075e418ec06bc92076210806ea58864106bd94b5da81ba43ec3223e7069060a0183006d2bf54dcb3a04ea29772ce813a01e20da9528041ac025484c1a92cb1b0450651ed0669dcfd9f036950a010ed542804e87b7f29681001b8706eac1b7106aac1cbb3be074e41c2176112006ded2b018e13e32f906d7ff065c418270620fed87805d36a4a81d8ec95a05ce0d9d9d40065a41a81b6d065e41ba706a9c1cb7063195c419b30d75328041df53b9074d01bfc73c0fb06dd929c18bc3be2f40687fa7f279f06037b1b60040fa06dd418234a6062edfe4684182106df41bf5670 0x17018a70709c1bed06c9c1d377bd06da41c37201db5071f418a306ffc1c77077881df707085c8bb2d50e413f7060dbb1950e412f70dc6528042857bc289cb41a28a7dcb5a05bb81d670679d380a9c38418370e40e30018a4067903983941dbd06fa01b22074c819e84e15ce062882f81dbf0779c036ea141070c402d95041076b8eb01c20071c01d782fe5ea730079cc187a401a24067c8900edba404a77b06fe40372d5813fc43c181b627ae3ad6ebfeb543904ab4eed2901c36a3ad6c1c54eb3b04f8f6bfb1681002f019bb08406fe41bbf06be41d290b5075c578dca41e6c061cce061e5ebc1db44b627d0b7060b42e82e40066e81e320bb06fe01bbe06be01d280b4075c1789ca01e6b061c8d061e019be0b70eda878042d4186d06cecedde9ced5b900066e018780b906fd81bbc06bd81d26429076901c6c0b83a2075b8bd01c660b25e0726079a418701819fa1f4067a01db1066f12d4b00ca857041875076e81db406aec1db8061c5f9c9e41b397a56e23b4067d4fc8406c7bb6bee6c178036a5501431066001e2c3b306b060e82b069000b418187106fc41bb706bc41d214247a7075fc1c67076b002a1c8814ae0da8728043f69ca010eda7280418210ae7bf0af00186e066b82bc1bec06ec81aec073f0ffde8ad950c2410a716006eec186906cb41d7937707184186706f8d3b01921)))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x418ed12484a973a04dbc9910004c44c019a3071ec1f2a07bfc19af075f4197d065b4197b52a7790618c18613e476b00ea965041e626a453a066811cc1e3e064c01c626fe4e8001844b84bc19a107ca01efd066b41d7b1cc9c182147e0718418a1079a42bc4070ec1871065b54a01861dcfea8a07aa7edac10018e8065f90e12804a8ed80063a5c744a9cc81dab46106ebe9d32cec1068a8ba818e6065f01f2307be019a8075d90a401950dc107c90019509c173f552956532065918bcc811dc18e80a806598186a070d018e200ca977043e002a5d08174a973a0433663a200eda8404183e27e064c00063844895075fca941da30688d044193f076841d6f20700973230420e439cf03c11068b01bfc004813470077a508363b25e81064b01928060e83d83fb612011e136a4e8134ac81bf80018bb067ec3f0f075e49fcab836a50201075f019fc24a064e01de4075a001d4c9811220e91c192387da93a043c0025500810095412047b654109041bf17f22ab749321a040062cc3d0700ec984043b21d201064bc1d3f26d0b40b52650e50e672d2ac0e7654b20b043a01bec23e2a2003076b40081dae001c7b060062aca08abdd067bc1a2f075bdbd800ed0799c1c2a06fc01b2a074e90f41db80728040ec242c81c7a06281ff01d206f5075b829cc8601067a4029d8d010e7062880062a43a86 0x11c3fb69e013b82672f9071bc02d8c0c1421b30b041b25a9cb42a0436a48601002905c41bb0062b11c4197e00eb81b0ec85b00069b8db0b858d436108601001fc192c16d16e075e01d7c4eb7a547b0a60959c19aa0618118d1b0197a7b0005b45b01aad074ec1d7d4b14b073b065b4016c16b07d941f3a064067a81db8069b836a1520165da019a70668c8081deb069ac1cb532b5647b3066d4187d3fe061d5e95c6bf066ec1e79071f56f148d2b9ce4196b005a45a87201f63062767066981f38067a01db6069b1c80fc56ad6d55ed585695595590c068981ab24200c1c765a7476067f3fb2582414f96fe001e81b261363ae56810fa06bfc1863071e504432a4ca016fb015f55d1cc01e736a9071dc0164073e819b67b65a1069901866077915fcfac0162064841f3c6dd80197f07cc419e1076bc1a27069941cf3070061bc3b2152010700ec8728043b21ce0100dc8720419fb068fc1dbf6f55aa06a9cfd419f900ec954043cc3b150a010f00c032a5881068b8183c579001b41c25095e07579067cc006c06bc81c6c077f8183600eca9706ea7d8ec1fba9609043aa4ca016eb001c615750679ea5b2c2c16be6e90019418f113207cb01f21066c41d7f2c1f2e311a5ce81bb7076cc1db1068ccbcc19a5063bc363a32b060952885071941809079b41844b82cc1971374061d41c3f13e) (cond (Nat.blt j 29) 0x53841dfe150beea584241073c5d80647b85ca63a040075e41a350639588001e2067f96ec1a2e07489e9018675e35b784ca63a0772bedac1006fd1992a801be068a818ee5ff07bc1195ca800ed1bd067e419eb07f061c97f919001bb1bc1060c19f807e07ac403f72141066e418f37a9006e4400da876041d7307c9c18ab528da7eb6b0419d0d4006ad43a4036a1d0107c981fb507889ca7b69d524106fa50c803729c0106ef29d72d2c1001ab00e41b1065c019c1dbe076f01af207680480707ec41dfe077981bec068c01a2e06ef81bbc5f4073916b3aea59241067b41a2577bfeb6549041ca606fe01bb8653b40b041abf659d8fc05a419b976a56d0ec1219530a04006aa82f86ac6b01aec076d01db807890e007543504e06fccb077bca483f4187d4fa06fac85d0c281072f0590182807b91912a5019e83eb063b21f6a5281072d464a832b066d48650c2815aa718ca81a9cb32a0771becec12b2002d868c1c7c070a0f654b32b041b3372844f4001a206b881dfa066f95f178d600193f1a01a106b841df906a854095ed78ddfd788007be4193e17f0b206a801da800654330402d90c4106f985d81e280032101041da7076a401d8c881066e019ae00b654305952e8ec1061b13a4ff002e551c106ee418bd064e51843e41abb066dc18bb07294193346362328906af58eae5084241 0x177eea586410649802285fe06d94192b0649457f4ba9f65b0402260650698d8801b2707ae42981f6106162106dc6a52d8ec106ca18841ae206ba81a72075987f8563e5fb06d881eea064a3d950864100feca504381fbc1b6c5f477fd8ea94a05f078edf941ae5624001d70068a02f17952e018a777d78022013313206bfc1b235fc06af418c7e41f2f06ee7fb2e86412ba1b30c1cae06e99de9deddf01b684b6953ba1b042e401fd0601f67e05ff06b801e36099c0193c06d998ad99418b7075b018b50628c01fc06bfd806d9c1abdd8eb94a042da50ae86c15ff6330c94208059a81b36a654209046007e07dc4a84a41afa5f306ad01e9ea41abc068d17c41af807aa81db0069901d381f000feb63047064cfb23edac15b9629141d28074901bae2b000eba67046a363a99681152a81e2c76f06ad81b7a0ec842805ed401f11f2401ab6dcfb65a056d01f2106bcd7b01aad0737a2068b57a81af107a8c1c07a41f2b18b0c18ed1a4d8eb64a046078a1298f76b3001ee121341aef07a8479c1cfb5e4627061d10e0b071ddda86892942a4012006d401a2a4579c1aee07a81243373a632ba1b053981efd064a41c77073a41cff4f700fba9504a1763ad968117e0639fb7ed9681064901cf65bf54dc63a050c85e4186e0079c7a01a245e106ba01e7a06707c8ae98c824106ba57886fc03615101)) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x11690fb3e6001b6926b07e95bd01dad3b77ae06eb6ea54864157b0a413c0ec9528041d7595ca63a042a4007ef49985e54064e41f790a50ee0729c1d7907e8479d6d96dc1b690ac0b6063a8186f066b4706e8c0255088172966006a9019a8075c81a20237143c129cdf8cd9ca50c681729541a04f99952cc6c10748c02340f11b7001b3f26017306d8d4f0e064cc1f7307f0e8072841d730a60b007bd48e5d9dba5bd9ba96c01fe457a141d6d67e1362320c1d2b071fc8cc3c0197b1b606e853632cb0b056e81e07c47c001710e94a0069a47ac7ca54acc6c11f3073f88d0006cec5bc1fb323c23d064bc1b3f0638018650668d4e03901c7d075bc1f771bd5ac07db41c81f6f00eba95048d1d89b941efe064f989c1f4193847d069c0032a55010ca6528041a64634063d402d949411ec06de402d8c8414ef07247a12c54ca63a06953acec15f9dcfea5a04023306cd83a88b01e428c1ee807ec41aa0069c01a6c0b3075d01e01dd8b58b96e01b3406f80282707b98192007662b06706be1d00feb670418214c1d6525a941ce106ded9e81aed0768418b85f600dc9540460bc081a26063b41b2c063b9a8c1a36019b80372958187a542a07b6950e41001be9081d3966a539069fc006bc17bc1a2006f9818e70778818e867d068c0006cb58981ae706bbc1a67625624069146f83663068c57b818b0 0x51af657acac100e2ad30b069b11289066808817f96f418ad00dca82041a69076e418b67ec5a776006bb41bad067c419290dc982806a372568152d10336d908424112106f91d8c0246ec1a65281bb506fa41be507227f074b401ba201c24061e8f8c1d685b927e0a954280401428740052a427d00406e9800c1ba10f90022a11240041b306dfc28a007bb41eb5072f41cb906bfc1e690a1bc286d0a1e81ee906fac1eb107aa41cb367b73a00a8724041abc06bd01d76074f83c867677fc0a8210804706fec00e308006dec6bc3b060a1f0287a07ba41eb10542108041afa07590286a0a1a0287707b901be607ab01ea807a901cae079a9cfd9d81af806ae01af0072981d72074e81ca4076b994ed06c1125072c5fdfb6a59241631b40b04ec41bf7001b761aa2770bd0e707cb01b7a27012e06577e5a7065a979dc848068d0032a154106add0dc7946f55ec19bb06ddc1bb70a1a96b55c01963073ec1d73062802e57c56841bb34b9226954c63b05953acec1dafe65a0418f6bb2568167f636271c54e63b046d4006dbc1fea2701a3068bc2d83801f2526979dddbe001d8c9811f80f7072c01da26f8725065881fa22275bf0ae1f92818790065425043b4193b0628194ac86c1073c81ba2074c10b834af076c0406ec169e5532cac113f069dc9845e8f9c8b85ec9801aa123f23e009ad95bb4e9) (cond (Nat.blt j 33) 0x400a42fe00c8198c00a2068b400a1daeb98a0402fcdc8fb6b04007d4bc00be01e58a00074061cc007a073c400762f566500bd01d419e700bcc3c002f2063f0006e7f80088c1dbb001b018a6001b03b615201001a9ba000695e6001be9064dc006fa1ff0006f9ddc8006b00dca8704006968006833a00283a5e000181ab40060061c4006efc029d4d01001887bdf6c1bbd74af87c4afc1a7d07e853069ec1f7f0638c19b162e069b52061904f41d635be101f73066ac18f0060b9f9428b2767064ac1bbf7744b62b9063e4ae83b29d201654b10b04906bfc1db9067dd6c81a215385394ff5a51c182052553d53c01f1ec71a2bb1ee2bc07df8f061844e81d605bb06e063801a6a62b066b90069e1f8c907cf01f3606ef12ccad91f418f62b77fa1eb341db61c25375380c1b6c4a15b15ba06ba018fe001ff9066fc19f56b41c1be506480000dca42041b6706e8765bacac1067f01beaa7dc95a0418fc0079966542b51e82b607de0a069c89060ec1a1ef4307cd81bb64ad063c07941db02b02b1134074e96d418ba0699189419a80a0dc1ffa067f1abc1be0063ee9f719681067bd6a94c14c4400acd4401bb25e37ba062edcf01bf4007521205db00481a7006ec102b11e4066902833067d95e81a6e07cc81f3007cb1f901bb2a84cb3b052a11c818eb7ef1e01bb654b21b041daa43747543b7e3 (cond (Nat.blt j 34) 0x1067f4d8dd801c2d06adcd9419c0101f3e00307ddc008284008f06a00306e00206900306eb00081dbd0022818400c286f069e41a571018a960008287a00706606e9d578217e5a006f077581bf706dcd7067c4018506e99d06dd81fba070e81ea4334066b1ccc28370c2065fc1b747a3069897073f00141b7507ee41c3973207a8c1fed06e95c07cac197d7ae06ce5a078a5ebc18f407ca40071a81db4076b1900364008180007fdc1dc1b713c60c6fd6c4c07d06dbc1d41ac1d01981f7507ebc9a41c3507084183206fcc1e7f72e069efae1cca4155cf80101d41b6f07c941ff506e06bbc1ff30c206407ecc1c33079f4cb5cb01d81a3706db41af9076b5ea01978001d0c07fd01b41b6a06a069067a10cc5d41bee0660018420732c1ff306c06da41b6d06df4286f0a1841a6b068d4372a063070c41fe307ec43c818860679c007fc81ac1c81b6806e07db01b7c079c0a06db01fe4173729070c0292307f881f70067f01bc1b6a1c6e81803c465750a1801a6a068bbb7ee628184dc63a041ee00600ed84280617718e81063b819e2155001fed06d06d9c507efc5b9c901c2b07dac1a81b6500dca72046d1a0a3f419f616c721781941b627d7ec8f65b041fbb06707d941b75079a41be506fac19bf1374818eb0789e5872c2c1068981e660029c69803265ad00285ddc03246ba00c8f72bee2c1 0x10020d56419a0003281a6400307fdc00829690024c1c710021def4008a06ee4009807700224010f706e4011007d0044c1b001028fc0090a100907c9c03052c28019af079061c41ffe00f4c81ca50b09ff82d81fe9071a41c6576236506eb41ab936706900324b14748e0a10bb07c078b8186f07ff01a3407774a852a041de7))))))

theorem ok : empty (outer blk 35 700 36 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 35 700 36 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v873 : CC8.value h 873 = h 3 6 9 := CC8.value_turn h 3 6 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1724 : CC8.value h 1724 = h 6 11 12 := CC8.value_turn h 6 11 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert h678
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert h789
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724, v1400]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724]
      cases h 6 11 12 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> cases h 3 6 9 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v873]
      cases h 5 6 9 <;> cases h 3 6 9 <;> decide
  · intro a b c d e ab bc cd de hx
    exact hc (Or.inl ⟨a, b, c, d, e, ab, bc, cd, de, hx.1, hx.2.1, hx.2.2⟩)
  · intro a b c d e f ab bc cd de ef hx
    exact hc (Or.inr (Or.inl ⟨a, b, c, d, e, f, ab, bc, cd, de, ef, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩))
  · intro a b x y u v ax xy yb au uv vb hx
    exact hc (Or.inr (Or.inr (Or.inl
      ⟨a, b, x, y, u, v, ax, xy, yb, au, uv, vb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
  · intro a b x u v w ax xb au uv vw wb hx
    exact hc (Or.inr (Or.inr (Or.inr
      ⟨a, b, x, u, v, w, ax, xb, au, uv, vw, wb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))

end OMACombCase1


namespace OMACombCase2


/-!
# A packet case by compact linear resolution

We assume a packet table on sixteen labels with the fixed values listed in `pins`,
and that the table has no cup-cap witness. These assumptions give a set of clauses
over the variables `turn a b c` (the value `h a b c`): the packet stripes, no positive
five-chain, no negative six-chain, no (4,4) witness, no (3,5) witness, and the pins.

Every clause is named by a 28-bit code and rebuilt by `premise`; `premise_sat` proves
it once for all codes. Clauses are pairs of bit masks. The certificate is a stream of
references: each derived clause is the linear resolvent of the clauses it names, and is
computed by the kernel, not stored. Derived clauses live in a binary trie. The last
derived clause must be empty.
-/

namespace CC8

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def turn (a b c : P) : Nat := 256*a.val + 16*b.val + c.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool := g (digit (n/256)) (digit (n/16)) (digit n)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def pins : List Clause :=
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,true)],[(564,true)],[(1724,false),(1400,false)],[(1724,true)],[(1385,false),(873,false)],[(1385,true)]]

def premise (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 262144

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner f t s'
            | some c => inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise (Nat.land s' 268435455))
              inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner F t (blk j)
       cond (Nat.beq t'.n 0) (outer blk NB F f (j + 1) t') (outer blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) :
    ∀ f t s, St.ok g t → St.ok g (inner f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8

namespace CC8

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x4013200eb96104013000db96104012e00ba96704012c00ba96204012a00ba9600401c03ae194100513100cb865040440326184100f12200b98610403402a6184100312900cb7650403c3f002e5d841002d80321d84100700b985504012000c87510400d50025800fc07a0098755040081d400c1d800d70020ab003d81d00261d4c1003d4032d9501003c003659501003b803659481003b002e59401003a802a59501003a002619581003980261944100290035d950100288029d950100280025d9501002d802e59141002d002e590c1002f0021d51c1002e8021d50c1002d802595181002d002595081001c801d9518101a00fb9350406003ae4d4101600eb93304050032e4c4101200ba9370404002ea4c8100e00b9831040000001f040261cdc100c00eb63504007c00d963504007a00c963504007800c963304007606f00b963504008d001cc1b002e58cc1001c402a58d41001bc02a58cc100000003c1008763304014025d4dc100400b65310400840019419802594d010018c02594c410000000bc1007653604048032e498101500b96270404c02e588c10180096327040580258c9410140096323040400250c80100e0054320040000007f04032e450100f00cb614040000006f0402e585410060096313040000008f04010c848100000033c100000bf04000000af04000027c1 (cond (Nat.blt j 2) 0x4017c0ca86580402670cb98480401290ba98480402630cb97480401610cb874804023f0cb954804013d0cb854804026b0cb65480402660d965480402640c965480402620a965480401660d865480401640c865480401620a8654804022d0dcb92804022b0cb98280402290cb97280401270cb87280402250cb95280401230cb85280402310cb652804022c0d9652804022a0c965280402280a9652804012c0d865280402270cb64280401e207654280401fd0d843280401fb08743280401f90a643280401f708643280401f507643280401f307543280400e70cb87180401f50cb65180401f00a965180401ae07654180401bf0cb92180401ed0cb62180401e809652180401a607652180401e10a432180401bf08432180401bd07432180401bb06432180401b905432180400ad0cb87080401b507432080401b305432080401b104321080407003fb714101a00fedc30406003fb704101600edcb70405003b72d4101200edcb30404003b7294100e00edc9704017500ecb9404017300ecb9004017100dcb9404016f00dcb9004016d00cba95040000005f0403b72141001a0032ea1c100198032ea14100800da98204018032a610100400ba982040000003f0402ea60010018c032e1c010039802e61d410059c0372d88100594032e9941004e003ee5941004d803ae5941004d003ae58c1 0x1008d3fb72c641008cbb72e8641008c3b72cc641008bbb718c64100cbffad8c64100cb7b6d8c64100df7b658c64100defb258c64100de4dcbee58c64100ddcdc3ae58c64100dd7aa58c64100dceea58c64100c98bca61d8c64100dc8bc261d4c64100d9ae590c641007dbb7248641009c6e614864100da8ba261d4864100cfae590864100bbbee4c864100bb3ae4c8641009aae60c864100cf4cdae58c864100bdae54c864100bd6d94c86410078bfb72c24100783b72e8241006fbb72cc24100afffad8c24100cbfb658c24100cb7b258c24100cacc93ee58c24100ca4c8bae58c24100c9eea58c24100bfae590c241006bbb72c824100c90a8a61d4824100be2e590824100aa3ee4c824100a9bae4c824100be4bcae58c82410068bb72c424100bbae5904241007ee61504241009f3ee4c4241009ebae4c424100bb4b9ae58c4241009b261c8424100b8ae5884241007be61484241009c2e4c84241009fd94c8424100ad43b2e620100acc372e6201005d43faa6201005cc3b6a6201005c43b2a6201005bc372a6201005b43aea6201005ac32ea620100a94372e5e0100acc3fb2da0100ac43f72da0100abc3b2d960100ab4372d960100aa03f65960100a983b25960100a903725960100a883aa5960100a8036a59601009f832a59601006883b6196010068037219601005f836a19601)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1012f10ebee61d641012e90e3ae61d64100d83b72e924100cfbb721924100cf3b71d924100cebb721524100ce3b71d5241012bbae1d5241012b10ab661d5241012a90a2e61d524100cc3fb72ce4100cbbb72e8e4100cb3b72a4e4100eb3aea5ce4100ca3fb718e4100c9bb7298e41011e7fb258e41011dcc8bb7258e41011d51bbfae58e41011cd1b3b6e58e41011c7faa58e41011bfb6a58e41011b7b2a58e41011afeea58e41011a7aea58e410119f6ea58e4100bc3b7218e4100dbfb25d8e4100db7ae5d8e4100daeea5d8e4100fcbae1d8e4100fc0ef2e61d8e4100f9bfb2d4e4100f90b8bb72d4e4100fc0b83b7254e4100afbb7214e4100af3b71d4e4100cf6ea5d4e41010c3ae1d4e41010bb2a1d4e41010b2ea1d4e41010a8ea2e61d4e4100f87fad94e4100effb6d94e4100ef7fa994e4100aabb72d0e4100dfae61d0e4100fd3ee590e4100fcbae590e4100bf766190e4100beee6190e4100ea0dd261d90e4100be7a6150e4100bdee6150e4100fc0dba61d50e41009dbfb72ca41009d3b72e8a4100df0da2e61d8a4100fa0d9ae61d4a4100d92e61d0a4100f90d8a61d50a41009abb72cca4100daffad8ca4100eeffa58ca4100ee7b658ca4100edff258ca4100ed7b258ca4100ecceb3ee58ca4100ec4eabae58ca4100ebeea58ca4100d88cba61d8ca4100eb8cb261d4ca41 0x10138e192e8ec1017a6a5ad0ec1017a95a21d650ec10179658facac1016f2e5b8cac10178658f2cac10178e1f2d8a8101786172d8a81016ed6d258ee8ac1016e56ca58ee4ac1014e261eccac1016e21d6ccac1016b2592ccac1016aa5ae8ca81016b596d0ca81014ba1d258ac1015814b21da4cac1016b14aa1d64cac1014a21d24cac1012b61524cac1016914921e594a810168a12594a8101681d2594a81013fa1e590a81013f21e550a81015dd3ea1e50ca81015d51fe1650ca81015e1d6190a81015d9d618ca81015bd5d1d610ca81015be58f2c6c1015b559a58ee86c1013da4cae86c1013aa61ecc6c1015aa1d6cc6c1014fa592cc6c1014f258acc6c1013b24cacc6c1014fd4e258ec86c1012fa1d2586c1012f21d24c6c1011861524c6c1012e21ca4c6c1010f614a4c6c1012d21d2486c1010e6152486c1014c212594681014b9ca594681014b10a594681012aa1e590681012a21e5886810129a1e548681012921e4c86810138909d94681013fe58f2c2c1013f53da58ee82c10129a4cae82c1012924c6e82c1011e261ecc2c1012824c6cc2c1013b2592c82c1013c53aa58ec82c1011c261ec42c10139a592c42c1013ad39258ec42c1011d24cac42c100fbe1524c2c10139919a1e594281011921e5482810118a1e4c428100dabfb72ea41011c90fbee61da41012f90f3b661d641) (cond (Nat.blt j 6) 0x69f72da8101bfdac21f72da8101bf5896a5f2dac101bedab2a1f2dac101be5aa99da61f2dac101aa21f2e9a8101a999ca61ee9ac1015eb723ad6c1015e371fad6c1017e765fad6c1015d3723996c101baae1f996c101b995c373a5968101b936ba5968101b8b2ba5968101b8363a59681017936ba1968101af98f261f6d6c101af18ea61f596c101aea1f71968101ae21f6d968101ad2a365968101acb1f65968101ac29f65968101ab9ac21f659681016ca9f61968101ab6a72d968101aaea32d968101aa69f2d968101a9da9a1f2d968101a921f29968101a82a3259681019fa9f259681019f19fa1f259681016829f219681019eaa1ed96c1019e17da61ed96c1019da1ee99681019c99d21ea59681019ca1d72d2c101985d72e5281019bea32d9281019b6572d9281019ae172d9281019a21d6e92c1019997921d6592c10198978a1e595281017b7adbf8ec1017af6dbf8ec1018ed8d2e5bf8ec101393b73ecec1018dfa5becec1018d725becec101787adbe8ec1012f372bacec1012eb727acec1012e3723acec1016e76dbacec1018a765bacec10189f25bacec101896a5bacec1016fb657acec1012b372fa8ec1017ff65ba8ec1017f725ba8ec1017ed7d2e5ba8ec1017e65b72ce81017dea5b2cec1016aa1db2cec1017da1d72cec10169a1dae8ec1017ca1d6e8ec10179a592e8ec1 0x43f71d2014b000653230578dabd38d1d4cd52ac1a15098c6c12621c32a1d201603f729201585b029d4ca014cedcfa4c752a0429084201005d05b8df1801a9c1803ef236e5681c8db65a07ae550e411a40c954280799508641654e32b0418bf8c842410039dd9802e4c8c123240d916c94b94858c2c1ea32109050858c2c10c852180429d486010754218044e08c03f729e0156bcadb98a0616e8ca810ca854804cbaa16ccac14fd0cba878043faea20113d365002e1acc3f7262013351310fdc878058d15a03fb262016272ef4fb5ff33700db986043f6e620100fdb940403f6e10136b2ff1314ff5b1eb6543904fb05f0ed81a81c81d8c860100c8654043f61ca010fd87480432150a011e93bdb65421907acc842410742108040626edcfebb040624edcfbab040622dcbedab040620dcecbaa0405feedcfb9b0405fcdcaeb9b040763daecb9a040079edfc98a0400775f6dcec98a040075daec98a0405f2dceb98a0405fd5f0dcea98a0406f86e4987fe6b0405ecedcfb6b0406f46e0987fb6b0405e8dcaeb6b0405e6dc8eb6b0405e4dc7eb6b040663d97eb6b040661c97eb6b0406e8d87eb6b0406e6c87eb6b0406e46b0987eb6b040639c97ea6b04072fd8ecb6a04072dd7ecb6a04072b6bc87ecb6a0406baa87db6b0406b86a4987db6b040725a9dcb6a040723a8dcb6a040721))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x54881981ac1c84981cc01690b33e71e30b46355af6b33eb39e9d1f51c4edc7ecebc182e6a96a30f77a15634652b51d9526431a07ae50c6412e327500c87220431d4ca010fdc72804eb001630ad3e11bd0ae63f3a52af0f123d52f7ab62f5ab0a00bb07f0a30a21bb2e10a5eb94309042948590c2815e10c96218043218860186a932a04a8aa1accac13b13af0a55b557f3e9004f0294298ee86d829d8a1689a98ef82a1ab8b67e672103a91b0fd86f10d02bad94842410634770c752180418c5f801397e9060a81e828cedd7ad26371b30a447d435063546321a04325906010853218041d5042013f7416320a043215060152d2a3004c81f0ec1790b6306321ac07d0e23f240e346c9bb838184b042e4e6309f8a80190a0752108042a9cea64219041d5082010a7542804291098c42811a553306f2ed0705f30ca85280616e99281ba8543905af81c55b1b004a41cce9d6ec01d950416261a20736281841a80b64240c96428048853cc3fad960177d07e06000495ed5c812f4f06f3a317f0700b55b70766bd0bf0b30783f342b43707b4c1f1952ccac117c07d06607c0a81f457c0048d2ed88c1b4e845f41b96d4b0c8742804b00754220430af3bb1a10c76328041c42f007af0ff5a706937d5b117906a0af00c874405ce8032150010fdc548044b003aa59c1ea65439045f1ab94f00321d081 0x1061d418296e36e5131062d8498f0735fb683bc4dd40a63218041cc014c84816f33091710db709dc3802b13e42bc18e9d72cec13de00784186012d47306f5f776f23b2e32e543f4f74330dc9748043ed96cc86810bc1e119b949ce996ccac118329952014a74370feca88057e91900060e9dcd0ed1bc4b19859cd9bc9bd1ad98d42bf2bd42d4f15fd0f6467749321a044882a1d06014a5006e04a8490199ff018a9076421805ad41a99948a4280f0a35c89d3110dd2cc36b91d1bf73fae28100e9ce856bc2880006321205afc186c0863218057a05809358b83721c601c86eb3b04e8802e4c841feb3209041ecde8ad90817c2ea590a416252311311c01ac060b83e1a5e26be6e26ee00b63230569d3bd3acb9cb953844e43fae620163c2244b64e20fec878043721d2015ea4ee62022c12c0dca878072bae62810feca78047f69d32cec10da75480429d502010a7541804036a1d01daeb98a043fb69201a4dc83a046c8eb65a043721520133f548320a0402e484c118f01aead95042413029d0420131d20c8681c83eb2b0400608daa5ad5bf128d1850b4ec47cd1ac1d4c86010e40065325052dd2c575e91f50b10f500a8742047a03729d201005b9da42e0fb18807a02e463ee0fc4283bc1ee66e0bf4741280e17003215081654b21b041c45f036ae0befeb2109049ec016a0b43e85fc0bb1e4) (cond (Nat.blt j 10) 0x152e2645665f616e0683c6dc4f4d0b332e2b80bc207c373fa62816869002a15081dcaf98b072a3acec10dca548043b5d2a0ca8126e1b32f80640018e97f15f11636b50b20bf0aa56b064c85eb3b042a18ca011b00a85328072a3adac17d007066d062ec18402340e71a0dcfeb9a041f9a942b0c855946ac6b00232060b5fe1ef403aea1417315377ba7e90a90e417d6771311a70a85428044bc68d4a07a803b219410743108041f818bb1950e413b936b3a7ecb310904b3c7061dcfeb6a0773faea81a8dc65a0599cc9d9fcab76bfae6810fda8780402f42f627c061008956f56076320805c905d5ef165c1f0186872217063a1b207b4766a007d6199912c5ec01d509010f537dba9543904309d07d07e27a57c61a37a0168d864de402201ae16c2ee27807c07b6c18a45a25cbc01d8c4201377c8ea95a06ea4c4241b6421090437214a010eb3bb007e96c9be85adec81c46a19d87358c11b18f1eeae9950e4116513a0f606c06a2e7255218ca8127017107e074fb321090723a9968107144187c2e6ea6fb3b058b4000a7544043985a83c029d08601065748632a0418801f06f01617a800b654505952e8ec1066060c9bb04e818765724a862417c06546066a0dc8728058bdefeb3219043a42f84b42fc4364ec9643906ea590e412621419819400bd642b31b07facc4241018f89a85a818001e5 0x4ea56ad98d09cff470feb8780441ea2271b91a01a26b446e0b4ec85439041f8b4ff761ee8c68174032b12263f3f7063bdea569d08ce959dc18f36f77ab17b2231e91e81ec87ba32a04fe93f04c081051878c701d12206606832912063d3f73f53a3627675063c42f43e5bd5dc4485ea44f111b43f922273512f0032103048807907951e07182a148601c85e32b06172cca811bedcbfe3b0406e51b43230fa060f4bc43f41e8701bb818a6060d93d120619952e8ca8195ba32a0515240cb541805ca65528c6c14406bf1e4529ba8e65b05bd18dcafe9b0403fa59410018bd7772f90f05753f13735f76656e577912c6bf7e34fb16b1ba3f316d1b71ae67f16973d43973f401a8b9c86bb00dba95046a436ea1e010f100ba857041b72b6e5681eba54390432950a01001826dcbfeab041835fea3109053d254a8c6c1b8ea95a040063f49b4480a31ae403f72d412ec734624176062c1da9db1ac9ed93b8a1fadcfb98a054ad3a418b56375e94eb5675ff3250b61653b718ee45f4413d1ac1e11a956feb85439044e8c73042a13efe931090401733b81e16f41a41a11a7b85e32b0401f62e61f4060805b05b53982c5bb94b89d0ba05d3f9950e417f92b51f76a71761710f6243dc02646f62f84e20bd00dc984040262063c82e97e85b1d883d46b86cfed950e41b6543190418267f82261f607175c)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x1421530b042a1d0a010d87428044d821c842012f92f54e31605a373957513fa65b31b04bf15b02a996e8c6810aa00be0dc95d8990da97a0ae03725ca012bb0dc984804193a7f412c009864104f8d9bdfd479c8d9fa47a04a049c4b42a190a0146c0a9642804197909cc55b4d9c3ecbdcbd5ca559402f223e3f057a1372f00da8728042a1c820100a8722076bfb22812e40fda72805abe9f725681654b30b07b2550e41729540a040064b1f9858029429dcd0da1da81f04e03f1a568412e070e62291bb1b833898421090458c37210a011611210f23ad92810ea43d3ed0fc53772701aa3fad90e412217b500b88196156273e36272e22e245a13167064e4e90de03dc7f6552ccac142d1b1221fa32109047e4cc01872578cac113b5310dc9548044e5c814f03e6a56ccac100ca9630432a5520100193967242a0e31f512b0ef0019382d4e41b43b44c9cd41d81e1c95e85ef44c59c4019484411dbe84084f44f90a03847cc4a43b4067b62bfeb6219047c8784197122f3fe00ad54d4cd418f97b37b52211a71a842f3250b41311300f0064e43b14f58dd0b432a54a011a80b84740ba1a9142dc2be54acc6c10ed0018f67b07b26726205244aa43c43a3ba1ee42042a22b1bd1a442c1a6954ba3b052b723ae56814700b60018c38c3fc4a01b01b8cbdbedddc49c18f37ad7af16212667b62d 0x5ebcd008ad8901885bded8dd18802a5d06010a97428046ed05d8c281427630a04dc802a1d1010a84208042a1042014e5849621a0402d9494137ad88424123e0019210fd00ba6520598007ff067c5fed1a519dea432a5d2011615e45e01ae7ac63e0fa00da4ff418617f97fd1fc2b57afec97439041c84ecb321904afd19518c8dde94a13e0076422052f17c847a86803f91f82884bb303fae5e01063f3ad948641b65e32b048c89ef71bf8ec10be0dc654805972cca8100fc9fc87c5160021d09010617c180cec18c689495795dec4d17a5dfd6bc3b41943b807a03360c184033b2a70743b5429065fc18391715b93ad62b1702fb17c0642383ef5c377f335974b32b05f0019e93393ab2a53b342716e2367ed066fcfb56dd8a4be45e818c19b4ec9321905291ac95720590c018e631de8ceaa5accac1152a51b61f2cca811796f86a617a1d6c0899dd1886cc2c15bd749621a045e45f0cc802307e7066e4f9c51775ad7714315bb6a31783315c2a1c86014a800752120594acc6c1005c929421d08201210445a14553d8032d2792ed16e1e057f0bd433fea3219041d4c420165ba32a0592e8ca810ba47fc9eb64a05008742180437250a014f00019b53257b9066acee4dfd68c9c4ddd7d4b94598f41167f006531305bb00194c0c13f13fb1b608642080421908601749642a051e1094c4281) (cond (Nat.blt j 14) 0x14018b252a476067f18c818600dc87080721ba52c16403a50d4109b2a0238009cdb2383018ae5265d862e7f66b6464060e019ea6e8063e94990c2815f121dcfae548641b95e32b054a482ad1c9f4cd4bd88e403fa4d4113916286cb32a048d42a188601eca8649040068dd899fb89ad32301018a64fe6ae6e0063c88bc7cc7b48ccbcc8d14929d72d2c10a752080404119c19ed6237eb6bd063bc18f525fdddd589d7d45952f5197faa59241062c018f0061d8d917914c1498183065ba40a0650ee82c10a9c86ea4b069390c281fea32090403a90dc1001a317e3ba932190478d8e12e13e018a86a2a96cb4b05fa46898acce418271fb1bfc86eb4b053f003ad0d41feb431907fad0c2411bc260071277575267017d1ef0193442c43667c5e64ec7e8061d12c803a5068d419a02382f17eb067a418a51e10be3ff3f76ff1c2881ac6061e4bd85e4196b064f45ecf8c7f019306736ab17507b1760d85428045ec5f0036195017e1d8feb6a043f61c60152d17647f7f742517a17b001a303a02ec3fa067ec1a53a93b1be81f51b91e003b259415fd767067f0fc4192d7372a92327e51cbc05cc9f0bd81965064dc5d592f72f81f64a107621080419292acec96219045b69f7196811737ba47a7f274a962a045d03f69d201001a293790a407722c2e57bf060b50b511ba62b3613393d30819227bb 0x17307b07018306740fed98807b6590e4146e0fed87804193f360060d4923a2f52b617acec17b4131a86cb3b05c35b0da8528069f614a812a30feda78040069f99b4183300fecb5059f8eb0187a726064e12c1cc95a8ce4182efecb3290415084201864cb3b05ead5ec0069e4ab41d9c899a12b0193a064d01830068d1fd8c063891b09c8b57628187626a1c9c457a2522544e0e66c27f060f08808c48d49d49d91a8233a56657c33526b22f001821528641a054a18c6815a7268231001a752a946826e0c9b44062f8182c063c9506606d00e9433041a01b41b81bc8a8ab8cc1584cd4b95194ad4cc89c578c9c14e48c199c1a41837001a73060a802e50c416e9465062ec1a2b068f41a3b6734ed6ef7a72b22ad063bd4fcab0b8cacccc0dad7854954dccb19958170060d5932406768186ba86cb4b045e09b004a3068a5be4192b63f37f1a76716ed7a52b02ab4ab23c53d2aa63b2e1063ccac4ca96fd48c063e062c88918e8df88ed9c006f7064a58f4a881a899db062f4b0888c02a163c6f6064a01a4999a062f0a061a818245346e4064b9fa92815a88063a9ba9dd9ef89948a4150c42012682695c27e156f588f807f432c00a7524048550c2810bb0a721080488dca18c681239009e98d5bbc192106223f4c18b50c186313b2190e4100dcc5ec197d77947f0a30a45312fe2b5009ddf23c)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x10b87f1526310a0404bd0e60019325bc0e527e001aeb6b7070061f41b1ba4fdc18e54fb06a8dad418c187f77106a9de0647637f1571060e469dcfc19334b106107d7d3bc19418ab0622a04ed2a43b006006b12ea190e41ed86439041b418e52e90684b13a707e0c006ba01b41a01aa46b4061f1b73c061e81a5b993e15b9c062a09f4a85d760793b1f76e7ee07a061b9ac81801852b8188193006a80690e5a817314cd8206407f07007e06507c2e84ac067001b018790686e517fb2cc641664135622624d8eb65a041ec18818cb94190006b901ae14f4296905881a4191ac018760656e256a6018a427927d061e17738060c9ab9c74192076a0793a23d2a018cb9111ffb2cc24100b930305086cc2c1821930b06a32d0a81340a8cb32a06a132cec128c00d0606da9c186d71ae53ad584f061ec9c09d1a953501a610fed658041828760065c9c26d964cb3b07593acec1062a13f2a324ca81201b0dd435d48601a75d64b0542b575da84a0436a08601a84c93b048610c281001ab067a21380947629d881af3069b19f018640dc9150618916ae536101870265269147e5cd819682632d241ca064b41ded818818362fe4def84ecc06760198d38ac0f001aaf06ab143dd841af2069ad9ec186300b643105c8818603dab12f94d3fb2e8e41061b498899aa172d2c11f5724ecfb98a052bc3b21ca01 0x136b0a74208065932cac1064b94e003fb25410ec8748058a86067f9518842813eb061ccbc218b2c6c12ead86eb3b0693618a81019e418e70638ffa484241067a0dfdd2188681863cb2b0761ba4ac1a4d863a04006ab01aab06cc0506bd419af0b8008654604026190c17af7ad5b97ab0638c2a42950f42a818f1064acb982d4ba81bf2a190e4106f064b1af0cc0cb42bd3d0006cb02d1ed5bed4fc19ed0679c18e3063841ae50b072d43b064a41aa1065066ac19a96f16418c298f2fd6290a90bb7a360e062f57e4fb43dc03729c010ad32e064a82ecb9c1b307448802a50c41063a418e700feca5045063b0186a6fc0f9321ba0b04da59dd7b43ec03a90d4157cd86ea4b043b47001b250b4066881af4ba9430906e8c8424136467216e2b90fc568d86eb4b061b28ca810d8621804006bfcb6ee062d829c18b40a372042e063f18065f0c581e57f02b9dd803721c8107b00c864505e9819b8066f9ec828cdb8294842016215e93b86276a92b27ebfecb10907613acec1062f610b2c6c1a5d842a06ea4c82410feda58041afb2f92b2063d4298006bd5b9018ac07d062a81e5bd909018f2381972fec864904b06e5f10a376b30197377d066d4187152706ab5b841bc182332eed943190650ee86c1b94310905f8018b4ba943190402a591412ab07f063b8bc81c69db652c1a75d94b0429d8ca01) (cond (Nat.blt j 18) 0x41824489a3b2bee6c14fb4ef123124252cd2dcbac0372a0414e23b606bf9fd96a0182efe96439055a432190a01062f018e02e9062d99a10d0bb0ced6895b17b83b29d20112600ca833069720ca815352ea0da5218051ecfa0007506d9419ff06a881aa84a51c806cec94f30fb0fc06d844a049019b5067bc1a21065f4606bdd68418272e13a7ec8fb6b0445622f13fdb9542190448c3a41971065bd5e4eb4190cd018315e54783e5064bc9e61724ca81001c419fd0608d3ec1b61067ec491251bed5cc2f439c007006d8019fa069f41aa34a000dcba0043fb6ea0106cd3b6d90e414eb0f30f45610f506900986400419ac0679819f8066d8192e54de819763080e20f656e2cf06edd0064902fc36a102010da84180402190081008641205bd818f406398f82a1b2cac1548621a04006dc81b700f8065067c402d50c41fecb43905f0af0f30b06310b21ef0bf0b10b3001b32067b019ee0b85641462f70b542f208a004eb1fd0da87080436a1d201065a43c83b9f06cbc19e906c948a5b067ac1a2d0628c60b50e95612fb0da85480518c02150cc1061e42c0021908810da842804006d941a280ed0a300b9313059e5be58c4ed46d82854cc00eb601b2806789ef82f018fa52c0e00e70e536752a2f23633643b7006540304019504c1006542305b8dba418e1062dc187100964250588818b2065 0x4fc44b5054c428116f065d8847937d001bfd06dac1bec1741707ed4fb5b516906cacea01902a5906010688038002e4c9c116f3a03be681aad069fd0844c8fcdc849a0e062cc18a336d3a500b8313042987654b31b05c956ed6dc49cf88281cacfac5aa9f6d9681a7d854a0429d4c6013f1062c1054c8281005ac59df902e10c0f916a8594f9819e20da8318041b85850618c281418320a05d96a0f2cac1fecb20904042742b42a002c4187962908dc8ec10990a90a4006eed8a018b406489ef13a82c11ddaa065ae5aa3b56aa11ab15098c2c107207d3bd36913c5ab00dca72040625062c418ff06ec90ad1e8ca90b51dcdc7b64c42414285e66f833e00da50d10a51e0dbc0264067a81ab771d0aa7f05b6060a0da14a04c02578062b818726223384a837036b36f433477001ab66dc5b50609d49c4bc19e90a9068d5298183b0608c1b2b0688cc982a1506012f74314ab3e92fa113b8ee82069d92b418ee36906199189880eb55e96b84d588938005b30618c4e8fe4fa51ccab403acc9415fe5781334be7ae3e00669019625f854013806ae1db495b17ff06c9c2841afb0dc8648043b2192010ec96480403fb21413bb0639418e30639cd883218ca0143a5f85f45a857224a204b4bcd294fc8cd8be86fb3b0558c013112d067e01aab06ac52b90441e81f81b6e068a01a2a069c81b64)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x5580fdc1abc1e30b31e01830638829c18b40a900da872041af91b742e200644b81aba1e1061d8cf3b6d50e415f31b34a5060e4fd02c01b8019040c106f90e1bc954cb3b04b94b3819bf437068bd4ec1a6b07b5ff5fd06b1b31b8439068d72a18424100863100420a2183b419b117c072001a2885a964a04eb836150601d8ec95a040071812e81a2e1ae06ac0447c1c19b837b07d54ee45dd3c43a90a18c681001c3006ea81c2d060b8fa4d068901a6206ee84881aae1b54244e924186a0a52caf00150c54147942d0c75418042a55060132d004310204026151c1feb54390419b03e25b00720e46285f65f80750fd6f81a94e942a3e1842931b058c4384000edcb10419b952b060fc6984e55f40067f018245283bf628068e01ecac8206f6e22b40120e200fedb4041824060883d8036e60810688c19b752f17b0653468908c35ef5f73b347e06b727473065fd90ac42c1001c2006df41bfe00b83230436a0ca014b8343c41a7d1a43680b4008543105bb1ce11b82e04e4ed858c2da10a4c2c1842910b050a0c428100b93050402e44041a83cb1b043ec006fd81bf44b0156ee9f6592814674a23ff471063e9798fb5b89cb1cb82d81c6000b9311049d4eb4006fcc1bf14ad00b532305fc45e0fed5058c2c1065c819ba5f05e25be77a064d0d853f83c8fa4cec29c3d4fd85b1afa14f2c6c1 0x1068d5fc40072bd8c15ac1b30654cb3b056c7b6bee6c106a80fb03724ca010eda878041ca906089ec818a4424155a023fd5375295a567e77a4a5001b2b77b854cb3b053f10c13f9faa4c72c2c1001ca75637743a24f83a45664ae5697780019211f15a9069e40072941af406db1585dc9ae06f1ab88dde8875a8069e07c25b2cca8100c9645042a588601943cb1b0650f2c2c14e14ba4f10018fafb9430907ee50c64106be92dc8b53b89952f80061ac192306bf40061b018326fa068f81a3a062995e0006aad0b53e198c8885bc5ac7dc1afb53c4ed06bdc442e5e51f11fe068f421331a106e065f50c90cc7001c2006aa93dc36550a0116d06be48819847d45a4036191015e242b1ee068e8fdc7ec1af44ea53942a3e900d85440763aa56810c1a4197642d42e0d9642804000ecb3304fb9d063006c18c87b80062dc4151906a97b32b04006184dfdbd41d4c8201217530a048fc365c86012e397ba32a05d841a7100288ff12d9906cc2c1001b380feda88040372a0814691e71ed1e9061984d84e81bb406a802a1906012f23af0bc0b05730a9069858ad1912e1518c42814ef4f4a4d962a05dd4ff402cc40c112a16712b129001b2f067d559c1b73063bc7883fb6da015b86c29d88601071f81977067ac1b2101d068d04c90f81bf209a5645b61bf019844c401d5048142406fa12068d0183c) (cond (Nat.blt j 22) 0x49dc1af9074e81aa9074e16e01beb2a0063f47b41be9069e419b97b7066dffb2e8a416b206af819e24b71730bf1306f200edb330471e80c6a8183f1a91e60da8648047a13f07a53f4006bd41d364ff1b04fb27a4fca74db3b0693614e811e1853cb2b054844c8006f8c9f09e018f5074b01a67067fc02d880c1060d81838541620b053f86a84813d49d005fc620520001cb506dbc1b71063841a2f066f4197b5eb076063c41b3f06c941ae76f54ac06306b37f12606070c0c1cb70709c19b34316e34e1081a23069a44d007bc061895811e805f106206b841901cec073a818657a30639d19cfa477bb53f5af5ad2f45b00eda71805ef802a1c481060fcc872c2c147672872c85dc32a057cc3b615201024cb2c6c1932cb0b044a804c61c018c85c1100258c801067da58b2c6c15e506ad40006521304e006321004b3c1b6048c4e6852cb1b045081ca506fd51a4ffdac5ab52e10c1eb55a96e005e047b7ee628106abd2072e81833062d55e59ed0d43b61d20142d7aa5675b5001ceb3380053217041928061d9ae95a0dfb65219053fce5ed4312be42a0eda7480558dd2a14a815b0018d8fd17916e0186e0190d78c0066c1ee96d81aa6001b33290e5fcde8d49549c9068dc75b5001cb106cc95b4306fa019fc066b8186e3f25e06a46a04ab2de815b96ad4f7ed9086415234226bf525437 0x11e43fb6714f262e060f57a8bc53dc2fc22241b856f02a172cec17610d85328041d67d8ec65a07b1becec1008ec1be74fa2bd06ca48dc1be34fe7e50d9641804a98a8c3f4043e06bb48d41be16b72bf2392e82e07b14fa1af138096421804183c7e23b32a46b42a6921b30b043f6a72d0a81065a036a48601014895bcb91f880064c51bcf9d1c0006af070fd06ef82c067387307be074ed1fd952c42c14bf068bd2c001d500816fa874cb3b04361d0201001d3a06adc032cc5010f7073f01bb81e9066b8032d050100b4103041d904201075f002e440c1075f802d840c10708418cae8ad8193306ffc64b5068a4183b6a506884ab41af5068ac1a3506cadcdd3b86a98dcf84217e062e47a0006cd19814ac182062b0d4d0acdbe04fd6947d1509842c10025a20608189c79dbf801361301e973900192e073c81bac075881d36068c819680eb63c52d00dc874053854993b1fec889898ab96e14bd5fc1b2b5a12ab060953a1ed65928c6c14e3feba319041aeb001b281e11e42a8548631a040218c8814b106ac04b15e84c04cc0074ddbbca8d6c4aa1bb44d14995e96d47b41a2d08a952dd8807a56c8ea41aaf011c02fe18f2c6c1001d345ae1f4546320a04218c820147f0b55212a0064f29d76cec120a8948c0229061e81ae2fecba09040073f59f9be08809e93dca941aee1e206bc003726001))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x16a24327325607a67a0066a9b901b6a728060a8ba65cacc6c10dc98280660acc6c10da9728042a084201da9eb6b06a365ca8113f009e01c24073914b01da837906a981daa08ef94e418227f07f67f406d89db1ad0197e32077857d061c99f58bce844b04bd48c0076cc1cfe06aed8b49dc1c23273071c41b6d06cdc58dbf41cae072b019f1066f41a2906de4bfc1ca61360d76328041da66ec00dcba404aa9bb4dfc4a81b3f0fed74804df5ff80361d0016765fc061b72cc8424167700206cc44f41ca6066dc1b7366f0698c0270077b58f57e41bfc66d072d02ac1c2e070c94bcbfcbc8c801b3e0c4fd6c5797fb2c8641076f0182f06db41b6b071cd6a41f8026a06fd89b81d7e5310698178d9b1799fe95a818ec063981ed79c0075e89b41bf90719d4b0bbc1b3b072e54848a819ef26906fd41c65067adbacbccbf019e90748c19b747206c8492f47e552e16c1e3061c47d1acd4b5db5ac41b377f72b942f217540a0543e700b9527041c216e70cb5208048655028112f0052101053cc197a951b30b0436a54601009941bf152426e06c84b9c1b33072c53e49841bed2f406eedce56dcbb45075dd4a01abf2c3f58bc1b2f06cb58c89a018615ee065d54993eda85ed53f55de1728ca81d8ea65a0436148601001afd060e41bb75b362d7332ee7352e906aa49841bed2f0065b53fc1b65528 0x55e8ba02e96d9a9818be3627b66a42bb6a7367062d819ec5ec141ba406e8819e02bd067a8257b076f41830060a85d41dc1e40064d41d2542f4a9064cc5c2e988424107785ca62a04006cc01c2a67e4a706181eb819be00ecb3504c84d9436a55201fec3219050a65530cac1064b06b90a81c41876001dbe2b1070f49b8d901a2b7bd5ec17144195b06fe5d26f06d06dec1e4036309ef0f001dbf3b00629d8ac1abd36264cf819bb0729419bd1bb6e93350818ab19800d84cf419ba6e82ae070e81cfa56206af0aa81c36571076f81de062c08183806de01b76066d0ac5eb819be56e2bc062c818b433662e53953e165063e8edd5804c40076e0ab58ad9e8d80cf019b96e7070e41cf9561076fcaa41c351672f92f6275063e54fc306ddc1b75066ccac1eb419bd56d2bb539062cccd6a56d92c17e61633b5001d2f0728419b91b733133e33a2ab070dc19f3106c1d858a59e019b76e506fd4a9c1c337330df954dc756b7a9018cd985ea1abd6bc18a400cf11e819b1731071fc19b71b532f338066d5b8c1bf3067c4a941c312a9070d432d50a016756263b11ad73e73c11e99e8003721c015670a9542804cb94c8689ef802a1070b55a0a941c315636a2168531829641a050d8a729641a04b205a4a01cb8a881c2e67fdb6543905bfcc9dbacb33000b6543046941cec534072f01a32258a4186a) (cond (Nat.blt j 26) 0x421d0420101007f5b27e5001e262e6071c8ba81c7637d072f81d38073fc1bb806eb01baa06cd83ecdb1bd1498de4196e062c0187e067f019fa067d9a801cfb7263701855a9070f9fa1ac96a8be17981966063b8dc9ad1adc3065a018e62ee070897f020a93343418384f74b7013c5ae4186946a001e242e4071c0dec1cfd06ea01bb636a061f01d36072f01baa524067e1c90ba01c743770f9062b99f9bc819fa073e4db840d69df997901960077903d6a4c84241236001e2206cc8196a470071981c22070801826475061a01a6206fe91b1cc06900078841d33073e81ba706ecdbbc19f7073d8dac1abf063e51b8de01ba537436706fd41cb9072cc18fb062f59847070841bff0609418670698594ae86c1071a01bf872e0639018e2061d821084201475465427531a042c0365d0a01064d65d2e8ec1070b00073d01ba106eb41ab9072b418f5062dd8ec1d2d372072cd3ec19ef6fb06dfcdb819eb2bb0719cd841873063cc1b2b2bf071ad5f9ef55fcbb579018e3367062e5b919d98f418e563f4bb0659f63ae5681064a8f9c1c30854ba3b040081caa340077dc1de606ab59c41b354650738cdb8b06decda819e76f5081ac1b9ee4dad6dda881939001df6073881b3446406ab19c0a36d06de8da419e66f406df019f426d2b6071895f41db4077a81dec2ba3bb2e306e062c81c2e7b86a2 0x42068b01b7a06ca07845b05c57dc1a2a061b8dc8fb521b6064e17981cb80788818783eb73e1a0401c361bc459f108c00c1b73074cc1bf17b50bb070b4361c860106fe018f84745e4062e0187a070c0183e762101c341af15ec1690006dc41d2d0749c1bed7a7739070a43a1c860106fd818f60bb5e2062d81878070b8183c760edafc9b041c311ac86dcb3a05eb1680006f9419213a20779c30748c2cde85ebc18690b600d8742040101ce31402d948c1076f02f018f806f8818fe4a2073f0b90a06a901ac3881c2a0ee002073e40073d0edc0078b81bfb06efc18fb47f06084321c8601064a8ef01aa4060b81bf867537b072f81cf614ec419fe06db01afa1b313e068b858d7a418603be1a8070a81caa3bd116e01df4061a9cc05c9d77252810709c6b61b70ca8166c3f300fc46980063d9ba8eb41a2a2fe0818c2c9407089794a852e0182a7fa72e070b09c4ead8b0b8418fa6eb5af4e4060d0b900078e01e397a9063d51e41cb9075a40254c8c13ab073c81dea072c01c3c070e81c38070d8183c0054211041b75068941a79069dd0e5285294037260814b13a0061c803b6594176300feb35056e46e46d1af579d1b8025d0841d65e32b0579aa52ccac173906efc187f361652b30b051b10c4407b1ba770a8d654a0579d0bd05d4828101e0da97480436a506014bf749521a0506548281)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x1721b30b058fc329946010a9721805ec81e01e81f83d48d08d5faaa32d52816614a907c001a42141d3206c801d2e5b80fc076b86a1de81c2e7f2071a81ab206bc06f5da9e801b36001a1b079d8407ba01d2f06be59841d3106bfc1d29074b41ca50718c1c61061dc18690758c69cfe81a790b0069dc9dc1c6f6322ee1a63f177b06194ab19c199caec19e907ad1cc802e4c94107ac48e5afc5e4192a06fa068e486c82c11a3066e419b76a032c2a26773f6001958079d81c24641c222cda01cf428fdc1a742056ba730d652109041ca1061cc186500b6303041be0060b81f1e819acec98b4ba4fb0fc57e0196006ee19d07a4fcd78c9fd95084241620001841ea07f050718fcc1c22072f81cbc072e81cb80a906ef81a6e06b801ce4062913b81ad3ed3ccfa819644ea7ae062f02a108601065947fea365d2810732280e90113de10306aa52070e43b4a6b3070ad486cc2c1072e8eb018ea001d390e97e507284f9ded4038c3c2074e01c3449f91ac01bf4072e8a7b400d68e06a94fb01a691b4071945068e41ba71ee179072dd890187b521640b04032a19c11e1a64cb0b041ce00091ca070c5efc372d4a0129aabed48424106fb41cb300fb655043b61ca01ed8fb6b0400c1d3b002075f80075fc1d660681e206fcc034c06fb019284ac6a33a9073b01d383819222043bf2ee068f069c1c38 0x4006062f01f77100185cc800607ba01f465002c118800a03640028002e994c1001e3600a865404007ae119c007adddcc0078d4ae8007ad4dc8007907b941dd3501abf06edd4c8523a7b1071e41c6b060a41c7306c8c1c6f060c4193352bedfcbaa044b7f2cc4241fcb3219044a01970538001ee10a2060c4f074401d41bb352e06afc1eb70670ea338434074941ce30738418e506c8c1b2106abc182353c42b7ef063f5998a06adc4071bc1aab6756740669438c20e54e80e406bdc007b80e074073665673066881d2806ff94b81bb252dba97439054844a0030182e07f0723439c1e701c1ab40ef073801aac539063881d2206406ba81eb24a3065e9bf8182a064b02cc49cfb8fad3fea56cc6c1065fc19a10668d4cc2fd48019f5542b31b047a9cb54a050a5442810da9428040181b018280791c3841cba06a994cc18bc072c01ab632f06be9e07ab11f419746f8075e09881c667f8064992d94b0fa0f953e419b6065f02e92dc19fc427510a05946cc2c100207ad5cbc0081bbc00207594006607ac8f2c1cb606e913fc30053210041d2f001c41eb0060801df2063064241cb2069f94ac1cb406d99ca96f4a35dc81aba070d058419e6062d01ca8064801c3606cd81960074a152cc8681075e43b6e620106bc01a7a075d19d41aee06af01a6e3be06ad01eef4f8079812c1b9002dd89c107e) (cond (Nat.blt j 30) 0x1760074f12f41a7e4e80a94bc071002441bb30020a4003068dc010b73300329bb40081d3400324186500320cd800c1b3500306cd80181d40181dfe00807500706488018192f005073e00101cf9003074e80081d73001d81d78074f81d22064b876190eca878041b0527e08ff4d3b04aa06b06dec1b29061ece8128ccf96dcdd0db41cbf5818ef0749419dca07b56fc1901c6b4819ab722005074075d8182a073e81f230c19c223806be01bf4064e90f942a22a506891d84a9c0073064ac327c074ec1cbd061f41b612ab070cc1b418d9e0187f7fe270067271001bb6067c81cbc601bf2002071073ec3278001c01d72078e9e26c067c018c006f073e44060a4194364196f063adc06c8daf81d376b50649c1cf707abcfdcde862e647f0768d6c41d213b94a15018dfe85c9dd4c91e08eecbc51a8b001901b226734ff2af001b41cf70609c18c1b216bc00eda95041d34075b81a81a5df419ec0617d5c49a13078d8372cca012723f32f277114196b2a5075d51982073f4c8cee51f4ca8bc4c9c1ca7001cf4060901801afe6b9375073d81822369720001ec2cc00e0135001e86f800791e9001d87c000770751f2001d07d000732e70039529800720e44b000390dac00e2dcafb9b04006d6a0001b48a000bf42b002fbfb24c641001a5a800068edb3219040066522001941bf9002dcfac00623f9 0x100308b40a0036c187f00358188bec00818502fe00207039ecc0082e00081a6400d45524407ee82c650b2c6c1061e29b7252810030640eda65804009e064774002075bc00d4253fc00c1de9002077a8010b20b9c00c1f240030ac006065f00141bfd00551c8c015b070cc011a06cd800d927500260ba4038f4585564370684bd074edbf818673ba3785f13a70c1fad07ea81f88c48c02017391553501a42ac1aee07b07906c0020730c1a2d0a00172ce4d51c948c065074e018644ba6fb3b73755ee3a443407780192e07d36507cb12c41a5d881ac1a00181c41a2d07f081fae069941cc1d2f009313550291063074d818624b86f93b53735ec3a2079f0192c4327e97b13774bf)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v873 : CC8.value h 873 = h 3 6 9 := CC8.value_turn h 3 6 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1724 : CC8.value h 1724 = h 6 11 12 := CC8.value_turn h 6 11 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert h678
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert h789
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724, v1400]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724]
      cases h 6 11 12 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385, v873]
      cases h 5 6 9 <;> cases h 3 6 9 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
  · intro a b c d e ab bc cd de hx
    exact hc (Or.inl ⟨a, b, c, d, e, ab, bc, cd, de, hx.1, hx.2.1, hx.2.2⟩)
  · intro a b c d e f ab bc cd de ef hx
    exact hc (Or.inr (Or.inl ⟨a, b, c, d, e, f, ab, bc, cd, de, ef, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩))
  · intro a b x y u v ax xy yb au uv vb hx
    exact hc (Or.inr (Or.inr (Or.inl
      ⟨a, b, x, y, u, v, ax, xy, yb, au, uv, vb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
  · intro a b x u v w ax xb au uv vw wb hx
    exact hc (Or.inr (Or.inr (Or.inr
      ⟨a, b, x, u, v, w, ax, xb, au, uv, vw, wb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))

end OMACombCase2


namespace OMACombCase3


/-!
# A packet case by compact linear resolution

We assume a packet table on sixteen labels with the fixed values listed in `pins`,
and that the table has no cup-cap witness. These assumptions give a set of clauses
over the variables `turn a b c` (the value `h a b c`): the packet stripes, no positive
five-chain, no negative six-chain, no (4,4) witness, no (3,5) witness, and the pins.

Every clause is named by a 28-bit code and rebuilt by `premise`; `premise_sat` proves
it once for all codes. Clauses are pairs of bit masks. The certificate is a stream of
references: each derived clause is the linear resolvent of the clauses it names, and is
computed by the kernel, not stored. Derived clauses live in a binary trie. The last
derived clause must be empty.
-/

namespace CC8

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def turn (a b c : P) : Nat := 256*a.val + 16*b.val + c.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool := g (digit (n/256)) (digit (n/16)) (digit n)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def pins : List Clause :=
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,true)],[(564,true)],[(1724,false),(1400,false)],[(1724,true)],[(1385,false),(873,false)],[(1385,false)],[(854,true)]]

def premise (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 262144

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner f t s'
            | some c => inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise (Nat.land s' 268435455))
              inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner F t (blk j)
       cond (Nat.beq t'.n 0) (outer blk NB F f (j + 1) t') (outer blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) :
    ∀ f t s, St.ok g t → St.ok g (inner f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8

namespace CC8

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013d00dcb6404013b00cba650400e500fb9650400e300eb9650400e100ba9670400bf00ba960040144c4032e194100d00c98610402c2e402e61841001d44ac032dd941001f80325d941001f002a5d941002980361d941002902f40261d941001a403ee55410019c03ae55410019403ae544100700fb8550401403ae154100f00c985104035d00b98510400f200d87510400f000c87530400ee00c87510400ec00a87550400ea00a87530400e80a300987550404803ed954101000eb65504038036d9541002e403659441002dc03259541002d4032594c1002cc03259441002c419402e595410022800ae06200b96530400ac00a96550400aa00a96530400a800a965104006d00b765204006b0a400976520400690a20097650040000003f0402a6108101f00987450403c02e590c100000003c1008764704007600965470406c01d9510101400987370401002e58d410000001bc100b96330402802d94c01008009653004018e007653404010c007653204000000df0401950d4100000007c1009872304074025948c10000000bc10076524040740290c90101b0084324040640210c80101700743240405401d0c8810130064320040440150c88100f005432004020025944c100b004321604024010c848100000033c1009650304010010c810100000023c1004320204000000af04000027c1 0x4022c0fc753804022d0fd653804022b0ed65380402290dc65380402270da65380402250ca65380402230d865380402210c865380401ff0a865380401fd2250d765380401fb2230c765380401f92210a765380400e70cb98280400e50cb972804012c0cb87280400e10cb94280401280cb842804012c0cb74280402340cb632804009c0041b600406c00543070400879000c7e80087ec01e21ea07653280402260da43280402240c943280402220d843280402200c843280401fe0a843280401fc0c743280401fa0a743280401f809743280401f608743280401f407643280400e50cb84180401aa1b207653180401b007652180401a107632180401ea0a432180401e809432180401e608432180401e4074321804017c1a407653080401a2076520804017307632080401bc0a432080401ba08432080401b80743208040178076510804016907631080401b204321080407c03fb714101d00fedc10406c03b72dc101900edcb50405c03b72cc101500edca70404c03b7294101100edca30403c03b725c100800dcb94040180372e40100400cba97040000007f04032ea40100400edc87040000005f0403b721410018c03b2e0810018403b2e00101f00cba850400e700fa9840400e500da9820400e300da9800400e100ca9840400bf00ba9820400bd00ba9800405c0372dc01003e402e61d41) (cond (Nat.blt j 3) 0x100e98cebae59424100e92ea59424100aa2e6194241005e7fad50241005df72d50241008c3b72cc241006fbfb14c241006f3fad4c241006ebb6d4c241006e3f2d4c241006db72d4c241006d3fa94c241006cbb254c241006c0af3ee54c241006b8aaae614c241007f3b72c824100adbee54824100ad3ae54824100a8ae614824100d80bd2e594824100bcae590824100bc2e58c824100982618c8241004dbf94c8241004d3b54c8241004cbb14c8241004c3ed4c8241004bbad4c8241004b36d4c8241004ab2d4c8241004a3e94c82410049ba94c824100492e94c8241004889d2e54c82410048098a614c8241006d3b72c4241009bbee544241009b3ae544241008eae614424100be0ab2e594424100aaae5904241004abed4c4241004a3ad4c424100498982e54c424100a8ae5884241008f2e5484241003a3d4c842410039b94c8424100392d4c842410038a94c84241005c43b2e6201005bc372e6201009803faa6201008f83f6a6201008f03b6a6201008e83b2a6201008e0372a6201008d836ea6201008d032ea6201004fc372e5e0100ad83fb2da0100ad03f72da01004e432e61201008a832a61201004d432e5d201005f032e1d20100aa8372d9201001ec36995201001e436195201001dc32195201001d42a1952010049c32e60e010049432e5ce01005b032e1ce01009e8372d8e01 (cond (Nat.blt j 4) 0x7fb728e41011eae61d0e4100ab7fad90e4100aafb6d90e4100aa7b2590e4100a9d193ee590e4100a9518bae590e4100a8fea590e4100a872a590e41009feea590e41009f4eb2e6190e4100ce3fb72ca4100cdbb72e8a4100cd3b72d4a4100ccbb7194a4100fbffad94a41011ebb6594a41011e3f2594a41011dbb2594a41011d10a3ee594a41011c909bae594a41011c2ea594a4100dd2e6194a41010bae61d0a4100bfbb72cca4100ff3ee58ca4100febae58ca4100daae618ca4100bdbfb72c64100bd3fb72864100bcbb72e864100f94ffae61d864100bbbb72d464100bb3b7254641010f4fe2e61d464100ba3b719464100e97fad94641010c3b6594641010bbb2594641010b0f83ee594641010a8efbae594641010a2ea59464100cb2e6194641007ecee2e590c64100adbb72c864100ed3ae58864100c92e618864100db3ae54864100ceae614864100fe0eb2e594864100eaae5908641007c7ed508641007bf2d50864100e92e58c8641007b3f94c8641007abf14c8641007a3b14c86410079bed4c864100793ad4c86410078be94c864100783a94c8641006fae94c8641006f0cbae54c8641006e8bf2614c8641009bbfb72c241009b3fb728241009abb72e8241009a3b72d42410099bb725424100c8ffad9424100ebbf659424100eb3f259424100eabb259424100ea0cf3ee594241 0x405ea965cb1b0403e5542cb1b0403e4532cb1b0403e2532ca1b0405e2576965ba1b0403f6530953ba1b0403bc532ba1b040570963b51b0403b1643b51b04056c962b51b04056a964b21b040568963b21b0403e8522953b21b0404b6864921b0404b4863921b04056e879631a040571427651a04056f327651a040560427631a0405a4965cb0b0403a0532cb0b0405a0534965ba0b0403e24ee953ba0b04037a532ba0b0404ea951ba0b04052c963b50b04036d643b50b0403b84e4953b30b040572526965b20b040524964b20b0403b24be953b20b0403a2531b20b04056a4fe965b10b0404fc964b10b040364532b10b040362532a10b040529327650a040527417650a040525317650a040523217650a040338321510b0403ecfedcba90403eafedca990403e8fedc8690402f73e6fedc7690402f73e4edca7690403e2fedcb590403e0edcba590403befedc9590403bcedca9590404a53baedc975904052bfed87590405293b6edc8759040527edb8759040525eda8759040523eba87590405214bced987590404ff4bafb987590404fd4b8eb987590403a8fedc6590403a6edca6590404f0fec96590404ee3a2edc96590404ec4a0feb96590404ea47eedb96590404e8fea96590404e6eda96590404e4eca96590404e2fba96590404e0eba9659040372edc8659040370fedcb3904036e))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x101ca2a32d928101c9a9f2d928101c921f2d9281013d6a3195281013ce9f195281013c61f19528101ada61ed52c101a9ae5bd4ec10139f193acec101396993acec10168372f94ec1015fb72794ec1015f371f94ec1015eb71b94ec1019e2e5b94ec1015db71394ec1012df59394ec1012d6d9394ec1012cd93714e81012c593694e81019de93594e81019d613594e81012ae9932cec1012a65932cec10129e1932cec10129659328ec10128e99314ec1014e6132e4e81014ddd32e4e8101abaa72d8e8101ab25f2d8e8101aaa1f2d8e8101aa2932d8e8101a9a532d8e8101a92132d8e8101a89d32d8e81011bd93294e81011b593254e81018ce93194e81018c613194e810119d892592e8ec1018c261ed4ec10118e992d4ec1011857fa592d4ec1017f25ae94e81010f592e94e81010ed92a54e810188612994e810188a1d258ec1018821d254ec1010cd58a19254ec1017e5d2194e81010d94ffb0a81017aae5b94ac1010ca94f94ac1018ca5972cac1010ba54f2cac1018da5f2d8a81018d21f2d8a81018ca132d8a81018a16f2596e8ac1016ea592e8ac1016e258ee8ac10179261ed4ac1016d2592d4ac1016ca58ed4ac1016c258eccac100fe15aa54eccac100fda14ea4ac1016e21d254ac1016da1ce54ac1016d21e590a81016ca1e58ca81017cd6c21e50ca81017ce1d72c6c1 0x1017ddb9b71fa9ac101eb6e5fa9ac101edf21fa9ac1001834d8ecb6a040060c97b75fb2da810018307b187ecb6a0405e9d7eca6a0405e7d7ec96a0405e9a7ec96a0406b4dcea96a0405e1d7ec86a0407a5a87db6b0407a3a87d96b04006082a372da8101ff96f69f72da8101ff1dc65f72da8101fe9dee1f72da8101de61f729a81016d69f725a8101dd61f725a81016bf1f6a5a8101dc61f6a5a81016b69f721a8101fb1d86a5f2dac101fa9daea1f2dac101fa1da5e8a61f2dac101d9ea1f25ac101d961f2e9a8101d8e1f2a5a8101cafadbf96c101ca76dbf96c101ed325bf96c101ec9d9ae5bf96c101c8fadbf16c10198bb73ed6c101eb3a5bed6c101eab25bed6c101befadbe96c101e9ba5be96c101eae1ffad68101ea61ff6d681018d372fb56c1018cb72fad6c1018c372bad6c1018bb727ad6c1018b3723ad6c1018ab71fad6c101bcf25fad6c101de761fad6c101ddf21fad6c101dd5cc261fad6c10188371bad6c101af76dbad6c101da365bad6c101d9b25bad6c101d92a5bad6c1017db72fa96c101d9f61fa96c101d9721fa96c101cf365ba96c101ceb25ba96c101ce1bb2e5ba96c101cf6a1f6d6c101cedbda61f6d6c101ccaa5b6d6c101cdea1f2d6c101cbaa5b2d6c101cce1f2e968101caa5b2e968101cbdbaa61ee96c1016eb71f952c1016ce1f2e528101caaa72d9281) (cond (Nat.blt j 8) 0x11da7bd30d63c5a21e6060f59b1699e4224600d4c9dac189cbd2a9ae1ad818723f6da810687879c4f5f071004d99a1dbd0b184ba17443e0f874180401d904010fec98805de0fe4036e618100fdb84043f61d2010f874280418340a767f4327f6d6817b300dba850403f6e9016301ba3f646600fdb940468c5d43f6592010fdc7480403721dc100dc87004cc5d3254a8174c953a043721920112a52679cdccedb2109057dc48727f6ca816f94e19724ac12999c01206bd3f60fdb98804fa5e883f7262013f000fc984043f258e01248061850d09c9ca5c8d0a002d4c9414234eb0fc874805cb448140fdca88043dcaa8fdb6a059e11a9bbfad4842415eb13d0fc95280403e70fc9648049a96c16903f254e01139009a1dd50a9db403ea59010fa8748043e990a014633f74b96f00742108057a00760edcfebb04073eedcfbab04073cedcfb9b04073adcaeb9b040733daecb9a04077aedfcb8a0400e1edfc98a04006083b7ea628101cc372ba62c1002edcbb73b26281002e76bb2628101cab73ae628101fd9ca373aa628101c9b73ae9e8101c9373ae5e81018c7b5fedac1018ce9ffada8101fce1ffada81018b71ff6da8101beb72badac101be3723adac10189dbdb71fadac10189f69fadac10189729fadac101ee765fadac101edf25fadac101f8761fadac101eff21fadac101ef6a1fadac1 (cond (Nat.blt j 9) 0x1007632604d060f46e8032a58c10a87428042a1cca0132b071cadb98a055b94983f7292013ed7ae18507621080429084201575a4c962a0405ed6ab0632af5007e57ad7ab0bca4c963a04dcc0062fc6c02cd1a81c163326ec0feb53805285b8c2dd6065237253f5f89ea021cc8601007321205e902dfa948424136e6a1f258e810c87218061ea58e814e1ee94a814a843c6b60018b61a777c0aa4610670af754f57850dcd32939b8cbf5aec014c844156a210e9ad0b0ca9648050f61ea54e8174a953a05551184ee5700ca8420612a54a81519e5127d0a9632804017f22757d5355b90a247174ba53a04bda1ee94e8172f2093ceccc350ed053d4520018ab17c07f4367029125325b642c00b953304bf432a1d20146c47aa96b53b043fae9e010feba88043258c6010c96328069d2d4ec1a87b53b04018c8441321650b04329d0a010c87328054bce950b4210842010fdc8480613258a81003fae5e010feb9880428c87ec2ca005a1c8c1ad0890e967ad42e67a7a143e783f6e5e010690fd984805fa50c0900b543504aee612d4ec12306dd8dcadccd3d0df2a3259281974b53b04325cca01069a97b53b041e832a5d201004f99c1dddf43406047831e8d090d383f6192015a717b406063b5da83e1cca015f85ec87c953a04183e0fdc87805eb02db61bad6c16b701bd44e19a9dc50b8677d3fe 0x112f064d36bfae68113a0609d68a9976cac17adc8fda6a04022d7ea060b94d41828061804c13fc1dc4d4de48ac4f84060901f1c849cc0254c941a4c953a04057c56c7aaa8fdc6a0402287e512e12b4fa06906a10183b0608c30e0062ac621ca820a416207237427c56a1327ff015ddff84c4a8c0063bd5d04c1ff402257fa1284f70660677390a06275ff4275ed064a018ee26b2795a71a31797330fdc73806ebfae68173c652a0403fae9810fa732805c8a9f254e8127b1c1ec4e401fe7b91214f07324f40ba37400c96440432590a017bd4c19aa060a5ff5fadf9c193f2e887c964a069f2592810b20e10fdca78058cd6bca8459418818285f76bd25ef84842951b044adbc02a019aa5b94ec10a300192536c07c7a60ca84280612e94e8184a953a06a12d4ec14a64aa07c72006e4f20169c18204e7c8db94a07236d5281b94e53b07b6d442416756e51f7120c8db64a0590ad46c1007a819633600ed4bc6fe38429089f94351aa4cb53a04ead4a401e8063dc196130cf884207e77fb7f70076322041b4da5c8d90ea4b96fb198854d52c49bd585aad1adef9084c963a04025485410ef681b01e528dca87b52b05d87a952a041b51dd1edbc5f4e3001e83f01fdbe801e10e44b300c9642043f7192016a757556b077061895a55dcc9d4428169f9c3e0ca88006f418ec064d818ccfcf0e04af)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x114186e187f47bcba5abd8b4a9db9d2dd9c44f8ddc325d0a0184c732a052cc4c1dcc4b7adbd4ec1060c0056d0600a12e13f16e3009e85c81dd9f05f55b1eb8ff0031d0c4160ec45d5884afc1a3100feb5505b8018a766a3ee74cb53a07fad4424136c3740b76a2932b51b043f710a010b64bc74c932a04db50b18c281180271565346ec4e04943f721a011735627a40628c1871061bc18690ab3b43be4324346f442c396c17981a335ae1ee84cb53a04dfe1d32cec1087420805dec595ad43fa1920130ac8b809ca13254e8116600fdc64046911e1cf9ef05cbfac842410618099e197acac1d65eb2b045e1f9ea3fb5a81009954e45a14dc18e818186606190183e655b45fddf6612d8ec1feb6329047844edd3258e8142ea58ca412670098018e3063a54d058d3e94c836a86a03b63b232c064060bc3fc0325d0011371bd5ed4770ff0a7120261121167179008f9fe598002550d4157716006580a8c6ece9c4d41fc4e4ac419eb060b0182832987c954a04c903e048c191cd86a06e05d85bcae070b8626008edfe1fc9fc44f9e16150025d90010096433055ac025d0dc10ef0f0062ed5c95c0463a732632b97321904193a27d2730fc1b50fd12f0fe1331b30679432190a01169620008d43b43b04e149c1868060d94f4916f00ca966048e9eb84ec0321d0810c87418044aa5d2c86c11af227 0x10ca97380612a5ce8122f0710018ed063cd798193b12f0a64b663401794193a73b46907c5e76e53e95c9c49f41b8d17f0698cb064881f93dc1fc1924141b021d086011a50a8421805fb46bd1a4d5a52737ff1792f722b06741d2a4ca810019fe3e54655e10f4064d85d5494021d09010651ea0780636fc6fa0fec728041aab931b50b05085942c172c931a0590019f82730645bb064c10fc5bc1aa14e767166b07f7f7062c05c469cbbc5223eca9519049a87166009956e4192e6b70a61220fec74805d069c018ad1a40feca880499c51784fb4e36677f367d0ca963805d2a58e811fd0dca74804023f567b63210905ea31fad8e814f70dc7328040062c84e1a941a620666af5775af06491c956c59acbd418ec4f56b906817d6c4a1397fad8864128b25ab3ad8c864107a1311232bd193c45b91c56c8eb97a045e65ee94e81972b51b055b1f985e45ea12a5ca811f14c064d974b63b0489405a687c962a0421c842016603a8063e4e995b16984f818660096320050a52d5600eb6350559018e1438feb310905ef5cb2cc68113600ec72404acf1d394ec11e600ca93304313e4e138371d0a011691fa021324ca8184a932a043fb212010dca8480721f94ec12a20ec01acdde44cc8060dc02a2060f5ed018bb1a553c13b068576787b03f72160100fdc82044d059c197900fec8604f6a1063) (cond (Nat.blt j 13) 0x11281a300b632505e858a5886d42c13780a9621805d2588681a63b52b041aa70a874180613298e8136d63d0ab06500db88559884b12c83a4372102010dc8418042ce12588281849721a048a7fad882414fb4403682367b04be7cd6fa065dc3ccfb8f0600dc9848043c1ce5d955fcd2d9c439418a518fc97e53b042a5cca01849732a04d807dc186e57a5f4063d87d479c7c57e002ea5d41061c403622304b81dab01ae71ad0a74f60b16f4636ec97439048803725ca010a7729631a042ebfad8c6414f44a40a91f157400cf48ad2cc37259201c96e53b05bb55ccf85ce40372610148ae0b80b901f43725d20100fec8404025d0cc11f60fe87480725394ec10619437250a0118cc81c0a2ae08947a07606f0060ca63280418418e4429631a046d298ed46c15e4334005d85ddd258ca8187eb63a058cad46c10018352ad62706a0690018ff7724a05fe5fc12e063acb0dc8748040321d101274272063b403aea401066c11e4792a52d4ec11e51b8060f802a5d00123f0640c6814f5bb5acdafca8432194a0101dad1d41936063fa9321ce810feca4804a8dcc59956941926178152fc05ba5f20659dda02a57d0e064cc18ff063e4d07b2aa0677306643380be5a40649418f7fa52109050f4325c8601feb520907f948424116f97ba52a0721f94ac1973b52b056b42a1c860106098beaa5ed4ac1 (cond (Nat.blt j 14) 0x101ddc1a761b723084c973a0419f700cd4d9de94192f00fa81b6306bb4da0ae119158040af12d2246221241653740e23343667a4064b8006bb0d9c18fb00ecb530418e266e172062c048d8831fad4e8112a00f981b81ae93644382b44606ba067e419e50678419bf541a2d42c405840321d00136f1200bd32f42d361dcfe98a04183a760a4c853a0419610e306085cd4d9599c19ba23a0dc72180418b65a0fb5210904fd71fa58a81062c8321886011032a18e0174a863a04c843f0006afcce0193a328a86eb5b061aa54a81dcfea8a07aa7ed6c100197406bf9aac032191010af1f152416c5721ab6285e46f4062a8182e16e0639019ad176865cb2b0533bb064d41931a8fec6a04bb932e52a53b63a40f000eca650403b2065a41b6e07642180419e427f42b06be003fb2d8107707500dc96404e8ce8429cab0183156906494a800361d1010d8741804ff43610820100764120449818755b50d8410807f2c8424116100cba250418b66e03ae20ea839089f2a7ad6c1ca9eb2b0489a12a48681061e7b2484241065ef197acac12a3d8fec6a0418e40036a1d20100a8742076bfb22810fda7480400b8223ca6eb5b061e994a8100de41a302671227e14ef0700604de0717af6e33ff065f8197007d4819ac065e019725fd07e236ec963290549325b94ac1061dca2fd3217c3c8032e10814ba 0x419b366f0feda780437214e01ba92109076bae6281621864a92b05972a4a8100da864041b31370066b8372a1e01a65cb2b072bae62810feca680404310689819ee7252ff0658c2e41a92ac1b0ab018337f906ed861ff1f032d1bb4a1060851dc02d4c8c10076320043d108fb2cc864157e0a100cba350419f0064eca765433001a21064060b8a9c1b2f3aa1670dc741804688188182362d2c1a3a6636612be27706ed494e37f1063c4182b0c1aac064d432a54e012b146e3b624694ed0488dd81c81cc006cb0d8c37294e0114ec84811c293214a8100ca85104499d2a146813a716401090bc91f85fc6e91a8fe0fd920a42a142607e1600108c18252f147d0648cdb5e943ed2dd1cc182317e84ca53a046e11991a0192c3f63f4402889fd0901f04f80421066e01a2406de819b713c6188c1b2437f0dc74080401d9008106084bb51e41bb70639ca543dd1bc5e89063fde84192d7b7425339108e5fbc02590d410dc9638044dc03fc46c1772ea47611188b886c8032a54c126327906be032e9d2012400be3ed3eb6711c1e418b9276a95cb1b0403f7067e81afa343bd19c5c818bf0053101041bae7f82e4462470069fc1a797a000ba97705eb429d442013fa32e2031aa77c3e83e60d87328041cc9c0fd44b04bc03f22e046c008743104210c4201238ba7431904fc44b84af29fad6c1))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x4295c3e51c5dcadc36a5920106be14b41833066ccff419bfea6fb5b04eb41b63061a01c2e9908641428651a0723a99281063017f018760a02770ca64280419b906457d7e357bc8ea96a041983cf73fa9a81001a7706ad4ab92b97f9f81bb01b2b066d819a8062c800698929c1a7c375521066e43801baa06406ad0196362b26b069c81a7606aa01c35070dc898c06626c5712ad22d00ec955053e818625fc47a478061f01d0c420100b531304197e0b206900cb536047d4ed8186d59fda8eb6b055c850711be5ae4a00da6428043f6a1e01dafec6a04006e850803e0032a1c012fa011f01a377703b636a4f62e2066b82d41b7f06efd098cb843385f25eea7cb54a061ea59281501981a00479068d81a3476d3b33674f35fd06a00b5431041972061c3facc86413aa00eb43504eb9842190433e9f2192813cd564013941b765f70ed2f07f2a3ad2c1ca8eb6b041a380a842080402a108810a8642807213acec10dca4280418ee0dc8428072ba592810a747e011a4e8ccdd38d7b4eccd9803b219415380c3fb29e015438532e4014b89b52e818300dc642804006dcc1a21067edce078d476c5e65ea06590eb8ba88e419340648018666b067266406089f9818a8062b01a750709c1a771fc065c87dc1d908201064dc3fb21e01068e721bad6c1008652304037219010dc863804ced0e3217acac1 0x10feb87806e3aa5281942a51b04006d88cf41f832ea1e010e2ba8e53b0773faea81013ccf85f9c2c01ca106c801af406b881abe070d9b27c064ec1933063959a56fd0f4a06d810b41ba66670dca6480440b13c32f900ca961042ac1e02fc2f4027906389b886f1f901bf90649818a27e21b606bfc6f5b809ece3a04232f9582997001aaa4ef06a94ef41abc2b25f952c106af56e819ee06bec19aa2b206bbd6c8bd09d21f2d528100b6435046c86b418f8061c8785bc9af0db41a1fa18c6d42c12271ad4e91f4013a8192a5b6067a81932660273062f019a63b8067d03841c227b8102a56b8bc21f29928156f63d00ea533053b1989df0006a89eec19275b34310679c9c018b900e543504192e63c070a721f952c10dc872805ad9ac86c0306fb418fa061d9ed86a81af31b16b426fec9510904dccfd8bb09079280065f82e45067c018ec06191dd9c89b801af126d72808fd419be37263a36e01ed4bdcba81dc8c8eb64a0652e94e814f7065d40064998d0ce9ec8d9818fa061d86e4da81aed0ca942804db49a2ea5442413ef942b51b04b9323ae5281070012e41d81ae6065d58f41aba0719c1c697ad2383a7067ac3c94cd300eca9404a942bc1af7da9eb5b050076369198b4372d4e01c8eb53a0589c53ff3b20dc8328041d0ca1942816f3063bc18bd067840069bc1a2c0a3066b018aa6b4) (cond (Nat.blt j 18) 0x41aa323f0fd2843af5692e3074060ac5181bf47fb06c1c1bfc2af060fd9201aa124006da5598014c8041067941b3c06cb1206a85aec197b060dd7adf8c8b07fc19fd23d0fb00874220488473ac5622e0301c4f8018280cba8480402ea10817f60670feb84804aa418394ee3aa5e81069ea5d294ac1021f2d4e812ba5419e5001af753c0709c1cec073a81b6906cf41b2b06c9c19ec071fcfe1ac98a01a3c3f406fb41976063c97901b6b068810060b888cb0c1b23243c8d951bc1a343ec638849632a040060b00372a54108192b63b5fb5f90f3125060d43800624068e1591000fca95057a6a32d52810fca878042f00c84e53b04b9419bb2c006c9c1aed064c002950d41071d0eb01a3b3ad781831068fdf95687ba54a05aa3fa94864106aec1a7b6ff63ba52a05c80ef99c11847eccdd206af8006ba0fa57e41a753e50638c1b3c067c60ca546c15b4064a81a2c6a2067a0bc01c6f3321f13303333be06bb4398a066d01a2400fe955054e7727f96c1dcbfe5b0403fa954143bdcfb98a04c3300bd068d41ab72b922206bbaa325528108a06a00daf72bfa6c10ab0f0001abe32706b9018b906cc819e75ab06484193d06ed01c6678cd97fc1ab13af3b326943632c06acc7172a3952c106ba599ae1394ec10b7dcfeb8a0400ca8328048001a2737929ff41a2b7b1dcbfeab04e81fd3fa944241 (cond (Nat.blt j 19) 0x1062c41c3606afd1a41c3e0b6067afa9bd4ec14600ba632804072409f911841aa6071bc3001963064fc19c9c807e47e226843f2673fa46306646b274001b3d101a33320b74e53b04c8773fade810371ff96c107f2fe331001cb542c7286fc1c9f885a407398ed0ed54430141ab00628a12a58e81073d418ff6a106eb01c81a2deb93209044e81f0bfaa72d4e81010064e019bc6246f8060e8ff818a206ac018360a7061e81d019f234eb4ebe5d294ec106dd01abb2a72e923823e06095ee41bb40002a1d10157d060f53ac0372a1012770ab06d8ceb018363fa061f8187606ab028c06f3301b7406ae41b64501d6012e34b066dc19330619ded41bb04a7060842060ec1dc1f8fd16ad32a20019b6064c9ed01baf06080186606ac89d17f94b882a17262a3c84e52b04a908c15e48ca125886812f6b97e52b07a98842410a506b8a5ce98ac1060ef23aa5e81501c2307b070ac186e001b41ba1f2d4a8107927d495c818382f00a1015cd0acd43022d0018e0062f0c237001b2e06ab401cc8081087320805b8509c18bd06d9832674cbb019c0394c941065809cc1ba10109418bb06d90182b06706e0c87208055e84b87e52b04193d27006df8006a99b80522f1019a4060d1fa03060a01901acff15e2e1f94ec1067c4006dac1c276be22ddcfeb9a0419a17e54275ef067fc30679c1b3e06cb94 0x41b74334374064eca652905dd405f606fac1bb3546d41c6d4e406ca01cbf0feb518043fad4a0166e6604664ab4ac0ae00b53110402d4c8411f65e60dc973804ac81c76071d0192b2b65e3441929066b43f97dca1dbf44067cceec1aeb1ff17432d5ef27152006596a7fad6815230da95380419b93e01a21705c0072dd2992941cf1070841befb9721090418f50d87218052f49b0a5ea06da09c4193e006f8032cc941ecb3109041bfc06fe927f5001b6e06fac1ba5072c52801ceb00ca765043d86d85ac985d8c0254c0c13bb06ad819e8eca9309045841bf8874a93b041ab84b506eef63fada81064d41b25017892c08073941cb1072ad8f10d18c838d1e81f03fcae81c67068e018fc064d8a9c18ea00eba850469d2f81bee06f883b803b215411791a0069f01a6c06ae81aea06d813cc8066a836f473c00eca64048e4087a642a044f44fb6bfada81001b7806dc56ed2a41aed0a02538419b506aa41bee06fb1394ed80190c5c106ec51c81d01924064b01a41c3d06388a856b81b3a06cd9f9018f22b24aba8dc96a07b2c842415be00fda84072bfae6813a7d8fca6a04036a59011a106bd00073896cc1e10e5cd4206fe81ab35a126d47022606dd80073856c9281ca0606106ea41dd0e1cd16516c0bb932aa072a403b21d41563301d3b06ef01bb01df9d1901aa71018ad06aec2f81875))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x439c19e306c3a860197b070913061941a27063fc7b0193f43306ff01c3c0699c1c743c1d2606cfc19fd4bd291a0fb02fc1db73684e00a30618c04397a44af076d92e01bbe4bc061892fc062b06f981bb1581a81ca20eb1323a61ea4f9501a61066f419756b1070891068a440fb06500ca96704032a58011ad06ccc4d818ed064a41cae06cdc1b294e1072d818bd12e0fa4367a106fe01db34ac06eec183f4bc06bfd2e41ecbf01e81b635b9018a13d91066e819ce8d3065c81bff381860068881dad070dc1d31069e819361e706ce8d473ec962190466230ef1cb8c446f0b94ec62557d3633a3eb6320904192225d886b52e403725d0106fd0183b37c76b003a1d8bb2d442412f8001b2c1f9063c01d3a018841c284ef2819b306037c30196b06fe07060e419fb1e05fd0e92bd091a5dcc3941b214b90f9072c81aa97232e72bc6e52e94682f4018801c272df37b4ee065a81bf71819fa064b83fb21601073e17f4cecdec18fb1a64a084a962a041bed2e407106a98361d0a010765eb017f13a81a3206bd12b018a02e27ec47d325074c97e818ea33806c9818f8017ec1bb800c9842041c2d06fe41bf352473e5203ac4b70a806be81cab0f2b63e52b04bf8006ed435c6dc1c6f5ec2bd5ea064a9db92c13f819f2071f41c7b070ac1bf906fdd8064c148819201255fe06fbd3a49e018c196a5f6 0x10778c1b3e071ac1ca106c065d0953c7f2164a8cb53a048945a97a403721d0100dca70041c6426242f26523331c412981960ca442c1328651a0402e5454100b9103041b6106ce4a240071ed00719c1dbb072941b3406cd81c6306400fedb4041a402d4c0c106b801abe063c01b2406ae9c881d7906cd83fb6620169bb61f659281a7d964a0418c8e14ec1bf31f20da853806a172c6c11d147a1e406ce41867328510a043b2592010da832807fb254641a8c953a040731a84cb3b047070b50001c25070901c26071d81b257ed070e01dac071a81df755b073d01cb006da58dd8d58cc1bbf0dc9538041ced734603fb65e0122c0738002d5094152206a980372e901074062fc1af906bcc1b3f6bd06dbdbdfb1bed6c1ec9fb5b055d96ac7bc36a192010da842804afecb32907fb2c42411b63b25a8176c1ae0d964280469d90b2c6c146ad8ec64a041bfe001b646ec0719c1af67be070a41bb616a1b2d6c10688c89478005ec57400d86440436190a011a62ab06ae001c03fb2d41072a41c7106cc97b003fae101621065b43fa1ce012fd0fed87804f99e8c19395e5070f81bad06b961bb2d681018bd3f4eb84f41b81ca6447b8ea83bc1d28685071d819210e9069a419e5065f419616b7070d01c2643506aad506ff81a29068b440638c1b3d0c1c364bb4b772b06adc4982a213254a810a1003) (cond (Nat.blt j 23) 0x41ab4079e8406fa8edd5903568071fd5b11b97bc9c939400ad45db41be34c19b3627234102ac1f881f8062b41def072a81dfe073a01b77072f01e691c1ab30c1be9069cc1af73b6563073ab63aa52815661ff071f55a91c17b49c138c00ab76b06f851066c58948c803721c810a81f5062a82901881c06301ca7077ec1cb9073941e66066b0928196c063e018b60739c18fe0d7ad3849b91a81c7b2363ae52816f11f906db4006ec9598182e5620029c1e003fb25410a0781b003b72c411c1ce006dbc1cb40798403fad4c16e657ad8e964a041c74467267101bbffecba0907fb2e86410658c18ef062b48897881bab53f0609d4ec0072bc1e3c069981aea2215e106ea14f94d94e807fd06797fb2e8e4106ee80072b818c1cb806d9c182f072b01e39077065fc1f4906085606bcc1b3906e941aef5be7b9069d402190881078d867457f47c998366a073b579003fb29412a02f2001c63072d41b6446c071dc1bb22ae87a954a049cc00786ec06467a069076001c60072a01cb206d841829078cc1ca67fb06dfd6e01a6f23875006ba5ecc1c41dea066bd88c1aed469071c08903b49a9bac9a7c954a040070f81e3307590cfc1df1071b81c72072901e3106f065dc2a590a012294fe4ea5bc26e0d6d41b7c4209832109054f5fcc35ff5089c9a45266001c3b076bd8072b41b3c060901c6f (cond (Nat.blt j 24) 0x1067c89895d01b60061b80074901bb3061ed7d0e0e1072e838838c2842bc1941ce6078e81ea50e9098a81ae12673bc21480ab52b52a5cf41b3f00d073dc3a01bf0061b042660a81418d699e06cc81c24001d2206ec418795f20bf072e03b619201071c01cf507a8819e40ec14462706fba1b2d4e810d8632805688193206cb818c1c20001ce0078d044fa2a700206ff81841881936063b81cff001aa7234073f80073ec1bac2b400c8651041ba9061c57a81cee311fc1ba7065a418ef86cba5a0772e84241002d81d02898072e41e2d073ac1cf7079e01e7a0bc06077c06fd01bf2074ac18819e4067881d6763607678e066e880ba2f809b70192e064a818e80c6b81cf9227064c018bc062e8d57a317f41cad4f347c2a0001ca40b5072e1f0bb77b06fc418419e163506fcc1d2a0678c1d660750730a15dd1c2e4d077f41e2c073a81cf6079dc1bf777f06a841b2506e8c1cf81b922e1489818bb0e5b2d4e813e3062e0f578072ad7ed1e93c49f806e7066dc1df2072d81e2a073a01cf4079d41b7506f85bf57e97ad3c060fc842804087ca54a047e1ca01b2400c0701f773b06c8c0073e43dcafb5b041f818292e00a7072900072bc1ce106ae01aac4721f40728c7f763b25281062c6532d4e810130af76f06f955066d58a41cac078801cbe079ac8d87e86062bc2b4280a0c1ec1c7fb254241 0x43c8182600ed96504a278066b55e419690618c1931a8d642a04af91ac9e085d0c281829631a042a084201001e7012a0e8068d01d2d0f6781ba0060a8036e60810e9075a84bc2ac906f946201bab062cc1d28074f81eeb068c59c001d084814ba5ec00edb630436ff323464320064ac3a765b94ec1001e68079ac4ac49438c3c429d9fecb509041d39004321104acc02d940c107b919a57981cea26c071801d63ecbfe5b041bbd060a4c86d42c1a9cb32a041d2206dd5ffc1cbb00b950306086542c1068959ec1b7f0629c03b2d54106dd83fb6a2010da821806a32cca812f92b40689cc0da9218041960921b50b04025084810dc87180402e509417e4001e36070c402e544c1079a40190844153b52e064b5fa4394aec989f9418692f1632b50b061ea58a81063cea5b14ec1001d2e06ef418a5073b01cf0074881eaf07ac43b419f50f3601de4071f4832f2e61850e007d2e96697ed061cc1abb06e067c41b6106ebc1bfb074c0f9b6a3ad6c176673463306f990aa14681dae964a04acc1cbd4f4001c277af071e41cec073f81eab0e40e56302e906fdca901873013071e03a02982d01a81d2906ee019f00ee6362f30fb081db52019fe0039c1ce6074a01bb7061fd2a7d864a04afcbc430f907aa81dbd3281c2902c81a01ce9073ec1ea8067b83b01d311003b7204163f663233061ac9a00))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x10fed74804d94d99d3614e8136774da83a0419646b6a83cb2b04372a1601001eab074d05941a6d12316b07c9c1da6075e81d68070d44c439c1e41be706eec189fdc18ef061941901c316e326925acc5e17d4809ab18a41969621063c41ca7068b4007a9c1eaa074cc4c01e01be6063b81d67164069b01bba06191b881da57f6070c09a01c3421ac85dc706598196a5f416a076ec3c01a701220e65002d944c1076989f41c81eba5a00749ccb56b590a946c1060e82fc5982068a968cae01d390e00019670728c32e992015fc46f065902eee98c8241074d90940073f8abc98caa81a2606399dd8007a801d27129075f858c4f43ec2fc1c5d06fe41865069941d6006ecc183d6bb341b01bbf0639c1881bb7681eb4075c81c7b76d515e8b06313124be01a6b0700da97280442ad060d0182c2a5066e819762b62ec0da942804a9444314be708650c2817018c0079f04fc1c7712506d06eec18e3074f04e43dc2ec940707ac01a15d84b452f45b3068f5e06ecc1b1f0699c1a6106ebc18396b7581d6e075e8193f064ec193da94c53b040190854106546087da94a041d2d062b04e82b003350da8728041828064d95f80074881cfd074c01d741391330f10ff0b50674c1bef2a2060841a3d074d81ba9060ccb0f37a706fc403550d41073b81bb4062f3fb2d4641381d30068e6a1f552c132c3290e8 0x17d6816689bd0006cc5c44d41852fc197b1b9101d670656af077b01dbe5704eb4ec274d86e52b042bc2a18860147201f91979f891d51952f01978077ac02d8c84106ce4021d098107db05e41f296bf546b81ab66fc077ac5b04c0c16e441db9072da1f254a81295e41b7f00eb6250761facac133e590a4d873a0419aa417320a04b10197f963cb2b07fad486413fb13601ee86986b0c62a060cb65bacac106aac1c2147327d2600a246601ee01eea076fc1de1492c0196c00dc9800458c68c1aab1a900b52130402d884c1065cc9881977073acdf41f8284c0a04ba1c1a35d96e52b042a10420123a001ee417e00b6523041af706bd41af133020dd803729081062e293658e815e75a556906fddfd559de8419bb064f41de00709c1a23001d6b17a06a89ba01db5076dc81a007c9568c1c2206ec01a20066f01f20ecafb9b041de0070955955ac1ca107690fe41d2d074a4500ed8650763b29a81565378062cc19290feda4805498ca5ea10ac00c3fb61201178062c9de1588dd558c19266b95247a6001d643c5cc1a7b13117906abc1929064b41ca707295bc55f01c770718c1bfb06ea419f9067a419b5065b41db8076bbb3ee6281076e41bfe0f753e6a400db325041c79072ce1d36cec1075ec5d3b6194a41008652504fb8d8c03721981008632104d8dde9d8b617acac1073d419b1364) (cond (Nat.blt j 28) 0x1067a01ab02b91098429418ac001d39062fd7ac1c67ba521090613658e8106ab61f294a810a123d7b0001de4073ed7f0ff8182d6a34ff0679ddcd19d1c000778c1e2d078c41cfa5fb061a07e01eef760062e16898d0a890b0dc019e8067a9ff8dd91981b7c00d87420419331e30a87e1001824076ec1b86c0187c1f01ae061e803b6d4c107c981e2c17107d07da9c813ec1af71f507e9819bb341d3106dcc182973d0761018217e757f0f5631a95cb2b04db01c7a7fa3720d87408041a71423001fa307a1ec06bd07c9289284800feda4041d83fa9d20106fa4d953a06936d4e8106e5f2d95eb2b07fb254a415b27b80689819a8078ac1c72069b803e137806dac1d3f001f2707ca81e211e41a21660724f05c1fa20a006bb07a81c6067e065b87077bc1f7b068066c01b3c06ce3fb2e8a4177562f5a15a9074940371d10100dc842041b6500dca40041b5fe8d901adcbbb6a54a4162156f7f1351d01d6f3bb06d94007c906f81c3a06c4ea066981df9401b6807ecc5f0581107df019e407dc81d2e1e46019b027f066d01d280bb061c02f51fd99d9ac1aa6074813b53f0b67900dca80058b838cabc9b41aeba96b52b0436a5d2010da9418049d51f528c21d042010648c010c4001419320a05482a4ed4ac10da93180407e8073f81df1485d0188707dc86d01abc7e617f4694793b0441a68 (cond (Nat.blt j 29) 0x41c3e0ed6428040078bc1e2806eb81c78073d81bea071882dc1e7f7aa07a9418666419f4067e199c1d62068881d6607a8c7079a4ae45fc806a881de624a001871078b81ea60a08c1ca906afc1ab17a953854d07ab01ce9071ec1c77061fedb209042d41d7e964db2b04186300fba9505e901d780e21d5067c019f4663074f819fe865cb0b041d61079fa1b72568142f0798c03b61901069f41dbf921cb0b0597724a81001ca07a0edfb98a041ca50779c1de32af0bd229972c2c1201dbe2400619490689c1c7d77d52c00dc982041ab2079e41d64060c81ee706db01ca27352d8914f01de40778003f66101ed8fb6b05fd81868060a81c7407d8ffb2c82410b500eda84052802dbb6bee6c1078d90b0036a5981075f80077cc1c75775460066f5184d071c4182b77d100078fc1df207ab81ce043f2f80052101041d23073dc4078f01e3a066f43b61d201532060a01e75061f182fe84db53a05ab02c81ab7240077b81df36f443b07c841f3b069c0018c84c15786e7074a41da5069dc1e72061e41c615418ad075941c730ca962805dc060be0af57484db63a055d01dfca7cb53a06a36d52810da732804491ec80071a5da41c374f6069b400779c187207ccdeb81eb70fedb78045f48841ff2078e81e363ed281d39074dc18731a72418ab77b5271403b2e84117f6003ae95c1069b5486e82c1 0x41d796a107ad81a33067ac19ef2684ae075c41d21fcb3219041be2062901de607c9fb7f2ea8107784192a772d681234001eb2072c41ca5066941db906dac7c8fb41aa91000a0c41e7339bc81f2811dd019a487fb54a041db777c06da4dec7c03b21ca0106a9802c1e3507ab81ebc06cbc1d69081ab106abc1c35075d41dbf061f4196742543c077780079bc1ebb075a01af806398a078d1fb01efd075c19e003150d4187dc54a043b61ca0106a8515003b6e50157fb6e8241076ec189f941db906584ffd0d81c58061dea3655281070b01e7506a9213714e814200ed84280400a0901e6807ac81d677e3264075a4607e80407a881ea46e5079e81c81879070a41baf06cf41b3306a94506a8419b9076e5e7e1076d4193d72c0628c7901d3907694a062f4b561f714e813556f23c1ae0062a1173d62672a002822079901e6606cec1b31076ddc7bf076cc193b0709d80065321041e7f07abc1d647e0261952cb1b041a2b1b407be5e901d650ed8538041f7b66a072b01ae4079fc01d8c90106ea403619441865cb1b04f066c46f0fcc1d35074c41d7d065ed7fb5b0418b46ed96dc53a061b714e81962cb1b043b6592010a8632807b67ed6c1a86db5b04036a54c10eda848043b6a1e0127b1f272b0799c1aae74dc53a043b5d0a01014e81869067adc0748c1d6f068ffb5bed6c106299e9c1978)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x41f2953600282406e8ddec1a6b5ba07cf01bab060b4182906e9c1b7d0e5072a41c6106ef41be90788c1efa060fc1d6f0c182f4fb101b7306cb41ae107c801f280dc873805c881b781346705fd063c80077f5dbc182906fc400a0841ca607c841db406ee8183c078a01a68778060b13e040c1a747705ea6313b60bf76573a063c19ba129cca817a47a10779ddf419bf00287e07bc418237a007799df019be001b256f86664a57eb6a526807ad9eb4007aa41eab07bd41daa069c9ac819c1ee507b9c18262a7296cc18e200dc962041a630b44be076841d7b0779c1a6f063fc287b060801cb74a03350c1c6b06fc41b7506b9c19c1dfb067c41e42801ec1ff40608c1df7082bc1d01d899c00af2fe46c1419f818007a981fec07bc81da76af07b901deb07dc019a307d901da52a7077d460adedafb6b07b6bed6c13cbed1a419ef3b2a7ed6c1067d01dbb7f29a81001dec06f34980007ba01eec07685ff49f81ff206ec43718ca01069a07c41f34682141a3a067c8826f075e01d28079907001e7e07ba81d7f069941ebc072ecb77f0a1f419af43f0778c1ce906dd58c72c2c11fb3f606bd83b21c601002839079ed66fa07cc0277c066b0a07781e941b723a41f92c1ab00018f107b981d7b541a610a1b41a631ec07ae01d73076e5fc8886dcb5a041c3c581ab606ab8d380079e01ee0079e81ee4 0x43881b2906dbc1ae1067959c41f2a672081f6607cc95cc1bb73af3e06af63c064c4006da81d2a7e26bc3f60ff6a977a06da019307e56ae062001eee07d901f305717ee060dc0064c01eed081c225ea06fb03a818705a3071e01ef307c9dfb41836074a15c01f63001f646da0619d4cc19230630c1e391a3081d27077ec1f6207cc1007d80707c981b3b0f60e9061b41ca15a707abc1eab3771a50f04fc0f107a9c3c8008282f1c5001f3064ae18061957c81a7d00ba307041d3406188032e80c10be078e40595061897bc1ce6063f81dfa074b1298b07c8420f10e40e9071f01e6c01550186152d06abc1c31078a438c284007fd544c1860063e94b17b41f3d06ab0b84b9823c1aaa0a2d81f3507ca41dac07889b060ecbac1cf22f3001f3c4d2060fcb80b941aab5ec078c41c3d07dc94ac02a1910136ea8ec96a0440648ce9c2b83faa1e0106a983981a81f31336075c01da856d2285f63aa5a81001ebd6e6078b0e34183a063d94993b8206a909f01f2f6c1da6215003a15d0707b91a72f001ef5064801ebd30b060e018f407ccc1ef907c842c01ba4335063c979579c182600b53150402d4844153e077c81feb6f306a817d83944f41860060f003eea5c1070c55d418330648c4a84cb2b05df3b7f2a28150000a8740059d43b69d201063dbb6bee2c1578001eb37fc07ef41c62073b81eed) (cond (Nat.blt j 33) 0x45073981d6e06fe84e01b3e06d898cb2c6c1067e5fdc1f7600c64350474ed061e501280ef76fa8dc64a042e81f2c0b9001efa58a065e818a40a0ac1dc307dc41dea0ed8638041de756607cc81f640a3c41e6d07ac41e636a4068bc1876074c419f50a6113a81ee31250ec064ac0202829501978062881d4212906b881c6a0f10798801c28284c1977062841d02862062cc1973079ac192f072fc1d67071f41bf30f006cdc1b7d06bbc19f367f07ce036a58e011220690c1b7806ce9fc03a82de9f714e810ea7a706dd4193d7f26bb06f001f7107cf41be2521cb0b04ee61f714a816b8665064e8007994d07fd01be706fa44076bc1d73073bc1ca70708c1981f32078ec1bed067b49d1ef0206af59e58cd9e8a07db81f3a57b06efcedcfa1add990193900193a07bc01e64070881e3a06fb019ec301949cdeec1cee07da41dfc071a81d7207fa41c2c5f407fcc1be60a3a01f6707cec1f29fb6320905fa53811b8186c525067e5d881f204ef6eb00193807bcc1e62281c2a5f207fc41be40a18430a3981f6507ce41f2707799fd01aae068901e380f2072d81d3e06fa84a01ac1b2e067a9fa01f674bf061ae5472c2c15237604224ed07bf9ba40201c2807dfc283f101ab8070f81ba806b981e360edb988043980372c8c1001e3d141fec06efc1be162b103e81981921072c41d39071bc1be5 (cond (Nat.blt j 34) 0x41fb12c1fb307e941bf0208946e04076a81da807aa01a2aec7fa5b05cd5cf43b1d0a010a4d01be0060f407dc06075e07e881eb307fa8282a060c01c6b0a0a0cd41eb132107b841b21060b03658ca0146e07ce81a2c06ef99effa948241060e81ee1725070adab4192b0d9721804061b0a3f9951a076bc407eb01be907ce41f7e7bf07f8850a3bca06084ad8293d07ed01ead2fd071f418f167d07af430768d2ac1afd060a0182963ba51a051a81f365b206ef8192c060ddc880068841a234675b1015619452073801b3a07de41dac06f881d2407efffb2e96410a0b81ea92f97fd071e418ed67907ae41b3d141fb407e801c251760c7e82077c5fd9eb9fe81f743b663829a9c0067f81a2042d3b5015496301ea907f802820060981c6107ff8cac1ea72f700db842045d9eac1a22077b804134540a39c32a552017f82ad0a4d01fab07a90bd01c74063a19d01eb406ed0018c8541060ac1b7d632ba1b04ddc1ae042c5a8101bb0060b42924637081abe1f31a6009067e763ae5e81078c1b8002c1f296ee74ba63a041924fea6319040183070d00141c6900507ab80181c6500607e9c01842f90051e80041f500333800233d01c0c1c7006fd01a7c08007707fb01e77079a41bf100196807bf9a070e98882873070d02871079c8e0a0bc197a065f818a807b1c28f607dd41f6907cdc1dec56b 0x4013a3f8004dc4d13f001326b8004d9ffc01362f4004bc19b9004d0be4012d0679c012c664004ac19eb004ab6bae5e81004a0484012d363004ac1a7e004a81aa5004a90c80124dc9fb5b040127ec7fb5b04012306e9c012206ed0012174ca63a0400ff7f5003f9d3294e81003f018f5003ec1926003e818e4003d21ced4ac1003ca1ced42c1003dffb299641003d41d2f003caea5d0e41003c41d66003c7fb2d4a41003b81d7d003b5fd800e9edb63290400eb2f1003a41de2003a1bd800e72780039cbe800e50798000e5fecb3090400e3079cc00e1079d000bd079d400e01ea002fffb148241002f1cac00bb7b1002f0bdc00bb3b0002e97a000b9279002e09e8006881ae800b62a2002c43b21d201002bdbd000ae67c002b418a1002b0ff400ab0c874280400a9060f400a86690029dc8c00a61f300295e9800a42250029803fb2cc1001fc03f72cc100288d90007b00eba95040067a48cc00762ac001e4ab4007b76f001dc78c0077637001d86fc00756bb001d198c00730e80028ee0619400726a80028ef22d001bdbbc007dc801d908810029327f3001f75062f8007dd00294c941001f727aa0028e623e001f6a629001fa7060b400a380a8000a3889ec007ec802d4c141001fb033801f06306206007ad0c9018280729018f86a40a28c1fe90a3d912bd0a590c073a81db606d901bec))) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x10769c29640e2075d41ffd7b40829e80ba065b56ace065e0286f073edbc4197607e001e340a9a4e064bc6073f028f307fb03e41dbc068c03a41fee0a49429650eb0769829630e1069a0365cca010c29819a40d97428042dc1cf806c981b3a065d4829bc03881a6a001fe90a7dc285ec002a58dc1078c02a6528192bba96219043d01db7068ac39029b607fa429200a5803981da10a4f82f032a5ca010668070659aea58c6410b207ad428ee06c841b3506dba93109041ce1f294e81132742931b05ba0196d0698a13658a810b9004c41ca806cc018270b377a7a9001ef307efc29ed07707f8428f80a4e02f81d790a4d82d0196707ec400c840c1581c2a064f81d38068e98b0365cc6017eb065d838819777a800193012907f881e240a2ac1ef007ef03a41dac068802e41fec0a39c28b30a2b41d380c29b707d0a306fc81bf80649cb81da41d320b476b3def93a763aa5e8100192e12707f801eee0a3941d360a2ac28b10788828a907ee839c1daa067f82dc1ab60a7a01c81fbc0a3cc29330b9075d029310af0c1b2a0a176287ca63a05d8c19242bd074bc2c4c068e5398007ef828a9061c01eec0a38c1d340a2bc1e200a29c1ab41caa01af40b007f068e0b853943658860187ca62a06e9884241003d81eac2a30a2fc016213e27c00584a80013c2a3004fca9401372af004f4abc013b3b6 (cond (Nat.blt j 37) 0x107bb83c03dc1d240c3ecdb693658a81070ec19683e27f0077b57843f000aa901efc1840a4a4e07c06bd829370c1af8061d82a3a4fd3f9077d1780cb13ddfbc2d1ca01c340a384da93a043e400fe065801f41c6a001c6d076d44bc3d0b0790a5902aaf1640e407a9c1eaf079f599d6ec193f06af43cc1a77eda951904b942c4b8c1835001db312d0f2241dc296213d074b41ee507ef41ea507ab420a48028fe571367061c43d01af30fb0c1e80075c81937075a81ce807ed000e007eec1e7d07ab419360a1cc28fc6723650f2003d43dc4c4296207657500ca843044c81830083981c630668c1d290be070004fc1eb80a9d4193b07407ac81ef40a7cc1b38069b01be9f214e810a1b41d250749caf819b7064ec1a6fa4d862a043b400a4a81ff5122082a32077f41c6306a0b206bcc3c03c83d81c01a39069a44cc286b078fc28e40650a4801eef07b95b91cd8007fd8292d0a5b43cc1dae0a5ac3a41ff41210a4a42a36065a05c42a22077901a02b01a380aa903c429e316107fe81af006e801e3c0a9c428e3061641d245819373880dc0a06fa081b6406cd81b3a0618c3b01d2250197f001d23068dc3c2e98c864169be01f848028f907fd01d7a0a0882fc395efe98ad46c1101cff065f1e9aa5ed8ec1583a213298a812f3001977060f41fc1a3400f0a3d01fed0a7ec2941fef0a49829660ec 0x10619004c1de03c4d46a44a42822075c82e81ab80a0c81c2e0a0d01cb006e0a69c29ed0bc0a5dc1aba3292c4a86ac6a909c19ea076f8c86542c142774cb32a04369c860172da7cb32a04187574a632a04186674a921a0698ed42c1da9e53b048658c2816a1066e400b20a5f429e3072918fc1be20e6a6cb52a04bf1c94186e74a962a05d2988681074d4006006ca05076c81ff407591fa028260728800c841410ab07cb459c1b6d97cb53a0420a7ec1b7006dc9fbdfc84bd18dff57b8bbdce01ab2002adcbc39018682f62f806aa44941bb3065c419ef071ec4b82b4007ca85b9c0aa5c1de616012550b0fe0fd0a8ac1ba00c19bb074f81ef209cb819ee0e3065c0186706ec8192a1242f706aa006c4e81f7306ee41eff0fc06db42d1fb01cfd07f9c1da15b90c0684e4907dc81bb80a8541de413e1230fb06df81efe0fc485d41eee0aaac197107ca02ab02019ec06db02cc616412806b882076801fe62a8073f05074f0197200292c0a73208041ef4a7d963a04197b121129069ac052520187e12106c801a6a128003da1f658e8106db81af407bc04802927068075e8a881fe001cb4196706bdc1afd06ea4187b0fb064b59a4048280d285b41ee60aa8c196907c808074d019b1065a82aa8082a2113a06d80b997883f9cb01aa6002aa507bfc91c292c076ec4d43e9107f0a4e84e003b2d5c1)) (cond (Nat.blt j 39) 0x5e00216816906ffc5c01beb0a71a607efc1c250a5b029720a6983d45e5206dc418ef5ef07fdc3a43b0296a00296b0a5b429710a60a6fc2a250f41b4073a01ce66a148b070929b2d4e810648c19a96e13e2170105dd006dbc1825063b61298c281065f97b1ae8df81d32639520a045a400a20f00a5a4e1c19a63bf16d0f3084fc1fac6ed0a2d000a10ef0a5a0d1819a53be16c0829720738c1ab512f060c81e2f1ad062b03c829a0077ac1df1061d81d2b1459c3004d039800f00a9b81bb306bac39550a5c29f214a8107fa000a5a0297c16e0e406ebc388ea429600a0f400a58c297b07c0ea0a695e844e04b86e44901de6077b0316416700dca8204ee01b650619818700789438800a5e429a31361b7077a84b02078a03ac186f0749000a6884ac1e429b206d8429781351b6077a42a5c8601009732104de81de10a4f01d2577c0a5883945a40372a18106d802f418be577061b96f8186a078f03ac1a858800a4f81d429ae060f0293a0a5d01b3d0a5f819b4066d41cb317a0e513e166625071fdde90c84c449c3adfb44ac3fd0f86941d237ee0073200042ec29650a4dc361c8201061a04dc186406006c8c19b73ac13b078e4dc4dca1f6a4e817eda93c52b045b4dcc00a5e550a0d82834077882f01c300a0905d81d740c4e01b20066901cae0e016162012c1ad429077821f2cca81 (cond (Nat.blt j 40) 0x401c7c801c1e7b0060a8dc01c5d801c6c401c1b7900606df001428ad0040a2f000c28e90020a7c400a7982f41ba512b401b86c46d07b8e06e9c18c694d063e030aab05d85b84d44d05f829b80719c1f7d07dec58c690293312f13006480513c13b13f071ac5dc19351790dca7280429b92018bd06e807077002ec4a4e06c1b206e9418468c6bc1fa91ba06c9c3162085f01ff36f1070e41b7f00d06b06c9018fd1381390ba1281b106e901806881b260da7428047a89063d01ba1287a06b82a7c1b40ada06b429f00a7c829e2123062804fc4ec4f81f770a4bd1d85d45c432e9ca01178932b50b052803068901b7b0769c1c829b472a931a0418b70080661e61418f00b51231ac06dfdb17d1b00a7b92801e7b0618d0cc36a4ca016b6a93b51b050a4c4281002c43fc40621a806ded717906de42a5d0a011bf1a90a7a429b90a1d83f01cf2061dc1afa063cc4c85b07b47b018b2421950b053e90b41e750029ad0a5e429750a5cc90abbc5c05bc58c1c2617706fc861793ec07ff820f30fe06bd81eec0a2f80145e02974205b82b43ecfa81ce506fb693718e8116e070905d41bf03ea1761e11ea0a5c429ab0a5f4296f00b520104286b7b707fbd8f254a811243bb06da000a5b840aba84f86f829a80a90f706bd43078dc1abd0fa29bd06d4296c0a3d418b40a1a5ed41fb3122077e69f254a81 0x10050c207106e2ed004781ff400406029925486810034069800ca64fdc00de06ecc00d91ed004401d230040697e5d2c82c100331d88008e423002381a0cdc00875419fd00248196a00206fac0087c8050235c7c1b330a01780a7881fe32bb0020615a300c65208f348d41feb078ec29fc1e00a2f429e01637b61ef0759c1be706594010f06e880148071e401491b80064c5980141be00050c282f0042360041f20040a3a80153401a7c00506dd0015557900622a0070a5f801c6f00202a3200a1b600a1e30091e40081f2))))))

theorem ok : empty (outer blk 41 700 42 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 41 700 42 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v854 : CC8.value h 854 = h 3 5 6 := CC8.value_turn h 3 5 6
    have v873 : CC8.value h 873 = h 3 6 9 := CC8.value_turn h 3 6 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1724 : CC8.value h 1724 = h 6 11 12 := CC8.value_turn h 6 11 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert h678
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert h789
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724, v1400]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724]
      cases h 6 11 12 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385, v873]
      cases h 5 6 9 <;> cases h 3 6 9 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v854]
      cases h 3 5 6 <;> decide
  · intro a b c d e ab bc cd de hx
    exact hc (Or.inl ⟨a, b, c, d, e, ab, bc, cd, de, hx.1, hx.2.1, hx.2.2⟩)
  · intro a b c d e f ab bc cd de ef hx
    exact hc (Or.inr (Or.inl ⟨a, b, c, d, e, f, ab, bc, cd, de, ef, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩))
  · intro a b x y u v ax xy yb au uv vb hx
    exact hc (Or.inr (Or.inr (Or.inl
      ⟨a, b, x, y, u, v, ax, xy, yb, au, uv, vb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
  · intro a b x u v w ax xb au uv vw wb hx
    exact hc (Or.inr (Or.inr (Or.inr
      ⟨a, b, x, u, v, w, ax, xb, au, uv, vw, wb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))

end OMACombCase3


namespace OMACombCase4


/-!
# A packet case by compact linear resolution

We assume a packet table on sixteen labels with the fixed values listed in `pins`,
and that the table has no cup-cap witness. These assumptions give a set of clauses
over the variables `turn a b c` (the value `h a b c`): the packet stripes, no positive
five-chain, no negative six-chain, no (4,4) witness, no (3,5) witness, and the pins.

Every clause is named by a 28-bit code and rebuilt by `premise`; `premise_sat` proves
it once for all codes. Clauses are pairs of bit masks. The certificate is a stream of
references: each derived clause is the linear resolvent of the clauses it names, and is
computed by the kernel, not stored. Derived clauses live in a binary trie. The last
derived clause must be empty.
-/

namespace CC8

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def turn (a b c : P) : Nat := 256*a.val + 16*b.val + c.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool := g (digit (n/256)) (digit (n/16)) (digit n)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def pins : List Clause :=
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,true)],[(564,true)],[(1724,false),(1400,false)],[(1724,true)],[(1385,false),(873,false)],[(1385,false)],[(854,false)]]

def premise (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 262144

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner f t s'
            | some c => inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise (Nat.land s' 268435455))
              inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner F t (blk j)
       cond (Nat.beq t'.n 0) (outer blk NB F f (j + 1) t') (outer blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) :
    ∀ f t s, St.ok g t → St.ok g (inner f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8

namespace CC8

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100b00edca50402403b728c10000001fc100dcb940401003b721c100000017c100edc830407003b2e00101a00cba8504018032a610100400ba982040000003f0402ea600101500cb8700400a700b98750400a500a987104012200ecb6404012000ecb600400fe00dcb640400fc00cba670400a700ba9670400c3e0032e19410090a300b9861040503d0032dd94100600c8765040100321d84100000003c106e009876504014900b98510400e800a87530400e606800987550401803ad9541002c01c002e595410021800ad06d00b96530400b200c76540400b000b76520400ae00a76540400960025c00819c00a90a20097650040500261d14101e00b964504007c009654704007a009654504007f007654604007d007654404007b007654204038032e4c4100c00b9831040000001f040261cdc100a00fb6350402003ad8d4101300c963104044500b963504008d00e000006f0402e58cc100b00a96310402c025d4dc1001b4021d4cc101400c65330404802d94c410105402594d4100e4c02594cc100c00865330402802194c4100800765310401801950d81004006543404000000df0401950c41004009652704000000cf040259494100600765260401001d949010000000bc10076522040200250c80100600843200401001d0c90100000023c1005432404000000af04000027c1 0x488ae594c64100882e590c641004f7b72c8641009b87c261d48641008e87eae5948641007e2e59086410069ee55086410068661508641007f87cae58c8641004bffb72c2410078ae61d0241008b07b2e5950241004a7b72cc2410088c8a07a2e594c2410079ae590c2410048fb72c82410088878ae594824100782e5908241005bee5508241005a661508241007986eae58c8241003dffb704241003d7b72c4241006d2e59042410058ee5504241004f661504241005aee60c4241006e06b2e58c4241006aae5884241004e6e5484241004ce6148424100682e4c84241002f03b2e6201002e8372e6201003a03b6a620100398372a6201003903aea62010038836ea62010038032ea62010079c3fb2da01007943f72da01006dc3b5d9601006d4371d9601006cc369d96010029032e61201006bc35d95201006b431d95201006ac29d95201001f032e60a010069c35d94a010069431d94a010068c29d94a01006841d950a01006a02a10ca010069829d0ca010069021d0ca01006883590ca01006801d90ca01005f83150ca01005f02950ca01005e82150ca01005e01d50ca01005b429d94601005ac1d950601005a41d948601005c01d0c8601005b8190c8601005b0150c8601005841d950201004fc1d94820100598150c8201004ec1d9442010058810c8420100f00fedc50403403fb7041) (cond (Nat.blt j 3) 0x1952b30b0402bd951b30b0402b3854b20b0402b1854b10b0402af852b10b040320932b10b04013b74a530a04013941a530a040137418530a040135218530a040361427650a04033f217650a04012f427530a04012d417530a04012b217530a040129421530b0400e3415320a0400eb425310a04033cfec875904026f2bcb9876490403382bab987549040223fedcb39040221fedca390401ffedcba390401fdfedc7390401fbfedc6390402b8fecb5390402b61f7edcb5390402e4fec95390402e21f3edc95390402e0fea95390402beeda95390402bceca95390402fe2a0b9875390402e5fec65390402e31e7edc65390402e123afeb65390402bf238edb65390402bdeda65390402bbeca65390402b92beed965390402b72bcec965390402b52ba27afb965390402b32b8278eb965390402b12b6276db965390402af2b4ca965390402ad2b2ba965390402abed865390402a9ec865390402a71f2b9865390401a9edcb4390401a7edc943904023ab9874390401eb23898764390401efb9854390402b2234987543904027e23eb96543904017bfedcb290401e122eb9876290402aa22cb98752904022ab9874290402a62289875429040272232b96542904016fedcb32904016dedc932904026726c22cb965329040169fedcb190401fcb987419040266226b965419040163edcb31904023d262 (cond (Nat.blt j 4) 0x1d95eb3b04046cc95eb3b04046aa95eb3b040475d65eb3b040473c65eb3b040471a65eb3b04046f474965eb3b040460a95db3b0404a2875db3b04046965dcb3a04046765dc93a0403b1876cb3b040436a95cb3b040478875cb3b04043fa65cb3b04043d462965cb3b04043b865cb3b04043965ca93a04043743c3fc965ba3b04043543a3fa965b43b04046a875a93b040431865a93b0404663e8875943b04042d378865943b040462875cb2b0403e2987b32b040373876b32b04042a3ea965b32b0403e8964b32b040377954b32b0403b8874962b0403b6874952b0404323b4875942b0403653b2876932b04042e3b0875932b040360865932b0403ac874932b04033c864932b040361854932b0404223a6879432a0404203f0659432a040420758642a0403fe758632a04017f748532a0403f83fa758432a04037a987b31b0403e43a4965b31b0403a2964b31b040331954b31b040327854b31b04037c962b31b0402f8862b31b040329952b31b0402ff852b31b040370932b31b040366987b21b040370964b21b04016d74a531a040360872931b0402f0862931b0402f5852931b04033a874921b0402ea864921b040336879321a04013f728531a04013d428531a0403a3427651a040139427531a04017174c530a04032a987b30b040374334965b30b040332964b30b0402e1954b30b0402bf 0x13ce002f8cf0a89180ca90b8af01d4c860127f0fdc98804ac83f729e010fdca88042e03ea1ca010fa8748045d0dd0cb03e9d0201a7c654a069f2552812b73a13690fdc648041d908201074210804ee3acc8424164c932a043d00477edcfbab0402bd475edcfb9b0402bbedafb9b0402b9ecafb9b0402b9dcfeb9a0402b7dafeb9a0402b5cafeb9a0402b3469dcaeb9b040462daecb9a0402adedfb98a0402abecfb98a0402ab461dceb98a0402a9daeb98a0402a7caeb98a04043bdcec87a0404a187fec6a04056be8fcb6a040569d8fcb6a040433dc8eb6b040431dc7eb6b040477c87eb6b04042ddc8ea6b04053fd8ecb6a04053da8ecb6a04053bd7ecb6a04053946d87ecb6a04046b87eca6a04046987ec96a0403ffdcea96a040465a87db6b0404634b0987db6b040461a87d96b04052ba8dcb6a040529a7dcb6a04052743b87dcb6a04043987dca6a04043787dc96a04043587da96a0404ff433a87cb6b0404fd43147e987cb6b04042fa87c96b04042d87ca96a04042b478987ba6b0403e1dc5eb4b0404f2875db4b040425876cb4b0404ee875cb4b0404ba965cb4b0404eba7cb64a0404b6476965ba4b0404b4474965b94b040466987b54b0404e2875a94b0403adedcfb3b04047ae95fb3b0403a9dcbeb3b0403a7dcaeb3b0403a5dc9eb3b0403a3dc6eb3b0403a1dc5eb3b04046e))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x13a032a336474378065603a1507a16e16c1644e20e06ceb029ce893c12c04f945f13620fdc628042b00325888100c96400473fd1e11e75cc0a1281cc02cc404100b32010468c5fc1b50bd085b0a4542cb1b055324ca81874cb2b0429d0f802b12af87c954a0401d900815803bc3b25f13801d4c88107532080401d8c98157facc824123e1f20762108041d9086012e8006f46eced5194bdd184d9450b50671310ad07412b36d13b4af3793310fdc868054e4390828b30d389f9d319428174c651a045c8a808c0fa8e1ae1001291b73eb3b15e032d4612f343d36106e5203673272ed0c75308041d4c42014a9566009543104dc82f8da1b0fdc748042ec0325d001784a02901ad312232600c6542061f1952810fdc548042a1d02010a87418049c65d2cc6c1166feb310904032e37a00feb9404f36d3392f92bf7d1f4d9d1383f7292010600610f824bf01951b8cf82a1d0a01062269a8fe96a045b85a4c652a04290842012ae0660a87218046c403a41b407521080418c03b43302b647433e20bc029d4c201534a7fdc6a06a3f71a8148017c36c3200feb98804cacac51bcce4321952010a86548050ecba4f4232b53ff00eba95043faea2013214a70690ed00ca966043f721e010ca65480428b236a5a812ed1390612bf00da8650723f69a810ca9548043f6a1e010fc874804690dd2ea1d0a41 (cond (Nat.blt j 7) 0x6a3fb1a811390e307d006f89b018d3c8fd87889804f97a49a0361952012617c1d4fac1f86fc6b4185300a95400436a552010dca5480431341361b400fda84055011810d8999d4ec3f01bc13823c0a70b2693f94a18b19dcef329fadac10dca748043729ca01202e4298288aec9de1f2cca81a9cb32a0402a588010a50dca62804daceec21c8420172a651a04006cca5eb3b044f4cd43e1d0201006ad0cd0a44ac372a1201383b801d4c9010a34f952f5fd6680613b706a009542504ac91d19b831a21a012200eca65041d019400fd8748040361d101d8fec6a04361082010600a60af12084a652a0763f29a81226005fd1848b4ff59800150c0c14ee58eb1f4b42c6803fb2a20120032e8d4122071b4b00e06720074304045d4ecc5fcddc746723f42f0074200043a4361c820147f0e987a932a072a7acec100ff93f064a05663743ae07017a10dc8a821ea5528100ff12a88111f8ec8dc82a81b859bb2cc42410da8718049d804f75e536387cb54a050c0fd9506cc2c1277076410804016d56600ca87004032a5d013a14af00ca767055d52e96f98a43fb26201377287b47bc7cc3699520107e00da9640460dc962806a3725a810a50e1dafec6a051c64eb3b0403ea3e0874cb3b058dc794295b4b14e75b53370bb309ad0b4fd41942bc2c06942c919c01601f01ee5f73e83be4780a5 0x11654ff1c1bc02a1d1011301360ea007641204f8469ccd42a1082014301301e627e0fec84805284c632a049c0043d2294b14a72b70ae53d46122d1a96342b306d2ad0f71230fec648055b83810d83fb6e60142d1f50fed988050c88a07d82a83fb6a20134a0be00a6542042f81ac8428128078081b805790ca7328041b4029d0c41ca4eb3b043729060133b3a908741080400be1771791f7065079005f1090a88037299811f30dc6548041d89b01ec3f85e004772a707e52d4311fd17927d13d53f56966d6b80ba00b321504c80ae8194371906010ea00dc96404037299013af16fa64cb3b04194fe1ca99068175f007c8a818f95899982a908053f04fc3bc4b247846c52636a2fa2b442a0be0a50e587c642a047d43c8c3ab171418947cc188d075743007c09f97955819902a0ff82d18f01c8d0cfb93e8ee92c11d91a9490da0be0ac8ab90a02f028c80e31f40f12ca3aa1703d8907c8184c07473b29d4e41007b91d91b09f18e94d14f9988298ff02bd491aac01d4c4810e70bb0bc0bd0076316041ebb2cc82412f32ad07e00764100401d908010bc0eb0d8741804021d09013a11e91bd1e1601acec529c5853ee506cc2c13ea3fe407a8598549caa50681007909c91b02a01998e0031d90015ee6a207b3f10a406826726d4f70bd0f93fb1e700ca9430450da87480438c4a81f5d32cc681)) (cond (Nat.blt j 9) 0x6e60842410ac0feca7805c8c37208601dcfe96a072a3a5ac1c8e932a07fa4c424114372a1e011fedcafb6b0432a4c6011b710bc05021e9952811232eeea9fb3b0773fa9a81009dc037261011fe1f04b447a1ab22c012a49d5cb0c8dcd85c1ba44b528d6ac1bd1ec98c1c1285a80800c964404032591814b50f526d0d87428042ac01d908810653333ab0c3d8bed69469d2a44b49d42c6a532cec10b3005187627012889b84991f16901a11d08f01a51e81fc19c816d87c964a051bcafc37190a0107632e4fe3a614032cc941ecb321907b2c8424162101398bb04a06b1cf86e06dc026747b2f54e506146d2350624730780600ff4751286432590601418a10f07810c11a95e88811f9c26a447983729920138dac50e9263a8c964a045b0ec82a10860184c952a04dd17a8c892f01acb9869802ef36742b5754792651e15a51f95a75b10ab46b0ac0ad0b374a651a0418c371d0601153fced5906cc2c141a650a072bad92817804b92bf17f0640a874cb32a042ac21d086013f3008e0b993812d83c1198372592015f942156b46f23b1b700a9642040299500107c0f61af4391ef2d5ed2ecae44bc48d4cc4e4a9dc27b84c631a061f18c681083888d42dc1f429d101198c438220350f87faa36592811330a8410804f98022f4634b74ad250d47f4a43b060218e9a8c39d0f43c1e2b32b91290fe (cond (Nat.blt j 10) 0x16b277426e5ee069ec85209040214c8010dc8328057a47c1ef86801b9ee11a403218d010dc84280403b21941c8ea96a07213acec136a3660a843080468c8daa319528127607900bd55cc6b548c6d81fc284c67b7695a71c6a12c57b57bc010840817441e536a36006515f4a03385fa06f0dc84180499323a552810fc3300710148d5bd3fc6c88949ad3bc3725520123433c2600148cbbcdf54855b56845d188d49c1ec69d3f46c01e43721d2010dc87280440e74f32bb0e84f90d24552212674eb56100dc966048c08ec3cc8f0cf802eb3791705ff1a34f91ac0750770fec87805abd8c14a1499490037219010dc8648069f721a810ee3bb42d0feda78049c0036a198117e36b0feca68049c040dca8680498cdbc500a9325059e8500ed4dd6192a4ac1ba9321906ea48424167600af56ccfdd5bd69c5d53ac5f819da887cc4843a1952010086542047c363aa5a8100ec86704372152013425701c620ca9f282fccb089c1856f93060161014d59bc214c8601feb210904600eb3250402b353b16b4e1174755affacc8641328c86eb3b07217acec1322748632a04214c42010b50a74208047f0c1f85b3210eca72c2c8e4e40f22d4521e854c85600ab1aed4d14a8026191c1009642304026109c10096425054e85812d85a525f86fc4a652a4fc1a21ec1750a74108047d8bf4be47c96b7ecc84241 0x59f14f1a996a8be96c8e8029819819c3d4bc803714217f64316bf6f9790fdbcd4d4be59ed6c4dfc2942a08a55fcbf43ba9db2d2c1a75cb4b05ba4369d4a0100a7524058c57dc29e9f725a81215430a04150c42015a60606680a865280529c824a00da0fd9fb48815d88a5bb9ae03d01fc3c81f01ed27b27b60098641044c40261504107f72853c2e00af5a253056a27c67a57e0ca9648061ea592812e40e712171ad8384ac06450d82e0800a7424054853f596614a1728631a07724c4241a86c93b0405b9a86cb3b0430a85f60ad0b00af0670a74218052a418c07e100b93270402cc84c100b921304218c860147c6280b24f400cdc38c7bd5947e03841ac3721c6016a67aa66c1825b00e866046e00cd5ee8f8deb47b558c02e4c8c13f63f04202a222763e4f24ee4fe5baec931090489599d1c51855ac91c8a7c962a04ac82bc2d4af803313bf5637b60bd1e953f1f20bb0640650686756a17a51b666556928fb4fcddb2cca8126427e223414d13b93a88d088802e4c4c143f43d46d0dc8628061ea58a810ca96280429c842015672aba7cb32a049802b429f2a3adac1016c0ca0ed94e86b58f15808fc2d07814d87a42c9b71f7e90054313059ddded3209d47e9ae57cc010c8401181d48e8a8373faea81563598cc8efb25482413a61e087a952a0436a54a0126227e0178d5fd9c401950841)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x589dcbc5a44a03c83cc3720c601ec8fb5b058c4fd51e7b23ecec1fb54219044d8ca8046a5ec073060a99e18c9899db9cf1ce95f9b90bb8d897e8fa03c43b92c996342ab75c06830ce85acfd04f4d984dc1b05062941b429d486016696bd727008652004aa83cbb2188641017a11981bd889ce15e8182667462e20cd9b81563033e5f63e40ea4ae1673f01393621330f376a2ea2a700dc872043b1a95ccdd8d2dd28d2cc2f9aec1e297721281343fb6960166533d00da87604036a19016ef0da6428041846f5ca8043d5e143f7315736f73376b95ef3bd0e672f7632e338a81245d00985210418740dc85380438529546e95776e15e567d73b25cd4447b47d5437219601542d2a53acec1003b1ac002a50d414352b7054210805db2a52810fec658052918e1c809903d84ec2f8043343572756932d6af5e53b3315bdae58d58ccb737341877005420004dba942090405b44307e70609d8a90c9c91598ca9ab1788ec02d91e890b956c6b62b672200b8323041b91842951bd1b5ca4944895014a1cc00c8534043cd6c85eb4b049c403ad0d414ac2a2010b5584c95a9d6f4eac2c51d4bf7b2a50e410ff3b6016b50a50adbf54fcc8da956ecea403721d014680dc7528051942b51c558dab4ab5d72a52810ca932806ea50c241ba9431904b3099eea4c42414a24b62780dc8528043900422420536 (cond (Nat.blt j 13) 0x418b57e85664fc32253e12265ce9889dc01dc1c88a98d8ff88ad8f0190852256e37f126060842931b069f658a81a8cb54a045a01b8edc063e72a54d81cd9f91b91a91db9dc9ef10a81cc1b9fcc02cc84417002cc40c16b032e6b66fe41e0ec8728041d4180737817b5290ec20cfd2cf5fb21a811620fed74804588ec4774da82a0552084281a82cb1b040319edda41a8195fa9addae44062f12b6a172cec113c0da8548044f0eac07a6005421105abd29c198cd498c38803b619416c2f50a18c68146d5f10f3729f594a81744dce98062f1f56213e91f6465673062060991fd294cc48fc356b6af3232e687d954a057b913004b33276a93683242e22393623a31054691c062c6a06703f67c7c97f8f987cd8919a99a18d97d8c98ba8cb8bc9aa0b1cd9cc8d9b08e03aa1d2013603b7a8fed6a0515fa583fb69201a4d962a0693594a815214632f7019e97c0bb19a98c08d995626a62fa2bd42a5e85e6542b31b0402cc41410873e63ea6b047800eb4c2d1dc06226b06765ec2e866662c232324063989c5541ed47a17d0ef07a43b21d2010ec8708043b21c6015c183563f62f42353f4ef0fed87804ce429d0c2013a767deb5421906e610864100fecb507fb2cc2417fd2e946d42fd8ec96a069f6552815b70fea8c954a076a3adac10da842804066763d77b57f3655bd5a32b93237616bb62b 0x16a96fd6f37bb0bc26f41bec2c13f53e53ecdbcee58b4cb8de5dece84b8a1f24ca811ef4b8604a76bb25a811ae01a9818f76ea06399d62c3657b87f80b90b4060e49b02990802f82a4935be0b0ad4fa6e657256453807113f77877218ff06b591ac1275e9db2cec14fb6ed076321804e984c5d804d58b1bf07aaa1b2cac1748621a04061b95ebc1965064c02d02bc906d0670086540041961932cec101ba02c42b018310b60a106255b89ec0186977443e2716a86685261a566a3a03aecb321090418660a924067c4d88835d0860112b0ae0a9060b82cc1f9afc18bb33a26100edcb105bb02859a8b1a108fc0299a90df006e36bd7eb7f515fbc6c1d36a0e810630645e4548321a05ca6a0f2cac1013a5ae418b55fb3340a3060a1d9d4dd4d41845e81813ad7bca9436a0860107da8cb32a06a324ca811b9ec9fb3b0406706b200a7544042881f418220a70723e96b37a1062bc8d59850a48d999c03729c01185d29f595281a75cb3b046c4c953892a00361948168066a6be6ae062a81f41e08c18f10908c5989f76011af0b3301a95f44ba54e901a833a51aa6ec6e85a9f6592813bf17001cf9fb1bb1dd9de9f901ec1d9fec6983dcda92f8d16e385bcef943d6d9072844066771cf5895fad0c48b58e50848b98fd5a53fcc955872f658a810c23a133d2fb7c9c9e3bc014dc1855fcb88ce40664)) (cond (Nat.blt j 15) 0x1842cb1b04a066b4b0c9147015a018fd064f50060a1c90183a67c7e235cf83fc3e9be13982c16c11981838393b8187f1381a55785a6061a8186006088b07f1f34623c36a0ca010086522058e9581ea82bea0f2c6c10ed7528054a0c428175da84a06e50c4241a84cb3b054a10c681014f8193356e7fc060d85ed5f1be818306727b86ee063f85804fc69458418281e8772738865cb4b0458c59059468deac5c05b0053c064c43cc3b847fc6f8060b99c1ed9bb12e82910e8182ca85cb4b041839063ec5f56c4ad17857a4182f56b579060cd6fc36a14a014341e507113c13b13e06090681db858006bd4a70f00eb061c0a8dabd1dca91ad5c8418fd7ed07466337c45006467b0e46ad4611c7901c0372376956956b5ff060ec183107563b625345b4ed55c61f2d4a811bb01fb4186e1e1060b56c52954bd4c44f0ef59f45a8fcc5ac273f2b01f91ba52b2f463f3b301c9002cc84013e90cb3218054a05a42e006b77210ea27d4a16fb2ca782f9a9c18295af06e7e9da7eb6b04036a1c010b81dfa50ac28420610a01ec0019256726fa76056000b9303041827821930b05486cc2c17aa32d4a8101ae55fcec4ca82ec07e00e1061e5e911b8a85ae15f86d59e8ec0ca4401bdc191bc5efd1dc380806290032a19c11018777a246e46c27f6b66760af1b36783ae2bc3bcda8ec6b050d57fecb319040 (cond (Nat.blt j 16) 0x419eb2459458018e52f87244ec2f900eda910539d3e4c904d0990d85cec182753d5a71f0236088fd7c51acfc1aedadc6a8fbd8f405a8864a93b051ec8e4072c5aa0619818a20679c19e9145844f018e1065c1d91af86a54b81824060890bbfb2e92417396fd060b549d2c5cc43c45946857c44c031711a41a51af1b03eb1a66391ec62706d3fd0d86528045b88fc05311a027a47701ca9ca16984f44e018bd2f006e061981966762062901878061d1ae8182042a7365265240ee16212d7fb6cc864126400db43504947e22f162a75db4b04580306788187b0618469c8b46a29db6d2c1066536061b06a86cded9df06a06a47a1fc06c4006185cf418736b57fb061fc18a57b97a10a75208057c96fb613acec17f56751680a5210805f896a5d842a04057c5418ba13312e064060f1ce0186e6b07f672c4fa0e45e406177227d061e838818b3138123061b01893f0183406281ef1489dc0193c06313f066c911d7b96e97a9d7f26721af6c4b5976a12811647bf2c3fb5d6010fed65805ded1573d6ec84a0438418600d7642805cb407767ae4e44266aa7f03f40d7520805fac02c840c123f7e475da94a056cdedf6a7ecec10da865806a1b2c6c186a932a04021884010d86218041f83e8280284056c6a07e66fc4ea0b45b40628c19ab061b81864060987660005421005595ebc2d0875dc84a049 0x1061e5df4032a59014e43bb06b066d8bd08063b019c18ae063d86ac698192b063360064b8e00e87440403fae1013403b610c12b000d8740058884e836a5920152173917b6b56bb6ef84a952a04ef405eb7e5064062fdea418e5060062ac6905fc192406870ce419be7c2f0186d775796adb00ca8620555f03a02a1259c818622104ab748652a049b8ded4fd7b52ed2cd0d4ec8eec35e10e6fcb3109053f93b04013ff63b29a810fe87480403fb610101ef418a517c177063f018143317e937b4744b74b548ae179cf850bda9418ab2e4060ccdbc552d3a6196ece84fb873c07bc3555a217b176063edf4ccc018a2066d42cdb062d9e8018a4062f06f836a4ca014b34b52b63aa40ef179612a4ca815ba42c060c056ec7e66a23a33be0da74280418a72e0a74cb3b054a0df16d9ca98c6813e8240084210804182f6e53a60e8721804369c86013b74f32f36ff74a952a069f254a8137401ec16d895762818387603c18aa774061e018b02c187216f16a063bd31cc9019b3209ab69bacec152336d2263e07bb060a51d97e48e80361d08152a12047e4e8d7eca6a0403b2ccc15aa01ead6c445711418332818a576f061cc1975061f418ab185a859418ea380372a0012fe23a23b3291f6a7acec12633675f57b53f401cd1ea16b803ae8d41060bdcdc606285dac186f065c418790629c014c8401))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x13e662c2752bb6764754f073c7604744a66b200182962f1e80a80648dfb455c18b57b9063c419290a40651bc2f06651e3065a030658548403fb29415a44bf1ec7781b72e70018270a606485fac18ef0649c28818c79831ba2ee6631e1065982a81f8dec18ed7a30fe1189ddbc18ad3223f64f762142b2b20676235ff3ec6254793ff061f528c1c9a95ce509d8c6811ae3ef06e24fc0fa807b1377138062955cdeec6d0f854ec07b00a728197d062c1ed194fc2ff4028c18fe7e8063b018ea1e31be0658c1ecde0dd9e895a8dddea06dddb06e049d67a06a20fb064c81b1be8463e788e5dd8d90ed9cd990acc6c13ec5ad72a951a04f9804f9063edf9418e9067ac36590a0146b06791a81cc86a250acc6c142aa7cb54a06a72d528187a942a04ebcf80f94ec0062107a063d5efc18e3067941a601ba0c90fe2018a7466065d9eadcb5195a8698acc6c12673e24f201e94dac196c12c061e403b298015667ae57600eba6304698ecc03b2e9815c07a1074066fc18b71b43672fd102128061d54bd58df8459c1a005fafecba39045061fd8b5e8ccd889cc9d3ac0062e06c46b0193107506936608694376e0e900187152d7bd140073065a4187c7a0153a0efc1bc19ba2f8063c018fa1af1aa064bc19cd91ce06903cffb2cca416bd6e366d6296b525d84a79b3b20eb6f9a7cb52a05c01fb41c01966 (cond (Nat.blt j 19) 0x5b89aa11060d0197c065d8196a25eb03d4b063c93f17c818fa00dcb33052e07f9ffc70639c18edba3210905ad1ad831d482010ec8658043b88e8dd4cac372a5a0112762586ca32a04066f7f57f3671060fca060b4193d065d4181a8419637a54f54b22645e9228223066a0eefb6cc82410ed5ea00dc8760418fb00dba350418f0062b8196c060d81a2e061b83a48dd3b018704366ac6a86ba320ba94219059bc39cd800371d40153c0f386ca94a05db2a4e811b30d763280407ec060d97678061a07fcec9c1f354ff0e061c0390c9c34e64306b6632d86eb3b047b806641fd695676309f7fb2c86411f032448fe41ac18e97ed1f7065f03802d0ec4cc03069802d42bd6c51b87b29972cac12fb07d33c5401fa1f5065e82f82c8ebc18f95c7b9edc4c92061ec9062e5a8401d480810da7208059c4cb01ad8e419610054201048e996a4ca8152f46833213d3361730874208069f24ca8174a932a04fdc0639060a47c87b4197220bc4bd0fbcf061062fdf8ca66b0656330b64ef2f662f1e11f76f31e21e82f2fec932904363c85ca93a04cb14a40fea932904032a4cc11c03b2a481018c87ac86818b80d991e064a819f80698c2bc798196b67462e2bc2bd3ab0a92e62e3ba9320904193b2e673f6e943600182a0689c7a47901969069bc192a0a50a9067d019247ee063c819861bd1cbc49bc2 0x10715a5001adad033315a86c006a35fa5fdc7a4193b6276ed0c00676b86b262a32e0d872180406bc063065067064d0835c88d9d206ac5ff019b0061e90d41a5bb9bf99728ca811e53a85634717f56b506ab19a53a4193b627ed8fb6b043b61d2010ed87280424b33b155ac1c6da99806390d00188eb121b2edafb6b05ab93840063a5addad5d060dc181e0c35d4c201064b01a7c061c1fa83064c16a818667f006381fb18d18d8193a247f938476fe064995e04064d0af0edc19ae1646606e66f657c3a130f6624e234e01acc18356de69c064adbcc18236bb064bd6a5fbc18bf7eb064e5ab5aa465ff1fd5771c19331726a71419ad0649cc8cc915ece4e12bd6af33e6f910186f75dc94a04aea50f2c2c1001a74066913d4186e7bc065c80069a1ac576af060c5869ffc192b7e76b77eb064d403eea541572064b8ec419266ee5a46a85fa00ed874045b12e818ff6a3235062e4c872c2c1061b0183e06ab43724ca0100c973105fa0a91af1bb0ddc3b61960163786dc32a042a1886014b50c39daad5bc3b6a1e01010399fd2cd8cc1925ca9fb3b0435f41f5a86cb4b054d47d44d06a84cc1861065dc0359770ca813760fd87a621a041974a6dc32a04183d4aa0ed654805dedfca6a040157b837260a010035ec37700322d00353e0020668c07fc6787fa6763e222f22a0f306706ac018b0)) (cond (Nat.blt j 21) 0x10ed652804ccc693b7f25a81536fc9520907f24c42413a90d79dda81b92e058446fe002bc18ff7250629c2c02b190ae4fc066ac1e17a419a54e876f42825bfcf281b625695a50649c757107b1019f90638c19e7068a57bd9c4c38ea1edd50a4c6c13695e572076832e17f06c53213f4b66fc87a652a0407240ad0ab0a96fc00cb435041ae975dcb4a046c1ab0192c5e8241edec94b8d94ca879806ff0628419330a74c2a82a0299be5389da4957f064841a230053200041b3b5620d7210804035d49014f3066881bd780197c3ff6f275dcb3a0532a10649c18ed5a54b2c2c173e37d5bb0648019bc062e019ee0691aa6a6943cb1b05784c881d24c72c2c15267aa32233d6f40018e724288a0a02d0cd98d38418bb737767065cd7b418e906b932cb1b0419a200c943504d86dc93a05db7252812803b61901066f818ba64dc93a04af03b590a01063d000818f9002067e000639c18bd061cdbb41d4186f0780760742c58819ed067ad68c19e7062ac18a906294183d6ff0679419690edb9880578818b8060a018f8062b3fb6cca416e56e1065c5adc9cde7de956bc3b5d5201065a9d7724e81a93cb2b040324c941932cb0b05ba9d76a4e81921cb0b05fc96b13a5f77c4f236f56c6e0001b9b8c1b01a8193b07045fb4f51ca4db88066f4193715af5afcffcbb5bdd3c4ec04964a32b0403ee8d41 (cond (Nat.blt j 22) 0x4da81a400e973a31ab1134a1fd102a487fc0e1772ce8101cf818e00e70e93dce1aa8a2c20a77ee535067902c588819be065a8193014901cf418bf0e70e60e87372471b856b5340678c2c188419bd6270639c5e003b6a1017346240da65280559c073a062f0394196e0e3734187568107dc88cb068f9d531067802b57f9a9828c3b614a017f585dc93a04aa41cd0b54cc0737062e41ac2f8389cc4306dd95ed4b819bd0aa5fb066dc18e773373d066ccdf019297e9a93cb1b040069064dde856d5f0019680bb0bf0680bd06dcc1a3833e5785c18e473e730066c18a8037218813783be064fc19250627e568b3b672306e71de419084201064e019f4063c19772528133a640064a818c2ec1902e5ca93cd477a696c15064c81a34495f070093215045064ed660ec9b6ff07e1c1a23063b419f1064d57c02339114f400b70b9062fa1b7256816237000b572c062b82dc2d8181c99dd965ac064b948c19b207f5f0066b17d99e069c5901d12f859ca72401cb5cac18ad0b50b60b47dc953b9dd555ab064b41a2f3d0522066c41f97bc19ab5f56772c19a731be418bb067fc33351a6063a44539067b453ae064c57b018f10734bd16625c8c00b472a062b019240b50b378c5767244ed774516a8192c068b81b6756e38f521066c01f57b819aa42d5f46760a02419fe063a019ec18193606699be018ba 0x40102641907900104bc18660acc6c100441ab80142ec360842010056c3f61ca01003640361c90100261ebc012a35921012b5860b34cb0b41c6b3f2cc8241b32c10b05abbb7f2ea810678439419fb0f8b32dc1b046d1d995e98f419a20044dafc0101a3c004307d000cb3a2003064d40141978006069a401819645b5005065b56fc0182997c80181aaf0070629801818bf005063f8010193100306ac000dacc00819e60020f40628400f10f20f37625090dc95280418ad098f4bd818f71e2003ac1b6f766063a01e83bc1e03b43c5d812894f419ec0b962a06799ce87481a2636d3b762e0eda748046b989819690095327042e8ca41ba35a86b00ad31eb8ed02fd5c82a18ca0136d06dc1cfc0361944110e9c196e064d1fd01ac206ca01a24622061c800ea063fd1)))))

theorem ok : empty (outer blk 23 700 24 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 23 700 24 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v854 : CC8.value h 854 = h 3 5 6 := CC8.value_turn h 3 5 6
    have v873 : CC8.value h 873 = h 3 6 9 := CC8.value_turn h 3 6 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1724 : CC8.value h 1724 = h 6 11 12 := CC8.value_turn h 6 11 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert h678
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert h789
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724, v1400]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724]
      cases h 6 11 12 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385, v873]
      cases h 5 6 9 <;> cases h 3 6 9 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v854]
      cases h 3 5 6 <;> decide
  · intro a b c d e ab bc cd de hx
    exact hc (Or.inl ⟨a, b, c, d, e, ab, bc, cd, de, hx.1, hx.2.1, hx.2.2⟩)
  · intro a b c d e f ab bc cd de ef hx
    exact hc (Or.inr (Or.inl ⟨a, b, c, d, e, f, ab, bc, cd, de, ef, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩))
  · intro a b x y u v ax xy yb au uv vb hx
    exact hc (Or.inr (Or.inr (Or.inl
      ⟨a, b, x, y, u, v, ax, xy, yb, au, uv, vb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
  · intro a b x u v w ax xb au uv vw wb hx
    exact hc (Or.inr (Or.inr (Or.inr
      ⟨a, b, x, u, v, w, ax, xb, au, uv, vw, wb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))

end OMACombCase4


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_case4Proof
