import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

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
  h 12 13 14 = true ∧ h 10 11 12 = true →
  h 11 13 14 = true ∧ h 2 3 4 = true →
  h 10 11 13 = true ∧ h 6 9 11 = true →
  h 4 5 6 = true →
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
  h 12 13 14 = true ∧ h 10 11 12 = true →
  h 11 13 14 = true ∧ h 2 3 4 = true →
  h 10 11 13 = true ∧ h 6 9 11 = true →
  ¬ (h 4 5 6 = true) →
  h 8 11 12 = true →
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
  h 12 13 14 = true ∧ h 10 11 12 = true →
  h 11 13 14 = true ∧ h 2 3 4 = true →
  h 10 11 13 = true ∧ h 6 9 11 = true →
  ¬ (h 4 5 6 = true) →
  ¬ (h 8 11 12 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro p1 p2 p3 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3
  by_cases c0 : g 4 5 6 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 c0
  by_cases c1 : g 8 11 12 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 c0 c1
  exact p3 g hp h67 h78 hl hr d1 d2 d3 c0 c1

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,true)],[(564,true)],[(2749,true)],[(1691,true)],[(1110,true)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1003c81d908601004fc310c8601004f4290c8601004ec250c8601004e4210c8601004dc1d0c8601003a44801d950201003f81d94c201003f01d948201003801d908201004b4290c8201004ac210c8201004a41d0c8201003c81d944201002d81d9042010048c10c8420100000013c100edca20401403b7280100500feba40403da00edba404035800edba20401003f2e90100000017c100ecba40404403b6e58100400dba96040000008f04036ea50100a00edb860402003b6e10101000db98004038032e61010000001bc100edb6604007e00db96004007c00cb96404007a00ba9630402c0366194100907600b9865040240365d94100707200b97650401802e1d9410040750098765040000000f041c80261d8c1001d4025d9401001b80261d1410019402e5908101500b76400404c029d9001011008764004044029d510101000b65420403802d9500100c00965400402802195101008008654204018021950010046c01d951010000002bc16001d9508101100987370403c0261cd4100600b96360401002e58d0100000027c100b96320402c01d94d810090076534040000001f040261c9410040076526040000002f0401d9490101400b4324040480290c90101000743240403801d0c88100c007432004028010c8581008004321404018010c84810040043204040000007f04010c8081 (cond (Nat.blt j 2) 0x400fb95421090401a61b10fedba804017d0fecba80400d800dcb9704017916c0edcba804017e1a90edba880401680edca7804017a1a50edba780401640edc8780401a10edb8780401660eda87804017217d0edba680401fa0feb9680400c5fc00c5a80085ac01f51760edb9680401f30fcb9680401f10ecb9680401700edb86804016316e0edba5804016c0edb85804012b0edca4804013d1680edba480401270edc8480401640edb84804016c0cb98480401600edb7480401250eda74804013c0edb6480401210eda6480401b70cb96480400f70edc5480401340edb5480401a50cb75480401a30fa75480401a10ea754804017f0ca754804017d0a8754804017c0fe654804017a0fc65480401780ec65480401760db65480401740cb65480401720ea65480401700ca6548040104b0026195c100212f005ac5d82e595201005a4361952010059c32195201005942e1952010058c2a195201005845e031d95201004fc5d82dd95201004f45d029d95201002f039c3b6e8e010059032e58e010038c3b6e0a01003843b6dca01004f832e58a01002f43b6d4a01002883b690a01004b45901d950a01005881d94ca01005d43a90ca01005cc3290ca01005c43210ca01005bc2a10ca01005b429d0ca01005ac3f01d90ca01005a43f41950ca01003ec4c81d950601004c01d94c601004b81d948601 0x4013bfed9219040174fdb921904013ddcb9219040139dc962190402f5d986219040137dcb521904016adb9521904036398752190401e5d9652190402eb9865219040133ba7421904033b98742190402e598642190401f9f9542190401f7d9542190401f51b498542190400fbfed32190400fddc93219040132db932190402b798632190401aa98532190401ab96532190400f5fdcb9090402b2323d9876090400ebfed9509040124fdb95090400eddcb95090400ebdcb850904017dfe9650904017bfd965090402a1d9865090401f90bdfed54090401f7feb54090401f5fe954090400b7fed93090400f0fdb93090400b9dcb93090400b1fed53090400eadb953090402e39875309040165f965309040163d96530904026998653090400a5fed92090400a9dcb92090400a1fed5209040139d96520904023f98652090401731329854209040079fed32090400b2db93209040237986320904012d9653209040071fed91090400aafdb9109040073dcb910904006bfed510904006ddc951090400a2db9510904027b98751090400fdd96510904022398651090402759874109040167d9541090406ffb4c4241001d36e4c4241007e6618c4241003b2614c4241003b6594c4241011fed21090404f72484241001a36e4842410098661c84241007ae61884241002fa61484241002fe59484241)) (cond (Nat.blt j 4) 0x772d94e4100ca7fa594e4100c9ff6594e4100c949bf72594e41009c6ea194e41010a7e6194e410109f66194e410098ffb650e410099f72e50e41011d7e61d0e41011cf661d0e4100d848effb590e4100cfc8ff72d90e4100cf7fa590e4100ceff6590e4100ce48df72590e4100cdfb2190e4100cd48deea190e4100cccfbf66190e41008c7f72e4a41008bf72e18a4100fb10f7661d8a41008aff72d4a410088ffb654a410089f72e54a410089772e14a41010cfe61d4a410088772d94a4100acffa594a4100ee7e6194a4100edf66194a41010a7e61d0a410109f661d0a41007bffb590a4100ebf66190a41007affb64ca4100893f6e4ca41007b772e4ca4100797fb58ca410079f7258ca4100787fb54ca410079772d4ca41007877254ca41007db6e54ca4100fbe61d4ca41007aee994ca41009bfe594ca41009b76594ca4100dce6194ca41006d7f72e4641006b7fb6546410079bf6e54641006bf72e5464100ef7661d464100697fb594641006a772d94641008effa594641008e7f6594641008dc687725946410068eea19464100cef66194641005dffb650641005ef72e1064100ea7661d0641005c7fb64c641006abf6e4c641005cf72e4c64100e87661cc641005a7fb54c6410068b6e54c641005e6e994c641007f76594c64100c8e6194c641009976590c6410098cbfe6190c641 (cond (Nat.blt j 5) 0x404af43c854951b0404a9643951b0405b7872951b040561862951b0405b3875931b04053d865931b0405af874931b040539864931b0405ab872931b040535862931b040428852931b040429652931b040465542931b04052d865921b04057f874921b040529864921b04046f3fc854921b0403fa853921b0403fb653921b040575879321a0403f7659321a040465549321a040574427651a040572327651a04056b875930b0404f5865930b040567874930b0403e9653930b0403e4852930b0403e5652930b040421542930b04053d871930b0403bc851930b0403bd651930b04042b541930b040535874920b0404393b4854920b0403b2853920b0403b3653920b0404b9865910b04052b874910b0403ad653910b0403ab652910b040525879210a040429549210a040526427650a040524327650a040522417650a040520317650a0404fe217650a0403b9421530b0403e9415320a0403b5425310a0403a1fecb76904047e2bfdcb876904047c4edfe9876904047a4ebfd987690404784e92b7dc987690402b7fdcb9590402b5dcb87590403672adfed96590402b1dcb86590402affdcb9390402a7fed96390402abdcb86390403692a9dcb7639040369dca76390404644b5d98763904027dfed95390402b6fdb953904027fdcb953904027ddcb75390404abd987539040273fed6539040277 0x69ee54e810149292e54e81016fd92e54e810138e9ee14e81013fa92e14e81016e592e14e81012f69ed94e81013e292d94e81019c9b8e1da54ec101b861d254ec1016bd9ae19254ec1012b72db64ac1015b69db64ac1012a72d764ac1012f2e4f64ac1012972e754ac101ace61f54ac1012872db54ac1012d2e4f54ac101ab661f4cac1011ef2db4cac1012bae574cac1014ae5974cac10159e5534cac101595532cca81011cea1ae4ac1014c51d69dae4ac1011bea16e4ac1011c69d6e4ac1011de996e4ac1011b69d2e4ac1011ce992e4ac1011a69d2d4ac1011be996ccac1011969d2ccac10199928292e58a810199212e58a81010fe9ee18a81011ea92e18a81010ee9ee54a81011da92e54a81011d292e14a81010d69ed94a81011c292d94a81010b6a2d90a81010be9ed90a81010b69ee4ca81011a292e4ca810119a92e0ca810119292d8ca810118a92d4ca81018b61d254ac1016de19254ac1016d618e54ac1016d989e1da4cac1018961d64cac1016be1964cac1018861d24cac1016ae1924cac1017f61e54ca8100faf2e7546c1011f65974c6c1013ae5534c6c1011e6597486c10139e553486c10109290ae46c1012c550ae46c1015d612e5c68100f869ee5468100ff292e5468100fea92e1468100fe292d9468100ee69ee4c68100fd292e4868100fca92d88681016f61d2546c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x400609661f592c1001823987d54b0405f1cbd954a0407edcad654a0407eba8d654a0407e9a7c654a0407e787c654a04077b5eda7b984a0407ee5e7a8b964a0407ec5e9a7b964a0407ea87b964a0405e5a7b864a0405bfa8b954a0405e1a7b954a0405bfa7b854a0407b55b9a8b654a0407b35bba7b654a0407b187b654a0405abed9fd3b040663965fd3b0405addcbf93b0405a5ed8f93b04063d965f93b0405a1ed9f53b0405badb9f53b0407b3987f53b040663a76ed3b040633965ed3b04067db64ed3b040725c5edb3a040579cb8d93b040577cb6d93b040637a76d93b040573cb5d93b0405a6b95d93b040623965d93b04056dcb4d93b04066bc64d93b040669b64d93b040667864d93b040565cb9d53b040563cb8d53b040771987d53b04053fcb6d53b04053dcb4d53b04063bc64d53b040639b64d53b040637964d53b04063564cb93a04063364cb53a04063164c953a040531a86b93b0405ef533a76b93b04052da85b93b04052fa75b93b040535a65b93b040527a84b93b040529a74b93b04062152fa64b93b0405ff864b93b0405ff53aa54b93b0404fda86b53b0404fba84b53b0404fda74b53b0405f5523a64b53b0406a7536a4b983a040534a4b873a0406f84f5a7b963a0406f687b963a0406f452ea4b963a0406f284b963a0406f074b963a040528a4b863a0404e9 (cond (Nat.blt j 8) 0x11f73b952d003b0182c0fea87806a3b65a810ed9648042842a1906010fea74805924c86811f0526004dcaacffd6d407274fe1b2fb662810fcb868040521cb9ed3b04ea17b0023d1ed46d4ff63386b954a04bf0ef01826001868ecfdbaa0406e7dcbf98b040061bf2bb6e281001877cbeb98a040061d72bae628101ae7b63e5ac101dfe9ff2da8101df69ff25a8101de72dfb5ac101de729fb5ac1001874b87ed6b040061c818e3987ed6b040771cb7e96b040771ca7e96b040061b2e1fa5ac101fdaa3b71a81001833caedb6a040060c723b6da8100182fa8edb6a040060b5d871fb6da8100182b763a7edb6a040060a4183e87edb6a04073fa7ecb6a0407ec73da7eda6a040060d663b65a8101cd71fb65a8101cde9fb65a8101cd69fb25a8100187ac8eb96a040061e1cc69fae5a8101cbe9fb61a8101cb69fb21a8101c9f1fae1a8101ca729f6dac1001824c87db6b040060881873987db6b040661cb8d96b0406ff63fcb7d96b0406ffca7d96b0407fac87d96b0407f8b87d96b04006182a32e5a8100183e6f7a7cb96a040060f1fca1f2e5a8101bce9f2e1a8100363b0026af0018367ec62fa87b96b040625ed9fe5b0406bde96fd5b040627dcbf95b0405ffed8f95b0405fded6f95b040060c661fb56c101ea69fb6d681017f72e3656c1017ef2db656c1017eea1ae56c1017df2e3652c1 0x107019b9403b54d4100d954305a94cbc18bf6ff00d952305d2e54a8106a5c6c580b500183615ee5df841ee1e8799f8cb819c18ac6a20b72a064b932a0419bcd932109041f80060cc5cdded6061cd49c39c1a003659541063cc3f2a1e017b4061ece6793290629c29d0860167c0ad74b632a042c32dbb4ec10fe864805d2e4ca8100fcb6406197b4ec16787fb060caa1b24ec1c65ed3b06a3fb1a81748632a043ea1d2010059002e550810fcb548044561ee5528152b0fcb878041f807ff06598036594c1060f93c82c93063d801d9088174b532a072d7b4ec16672f1b64d32b04e2f2dbb56c10018667f877b00954350551521003b59541702a86a0b06181d2e54e8101fd1ce84d10061991630063b1200d9651041833061dc03fb55416a8fe532190489489c3f2d920117acb6e53b0418392ab0a874280445b05b20a274b652a043f2dd201004ac8845cc18333fb3f90a87328042a1086011f5067389b612d8ca81d9632190401267677e600965330418370053211043b654e0100db957041822db53219043f2d4e015f6061909f9d8d6062f97602e1e00a8644042a190a010fea7380570fcb84804998b998f15eb2e7b56c1642950b0590a546c166f0a84208041d0842011bf84b932a04c86542c100182e241d8c8601235963d52b040531480254c8c1849321a059f50dc2a10420100182d13f)) (cond (Nat.blt j 10) 0x116adb63209076d94ca41061fc1d4c82012fb0019fd1f606c060e5ff8193a06536e009530307fa54c241cb6e95b0439058cadc3e9d06017620076412044bad93486c1db641090402e1900100b864205f8c4819ff2e7b4ac17c2b6196e4ac1874b93b0418b20a60a4007a018a91750648c193d064bc18fd005210104014c84017dea401d4c541500194c941067f15009520304cf03c81cc7d85f03f2d8e01765b63d92b0401e10628418fb32306484193506091ff4193c0bd33b33d32d064943bc02a1d0810a874180403ae54c16fe5e40e4009632507fa58ca410f600fe95505886542c119cc04d859818ee2ae0affe52109042a9d2d88681cb6e52b0407bc061d9fe5ef98441a27063c018ec0f30eb0ccc0c8838d6f02f0025948c173b063ec07ba061d06cc6d018def160689418ea0f1063b818f4064a18258a00254c9415f90639693194e81d952109046f654f486c10639167a6064865ed2b07197b4ac1061d9d2194e81067069006b06adfbd4e838002a1d181075321804014c848153b062f439c3b66120133e0690b8875b93b0407ac1a621fa42f1eb81bd4d06065902f44f84e8390186e0fea718042fcb0e400a8712047d8399886ed95a04833b0628c38e196e4ec101e9c18611a17e452f00965370403fb65417a70623803658d4107800d953307654c8641061f14c03d83c003fa6101 (cond (Nat.blt j 11) 0x10ed00192d377066ecb941ec4f818b05fb2bf7777752e10fccb8e95b046ac5087d068ccc1d006b4193316e0ea642b91b04196a060914ca442c1009a018ab1a71aa1291390f487b932a045a83ea1ca014c00658c025509417b86fe521930b053f45b40262062945e0a2ba09a8868d1f1db8192a687a802b966d132068e818a436b36565b932a041aa9007532604825cbc51e70649c1d5cf45f99cb8e93b0660c8424165b832a040db6521904bf940e7008e599c6d44b8187c0658c5cc794f37fa4c8641009321305c9c7068b84a83cc02e1d00100b8644041ac18fda8fcb6a058899801a3174b653a043c9da72d7a4ec10f7001973064ec18741ad1261c55fb0680f216f1bb64c8641063d9d2e18e812f37b9761120232dba4ec124380022d1a91224670e2063cc4832e3a5ac10630ed0018eb22a065b48ac0259494166a16b77e6e44627365264e2b65d32b040150804107521080418be0a74208058864c2c13b746106e06700890197f06f0619c182c069d419605ea0645b213813e0b5718c86803e402e5d0010c4c4c8d98dd24c868143e064008801829658bc5f43d819750608c6b418645af135064ecd8c1a72064dc1961009632305980b1d7b819fd0bf0c1dc2d4c86015b10792b90e063b13d007f99d19c999818e41b61ea0bf542a1d02017dd2d4c28174b521a054a4dfddf406018b1 0x11b10611b8068810e818ff1f21c6b50a83c1ff1ce87882c6e3f2da810096513041830061805ec03fae181068a4e84eb518418750722672614fb1e50fe8748046ee1d2e4ac106e1e10019e4065d8ad86c819fa4341a0063e434323fc1a21a97341bc632951b04182b1673a30019e02b4063dc1a22066f8cb0bf8c98c885f002590d417f37310a8060a58ca542c15361733a00743108061ed8ca81631950b042a1c86015c0065a8ab418f01e3718ec1b019f306785b066dc79c8e4e16b16c2c72291a2242a04f86819dc5b45b87ac28803fb6441636065c8af8ba01e83f2d0a0177142b651a057d10ad4c681535fd9310904d8800659c03a5954163e0b3067a80067ac4bc5e7fa5482410b200196f06aa818e663116116200cb765045cc7c85dedb655281304985945985a059deb402a0069fdfb99c07f05d44065a019660751610c2b87c01b4b13c748652a04027e1722f81710019bf069f19b47e45c83f2dca0106788c35fa819a6185b42a85c11e81a81dc4b5d8802194d41535061fd79429c84201061abfa4c424172b631a041ac0069f888c18ba6651e7063f83e9d0a0113ab64d92b044f1fdde846ca9fb656811b50a80f90f3065d00064c019b5062d988402614dc12ea2e4009540505efc0254804107e7f4161436304066985e83f149532109043f192e0ca81065b8cc8c887d86b41936)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x419fa00cc58f58e528d10e62790cb874804c90006cd819ef13f1b01f21be1b200d962504b141a60068b92985fc6cc5f01aa217e064901a62a65ed2b06d97b4ac10679f2bfada810019ea32a1ab0c891729598794183a42843000ca8640419e40019e832777c7ec1a96a8069f05885fc1a3c6ba42ca75ed3b052f46808dc03b4c9410669418fc964d21b04006790c906941fc1f803a58d4120ec5adc9f72bfa62810ca8748056fd4f4036484c100e9323040364c8c100ed327041829063cc1a71001a2e067f05b468654fb4ac1063c41a6f0019ba2782ea27000e9653046f06a003b595c16ac17c068f0186e001d8842012325aa2207ac06082e1764ec13690019b4ca8e96b0419bb00ed963046872bb662811766b3067c402f0069ac18f8069c419331a038032a11410fca4180419f20fca42804193a0feca48050b8567a0c3f29d2011ff1667c02686702ba26006400d963304591cac7dc02e8066a01a691782304b8422067c0192b1e4466434068b002a190010609dd95bb47b43f299201132060f09a81a2cb84d53b04ee4186b1ea1b64713af5634ef12c832951b041a380019a306a9cb8c1a3e063ac4b838171bf1ac0678d8f4ac46e03f2dce0100b9732041aed0a00689c66b12e5e9fcb6a04cabf54c8641067a4eb50ed09438ffa58c24174b630a0402bc065f01a371a56362aa (cond (Nat.blt j 14) 0x56e01aee06af1bc17065d003a50699402a1088122506bfcae819e006e941a6c00864220403aa19412b9d964219048c0036590c1964d32b05edc1b43f2a12010ca841804021904810780c1972141dd5dae57b4ec1001aee2a4274062988d6a1bb4ec1007a0196e06ab01b01b41a3306e00ddc19b83bd3ef1b87217d5c4fa43060b418e700ed93505ec861d6c99881a3e2a006288bf84d05b81aaa0019b63ed111fc306ef01ae306ad41a7512d127064ac9fc036e44c15e00019b400db9330504782f6068b400609c18e17ad842931b056a96b09e81aa412e00197553f067e81aea06d901a79067a0aa4294029d08810ca740804329d06010fea64804bdcde5d3231ed6f50e53862b307933f068cc3c76e194e417e010de9598206081e998816901a7e029d764ec1186fc19ff061e8ff95d0060663d067f818b7140065d0d9819a700cba81041959b58ed68418e7062d4036e48c14eab65d93b042b419fa563065e4032e1901441b650ca85480548518dd2148681748532a041961061d41ab3001964065fccf8bd9ba061e02ea06a881a3e4b616a16b00db6530418ad3418bfb65d92b041a700c1ab0f95321904186f3654ad0f014d8cbed084621b1c6bcdbc0065ecce8036e54c1533f9521090419383625340ed00db85104cfcbdcff432e192010d60ca8648046a4da4027cca8ed6b06e1b656c1 0x10770610019e406789aaa58b4c6c10ca862804cac0068d0fc50cd1a5df6a36552814246ac063e018a83fc0a10a0a84d93b06a3b592814fc06bc01b3c00a86460469cddc19a54b3642d91b04500fb41a2e068e83d01af106da0c8d80ca4208043290860106b9c64633847750b33fd43d0cb642805a9018a00794ae4f636e0ca64280403e806b990b88a4241e0791a543a5c18a8066d9cc800f77e13ff2ea7b30b50019f83e63e500cba71041a6a2ff0ca74280418e66b20e432c08df03d019a806190500f8c38dbfdcf72a365ac13b606aa802e1d0810669dbc41a38427510a041976b75d91b040067fc18e243642842c642910b05d642930b046766065c8192c0a406906a42e173a4d653a0418e1068d8f96d97646c10a70ca8428042950a1946813ec001b752ee0e70a300ed81a7306cc4bb130681f742e4203fc060490301c2306bb040e600d985505dfdddc1b2306ad7654c82410019f4067bc1b2e0c1ec7d818ab56700b95350587fe0b706b9819607705ec6fa07e101b246720108cf942a41f41a6c5ef14197b06c8d9c434b74bb06b8c487654c42410018bf00b9325041b22066a003ad0795eb0a5069a0b8c6a6ed95a041b01899b92e15d018bc066981b20001abb3f100542110418b4d9842190418a10b93fb069062c6a3b65681007d40254c9c15a006a996b818667647680b6072)) (cond (Nat.blt j 16) 0x1cbed86a04a217530a0432dc8601b7d932a06df60ca81f93210905394006a8c02e194c106be03c1585eed0bc1ae606decdbd6e56a418b7067cc0218c9412b77a8068fadd764ec10a74108041ab52a774b651a056f5be41929001a7d0eb53c7e646e0fa06db81b3c1ee06dd8daa932d8e81b63ed2b049e41a30066f2d8f486c1531920b041d8c4201001af3069dc3950b83f87952b8da91a07a07ea9f2d928106cd47a0ad13a50c40068e81b324342b67a47be7ae06eb72ba6128113a2cd1f027410032a110132a0710bc06be8290842010e128006cf90c01ba9009543105fcc1b65ca8d94b0432a1c2010861018693b566b32f010a9d90c063e2a1364ac1001b2806e8c4c444a27b4cad954a047982065e42d018651e76f506cf41935221001ba112f00ca744051ff29364ec10b406d801b261b80109508c1ba033b068b44e803b2a1c1609e84d8036a1141479281b396477ad0ad0af4a93654a8108421080432108601008642304196f0aa060ec032191011bc6ea3a406cc8192a1f600ff41abd101b33071a8ab51951cc9cc527e06de0ccc1a390c19c3a41fc1f029022ac46d5f76670a6002881868066a83dc19f27640f806db8006ff18b41a403fa070851889c002a1d10106dd0cbc1a350648c18fb00a85440401d90981141c018ff4697a5066062dc1f4196f06bbdcf4488276106cfc18fb (cond (Nat.blt j 17) 0x14ef06aa6932d8a81b62d31b04006fa01afb4ba06ca52c818641a20ac061f81bf0070d4fc0433000ba841054bcfb53bd3ad2d4294feceed1855f4e814d7f4c84241001abd06f941af84b64b74af0a9061ec036e50c1061805f8ce08c01830070c4fb0eb8a0689858418f26ee1c02e610016a784b952a04ac09c81be86ee7b006df10f043656f02f6417520a04f98f9612d88681066f8aa99901b69014a4f94aa419bd001be66ee47e06c8cb8d29026ec36152807c4e2006809e8a901b2606dd5e8dba5fcc1be306a26db7d952a0404ad06db41ab306bb92ace941bb532f2270609ccb81c283e313c061072c01b7506dcd0d6a1b64ec14785700cb8548041ca806006cb81c01b6252356106ed4cf1d9632109041be4622a4cb83a040194c9c106aa89071dcafc1abeb84d93b046cc32e10601168068e84b83d92b041a27065c6106482c176206701d20c8681418320a04190047f4a006ee8b885c50821d6d8ec1070b122f60ed8748041a32073c483b100431000505cc8281417530a041a6f7a9067f401d4c481873d92b042a1cc6010212d8c68184b521a044b53d92b057e2932d4e810019f4064f98c6482c1737075310804032a3681600feb84804fb8006ca9f9d0ec1af27f706e8c7f01be860e9cbf8fe54c43fad9201441b233148802e18d81287f48bc1b6b74b832a0419ea865d93b041ae0 0x106fdc006fc1f12c3b1261072ac1b38072910e8010840810ff6ff3949d1062f40248400106ba11a81ab24680f16ec4e62393bd22142813afd9621904ec9ce41c2d141a3906be40364c841009310205ccc02e4c541001bf552952146a3bc06f82d97b4ec100eb765043fadd20111488b3a5874b91b041bed3e1a8feb6a040061c46163066dc00759c1b324b2934cac1ca4ed3b041a2c013fc1bbf071cce801c7a4f7062b50edbe4dd50e50c92dcf88eb8fe4e901bff0678c18b9062cc5132ff66281cb8ed6b0418bf06f8c04f82804fb4730ae76b84b951a04025c40c10095103042a1c42010719dcec2066c50e10dc1ae36ad6c1c3d013d4dc212e4c6810a6009310304006ca47906a9cbceb81bbb0688d7c404f206ec81b3306ff93c43b8dcc1c6d42806be8186c061f06e82fc3fb29e014e9601c650b4210804fe83801d3342c074d41b6942a47c4c5fd6d16c16a1be01ced0a500cb54004ae41b720fec5480419ba6701f9341ba56665a406891bea9314ca816fb067fd5fd69c02190d41634a4cb52a041cf04b7061101aa1632910b04214c82012f31f536306bfc04e7070f2ccb646c1b52d91b04b8021484201875b32b06e1764ac106be400749c186c4f41a01c2a01be2b62d91b07ad8c8641069d81d8c8201277001aff4bd1a66b8065d05a418fa6f66f42b81e977607091af94a4c4281))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x6e3b65a815ec003210304cac03fae101071e10b10bcfd81b647be001c37577071d41ce90680a6072b45ccfe0aa01bb306dfcfe90290a001d085015ee5e00074102047dc9c41fc5e81b6b5e7964ed2b049bccc41b403fad9011280708820a356b4a74b34203ff001c325724213e2072981b68ca4ed2b041c802990841072a997a98a8127c1f83ff015b81ce006ea81db514032a1c0116700ca746040321d0815b56757a7267201b61015a81db1562063e021723e07a647e674069e80561063dc1db0201cbb073911856451f528c4b0a015a01c281cfdc1cba641dc1db51642790738d1f81ba406dc01c7a071a06e4ee51e654f4cac12b7084310804290c420106cec982e4fb4ac1065a84ed3b059b41cd0ed1f4fd04984001c223f1fd953190418fb071cc0070801c2c5605383ef348071e82075e41c7207181ae09951b8ec4eb8db81b363b0126375071d049da6de53c376070a0ed1d3fc001bff53e5374220688c19b3063cc8e0de4ed8b00a8751041c72063c14e82a1486016f33b647f46d07588ef0edc2cc3fae1e0122db85ed2b05d219468106cc1e88006fe54e54c418e73ba3bc3e83fc2eb0b03e6070e5dbc18ed007621204aac4761ee54a812f13a7cb9fd3b041c6a07f6ec0186418f706fec006fd0fdced765884241377009632705c90018c84814620e4070c418e54a95945418f3 (cond (Nat.blt j 20) 0x106bb8dc9d2e14e8106dbc32dd0a011ff0629805b70739d6d8d075d5822e06ac41df506b841e281b3074c93b58bd8ac9073a41cb70095313050ed39cda09f17a17981ae62e16e26e000ca644041d2336d181be50e55f3cad854a0492e45be5bc06da8a872bb61a81862d91b0432e18a0101ae81cfe5a817c5ac0cd9805af072fd006abc1ab9623627148981d2a4e50659435a717b064f58841ab7061a4dadae42073f56fcd956ac05364e56720699000c1d6b386a41bbd0bd23b08af419370698c6941867005ec6cc0071ad6acc077f069d0b0af01d264e106ecd1b90e8192b06a430072ac193f077082ec694fb17d48ac1cf31e51e41b2001c6a073b16a41ab4120077ed0e50bc1caa06ca018f0069b81ab242b4a4064a968969819385fc5fa1c1b6e7ee0054101045b030ae427531a05088193a4e9069890841b74239063c92c405a75f947a3a2467748531a0418f006b06dcae17b4ec1016917d8187247700a74240518cca81bb90cb872805ca194681238001c605a057f17c4212b106ef01ba8077b41cb60af071150bdf28010c408106da47c01cb1067cc18e7d9632090423f442f17847657606b0663b83f54ac072c8193067e7343f74ae0179d7bc7fc688057c06d0ab072c81de9073dd2c81ba4074e94d12e92d820ac1e62ac1a2015ec1cf64b14b20718d4cd2d55cd5dc19294af4bd 0x51f958888978188019b2066d819ee2c1cc0258c4c100973130418b0632931b041d371ae1018f3427631a0418b0008763105c8c1ce9066941b771310649d7dc9901c7652c16f2b40188818bc5f04f506b0a0077c538adf6552812b2070dc1cf7b8d954a0402e1c8811418b15eb3a607394196506dfc0072f81d2e5fd070901c3d5fe075e54e16d92807e17d96a91d01d26071dc1d285ec27506be01b2847f06ad01ab800da93305ad595e9173550073f401d4c8012ba4f3072cdac894ef3f7077ad0cc1c321763280cb8428040214c881428531a0610a442c10cb8328041beb06eb6e0f646c1428310a0405f306bd8b957a05d81da30719c1b45dc1be80c192812b427530a053b13f0006ea01bac873d91b0610ae46c1427310a053e005ee5ba078ffa54c864106c8ce941ba30d380af818bb5e12340718212d94e81010890fc2c2e1ba56c1001cf95e8260078e81e3e074cc2a4c820112a3e3263db63219041ae9fe95219046b0adcfd05a1cf8fc01afc001cf5065bc8f01e36072ad7841ae35f5074ac3074bc014c808173606be00073cc8e81ae1073b41c68281c7a7e167910da41b6306aa4192936a0cc3beb74d93b04192c072e01bb236b01a4b51a3070e00071941d2407381cd8eb8de09070dc1b76062b88881ba6005310104c9d442810a731080432dcca01b73d91b040078ac9e01cba)) (cond (Nat.blt j 22) 0x1001d28564075a01dac73e2e906ef81a3419f9027b407ab41da22381c06670789cd9d2a002e6158156ccb8ed5b058f4cd8ded6f72bfae281001eaa0768d5b754c84241001d6f072881d21661654f41d6107695efd4acdc81dbc577071a41eb2214fd581585de470cea0192f5347bd075adae5aadacdcdcb841bb700d53230558c9e14a15981b6c2776366f04f0336001d6d073fc1d6f63e63f2b606ce41e7d53b075c54a442bf06c9c01d908015317ba075a0eb9ac0014c40c106ff40073f18f01db75720d4e94a81cbb6a66a406ae81d660759127b81ef52f064a81ae406af96d0cb44fc5801aea07488063b0718c1db65714c27b95f35735722a553f53e16b7a556363306ae40075a01d66071ec1cfa63a07aad4d81d3a075f9ee149019b43d1eda91a81ab1aa1ed802590cc13a7321625067f41b7506acc03b6554163a0096503054fc18bb842951b041bac5265393a6716f8ea1ca89b4183a060e14a05074a81c6c82b631a061ed90a810a8210804e98197701898db82c5ca10c681079b0ee1086542c1821950b06e3650a810cb821804062c073b01c6d066997e81cb14a2074d81d347a84ff063e8dcc1aa62f47784f884b953a041d75072881c7eb7d953a057f81bcbec19685f6073c01bf0064e81b41be026c001ce9073a01d37628629076901c314aa0097537047e88902a41e7907e072 (cond (Nat.blt j 23) 0x41ca9490155f41db357eb52d51b04da0306ef01b785ac06af16a89c0eac186a062c018aa062b16e8e81cd1cd98b0dc6d8b546c16731e45e73b4001cbf074f99f81df9076781ca63cd57a076c15ec1b7600db955041d7d57d076cdfed6cd8d482e75b71ad4be7b3675269062b5b06ef5d954a569d6a40074f01cbd076a01cba67c077dc1d1c07290d2cd901db2578075f1fe96c81ee100a6433041db5075fc9ac02a5918164a0a94218047079a1fd418f90098427041da2007421005b94fa998c3cbed96a04b806999b89881bb673e5225a2001cb606ec5bed68419cc910bc1a41cabb8d932a040673074cd9852d15996b49b58ad9ac1baf6f973b755fc19b752822e073a88bc0076801d3266007afd5b81d72076914f1ef9ef1b91b881eb7076b04b95d81d7c075e8989662a7ee53e068f532109041ce807391bdd994d898f41d37070dc19610b606806eb5b57d066d48b48b00074c01ebd56c076d09073bc23b7070d01aee0b27bc12c001d2f66f201cee1dcddae41d797eb6b7567067a5fa5fb41dea076fc4575069d41c2b4bb076d41bf557c064fd599ced6b4d81ebee1f54ec14f1073864cb546c1578001d2c66c141ceb11ad81d767e86b4075d019e6568075b1ee01881eb1076987fc8f0193ce5321090558ae1f94ec173633b5a8001d29565075a41dad06efd5bded41eae0768c8e48 0x100ca7400403fb2981cafe74a0406bc201da4076817ccc5f22d017063a01aec1ce35f900d953505cb01be2072901e2c0ce9418724fb6ee3a65bc3ea5ed1ea008741705ac57b57e54f94e01db9001dee065e018f632a7e207bfc1df85e256501add9b43fb1d20100ed962041e731d8cf2bb65a813e416800ca742041d6e0fec8780723b65a81075d41b3d064f4196d37d060bd4d4272306ee41de7063bcc8deddeec1db106f00182e2ff06dc0c881c7e063b819fa077e000688dabc1cb7079b57b5a667183fb2620100feca4046f578d79da95aa57909e403b2e44106ca81d747fa5e0064e14c7fae4c641076ad4a806aa073ac1d6a072c81e255e00a2060a01a9b64dc823f106c901b282f46a21ba001cea6a9075a41e240a1069072c5a60dc41823077e41c6939fac4077f41de95b7060953b53a8ac53acea578d8d59841aad06f941c93d418bd0734f0071941dbd7f1067a4035485416745bbb63d52b04de19ec1cfa5ef1f63bc060cc9b400739c1d666a6078841f81981cae5d5077d81c662df81fa0db99d16881da6077a818200609019763f23e300763260479c806f841b9a9c1bc1bfb07187f94c82411025019e872a3f723f07afd0260670738073edbc88ed4d406a3072ac1ec18d45ad273062fc18ad062ace8f2e394ec176a37367a6761b25ea001d6107389a841dfc079061))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x4dadfa0db54cae46c1c8eb64a04da81836078a0072107523163757d2eda7c931a045cc0077f5bf5bfc036a19414bb06ed01c6e06ce8ea419b8067a8193a070a98a12f01e324f6a65d32b05a941db86336a107101bf01e2a073381ea225db9799d89dd14f41b76077908081bb2071b0d066d81a225fe641e6e001d3c7733aa3a93a7060941dfb00a7423041f63078e81c2e4ac3e00ea7328041869623eb6f95b07ae3e56c107ab01ea409d94f8cf900074dce9418227bc06fe8590cb80078941e236f5075901dbd06c1c1e7bfeb951905d996f81b6e76c72673a5350095411041ba306722362956f0fea72805ba8af82634074e5bb818e672872223a766061983071f819fc078e81c762bd062c0ff006f1077fc1d326e9076e5d8d6edda5c8dcdd4c9cfd7d17cdaf423a02bc065ad8b45897ec0077b92b41ba63a0066a97a006ed07ab41981cf76a76a507a62d39a0769943cda86d95b057b03b65520156bcbed95a0461fc6e46e8a7cb54a058b41c3757fa7c864a0721bad6c100fec8404007a9543f707688ecc1bb10c1e390ca6418045a1fc81cb4131066801df8077f01b36064901a2e071d80076801975081be9078b4bf41f3a7f1071d41cb35f6068bc1de506e9c007494d3733727ee077901f2b078917b91d80077c59ed9e403fb1d013421c1ea0301e3207289cd085ac017ec03a9d081 (cond (Nat.blt j 26) 0x41fb207ad55ec1a2b5f2079d41eb1066e4197d068f465a32affeb3209059cc3290420184b321a04ce0abc06e906f06edd006fcc6a0fa01b790d5dc1a27079c41ead535519320a041cea01ce9cedb9c1efd00d9734041b01bf01352e306ed0d1a5079b019e4204d0f94f5b00b107b8019c1c6653207a806139068a04dc1c3c0679b6d944241b65d31b044d81dfe37907493fae18e4166027b0eb874804a8dca81da9001d3b73506707295b84f801c6152d079ec1a2f079a41b710ac06ebc806fac6801e6724a1d2d43ad90a01065c81ee900d9634054d16d52b56a41eb9060074ed7918ac196f5374330d1a098c26ff23872707698a813c4c8c9d8072e4fe7622a3064b8c8807316bd00ea87404306f985ec1e623fd2fd07bd8fa8d99d80192c001e2d72f0a600d9534041be417907983fad94e4107b881b690658cee01c7d4ea0679c19f95be070e4196952542d079853acbf50e09c019e14620648cfe8072c078e828de07ac9956d7a477277e5f61daf8306f881b683b73819e6067e01c38077d01e62a64d32b05c33d001ea76b600eda7205e869d364ec17ec3e6079a29fad92810789d03ed001d2c078d1c901d67074c1c981f5807ab137785f05a877006bd81ba077e7385672d9077a883b500dc93304182f07db01e730799456a34333b31b9078941d12dcfad2f5aad8bce072effae44241 0x107e882b57f41c0c2c1ebf296a13d41ea506fd5da41e200768c1ef46f90e923042f3b80e6079fd1ad8fdc941cfd52700db655050fc1eae1840778423b03af069a01c7c3b8001fa0075fc1b82ad7ec84f36f70e70e406fcc1da122e079f41ebd5a642d469073edc8ced98f54941ea314373d077c818fb079e579ca060c43c10f07007632005a982801cac43e063a0288000b864304301dd41e3d5e94a347501dc829d18d181af00737062ec1ca507b9c1d7343c065bc1f4007a8019c3a42901ef807f06fb18f018be167079d8484da83981ee8010bcffdbf4395aac0075d9dc01942881bea5f20e7063070981ce006eb13a86ec1ea228191407c95aa83a9d0a0100ea744043a9d06010e1066a403b290c107b951b02bb2a3656c14794380b60a85318041e3272e067d81a3efeb8539041eb906aa41a6b0ea41080419be001d6d76676707ca4e07906ff4588bc01be1686c81e79541ba3568067c45857a5384fc81cb7716f42f81eed074075bc1dfe141c73063e44085981a35164071a419f3069ac5941e2d3a8459c120dcec1dba01d9819665bc63e37c33684b652a04cfcad80763078901e74764065f16e94ec19fc06980197e3bb53e078a97d5581cc019a02725a67382b2076dd9dcacc0075a5d89d8c1d41ee900ed9330403ae4dc106df4197906eed406fdc6b178d2ec1cb1596dc2e01d69)) (cond (Nat.blt j 28) 0x1001fa200b97120407bc639001e780098513040079e5480007ba002550541001ee642d001e7517f001ef622c001ea300ba831042a0c82010b832180419ba1ee6613a0067b0021d094136636d076ac1e26060c4da8db007ae62407ad8ca01f7d00cb866046cc1ba307ec8c8d2e46d11bc6dd8f96a06d46d81da10758c6e46e007ac0be0a175b28962207ad01eb6123073881c22075817a01bfe07c801ee407ebc1e72076b9de3ae3e5ac13211c182507784c94c98ca462e932746c74cb83a0713ae0e8100c7412043fb10601001f75074a01c7232306990da40079941dab7a47a50b707a5940c206fdc1bfb0799dbcc1e6b771072ec1ef95e10769c1e6d07afc1ff4074e41bf3078f0183b07e801e286274ff6265fb5e74a54763284b37794ba077e0cbdae089ccacca81d7906acccb01d2732e32d01e901e395fa07ab01eae77207a9018fc5721b907fa41ebe07aa07b41df753637e7783741e007299dc11d4007791e8d2078077f14060ed0c81ead0b506ff5dc5ed5307b9c1eb507a8c90f74b82b36bd72f1c667614da4307bddac57881d2500ed92504dac1d7836c36a0033675331bb007632404b892ad4e01d363e72e0069b8b94dc0007f901ee907ae54dd4c41d3536f3e6069b405b55f2076d11b40077d818357791b97ad081fe207adcdb54bc0362063b81cb006aa1aa81cfe5bb001da1 (cond (Nat.blt j 29) 0x40062e53ac0062e2a1b54ec10018b7875c93b040062d5cc00062d21d6e4ac10018b206bac0062c5d618ca810018af06e880062b81c270018addc87539040062af6e1d4e410018a9070f00062a01cb30018a7073d800629b721d46410018a4db87519040062881d230018a1075f00062836e1d424100187e077e4006fc87c40061f5ecc0061f03b2a1e0100187a7360018790ea8748040061dd5dc0061d83aa1ca010018740ca8728040061c9d94007abc2a590a0100186f766001eac0a96328040061b03aa1c60100186a0ca8718040061a1aa800619cfc00061996e40061959a4006190db80079a5b940079a003fb64c1001ea100fdb95040079fc03f6e4c1001e7d00fdb91040079980372e1c100183600dca87040060d849c0060d4032a1d0100183300ca872040078f40372d941001e6900ba86104007be4036dd941001ef75aa001e6b729001e6a1ad001e694f0001ee400f985504007b891c400608c02e1d441001ee200f965504007b815ec007afdab8007af9b84007af402e59441001fbf00b97420407f966f01fe108007f7638001e3417d001dff0f1001e3500db935040078cd284007ec402e60d81001eac57e001eae66f001ead009653504007aadb9c007bd802d90d41001ef4536001ef3009643104007bc402190c41001ef16ad001ea25b9001ea162d001fe76a4001ebd57c 0x4981100953170419b40a0a8024c8541065a41b337a82f600494f06de04f028360a0d01a2070c46c141b76069c9cb52e46a8e07cb018ae0a0a00214c40146f6210cb8318051bc214c860116e07a9d1bd1cc00a0c819fc067c818200a0b028662c4e82862063809a42ac1f178c18e6741f65060e9da499989c182ca4cb73a06932e4e81062b8187c15cee54681068ecfd82a4706088282147507a8c1bfd474feb9209061cee4ac1001a2e73026307bd037f2078b04b01ea81387330a0809941c2c2667ff4b243b069e000fa0a0ac19f5067adfe428251028a926207bcc1835062dc182907ec41a33341aff17bfeb9529041ffc068d80254c5410018b607db45e43dc4f4809cfd2a9307cfd4a001c1c41d84f07e46f05e05d85945901f7e065f428a10a3881f6a0a56610fa0f60ef062d41eef141faf07eb57d418b35fc5b8062ed207ce9bc401d4c8810075324041dcbc9ef612d4ca817bd065f8fed0ec1e7a6be4b43ff3fa001f7a065e41f780f507cf0197b07da128d1ed9a402e194410798828a847b077d14890901aee07ce4c8129054b247c47d47e47f4a006590013617213f07de02c47cc6d85c04fb19764ec1065d81f750f207ce41978074e818ae07ba0193a064901ef622f133062b018f0065d01fa647866647912e081df24220cbf800a0cd1f807ec06ba9a892b80062f2e1f656c1))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x16aa06e89eb018bc063a01d6c072e86007f41aad06aa41864060f41d6b7300019260b21760a1f831640a0b822e62bd067d8183407ba8b881b3606cd13f88f4af818e6066d0006aacbd01865061901835060c00064905d05d41915072e9a98283e581b7e065f9ea018b8063901cb608cac1bfa001e7b079174065ec197d7bc0608c1b670e4091f11b93ec0173065e90c51dc183d0095215051dc283d070940061170063d81f301374c1bf80ba0a4d999481321310b706fd818201c227c0c186213b0604418b46740a0e925e6066060cc1fee07dec18f4436063f000b11310a280186f063dc18fb2753bc5f853d066ec1b31004f0282600d953005e16d142d01bf312f13406895006fd4a84287507cb49e58e90d4183f2b4063f418b10fe060ac1ee1093d430a5a99c41a6700ad0ac8062e4f32a506cbd1a019f1002b04b028e0062e98c8183c27600c130068b44b1a16a0a2fc28f006e849137069fc1a7d00b95300428200a59c282a065a81972065b84e43e418ec66c0caa0182a2aa2a92b00bb2ac18182c0798018fa063e09bd0c09c18c03218ca015eb068c405c59c9181a7a0a0a019700f7065a01a7c12d068a84a81f2606098182153608aa49ac7f818b6001f25084b01a29535078e4b9018290a10a827106e8c18a16a4067841b21004ac3b64ca0106c84b883982983a9c860106e800162 (cond (Nat.blt j 32) 0x1003dc4904e4d16f2e4070d41ba95aa066fc1e7506c9418770074212052d4329c8601eb9fd3b041b700090a0c441350f36616355760a0901d6306b9c30a1a41e2d07b9c1a6f081b7f06e9c28b10a1fc1cb3072bc1f3767406ff4007be16e81cb0070a028ba007073845a5fb1ed41db30a2ecab5edd7f0287b070941b2b07d840181ce01682bd676062c81cee074a01df4075e028780a198287a0c28ba0a28018747b606aa018757b4fd52109041ab10c01059859caec1c347e90f6068c01e226a6060bfae7f56c1062e41aad0ca732804007da41e9a22f4428ba12a064ccac0c17706afc1abb2340a2942861281df707ac41d7d0679cca80258c0c106dd9d841eb6061b8bc19ac1be8158b02a18ca010ea86480418a6b86d53b05106ccd4b40064b15ec28c3a4399e7f7728630a0418e157806194329c8201068b819a4642931b041b3d0110c8ac4bc5b8283806ad880a2c4484192a2a72260710a3d99a172a862406ad028a60a1e36d4c82416a3069a590060a2bcf06f06ee028f42ad06e7c28680c9ed9981dac0086533041eb5073cd5897d58841bbd068dc1be50a29c1c7d07b941b6b06dcd980286b071ec0064905f428ba07a901cbefeb9539054ac1ba506e9c19a50ca7108047d179c1c32071c83a41c2657107fe80281a8aa02d01f392a5666461064a4a9803fae5410c29a1081cbe 0x10d7c01ded7f17f40a3c428eda86c95b05fc81f787f17f60a2d84a5fd4183c001fa9173075e49776141841df50a3943e829b8124392c419792f62f5073ecbe06fc61a90a2ac28a906bf59c830b8feb95090418a61e01ec07bd828e6073901a6807c984ec18ad73a062b0006bacdd460a2e41ff21310ff321750b040741df10a2bc480a4ad065d4bc85fcbd028f1061e818220fc1bb0a6ec21a50a29c28a506be59b831e507d84aa81ae93731028e707fc04bc3e4f800252b01974701fa40679819ee069c818a20778800a3bc1c6b12d0a3ac84ab065cdac1b0a4cc1fa312a66c071a41abb87b953a04cc81874062801e01f3600bc03f064a9065c4bb81a81da7077fc1d696f30a6e419e30a28c1af51280719c36a4569fe96219041b6800bb83e844a7065bcbb01a01da50a2ac197b07aec3c029ae2eb5c1cf14c18a4321650b04c984a7a5bd4ec1014073b85dcbacc09a9018e06a2662065076881dfa07ae01d28060fc28ba0a298287407be9106bf828e812f072e002d31760a4ac036d95c11742e916013e0fc2e1101de60c6c01aee0a6ec28e00a1f117019bc067901ab006a901a683f5fd53209041ccf064b405bd076f19d428be066905c47f0013b07fe84f4af81d670a5d18bc3e43f0f1712e60a1bc1baf068b41d2d0a0cc192b743feb9329041a72069c1f958c1fed6ac1878067801e76)) (cond (Nat.blt j 34) 0x132d1ee0a6079f0785aa4a0a2802103074895a418e112d5250a0ac00773828b71eb0a4ac18b106432b13b06db41eb307b8dec58fc498007ef8cb490761b93428b6075a81d704a26a7079e84e418d39819ae32b0a3f024fa56732c121001d4306fe44f070a1f4186f0623291bf063bc590c0a2d47a5bab658c424107e80186d0698053b15a4004e850a1ec186d16232a1360604e3066acca0a0a2cc7a42841cc1e776e81b50a48c1ca120014840010052102056841f3906eae93194a8118186907df0013e1b8712fc1fb732600fecb6041b86c450a2b81d62075a11e819aa13106698c8c7901f01e721b0665060b42821061feb930904c8c18ee0fb072841c397a7073a428fd062d8014c40814f907de254b4c6c1001a81d2407ec880a1c871e806ca0f4828b400ed961041b2513808d0639d2b41da9078ddad01c77079f55e41b7f0051e63428b206c904dc60a1c154b8066801a01d2207ec04679063981ee207bc1085d82c1073accfc1a7316106b8c01cc84410a38000c206c8c18a70a2b41941df90a3a43f829bc128492d4197d2fa2f9073fcbf01fad1c2f06062ac7947c41efb0a3ac1ce9069b41f2b160062c9cfc18b10020a1b01901df80a2d914b4065f01cfe1a607eb018297f27f50a3e1fd01f7a0a2e1ee41db67ba0638819a00018c1df70a2d506b81281a507eac5d41d7b2dde07 (cond (Nat.blt j 35) 0x41d7e4b01670714f4066f0ce47e82c81aa20a5f018bc0c18f8a7cb84a054cc1870063b819240028850c8852c01b781028aa6428e207d801d2807fa8ce551e5075d81d7c4ae1f61f806f4f2066e81d3c061cd2a81839139137060edacc18f206b8818f0465074a9695d2188681071fc1b7d07eec00a05c28e007cf83074981b53c01fe83374c78c1d74075e92b019bc163066e0cd47d82b81ea41e20a3d14e5fe81830222068c81a30061c418b84ee52d4aa0a0cc5ec4d55e8007f5828bf07cf42074941b13bc19b707f9ccd921e2075cc1d794ab066ec19211623341f50ad1e1075f59d8183e063842832072062dc1bf952c0a3cc182f001ad3b81fe6335441f878550a2f81d72075e12a819ba066d82932081b74201eea0a29818ff060f40101a93b41fe5334401f478140a2f41d71075dd2a419b9160066d4cc86fc29230a3c5308183c333063f94841fa90028f007c1be0d2141a53b01fe43333c6fd30a2f01d70075d92a019b813f066d0cc47c82a81ea01f03301600a291cf818e607b910e41a2e07e81edc8a41d2657f241fa8748631a0598c00c19d3a81fe2331341e86f510a2e81d6e075d129819b613d066c8cbc7c02a01e7e1ee1fc06fa81bb2068b0187a7b576107fc10e41d24671071b070a2881fa8728631a041ab7001fe032f2c1e06ecf0a2e01d6c075c92904ec1953a019b0 0x432e14a014401ba721065e01a24001a419731f0076841941e6b06673f073b46e4006806cb8193c44296c06cd8296e06ce0296806dc3fb2e4a41fecb90907fb2e5641ecbfd9b041b76fd9632905a91e3702db44296f0a4f40194c801061842828521b90b05bc00214c9410a48002d4c9411ffecbf95b041b765b20a1c419f4541968ecaf98b07f6d44241db8f95b046ae1d2d46c10a0d80641d6b0a290293906d842e4c86014ed06bf8192c0a4f81b280a2d41b76ecbf96b07fb2d8a41079bbe58c8241f962109041871075896f16f428710618c04c02d9494145886e42c124a064a84fecb85904a00b8650041e25001bb80a2bc30a7ac5f1b95afc19e8060a828670a2f212e48681065eca6b8001afc060a41cb048282825adee1b64ac1065d419ed0eca748040241af91a86a42a3076dc197b0dab419eb27200807ed94f05984ebb2fe62c16be000364c9410789ff648424106688dd4025484c107194287227c27d0a28028fd06eaca8994ae42c1536001fef0a7075841d13dc19bf7828e71fd201b7d0c40a5e01ffd061802060f818f71320020c28390a67428e607d909074b018be1c1b7c06a901cd3d819be07fb8187307bc818f10649c018833c1680724f5066f4ce9c0a3947ec2cc2941aa30a5f41fed1ed068ec18f9535061c819267a60050a46c28e407d887074a81fec33b5c79c1d78)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x1609066c0ca445401fd0a9b08d09dc9c419aa1000729018ab06391a06a9000a7b87efabf662810a8c09b819a1063884b81c6ceb8fd5b072e7f56c133beafcb8a041dbd002a019c29a206ec01eb2068a01a26270065f418be12a062f3b27f56c106ee4032e54410180a6941bad06e53a0aaf029ab06dd418fc06dac1979063068e50388907cdaadd2e4c6810a8c06f06d403b2e1010ec8748041a3a141a20067e01efe078d81afe0a995d2d8c6811c30a5ec193b069e403f6554107e8848818ad06fc818af001ba70a19c1e71061ac1bbd06fa57d00068c890a2a4197e2f7eafdc8a043a908601078f81db8070f030a5d81868061e01e640a4a83b2d52014b40a8f800a2941f7869ca43b2d4a0106994006cf8196c0a5e01ba058184297e06da02074079e81d419f6073f0bc80281b3d065ac297706dfd5068ac3b2dd2010aab4297c06d9818ed061cc3b2e1e010689dd2e18a810a0e029200788819a006ed8e841a6a74b852a0428390a5b422ed067c419e917b069ac0062841cf60a0c81bc1bfc06ee028f100ecb640419e70a3a81971c65d92b07abf71a81001b82aa50a5d01b3e063941b340658970a5b81b7600fecb50460a7b429e6068ac28ea0646e8065dc7d87d003fae5c128187711b80af8306eb81c62061a41dfa073c01aee0a1a100a0b01a6672a0a3b41bf60a59828326fb (cond (Nat.blt j 38) 0x429f00f417893d952a041d8006ac828ea0a4e429f406ff02b2b0a7c018bb073e01da2067d4218c8601270067cb72a18e41003c4606abc28e706ac428eb2e7fecb839041ef4728067e88ec39c1aac0a5f8824b301d7a0a7a01f2c16f7a12b6e194a41ecfdb8a0400ed0a7cc9d019f72382ffb2e4e4106ab01aaa06aa028e60a38838c3b29c6010a5e4aecbd81c2d079ec1d7972c5dc8c3a41d730a7943b215201dc8652904021948c10ec86480772a14a4116574a853a077214ca41009a029e306fac2afa0a6fc28ee07ba418aa0739c1d7100932120419b62ed26523d0ab841e30078b17075b83b2dc6010648c19bc06384ba81b330a6edc64c8281070f02834002fc29bf06f9c29e506e941baf0a8066cd5d01ee90720a8a08a9b2643c28a72818bc079bc28bb06b2c9b080a4b819bf33906ea42a20501d63766063f3aff662810a1f8287c071901eac0eb8538041c670ea85480614f24ac10a4e82aa4a86c85b0403aa1901001be0068d81a2e069814855b01eaadc86329041bf506f941ef1079ec1de50bd660002d88ec28e10a6d82a7322413b3f66281294066c019b5068d41a2bfec9329041ea61e306fc818f107bb800a6cc2a371f007aac18f00a5841eeda8ecb6a041bf007a900348d819028bc0aba029b706e84192806ddc19a50a6c41bb90a6ac1c0287707206fa440c9bb6d484241 0x41a7e27f004cc506806bcc292d329064702829068f49f81aef0a78440a1e41e3f0a8bc1d377e406d7b0066004c8cb8406706bc8292c3280636c2828077c018b6078f832e54a010a8b41ea3074d41a3b7e227c06bb429bfdc8653905eb41a818c012f6028250ac9c293a06ef42869192d06d829f532b07ac41ea3301df5007210304abc7074c040a8a018b2065f81cec0b91fb06b881aae07abbfb254e41461f254a8163b0ab072881e0012b502821101d2d2792fe141cbf0a4d81bb94b00a7c41ead00cb9330428640ac8999d5e028be074a829b8079a8ec96a04d638072941ca13ac0029330a189106ed92b429ee077981e34324079f01e6c2fbdb32109041ffd065f81b6506cfc1ea3062a42dc2a210a6801d27072e429b50a6981d89c7abf2da810b85b7c65d32b058d00077881e300a4bcc801e782a70c021d0541074955d4197a077bc1b3b004888e4a94a077b01ea42cbc8bc4a8490aaec2b43b2d9201079ac1ab5079f485d8c281417630a041e7f074f4a8019f837e84b651a04ddc2937069f8aafb27f4ec162c071cf21f4cac10680ec871804026f27923127d0075100041de32740a490bd41e6d6a3065a41e75061f41a029f30a69c1cf90029f807081a0c292307bf818bf076981daa067b01e62070e180a3079b002e1c4812e3065f418bc276003d9828bac29fc2c372e071a86)) (cond (Nat.blt j 40) 0x1063b4bb800830a69470750a8c818e441533c33b2ba0a8e81a695285270a1c81a2a068f81a3d0020a59c29a40740a8c418e33d3c16e42a75573501c270a3d41b7906df42a392e0527077fc2871068a41a3d068f0016a14c881cc2a3006388e36e4e04ef5b82f70c6ec1e722e32ea06ff138c4082a3a072b018210e906bf02d89005a41b7906e841c2512506bec3d401680cc801c42a2e06380c36c4ed5b60a9c95c0de8286e06e801b7e0a8e02a36072a86c1ffc1afa0a3c82874077f8b801bfac87d53b042cc398016606f0a8b018be072a92f13ad6d02a3e0a3f82a7056e0a7d028f2077f0af82b3a06fe01bb6063c080a5fcbcc60a00b2102872db8650904021940c106be01b787f50a1b02a3413e5720ef0058c1b018bb14297c0729c1a2c4b94e8186d0af07af65bd4ec11ec06bd81b767f3066e44f01bf20ed6bf0029ef06adc8650904a1b11e8001ca30689c2a2d068a03201a13ec2865371068c5085942c1068bc19fc004f41ca1181982ab60a7d432e4ca010cb953805fb19e019ae068b4283f06994a981af71e3b86d93b061b2e4e8106c073004e01856982b3032e0a3b19d4a06d06906be029320c2a300a7f95a52f52b81c7c06e99fa41a622a306bd078321b54ec11e107106a004d82b2c23fb2d8e410a6c81a9e3283c282b0c286dfdb65390430a8b81d340739829e20a6d41af0 (cond (Nat.blt j 41) 0x106b8003fb25c107c944b1081e8dd9cdd81a65069e0e8c5901f2706c941ef70a2f5af801a611a3a00af067bc1b3a0a7c43082b3f0a78c29e772e060a9c982a2372717072806fc1ca802f32fa0ad882b9937f6e206e064d819fd064dc1c21067a82a220a8cc182906bcc060df819ed06ce0bc8be42b610ad6e106d12f064d419fc064d81c20067a43cc2a320068cbc4be02b1737d6e00a39c1e610a3a428e506cdc2a3106a801af10a2e76d94c2410a7fc5b01bfe12d067e800aa5ef54293b07ab5780ba400828680a5a8f005fc1a13071ac2a203790a835c8c41419f2067a01b3337b37700f98350419286bb082a6e067d45d4197b66917806fe04a5bec017d0a9e41991071a429fe3770a672100f963507b2be5ac12e6064ac293b067b819e4377373064941c6d0a6f81bb90749dffc7d829bc06bb418f426814297100dca6705dfca842a280a7cc19bfecfdb6a0429a6db8f93b0402cdcc28019ea4a46fb0600718c29f60a1cc1b7f728a7c532a049f42a2406af8b804a02874dc5f93b041bbb321b90b0429bb073d001dc074fc1d7508293d0a9bc19ea1ee067941bb11ef07bbdc9401720ac9db18db9e9c1baa067e019e93ea0a5b81e7e984210904bf828b50a2dc28b306bbc29fbec8f96b041ee00ec842807236552810160760a8cc18e53714440a5a42067cc287337f068fc1e77 0x42b69775131dc86319043f801e34d406e8c29bd08da81aed32e06dfc2a710b407dac286f12f0fd44c0a8f150a2e41dbf0779c18b40abc41e3d07bcc2977001ba00acec1f6208ec85e46e4048784ef41b7f2430a60778c806ac43b29ca01281aea00f1bf4028bb0acfc2a3c06df42b380a2d4c072d510618c18330a8e01b2b0eca548046d41982a68a5cb93a05d294ca8126e068841aac0a7a428acfdb853905bdc02c6e8ed81b78076d81fc1dbc062ac1aaa7bd101ae40ed32506dd82a680a198183706fb81d74076f81e340aba0296e07ba80286e4ed41b790a6cc5076d41f81dbb062a81aa90c1ae332406dd42a670aa0a1943cc3b218a01076f01e320ab98296c07ba000a0d41f29078dc32e552010053b10acd42a320a2aff64c864119fa418280a8b4bfc03b2190106dbe1b2e56810a9800082aeb006c02e41e4190eb0ea0193a0c2b300aca41d5972e4e810a8b15fc1a227330a8a018330608d72fa601b6b0a6f02a3d067d001ae0620770b73cdf4c8ce069b0c241a21068a41a7f0a79ccec513906d881f2e08cbdcb8bacb9c3e84b401ad06107638c882d88068801a28104e01b6107cb41f2f37d341d7b13242606cb4df01a6b069f829e633a0daf02c41bf187c932a044ac3e1d07cd02a36006ac2c01d2112a0f7006a9e07cb0b37a2ff281cc2cc5067f41d780fa42180403e9d101))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x428e90b0c818242a60c1cf10acd4206bbc2863074c53065fd40a5fc2a62065f80220070181b2a3a70e506d073c82ba07fd7fe072a81b6a007fc1c01bc2abd742af706b88d902c23063c0025884c1101b280a2c8e94e9c2ae40a98c2b7e14287c00b93270419c62ab00b53230467f9073e81924072d9fe81b66001b01ad90ab841bbb0a7d41bb90a8982a600aaccd987c81bb73eb0aaa513a607ecc80a3c403ee4cc1067840254c841077ec1af000f953404a803a01ae8074f003f655c13f9070aca8018ff2b1c84d53b04a00c864004d001901947d0a06ec87ac2b6d482aba0a3b832e14e010adcc1cb10b80738c1802c200ac9c1ae3081d370739c28bd142a207f0386e41c7d07b0018c1887c8cf41bae0aa801cb006ec07a41ce20affc1ae207391fa82ae006ec829ec202ddfc84d93b0490ac943b29ce01382ab60adc02a6d0a8d41c2406ae41abe101d20068efe54c8241065b418a4122db6f95b04296c0a8bc196b007b429730a0bc2b23120db865190406dc1eb33606e9c2a7906ea47882a301c28e1072f41ca9072edf8c2bf80aae41abb84cb93a0421360adb81faa060c01ab3001ba90a78c2a2407b57a0d8dc8651904296e0abf801215428b10ec6428040587941ba31bc3b533006e8430aaac2be406e9429bf0a8a82a7d066b02a81de706af09b41ab5074a41aae273060ac2979 (cond (Nat.blt j 44) 0x10a80a77ed0b1882931075bc2933075d490789419e70a3b41dbb064a0292b06c9c2c640749c1cfd3a50c1d6906a8818e33ff070b41c2f06a063b87b8d848bbabf6e28106fb01b360a9a41bb447c0029542353a30b1801d3d00c9635041d341f00a1e0032e54c1064d8196507a841e2373b078941def0c4cc1ce72a91aa1adb8ec93a041bb24e306cc8da86a80231407b41fe5073ac1ba700cb86504a981b301a71a8002808bce06bfc2c3c073fcfa42bad0a9c01ba10a9b01b2f08a075cc1d7106b841a2937d07dac7ac1be11b31ad06ef46b8007f06bf82af40828280c00a9b82bea37b0689c1b7b069c82abb001f01f4b06bf02c39073f02af2073e02aad06dd888c1bb80a8fdf881dfa06df81b2c0aea82aabeafd96a041e3abf6da81066e828e00a9e41db2067a83a9d02010aa9018b1068981f210a89429a906f652b91b069f2e168123e06ccccb86e4007707622606bd82c33073d9ef02c310a4882920069c418b2074f81bfc081a2346f0a8881be81ec1fd06cc00225101d428ff06ddc1b250ae8cdcc6f07f01bb10a8e293214e81ec8f95b046881bbb1a70a1841bef4e7777008881cc1c82b7b0ab802a670600abe82ae806b9428fc367402c26063cc5201b2c3a90a2d81fba1b9081af20b0bc19320759029fe062b87a002210ade870a9981b2b3a807ee46e1f0ab9c2ba10a9f81bbf 0x51d82937742951b042b360a4e018b4db642190419fe0a2c41a6706ffc1a58a418f90020bd064f40082c6f0033af0030a4e40091e400b70b806626706cddff42c72077f41d6f18293d073d429a10a39c1e63079a589c19384373b50a3fc1ee10788c50b1982b710acfdfdc1a39fd531090402e54d01b9c953a046ec6f81be413c06d902af21bc07e9802630b30620b47f90828e30a4e41e3f064d01ebd077fcddc1a2307b841e2906ccc1e653b14330acfc1e6717807e9c1fbf501bb91b21e106d8c2af117d1e7134009881842c82cdfe02c6d075a81b320b1bc1d32078c142c2b28078d860affcec040abc01d260828640af06cfc7fc1b221b137707ef81a22078a02924009842c42c6c075a418e5073842c220aaf879c8ac4b7e58c8641078c800af23f078b42933066ac1fe707f9619724ec106a8c29361018ef068e01e300ab23813e072e800ae0ad182b23074a42abc3dfcc1e2b0a4c41b2d0b1a81d2d0b1a018e50a0e41a3a874c93b042a361033f40aba01d6a1a412d0a4d01e2e082a418e0072e02ab9008ec69c6c01be306cec00ab0aa7f00b1941d6206ca81bec07e881afa06aec0239602a42a35067a428ef1e51f60a6062f4192b0aad81dff775062f81a350b08800a90a8238281b280b1941d287ee0b18c29340a4c81d76075c02075e81aa3063901c2e4a106b06fe81b6222f016)) (cond (Nat.blt j 47) (cond (Nat.blt j 46) 0x10ac90d264263282ae806290032d90810a5c024aa076e01cbe0adb82b764ff661077a01c243fb0a3d01f3a002903d4a95f241eb707ae55a49881af0064c5ca91a91949a02e09fc1baf064d8fc03b290a01a8cb54a05fdc2b710aecc2b6b84cb53a041a2000ea844042ab80c1936c86d95b046cc2e8027f642b2d0aca41b7c1300a7ec4c418ac062b800ee27e601f7fb2e464107ac42b635611b2075bc8e48e829770b1f02c360b0d11e81db7067e81db10a0d58cae46c1061e81b73064a1e903a51848fc1d26122074f01bee3e70b7384915e09882a720aaa418a1067e004d507a0eb4370ad8429750af901bf117b22b2263e60b0c81db5351ac3142b2906ad47a82baf3e51e0081daf43907edc28bf06d841b69075e42d8917622d1f2074cc19a3001e540ea06dc41ae50649819f80a5c11893d829fa075b02a7007ab819f7215d82d41c01c660e722c0748800780e9076f41ba106b903b2e1a01071b80076442b3d06fb45dd0cc88894670ecb638042c704760a0882c2d2260adb81caa1d1e81db800b9540042ba9076a42abe3250a2e42075cc1ebf06d8c1d2f066ac1b3e0d01079053bf001cce0e443207ec028b832406d881d7206cf43a990a010ae06f8402a194c13bcea6fd5b0488c1979074a400e0281bc1b670a2882966071a81d60067b02ba400906e0bf43b0b0990f539d3a02b3d 0x430aca079c196b2a40689bf654424107d99aac1cfe01007f07de428610c02d94cc107be01a6114300e07d2e30e2252ac28630a6c4a801cfb070e54ec030d07c201f76094e81c34071801d6c0a0c8293e6a7004c880791c1e8b07b30b843804c42bf72f66e407dd41cfb073e41a630a6bc1f610a6b41db3072ddbe929818bf6f80adbc1a3d1671223730abb81a81ead066cc9f84b802c1e060790bf07a2e00065315042bf52fa07dcd0a51c08914dc1cf70698429ad07cfc29ab076c41da74a74a4062f41b5ab45942d43aa10a01429067f5c074f80090d400c1cda9c0142e8282f00512a0a6d8010283b0034b20024b300498ad82b7c40206c84196247e072b91ec1c6a073d0a809842ba6069a8006f1251262b53c286946b0adec1df90c28ff202bebdc64219041d76075b10a81e7e06df42a38066f0286e068841f2022e4251ac001b4acc2bbd47d073c41cef077c41def0ae8d9b82ba10af8c2b7b077d59bd4b10a02aec070c52e81f67460063e538429230a8f429210ec964807fb2546416b96bb088c07f4fd429336ba429021f254e813ef4276b8001a03fcab83f82b41df24b22028620add3fb2d964100cb6530428f607d881f60424421077b82b7c072f01ce40738028f007bd81b7a00b6422041e730e60ecb428058fbb1bf56c1066c41d3f16162282b431a042b6200a9c2981842b6d) (cond (Nat.blt j 48) 0x10adc95ec2b7c074f41d3b06a9429f1077bc1ded073e42ba206bccabc2b01a7f27246d4740f906a8ff64c824142907688ad0aa0296007cd80141b1e00440296a00306a00b6535040341943f0bf41981a01d3b0afb440a69c287d0aa9d4c018a60d1c95d41abe0a2b41f714ae071f4282d0a5f7fb24c6410e232f0bf3280aea81de0002d01983e82d4bec20a1ecae029bd0a69429e373a06ed50e0a9899c287127a4be4340acb12a000b42029e24681c2ca6062802ba8081bf71400b20b30f81c29e147b072b42cba27f2a40a6d41bb3742b91b05d2d4828107fcc2a7700bd8599f0b00f56818440a6f8342e074c82b732e01e20b70b6320805ba002f47c1ca8066ac18fa072989fc2ba02ee0a1e8065d0ad0ab2f3781ca7074bc2be1074c42b6e0adc11a018f656b06ad01d33071c42aef0a18dae0296f060cdbd41ca5060bc9fdafc19e52bd428530a042a34002ac2a858972f1701fa546611480ebc1d2906ddc1eaf0af842aed068f8287f0a2851f81f3d72b951a0461dcd48f0ba828700ecb728041ca30028c2a04fcbb9907e8918c019485c10b08def07074ac1eb1074b42bbd565068e82ae90a1f51f9cad946814790aea3721d0e410c286b2370b10ec8728046edcc004d40a33d5842bb9071f41c676f80a0e42a656ee6ae00d93150402e70e648284d0aff5ed82a6724c881f7b0a18c5 0x400c213933a26f003211a800d9238003343c5dd80103c0b0ea0030a0676d94c641001f86132203b42b741270b3a829b33e100215f00207c0a2c4033012f444143a822ed072988c01c300e42a5073800091f40103a029f60030e70a7cc0094cc03c1d838c2066bc6071f41d655a300b684a4ca81d4e17a202b8623f65b931a04b9819c5d81a680a6941ef50a0e41ca70ea72080401d08081007188176326071281c0380494423b077b02a82ac182e653b91b041f39fecb5390418819a8065e18c42b65071d91bd5f18802afa064a56801aa05a10acc419f6002ec1a42f01a81b4406e0c4882f41841c792b3223))))))

theorem ok : empty (outer blk 49 700 50 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 49 700 50 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749]
      cases h 10 11 13 <;> cases h 6 9 11 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 10 11 13 <;> cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,true)],[(564,true)],[(2749,true)],[(1691,true)],[(1110,false)],[(2236,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x10042403b6e88100000023c100dba940401003b6e1010000001bc100edb8204007500ecb8404007300dcb8004060036e600101606f00cb980040000003f04032a6101001a8032e1d01001a0032e1c810029c036e580100294032e59010028c02ea58c100180032e190101700f9865040540366194101307b00b98650404c0365d94101100d97610403c1d402e5d941001d80321d841001d002e1d941001c802e1d8c1001c002e1d841001b802a1d841001b01dc0261d941001a81d40261d8c100400cb85404000000bf04032e1481001b80261d54101e00b96520400a900c76540400a700a76540400a500a76520400a300976500400a100876500404802e5910101300876470400a600965450400a400965430400a200965410400a0008654504007e008654304007c0086541040000009f0402e58d8100000003c1008763304006900765320400720065437040070006543504006e0065433040000001f040261c94101e00765260407001d948810019401950941001a00290c901001980250c881001900210c8810018801d0c9010018001d0c88101e0074320040700190c88101a0064320040600150c9010160054322040500150c8010000000bc1007651204028019504c100d00432160402c010c8481004006540504000000af04019500c10040043204040000007f04010c8081 0x40703b71d601005803b6dd601004d03b69d601006c832e1d601004e83b6d9601007bc32e59601006b032e19601008e03b1d9601008d832dd9601008d03a9d9601008c8329d96010060edca4804012512a0edba48040000004f043b721201004943b6e1201005e43b2e1201004843b6dd201003d43b69d201005cc32e1d201006c832e59201005bc32e19201003b43b695201005ac32e15201003b83cc3b6e8e01003c43b6e0e01003bc3b6dce010058c32e1ce010058432e18e01004fc32e14e010038839c3b6e8a01003943b6e0a01004e432e1ca01005e032e58a01004d432e18a01004cc32e14a01006fc29d94a01004bc32e10a01004b432e0ca01006e41d94ca010079c32d0ca01007943650ca010078c2e50ca01007842a50ca01006fc2a10ca01006f431d0ca01006ec29d0ca01006e42990ca01006dc2190ca01006d41d90ca01006cc2950ca01006c42150ca01006bc1d50ca01001bc3b69c601003b432e1c601003ac32e18601003a432e14601005d429d946010039432e106010038c32e08601005bc1d948601005f4290c8601005ec210c8601005e41d0c8601005dc150c8601002dc32e10201002d432e0c201005841d94c201005bc290c8201005b4210c8201005ac1d0c8201005a4150c8201004dc1d9442010059410c8420100500edca00401403fae9010062c03b6e901) (cond (Nat.blt j 3) 0x10039ffb59024100cbccea61d90241004836e550241003aaea150241003bae9d5024100cca61d5024100deb7195024100de36d95024100dd83c2e995024100dd3e595024100dc8aca61950241002c7fb64c241003b3f6e4c241002d372e4c241002affb58c241002c372d8c241002c2ea18c24100bbcbea61d8c2410028ffb50c241002fb6e50c24100bd261d0c241009f26190c24100cea5950c241001e7fb648241002d3f6e48241001f372e4824100ba261d0824100cc259508241001bffb4c8241002ab6e4c824100b8261cc82410028ae98c82410099a618c824100197fb64424100283f6e44241001a372e4424101ffed6109040064dcb61090402a52b0987610904067fb504241001d36e50424100bd259504241013fed310904073724c4241001b36e4c42410019ae98c4241008aa618c4241009fed2109040064db9210904027a98721090402e265421090401ac1b10fedba8040000005f043fb2ea01008883fb2e201008802903b72e2010068c6a03b6ea201006b82803b726201001f83b729e01005f46883b6e9e01001e83b721e01005f83b6e1e01007c83b2e1e01005c03b6a1e01005cc5e03b6e9a010021ab00216f008ac5d03b6e5a01008a43b2e5a01005c03b6e1a01001a03b7296010059c5b03b6e9601001903b721601005a03b6e1601006f03b2e16010068432e61601 (cond (Nat.blt j 4) 0x1007effb590e410088372d90e410088b72590e41007faea190e41010f51a261d90e41007e372d50e41008b36e550e41008a6ea550e41007d2ea150e41007e2e9d50e41010f261d50e410129371950e410128b6d950e41012807eae9950e41011fbe5950e41011f365950e41011e8eea61950e410078372dd8a41010876e1d8a4100ffd0aa61d90a41010a261d50a41006c7fb64ca41007b3f6e4ca41006d372e4ca41006affb58ca41006c372d8ca41006cb7258ca41006baea18ca4100fb4fe261d8ca4100fda61d4ca410069bf72e464100f9f6e1d8641005effb6506410068372e5064100f84fb261d90641006cb6e550641010c86b2e9950641010c0dc261950641005bffb64c641006abf6e4c641005cb72e4c641005c372dcc6410059ffb58c641005b372d8c641005b2ea18c64100eaceda61d8c64100ed261d4c641004f7fb50c641005e36e50c64100eba61d0c64100cda6190c64100fd25950c641004cffb648641005bbf6e48641004db72e48641004d372d8864100dd4e8261d8864100dfa61d4864100c9a6194864100497fb508641005836e50864100dda61d0864100bfa6190864100ef259508641003effb4c86410048372cc8641004d36e4c864100daa61cc8641004b2e98c864100bc2618c8641003dbf72e424100cdf6e1d8241003affb650241003c372e50241 0x1017d569a1e50ca81017ce1650ca81017c5d650ca81017bd9650ca81017b5ce50ca81015c5da18ca81017a5d610ca810179d9610ca81015ae1db646c100c9b2cf646c10159e1dae46c1016e9952e46c100cca98ee46c100ed68cae46c100c929cad86c10139a0ae5c681014e212e5868100bfa9ee4c68100ede8ae4c68100dca92d8c68100be29ed08681014f21ce506c10139218e506c1014b54e21da4c6c1014da1d64c6c1014d21d24c6c1012f21924c6c1015e99524c6c1012e218e4c6c1014b21ca4c6c1012d218a4c6c1014a21d2486c1015c1952486c1012ba18e486c10148a1e50c681014821e4c8681015a150d8c6c1015995098c6c101591518c868100ba2952e42c100ac29ed50281013a53d21da4c2c1013ca1d64c2c1011ea1924c2c1014e19524c2c1013b21c64c2c1014d1952482c1013a21d6442c1014c1952442c1014b9518c8281014b1518c4281014a951884281009a7fb659241009bb72dd9241012bf6e1d92410098ffb655241012dbe61d5241012d3661d5241013f099372d95241013ebf6595241013e372195241013db6e195241013d08faea195241008ebf72e4e41008c7fb658e41008db72dd8e41011df6e1d8e41011d5283661d8e41008c3f72d4e410089ffb654e4100897fb650e4100983f6e50e41008a372e50e410089b72dd0e41011cb661d0e41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x1019b69f2e0e81019ae932e0e81019a5d32e0e810199d532e0e81011a2a1ae4ec1011b29dae4ec101a961dae4ec10118aa16e4ec10119a9d6e4ec1010faa12e4ec10118a9d2e4ec1011aa992e4ec1011d2952e4ec101bb1952e4ec101ba9952dcec1010caa16d8ec1010da9d2d8ec1019b21ee58e81019aa16e58e81019a12a292e58e810199a12e58e810199152e58e81019c21d258ec10198d9ba1da50ec1019b21d650ec1017d219650ec100feb2db64ac100fe32d764ac101ab995364ac1018de1db50ac100fcb2e74cac100fc32db4cac1018c61db4cac10108ae534cac1017a6932e0a81018ae1dae4ac100fba9d6e4ac100fb29d2e4ac101082952e4ac1019e1952e4ac100f9a9cee4ac100fea94ee4ac100f8a9d2d8ac100eeaa1accac10168a16e5ca81017d0fca96e58a81017ca16e58a81017c212e58a8100ec2a2d94a8100ed29ed94a8100eca9ee50a8100f9a96d90a8100eba9ed50a8100eb29ee4ca8100f8296e4ca810108292e4ca8100e82a2d8ca8100e929ed8ca8100ee296d8ca8100fe292d8ca8100dfa9ed4ca81018c4ddaa2d0ca81018bcdea9ed0ca81018b616d0ca81018add6d0ca81016ea1d658ac1016e21d258ac1016ad6da1da50ac1016a56d21da4cac1016ca1d64cac1014ea1964cac1016ba1d24cac1014da1924cac1017d19524cac1014ca18e4cac1 (cond (Nat.blt j 7) 0x1721940b042a1c86010015084201759210a05d52e4ac1467006809a82a194a0101bf7b3f6ea8101ddbabf2e28101bfb2bb6e28101ce72bae628101beb2bb6de81015bf72fe5ac10159bb63e5ac101ebb21fb5ac101eb2e1fb5ac101eaae1fa5ac101bbb2bb6da8101bb2a3b6da8101bab1fb6da8101ba29fb6da8101e821fb65a8101def23ae5a8101de6a3ae5a81014df2df65ac101de321f65ac101ddae1f65ac101dc6a32e5a8101dbe9f2e5a8101db5dc21f2e5a8101caa9f2e1a8100253901da1dad4aaa1ee5ac1016a6a3b7168101ab72bb6d68101aaea3b6d68101aa69fb6d68101bf69f2e168101b894929ee6168101ce93f2a2e5968101ce14829ee5968101cda1ee5968101e853daa2dd968101dfd3ea9edd9681019e69fb6d281013bb2db652c1013c3257652c101482e57652c101e82d97652c101b969f2e128101b8e9b2e128101b86972e128101afdd72e12810139a9dae52c101bfe1dae52c1012f2a16e52c1013829d6e52c101db93a2996e52c101db2196e52c1019fa16e5d28101bc12caa2e5928101bba1ee5928101bb13aa96e5928101baa16e5928101ba1d6e5928101bd21d6592c10129372fe4ec1011efb63e4ec1011e7b5be4ec1011fb2db64ec101afe1db64ec1011eb2d764ec1011e32d364ec1012b2e5364ec101cb195364ec1011cb2e750ec101ca195324ec1 0x5ec81f94e053242a84320a617c076620429310a04f941d9082010a85408041d86b400629d00a1070526310a048d57ed0b42845dca9549d906810842108065934c6c13a41a8075019884a43a83fae16010feb8480402e9d841061bd7062d418b37a277473a0a853280468c88f658c8241007632204bf42a1cca01342b01bb65908641007642004294a0a31821484201072527431a041836590c64179cb549cc42811683364a401fa082ed2e16d90a813fafe932190458ed93a4ec172800186056b4ad06506606706806906a5e526d06b01f8c03658d4100b98520400c84041d9321090535152e485b932a04fc5595f13b5564f75d8001839434cbe965a041917341d8c86010096325040258c841d962109050fd8754b93b042a1506010feb7580551d8c681547621a06ddbb4ac1963d21b056f00060d402590c413e23f02c00c840c12f658c42412d49d8c68113d302a1486015323216e50a81421930b053881d908601964d32b04006089ce7658c8641547632a04ac42a150a01076210806152e4ec152846acb9ed3b040258c0c100963130549d8c2810863108042a14820157c224962d31b0401ae1b06b2a8cb54a0400a7521804029d4901215430a0429c8420100bbdca18c68143a1660028c2d4b00875250401d48481217430a0659484241874b93b05d2d94a810a8742804007b37b4b326b)) (cond (Nat.blt j 9) 0x402a1d5012a62a47fc7ee0a2532761b054c9842c166a01af068d517a6f82565c18ec062801faa3b2da813c6341a01a4df03b0712c0a20a312700b87430437b10a54a975b642a0429ce0a24a20a30018724391eb351fc02e5d48137201ae1558192600186917c6b50a8061e41dcf25a84e1730ea875804f0a80a90aa0bc0bd0be36d0ab47b5ef00cb933047902f82fdea8381290386a3b25a81fd3210907b27f4ec1002a82fc2ad3b9fd9f913a9d52d8ec10ab0e20c2b52f42c007221f21ec1f40bf0ac77a0ecb758042f49d52ec29c2f02b9fcc2a401720fa875806a3fada810ca875804599b902a1d52010a8752804186a0ea3fa5a810640018b4087a478ddfc2d828ddc42d42949b490a80b366301a9440a963280402590d41063c40060d059c6074062c02d96ec434e0650720660af09ddc6cd19d3bcce4e841a42e81b02a42a00062bcd301c41a88281a02a0150c42010a60070ad963ed2b05efdf8d8ec2c02801ec1f40060bd9f41bc18ab0a963080551d8c2810b1482cccc8ad91806a9dc2593b4ec10fa58c82410737ba4b20ab00acc0365894106294218c8201086321804cd01957b02980364c841063069001825065062c418355b24f64b41faa86ed3b056ad3b52acbe46521630b041e4ca0ab10d81b06801e81c41ec1b81f06d01f54f17a2164c8681516320a042a14420101ffdf (cond (Nat.blt j 10) 0x10a54108076e1cca41417320a0401fa53e228773062ed4e1d95cbc3b2d960122b0ac1630a401ccc7e0196a253f8b53c2262287710a965180429d50a0153007c081ade91d842fc1d0072e1f576a063c83c1be9ecb7ed6b051063e5cf496282c6c45e4a421760b0429508601007c43f5d99ce92b418214e553b063d81dc78028c7a0284294197e060fc182326d00d9643043d36590c241fd96439053d02a818f2a3b5ac11ac12e5560fec858043944b86a69721d281db874390450f916b172b87d32b061ee4ca81071eb9fd3b04013217030398ce9113ac64ed3b05acc0062c47901a86cc1d86ec1e0193d4c19777390740777c18e10f17524019710618018327f80e12624401d8c9010ee0ac12f16d07a0720ed0e3ca8e96b041dc38c59c59471240e5963d41b04395fc5fbd5ac8b6a1bb52c1feb941905a9e14a506c1526410a044c001bc062a43a41b86cc1b018b90be0a5210804eb4cc43ad2eff65886410e22243dfaaa3fb1a810feca5807193a4ec1a5c642a0401b50ce0671ac1019686c1a01a50183fc51200fd00b8545041f401b30651aa0a8751804196572760194198d063ed2981edcf800e40ef006c0906200ca8630418a41a6062063294b54ac38ff658ca410096323043d438fb2ff66c15200f90e30e400cb752043943983fb1d6010e7c76ed2b05a8401a80a875380418f3 0x7650842411ea1bb009d819754d6e9fbca910454067a06d55d96c1fac3f04a9691d5ae064dd6d01d8c42011af1b71bf07632080469c2c86dc024c854131b9c78885770aa2ed43b7bc00d9645042946dbabf662810fea758043170942d31b045d9cf55dc6f41dc01b40611b5a74ed3b05bfc026c5b07e50f3066f82a1d06011f0417630a045ac606e1f42e61b15746fc0f30ec9658046dc3cddac026833a1eb0771ed1005ad7e25e5750d4685ec16ec5fc6d002665a07bb5aa2747bf5ac7e10ca5fc1eb32c338427631a045fc1d05f46bc6c9b7ae001963009863305ce588d8852d52ad1fc55a95a77be00a865405eef6e18c6415f76337aa863b92b046b46a86ac0067b818bb061c43ec183b13c2bb0a7632804588186e2a85e66247b71eb016855dc47b67b21e05f3002a18c6010c1e1e901ac1c801d50cc10019a20a76318061d6e52c1758631a054d8329d460122e01dbc8d15e0991e57a7af56e2660ca754804029d51017429d50601063c1f95d90032a1d01060e9cb83fb21e013355330a74218053f84eb2bb662813f53eb13c0feca480458818744a8db86329044a293218e81180194c441748631a0429d4c6011969d054c828100182f5ed32b1621666fd00431020721bb4ac10a7410805d2188681015a9591de403658cc11331680730fc5751350619d5cc6f04e8bc69321ce81)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x57e8183520ce81d8cf0f63e06b626060ec19bb6242ee060e43888a58e84cc7d04d039d8d819606341350ed27f1f61c7ec7e03295060100a5412048ae17259281caeb85a043b290601060903c02f00060bd890fe81823203ddec82807dc02b9218dc1a645ff060d019b45f3060b97f41832068ad79c2804f7659082410096425048804ac193762b1ed3a923a281b42f801d90481d96410906593486c10b87ac1efcb9ed2b04fcc07ed2b25ec164166079068905a881fc1b00f0746c42a18ca01083808eccb42e83883956dc02b05f42be1fb0609458859018290688820e11b05b61b10e42350b90e72331fc7f91ba12e00abccb4cacca5fe029508201233db873190509cc42810681ed01f9819ac2ab5ef0609019fd1ea5ab009763705791ffc4c04f8ae02d01c578819f366a57e065060d9fcc025cc4c11722c19e100a874404c0a8641804e0948469c7c8c9405ea7ff5e07fb36c5fa46857a7ef060c97b01821066855e0ad02a1086013fd0cc8cc945dc6f44cd51cc42811bf1f21f877200a8c19765e77fc5bd7f83695f7465067b1e5e97fe065f95d55e44a42a1d42015ba067d02d5924c428117845dbd21ef244bc29d886011231b622900d957cd185bcd5cdfa0182b5755ad2f94670b23d0107952469649320a042a19020100b63c17c0a76428042a190a01a76ed3b053fc5a149d90281 (cond (Nat.blt j 13) 0x4abdb1b740ae1f066c83b61d601064e191711b817f067d419363a01a812600d7637048bc197f2fc19ed4035cc8c100d9323050ec8809b402e1ccc1088c1ad89c07bc02ff68193316c1b317a065b4193137b1a32682721f20bc26006f22417d6b713c00bf941b024ac582f764193037a1fe066d131b2069dc5e419f70ad066fc576a852a049c09807fb6d9482412a117c085f8490192c2206241ff17d5fe1aa00bed6406bc19f4065a4192d37717f2641282691383e106b23d0b800be819e72271a04019f1067cd3b08857e8d908f8192afd94219058842a470aaa7ecb6a044d49981fe192e4ec100bd912c5f06a85c4c067b419ef06590192837217a23f222127065c81aa35ea5b20b9064987e988002590cc15fb306c4ad08d88dc8e2e174cac17a60c9f84e87d02c11d01ec9e57f06f8032dd9411720b800bc85e0822117b22210bac9832e7f4ec11787f62a217b0a2a7ec96a0402ef1a11490fca75804a8f2bfae28112700bb05f802a1d481067881939063f4d9c5bc8d07dc3f01967069e01836060d03ed6fd69c2b818fb5f1db8643904aa41c478c7a88c5427477c1f91732200a86218061ae4ca812361222e127d0eca758040620060ed5101aa022f13f3ea067a4182f0cb5428059a5509d86c100b8cb33f5fd060e03c843e33bf13c06980192b1e2060b029084201321760b05bd402e0 0x132316636100dcd58d1f402a1c9010753108042a0842010043105060a50c68100db41afc065a659750ec1065f8fa05f9fa9fb0197a53c2f90ea8728046b000629cda98c003f6e541068a8197b3e51ed16b00db6370588019b60679019ae53e0096525065974cac100b943505995fddfe418a436033eb94ed3b054a94a01d484201db32109049e07ac44b20c8621804cb84ccce0bc03b2a1e010032a196010761320feca7807b3f66281ecbfd3b043b21960186cb32a04036a06698196a3b41bc2a1066d01a66064b83ef659486413fd2af7eb4fb00cd81c419a4065a0ec86e89fc9886c47a81aaf06b1c9953e020f90b77b226c2214ac27900cd4606b1e70602e806f067901c01a87a41aae1b00659cec46e498459819a332e1030659459d8fc1858d422af609e09ec1909f00066c098819663b00e37e6060889ec8ac8a49e89dc2f89e0076f37d0cae49d9294063876c06589485902c137b2742b74a30019fd3300661e26cb8c1a819bd341ac1948f41a290688419623ac1b413238197e279161066b01abd2ba23014ca4c63600ed6450403b58d41064f9ca9f817a0de1188d0cb7328058b49e53fcf00cb06f8afc7801aa5068a42c83bc1f18e8de10d0fc98a9ca98b1bc93b018fc3270643108054990c68127627e0ec875805fec5bdfdfb3f6e281c86ed3b055cc5c297218a8100c941801ab2)) (cond (Nat.blt j 15) 0x167a3461419313e8064cdae022b81c44227019e83c3bc0005421204d80cb8b955e80063c1b0668d694a064b9ad4f942a594a01064a41abc0098651059d41a70064c818e6063a01a720ee0688419e542f2372fc2bf66b162068bc1b6008ff4e0678ca13a2b71e526f32a2f432f001aaf17513877200b764305afc43290a752080429ca93650c424101e996a95c82b8af7f64c8241060fccdc7cc8885fcc1c048192166e062fc18e1069ac39c19fa066f90a08c0bd4ae19901a2806ce59c913fe3fc3c19f23240675a8570758632a04183d7b52ba46d3351f12ab758642a04617e0e40eca65804412f6b7066d4fb69b2e5281247f45e87c7213b4ec12403f03a3066d82f403a517600ca8640419270ca642804fb51cc19b30018fd06500b8647045d76e1086411e9a5c842a0400cfb84062c418f3065b02e419b03fa2227760680ca752804197337a3763e7667066b4caca846bc8e4bd0af8be40062e598940818f163e065a95b018af0b7067e10619f1d881830065b08e14f9580186e5e62f306aa930662f62e82f05e8061a8196e65998832a0018b80b6066b4fdd8cc1b2a065dc198eb45958f76e1d5241660d965319043b660a0140184f77006206bbcc2f22e419467873e065a0dccdc48d0bb018a9061a818665445e43260ca8628058fc5ac3b218a01681bc03753706610c8652804dad5 (cond (Nat.blt j 16) 0x11f00ea7548047c08819bc800a763404029d4d814b9a7ed96a0402a14c8176d7ebb85d93b04c066e1520c828100fe8c387ac1aae3ed1ec3ef066f81a7000a87310429cc82010a83208041823069dc02484141147ac7a8eb7b6484241b7d965a06dd764ac137536b0064ae1e9b83d92b0723b65a81061e000c1aba00206af403ed064a160688ca81cc47dcff4ffc6f019a1067dd3cd0365282336321069b4c8c00649cfb1506889cc0ff06ec19f627f3fe066813c818ff1f74d97320659c0194c84167d0a7532805eb09146a8cadd218ca81425310a0429d082010019213e63c19fc72a3f61b5067c09e4fe0197a4ec2f2066d0933f1b336163000d9313046cc6d9ad5ba46e46e81aa41b772b0658018f81ef33d006521104c1ef2d9e18f8d8418b21230bea4c862a040063f4f88b067e1c98fc8533a1b1067b09d4fd019764e82ee063dc7b4193b3c8dffb2e4e41fd9630907f658c6414d59caa98e43f803be1c19f47223ee1ad067a09c4fc019724e42ea063cc5064dd6882233231499c003bd1819f37213ed1ac0679c9c0fbc19714e32e95a10bd7b500a7542046a86b5ab1b806c03b295201063b81a7a0a7540805c8019351ac1a7068e88819c0c8df836e1886413c2d02cc0063cc3cc1b65068d01a26067a90d059d9c08f0b90c85e069dc1a7506698192d063b418eb064dd6a01ae0 0x11394a842972613a064d91bc0060d418e3067c08882348d818a56e706bd4196f011d02a01c35064741aea5742212e8070dcd06bc018e2067bc1b6f465327326067a47c551cc8281468426268a4cb73a06931d8e810c1af1061ef6dcc86413a706784006d8832f23fb754921b0419680028419be2e3b73d21b06dcf64ac12e20658d700ed92504046907d070a99481abf5691f62bd0709c18a5069e41bb7067070b00150810106b801ae206b90196d7a24019f4065ed1e9ae1be0a06ba019623ea875b92b04c3bf28fa94cd4d4b0f7382a104201cbed96a04fe212d48681060c8192023900feca4055ce932d4e810fea74806d4f646c1468011c53061a52875b93b04043d065c169402e4c941a7cb65a04ef83fc32a1d2013ed001b41bfa240150410106ab94e0794ab01bf6061d01a6806e99606ac818a6066cc1aec42d00db863050a819fb2294d19da9db9c18a33f2181a1d3218e813f1fb65a8106d84031d8d010c7320804183f06acc192d3b5575240066065bd18909c19e606fcc010c400106aade85ffc18ed00db93304036e48c14f94fd5710753208042f88b6594c864106ab5d20c86813ae7031d48601748521a053a2e1764ac10fec7480419f0c7ed85a0614f646c10109593fa066e41873066801b203f60cb7548041a7a5241b127806f881860068d01b7200653270402a1d581))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x4024c84416802594d41965320905dec1937062dccfc1adb065fd6fc1a6200db861076d8c86414a42018b706694c0bb00db913041a31067ec2882ad1ac5e11b42bc3aa1d201853b91b0401d508014783e1063a4ae939c8929314ca81c53d91b0400f50f60679c1fa932d8e8174cb63a04ad42e72bb65e810ab2ad06fad6a4900192206bd018aa79db81870065e8906ae15f95f20cb646c10085322043fb152010b400d85350717b60e810b30c531080431d4ca01061e400ea766065c92ac1a6a34e287748532a041a710ba003a01922068bc1baf4a5063e02c53903b6596014e50e02a12a20699c19e646a06af56e482a8061ed8ca442c1069b8290c4201065b5520c428156c200067a838db2d9063cc1ae53bd367380218c8813fe06aa0906d8928d2841a622a00e60bf074210804183f112f6e36596812b7069a15218ca810019e707b57c73a061d818ae06598b1fdb83d91b06e1364ec1428310a041a7f0019e14a60ba0678d2003210604018c8441061e801d8c8013a233b3f3343218ca011f2063981ab8068b819b54b4732061b81d0c4201084310804343300ca872041989c50882c01c018310019b90b247e3363ee13f711d43faa1e01060cc193d462a8ed96a04ffd5a21cee46c1064dd082d8f646c11ef84b632a042a1082010018370639419f20629c8dc1835863b91b048e419a9 (cond (Nat.blt j 19) 0x42f18e4c82810e60fd0f677d081a7e0c60118d2e01936068981bac004fc1aa05204fc069f0ee470bc0e122406eaff648424122237f525004f54a41a663bb069f93f92f0ef0a9818bb0fa181ba506e841b7f0b75fb46016f069e820ba0bf0be06ea43801a21004f01a7d4fd065d81aa30708d3e6132dce810b606ac01aac4facad965a047f819721ffdb7f96b040524138069841a794f906ec4884ed92dc1a6d3b72a137e37f065c81a7f06ffd3d4280606781d72472e0eca32804237f3cffc016806995528c4281ca3d91b0404ff06fb04cc1a744f4069a0de10b0ec8de81b8446946a013f81beb132062f8196c069e41bf94ef072f0193a06cb81c6c0aa07a3c8d0de4ec4ec01a7327b4f306eac1a674b11fb42b0bc3672af100194c8c14672e03f946812026152442c1066e004fb12f3ad069c13c12b8d901a6437406ea07e0eb89e0dd4dd81dc1969069d81bf64ec06a081a74069066ec19b76ff1cddcfdc04fa12e072e0193606ca819b40086435041a6e4ee06988dc81a0ead2b0d88bb81ba61f63ac2763740750659c1a7406fd13a81c673cfd45066d53903fa1d60100fec84044a0bba9721928106606ca018e2001a324f53a1cf646c13cfcc294c4201732b91b06972dce81001a2b068b53c01f0ff81b01cae064b01b20070f8193e069ac193406c9818819a800a9636042a4c4201 0x5f0af0658c1905d41c21523793e41a84ec506ad04001b3006ed81afb064d81972069819d19b9ba82bc1af737f641c2052274b521a0474f713906ccc1ab406ac8190fd36e3e5ac1075ecfdb7a06e1b64ac150df1d72d8a81db621090405791ad0729c4fe9f2196817418f0531ec8f96b041aac874b63b042c03b21d201568eafdc8a050177a7ecb5a0419616a3001c65069e46946995c802e5cc810097323041cf7072b019ae066d019be06bac1c6b00dcb7704036dd8c100db765043f848ff6dcca4100dc7670419b306fac1893e819b14ed069952ecfd96a044bdab9ad03b1d52010eca7480453bd069f4dc13ac48b2ff65a810a14bf4f8a7ec65a043fa9ce01029f2e56812d2ec006c805d85d419b006af41c3d53307480197e06dc81cb000b75350402e9cc412340ecb738041b216351ef43d0075322045ad94e486c113b131066a41bbdecbf96b0584be068d93ac3b29ce011214b316948ec3b3f65e8175cb92a043b1d4e01005ad4dda073d4197306d9c0190c5c1063d819a406ac4fa4fa0ef01aab3f72b352b06b881a7f4e93af4a6382902edf98800b931506192e46c10ba00a8644050c81b39843b91b04fb828952a1ce8146817706a884db732090490058c1aa4524067bc19ed52a228227014b8588197a06a8d48c1a773a73e1065f01aa9070a41cf1073bc1baa06e981ba4)) (cond (Nat.blt j 21) 0x44cc1b7f06da03a04d19fc1a7f13b017882b01a2606fe039419a20768019fe06fc81d30068c01b3d0f7061a81872068b81a68066b86c85886ac183265385840806dd81af706bd429c036e19413a1068a456b36af22707a1a71e13ec069c47ec7e431ea0f7187e2972d8e81066883b801f31e04c78ad8f64ac1066b005bd27e0748c1a315b418cb41db6d8c82415b51e51bd016ec1af81ef06cd9127c4ba065ec1cb65ac5b02b42a2146b01a2f068ad6d96c81aec0ea8658077218c64111d2a18e8132817842c1bb069b06e478405b71eb5ac2b06ab6a553a1c3c418fabf6e2815b187cb65a045d41a7507a13b0ecb748045186d491b77b6069c005b31e7241973072b81a71068942bd613e7b96a106d8c1ae606ca81b14d84e7f6d8c6410a87408043ac29cc420174b310a046c29f218e81a7cb63a05707256665681a16d1b0a7ecb3a041a687ae016ac1c740d4e85c819fd394b81abe006f96a819ee06f801a3017a1737fa067d81c73067e01b25072955ec69c1a52a05ecaf98b054e032a1ce01065e0b873b92b041aba001c79067a81bbc065c84981a2c17616f7f60759019e206ed81cf41a45565c1d62659310a0419f1060d419f3183065d41a7f241c25745e419af75cb93a0419c00679c1d2a0075422041cbe0678019ee0758019be06ec81cf0067c01afd1676e86e61e86e972e4e81 (cond (Nat.blt j 22) 0x1345996841b23626141a750719dc8dc949dc32950a0100ca544041ba65e206afc1a330ca42080501f57be5b1076c41c7a1a2068018b49841ac1deb069a41c3d075ec916257d06bfc1841af306c8cd8d2fd7832a365ac13660eca528049c4def29f65ac152a761a05bed529d8681071d801504181061005210204062562423906df9806ce18dd2dd6e0400dca87043fd7dc9a91b4bf018a2072dbfb2e4241018888d85c0181506dac1b3563447b631920b041aa906de81aad631910b041abc06b812cd2d01d2a06ddf6d8c424162d4c1ae5066fc1a6d06de81cfa5f006e901b621c1c3353756a4ab56933c06dc056551c8428133db72d91b06932dca81001c63547321a046a46c0022d5f9074fc1a6706dd01cf45ea076dc1a35070a6152e4ac1676565005420606590c4241071901c28005430406972dd28110e74b632a0616d8ca815775355754f5017c55ec01484101742b91b053c95d01a71008884f17f8c0063103041ae3068ec1b68073a16f978858b6e18424106e801b6106ea01cf4068c03c6152482c1070847a0ee48c0ee8fd8eec1aa7069ce15258ec11f75a1230542861b044fe615042410e33e706db439632109041c2f1bc6a31f700c9552084281723b82d91b0401f7068c41b3e072f96d02b41ceb0689c78025f31315f51f03b12283b206ddc1af657a22906fb419ab1380be 0x4ac81be706ec57ad7a50f41cccfc32a1ca016a1621ed50a8106bb2d5364ec1019e8ab88cc3e41b2806af81c2e4f566f5e506f8d79c02ad2ac064bc1a6f075078dc1ab5072a41de7073e49b46b97a42dcc648428106da96dca5409041ca976b06fb81e41ae306b972b61968163106b8003299501063f54064841bf0075c19981df200a5422041a781e8077dddb81c2600dca7704c12c06a076851b4706fa01ba806e981ab70f6270108bc6c9d72d8e8112a1390f6fd93109043001af806b807b75d93b071d764ec14631260f2019b19b4a841a998198a1d6d8ec14ff36400c8752053dc1bbc1673644604e2ca4d92b06931d8a81235068dc027c668077af2bb61681caed96a041aee06ada15364ac107084263a0f05f822c001bf806ddc6c09a402752770a1078841a7f071cc1db17c5e16cc1b3506abc18f3063ae594c4241063b81ab006ef43294c601441bf506ed81b7406a948ac2843901c775fc06373306feca9d24ce8d7c01af1069954062c5fc4943558032a154106ba01ab006bf02a14c6010e426406fecc00d8755072bb61e8142b72775a862a04628be88d86c294b646c123474ca52a040639071bc02950c4116d4294267220c75318045072dc6ac8ac1dba1a373117672f00ca742041aa60ca8548048ba15364ec122e001b41b2d075321805df8026563106f077bc1a6d071841d7f))))) (cond (Nat.blt j 35) (cond (Nat.blt j 29) (cond (Nat.blt j 26) (cond (Nat.blt j 24) 0x60ad4c681374001e3d06b9999108402f50ff079fc1afd073c41e2f0bd1f663106ecded41c380e30cb632805ec9ee002a1518109ad01c6b070a099d8b09a18a81b6f00bc8206fac2e819660fc06ed01c3306fcc1bf106c889e81b2e2e3071e9ba08d13a402f16bd0fb079ec1af9073b41e2b0b91f262d06ebc1f01bb3069f41ec19c1cef7b1070d02fc34a042d061a42d02c8329c86010604de7a401ae9aecbbc3e41e7906bdc1ceb078a42dc7c18ac1bad079065073b5ebc1c320bd06c9c1b2906667606c9419c2e1ab8196307a0096533041966069e94b8d0f407499ed056af1650708ca8589c2bd9b51e45cc1f17c82c4192a2bb06ed029cc8601853b92b044c8aa5c873a04007489ec01c6a070ac7066c01b3e06c9b29764ec11c1a354afca7d95b045b4329d060106d748531a0614f64ac100b901be5070941cfc7aa06b26c1690f12760a53218052a41a2f00b80b883b01e6c06ba81cbe077f02a878d7f81ba006c601ce07a2070942c00372954106bdd906be4193506c06bec1c2800321000543eb06ac0f6a112f070841be106bc12dc1dba0a32c19e2db8543904032a1501076b4f98506be8bf91f899ae3f65a8136d54cb63a07b3ee1681100c54d93b04b0ec542805aa3b3f6d68136701a88ad99dc1c700b85428057b0036e154143f768075728531a04d817e9a060841aef14067e (cond (Nat.blt j 25) 0x41a212d4ca81a4cb52a05ed4033a7264c1eb116407b901b62074d81e7412223b67606fe1fe81c7d1287f806a070cc19ae0e5079804e81b745350ad35aaca141bea20193206dd802a1c9813b60dbe886a8073c41c6e3bb074bc18d9c9ecd9c29f2d528172a0aa0019c1c3016107b841b3f074cc1e710ff0e2073c41c78070d82941b6732852e72d001ee006cf81d3200b6435069f2d92812e6074a94ac6ac1b64071d406ff33306f8caec1c6a070d19b21cad86c16693b44bd2a300cc5bf41b6713b07aec1b39074b41e6b0f923266d06fbdfbc3a950a0100ea654041e35201ea652a9642109041eab1240053202055b5fb5d070981b65066841b670fc674524061ee9f150a812be7226b16656634b70c1b6836c27deafd96a049ec06f607c0726fceafdc5a049e403286f413207ac81b30074901e620f022966406f99fa01c6b0f606de8197c0b300631050540628c187f4c2d40214c50100854350496e6072fc1c260732ad66c0ea7218041b6000ea87405e8ea3b5968106d92e358ca81074c48610c281008521004990a0738c0215088101ba4bf41aa95e75e824021d4d8112607a981b24073e01e360e40a7758531a042a47f18dc1bb97bb070f83a41871061dc1bbd43706db4196f06cd41c6207789ae01cb306fea1ed8ca8166e37c0075210049a9bac1b3506b101b108432dd0a01772662 0x41be1073b81e6e76406fec1be3070bda59da01cbc6e0097b9899aad7fc5d81ce41ad179001caf3a6772767073f9be8aacd90a9ccb21d6e46c13340075310055a82a1cc6013351e9728061f4b84b531a061ed4c68187b532a042a1c4201005321504a802076d95c1bb54800769324008410405384021d00c1007410004007288de5d954fdce81cae27e33706da5fcc617f2b96e0423062ce1d2e4ac1852b91b05727da7c852a05da1da8490c8b21764ec11ee001c7d374760735072a4cc81dac12f6e30a9b53d92b049e4485d94013a067981bae067a81be6641b6206b17c07bf01b7a075b81eac2736ae070c01832072d45802881c6b0738c1cf2072cc1c7106e884178076a81da8060e0adc1da0081da6070a9fe94f4db8ccc00085412054b1aa5d980071b84dc19eb06fdc19e306eac1fc1ce007be41b77075ac1ea9076ecabc5d8cbc1cf70f8001b3e0c1d74074a01c6d0087211041c35176478061dc0071d4db1ce01be8060b01caf06ff801d88401b62d91b041b3a00742120418a300a874604af49b41866326729872b91b041cf3071f0fa5a8090f566b00b853105f804071184de9321ca81135724072899a1790bd14ae932d8a817386e92f01bd01cbdabdab97896ec1ca0135133169a5cb72a055d0006cb52d91b04600cfdcadc801cb75a679cc4b941bed6abb52d61b04014c85c1)) (cond (Nat.blt j 27) 0x43b2152014a201ea0ef0ee81c3c77d061d9cacdbdcec984db8183206fe0ff0ead4e0da003bb7a777c348068ec00c841c1198818e401d50c4108186b53e6ef01e901ce13b84ba6367374be637068b01eb607af8a068e01f6206f80dd41bf8071d81bf6070e01bf477f77d754932b051ed4a4ed11f0196d642931b057ad6c4ab407a13b51c1f3f06ef41db1077bc1db7076d41db31ad0063215041be406f881be0067f81c240064303058cd8c58941cf406feddd1b855a01ce87326e24b91ae17677806fdc1ce206ec6972d92812a9db6430905d89d9958d4bb7218c241229001cb677b3af06fa41cf6079d9db01f3906edc1dab07ba46e41c71071bc02990d4100a9646041d7d17507acc1a252ae068a4691ba41c6b4350bd072f0307c981de7076bc1dad076ac69468c1bbd06ee469a972e528162c5fe073b41c24070e1db46a01ce11b21a04e817a73d01ddceac2ec1cfc1b507cd41bb30769c1ee51732ac6e7071a41be3136071b41be5073c81e72768061ac1cee1790a407206dec510add5b9cc0cccea01cac6256ae62a33a57107a94de820778c18716fa3372b122322476a01dd8ea8bcc6c01b6a2ea874b62b0418e32af221335768222001ef1076f12cc6b803a777306e0a01b107cc41baf0768c1ee116f2a86e3071941867073a85d42dc1ca0072d81cf806efc1a23067ec4c819ff1a7 (cond (Nat.blt j 28) 0x41863a8d652a04006188f9800618548804720ed98580404710ed9758040060f1b880060edbb4046e0fd965804046c3a60018373710018363fd011a43b6592010018336e60018324e80018311b5011903b658a0100182e6e200182d7b200182c72b00182b0ea8718040060a432a1c601010ec3b6586010018256740018245ba001d3e0a9631804006085ea40060803aa1c20101ff95f407fd26d01ff02a1c820101fe82c00073e403fb6541001d344af01fd47cc07f512701fd179407f300ca87004042500ed9640407ee00da86304007499ba00074a4036e54c1001eb76f7001ebc66c01fa0f9c07e766201f993f000748002a59581001d2000db945040073f8036e50c1001cea00dc933040073e8036e4dc1001cf83ac001eb9009863704007ae54bc0073d0ea407b6465001cf23e93c1bf97aa068f41eef6c1a6907dcc1bf1077941c23141d5086015bf07b8833a5070a01ca6070981c247af7ad4cce41ce547753b767dc86439051dd1e92b003e6073ed206ff01c200629018a66ff1a36fd13e135571072fccdcde01c22060f003e52de981cfa5c1a65311070dc1a3907dbc1bed077841eff006531304197c06ed01c64061d818a46fd3735790749d6a8036d8cc1201f320874308041db83226bdf932109041861b64d93b041836db6f93b0418330be87cb64a042ac5b05d81cbb73d06a46e 0x41b6207fd05801b6e074a819c1903fae1e0147f0779826ab061a01e41b19fd9804e01dab26914013813e06db01910137076a89a019aa6d32a957ccaeb65a040074881d24078c46077a4ce41e6a07dd44f04dc1b6a13106cf81aa2072e81d6a101d2652a7e506db17d50a93f93b819785794c2062453d1aac0077a81f7457c6a786cb93a05ca40074841e2e2f3125073ec4e44d04cc2871073bc1ee30a084492e1b64ec106598193c4284ea079b90992dc4989d04064e85181c9a901861004dc1b6512c1310a1bc1ced07b841fff122073fc1a01dfa12b073d43f41c02f429c1ecbe12c46069f41cb50759419a57fe060d01e280ea8548042833122065e10903214c6017be1230658c4901939125064dc49aa32d9681c8ed65a041b59fc183c00286a073a01ebc06ee018c1b3407f984b04c81b60073d81cfa0f90c197e066821ee4c68127c1b02371b122e401db823b471064d400f0073f81d7c073f01cfa0629418a112906a0c86428041838559ec04ba4f7012e55a404b856b012dd8d404b6678012d8da804b5eafd97a0404b33e2012cccd804b2ebfd96a0404b01a6012bfa3f65a81012b69ff65a81012ad0cc04aa231012a529804a8b8ed96a0404a63f7012950f404a44730128c183a0128898c04a1060f804a0263011fc183e011f8183f011f4ef800619ea17652c1001865a85d93b040))) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x401d884810e233a0619018aa06cb61ed8c68184b631a04eb98ec3f06b46901de112f060b40301f6006df01ba017a0758890ab1440609c8066e9964c868106da41d670a86518043a818e9005dc1d3f071bc36ba01ad8707f07c0ba061cc1d640758818eb0639db882c0187f001e6a071adac16c81d7b062881d79063a81e20dc86329056d418e75e75b2001b7f060801da1066cc0101d381720a2a81d2807bf0283a074e81e6707eac1f26079841e21077fc1b62074c01d8cb0dbc1d3409b88fc01b7e06da0aec1da06bc066d800a0d1ac43218c6016b307607b6bc4ea061e52c02a81df707d001b7116f3432d8c601081dfd141c81d38005b45a0b069c41a77074d41e62141fe200b763304282c166075b01f45808841eb26b10e682b631a048855d8890186667e00590197816a165201a70069d01d32078fc02e18cc107ac41e38077d818600749d4e47d0183e0c1aaf439222137079fc183b85b631a0441f8065a81f261f60058419750759c1ffb1670a1fc1cfd07bc44b9bb10a18c6811e7a7ed65a041eb706f950e2e3590a811f307c880074a44f4287b073e41eed0a0ac1d2b078e002d94c41301e31077bc1d202fc33f0749076e70c488196a0659819ae5f84a2079d8ab41de900dca57048d80078bc1cfe6e5127074a01e35077b4be81d2207498cf42878073d81eea5f1077bc1f79 (cond (Nat.blt j 31) 0x48ec2e80073a81ce8064bea32e56817250f30638802d5e4196206de028601200a0e828e81870064316041ce12a7061f81e230739c1ce56bd064b0192a072bc1bad074ec70754208048083c17cc18bf070f1c882a02f00064a81e600638819265f36b662817d5f60070a3900190c4410054314041cb6071981c64061985983c81ea1072a81c20067c9ff818bf06ea01e75074d999858e1524cac13c01508501077f01ce0072f01cbe0649419236226b00b6623074b1098c428177267c434001d7607a8c28230bc1ae126171381ea1064d83c4b0bf064e81eb4079c43d83b84fc18bb281d78072e81c78061dc025cc0c1854930b05d524c2c106d8c1ae77e600a854404186f060f04f151d84281067a5981505cc2c1060f41e737b056267e4bd6f7069e81b32621930b04025840c163f323076f0c94c900082d81fac1419315fc0ed079a0192d17f1a5165066ac186c060e418370040e5064b86901bb2075b01e79079cc1e310a0981d620b66ee07aea1524c6c1548631a04ab01ac017b1a1075a41e7606e9c1ba34c1f6707d944201da3075ac58419e9081eaf079c01e2e074fce811d1bec1f3d6fa2690779c6fc017a06e887075a858019ee079c520a2d019ec72907d9819e80d93218041ba50768458c1ba9076d45fc018c84010759028b6074d01f280a1985a42bc1a38061ecc07a901e61 0x10f816012c064bddc8007be9989be41c5ad80071f81df2073c81d01b621eb63c0638c1afc004f859a14a4c6c1652931b043aa14a01064a04a4013a16516a1b413e141ded0719c1ced06cec1bc267112f42672a12a6ff6fa1f80790648c0073b01b3a077b04f83d46a05905a4282a064d56e0cb9db5fbc4a031d90a010c7621804cb87d41d9ad401b013b0f26af07ba84b04f85841970065b99b5cf9bec29d90601120073c87cc1bb80d9b5ef51fdde1e8d058c828106cfc1e27004cc58c1de4073901b340686f3063f01c80132134759310a04c17300e074841e61074941d231306fb065a81a7707a80715995db0182b071f5dcf72150e41280321d40113307b883a8491999ed9f92971d92810fc000190c4c1074c01f7a07dd819bc066d178c1eed5e20eb001a710659003b21d016603f407b944060901d30074b801d90d8176cb94a0409854319041c7e76107541080406c28f8073c81cf049607af45f970a95408041ced504bc01d500815a70a1a0286e065c01ca206e981cf20f10ea740804506438286407aa002e1d541065a19d4f85cd01e6b06ee82078c01d6850f582d9b943a83c5dcc3f818ed01607ae01cef0ea068bc1a2b0ca5408052f1a84bb18802a02dc0501ced060b4321502016f900c8654043a03943e04a1ca1502810ea7208044068a41a2506aec3a95020107e8bf64c8641)) (cond (Nat.blt j 33) 0x10a5d81fe3142863079ec1ba91b00a3d41fbd07da9da01b45a01c33064fc1bab07cf01bc5f81cf5068cc1ce70799c1ce506788e6bf060b45cdb81b881830002941e190a5d41fe21020739819bf15c81ec858c1c261ac005d9807fec1a35068bc3a9d460106c0709001ac06ecc19701b2172006b82841d1507fe01a3207ab130a0f81e761fd06e9828301ab22607c8419bd066ec1eef4028286a006ee1a8402e50c41079841cbf180190840134287a066df72a50e410a94218041afa0619c03f64d411370019b707bec1ff2068b07e87f01f37336d084241216430a047137066c59f9bcbfb2d0e4186cb42a059fdac44cee1b50ac100fd94507f5084241005d19dc196306c91e999d0580017c657660dca8549044f85c8689e901ba2065841cb0005f48c01fe7068841e7b009641304282c079907ac1b741791ae067063bc186c072b8d499b84fd616f63c0a0d3fae50e41005bc2920073d01ce4854943b041cbb7550739c1bed77d06b0a2ec4f912e92be4019a80669830709ca0075424059a8007ae01ebc072e45d05dc18f11f806ddc1e3f073f43072dc4f85ac193a77d1370e20c86418045001f2417576f66c12666d11c8f6e190a41dc8642905a819b8007c85906482c14ddec2dc01702ab0c1df609cac606fa00072bc3e8016e2a907abc197d641930b0418e60cb9428041c7e081cac133 (cond (Nat.blt j 34) 0x41b6674b621a0616d88681229063e81bf4517420a040067bc19f37627bbc86d32b052d80078b81eba063d145cc8281063d400ff273217540a04196a22587b942a040221065c829330a4c4292007fe5fb0029d89010a7620805e8802a1958106ca0018c8001073fc1eb106cd42063a83fc1962065dc1b7506eec1f6807dd06d80065e41c6807fb06d41a6a07d9de901a7c42727d066a0006efc1fed07ecc1f760a4ec1be9072ec29ae23207fe4322a4bb067d819f40a0f5df819aa203f41cf90a751080419a623c070f09ec1f717a2069a0007dd01be707da051f31eb1e1072941beb071941c3b06efc329c4201073d8029c85017e52391b206ddc1a690ca8528049941f4193d6b60029a807fcc1f70067b819a4073cc8dc1e06126066959464c2c107c0898c1ac193b6b401d72e52810699031d4420172d070cc19a607da06a800a4981d38070c828287be0698800a30b00640a680286d07fb41ea506eccf2cd073c41e71073bc19ec067a81f22081cbd072e41bb70a0dc196b064f41c3d07f8d9ed9f01cbb16e6ea6b5002bc28818c286c07a90a1a10a5fc1fec38c073c019e9248ac1bb4070c01efd067ac1f2f073b8283e1b91ea2342c015040810a1b5d007510205ab03a9c4201004210305aac1c24659421a0402e509c106c981ee4061cc0258844135616306780015c881c281651ae01a 0x41c3352206fd42e4c860106fd81b81b3411b341d682703b50cb54080429e3062a152e4ca816c1fe307e8428b269d069e019b36b8014062cc98019af0029a272800b94370429a9070ec1b730095433041bfe26a0a0e029f92210a19828360a807ae81dfc066e60ae4c68119be801272662b10fa07807ae01db800ed9350419b6070a53e01ac032e4d41074d01afc06414a981d6600ed945041c3506db41ee3078a4ac09942833072e485d8c2811fb26b6f50a0c1c650c281071c4007090286406ac01aac074f8d0a38819ae079a81cae249f48d48a089c1fb71f907eac19f527906b801ab8854b32b05dec19eb1f6742931b04afc1fa3234064c41ca21419a30629819a40659dcec1930069e81f2ea5cb62a06d8b4c6c10688c1a277e57efc86d94b053a80064c43842f019af527410a04006ff019a607298282c06ab81aa80a5881bfe6f80bf0a0b819ad0e100a852404188506addba8282507db01823069ac18290f7652930b042e019e682b641a047a819fc069c41f64069dd7f4018282407eac1f690a6a8293e06feae17652c1821930b044a828720a1e002148441b8d942a0419aa065dc1aa227f001a7b069fc9947941cb31e807de89a01aaf127301aa17fb22d224521760b041973247d87d41ba6065d019e3130065d5da8183f065d87941bfa642930b041f7253a43c1ad934cac12b1)))) (cond (Nat.blt j 41) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x401a9381f2007f948e81fe30a094296f069181b74060f1180ae8ab81941afa0a38059c9845bc1df642606e901dea1e6062805c41aba1721740052370682ad06406be428bf06dfcd07bfc9802a3c0a3f428e5066f81aff068e43e9d4601060fc187922a23306dc03aa192010ea6428041eae00690907becaa41901801afd0a2b429b90a6a028a10a0b8282c061d1bc8187122c078a41b717230a5a829680a0801fe007ef8282a077941df90a49c28f90a2f5bd457ab177066e81eb122a0fea65804307ab01830076e028b6723a6ed94a041aed063f8889ca8187b063c81ca707a8dc8c18ef72b0029e81f42342235b3063c401a00a6d5bb81de10a2e428f50a48c8c41df50a0a88a0287d0a69032e4ca01070b01c6c47c0a084ca592e4ca81060b07fae1b652c1005f0a85c6028a506bd4afc58d0162440250c0c10a3d8bcc6078d0024c414126a060b59c5cc41b6706d9418a506dac293e07fd8287706dcc1d2506a0a3f432dd42016f1009320505d6e4ca81009ec19ec581cb1072bc8266181b6122e00ea71204600e721505800ea726043a8842010029a60a2e018610a306cf81f41fed072e00072a42acea01d2106fec28b1060948b828e507f8019e4005bc9d0af40260c0c10a39ce281ae30a1dc1ae72b11350095437040254c0c10a8530804d8432e4c201067804c0ae81de12c1d6d (cond (Nat.blt j 37) 0x107ff019bb3220a7dcb9c2a2d0a3dc1a2806bdc2073ec3f49e81f39078e41de5071b41cb506990e281a2e0a4b42e001e11a74828b6201ffb066e8c880215010100875030401d500012e90a3e41af30a8841df72fe0a7ccb8c2a290a3cc1a2410329d02011a65a227507ce01e38077801cb0072b0900a7424041a3e101a280a49c2c801bb3019b40a8906a46a8b802a260a3c01a210a3d81af00a7f81df40a6841e240a1e81ff55651468428b0728541a0429fb2fa0a7bc1d392418be062807072b462380cfc81a3c272218540a041a25076f029240af006e09066c42a211a61a72bd0a88c28ed067f828f306bb429fb077c4297e07884287707fc958824ff077f41c3b0c59402fe076f81dba1ac26a27e062c01a6d006d87066bc1aeb0a7dc28f1074d45f05062e829ff061f0bdc2a21070ec3072a41ca1085421805de81a21233006d05066b4bd029e92f500875430429fe0a3a05e4215042010a7ec1867078b41e290a9ce9f2e528112e00ad41c01b1507c9cd268141ce90fea7180430a290286a074801cf83e70ea7418041c3906e8c18630a484006c8829ab26b22a06ca01ffd2aa138068848c019f70a48868019e4001b0906ddc183f441f232642b1068463089a81ffc0688028e906c8c187d061909e08bc006b201b76060f9189007c8898cac019c28270c28e8101b22071d83a9d4a01 0x12e308531080440a70a9ac293506fec287e37c0799c1bf91ec4b306cd42a69651881aa906ec59ed0a01da10a0d12a800a1f5189f90c98de91841bb037827906eb8b9b2bb59681007f419f633e79f0603282bf43343e10297436a0d0e9180296832408283706a9c193d0a5c018b200667c062c4296d007ecda01d340a4e819f406cc01d6800854020429710a4d41bb51c014c84011a6062ba9f594a812bc0c28ed0a0c9fb8d932a059dc1a790a5890cc01f6067bc1b312b13375d86432dd02010a4c01bf0005430504ac8d0a39c1a790b37ac007ccbe06e41902a3e0a8f0292e067b0784188292833406ca018b91e2068e41842a360a8d01e2c4112b10a3987201f6a079a85e81ce6072f83d5ee06805086071d01e227ab0e4001e39289076f41e3706fb41abe06af01de72b86b739ce41e3500ecb64043b194a01001e361c1b240a8c81e280a6e479032d94a012b5078cc1ab8001df4077c81aef5c01ec749067941b210a49c2a35062c8a2a22e926932c0a884a90b886f06f4217932d34e3c6d5a5c1aee07d9c1e67072fc1cb70ee7b100a84b84ac41b200a8b81e24078c83a994a010ca6528061ed94a8127a078b4abf2a36dac11bc07fec1dbca7c652a07abf71a81078a001e40a3fc19bd06be42a27077f4c9451873240a7e41e2b0a8b41e7d27c1ad1b10078c6a540a2e0a0a491c6150281)) (cond (Nat.blt j 39) 0x4293d602af60a5fc297b06ee61d7652c1078a02af70a6d829643e920adc29200a38e19764ec111b801baf06eb460a2a8a07da41af1983210904296000db83304d0002190c410758429730a4e41bad0028b7078881a42930074c81bf406ec81baa06ea040a2940528631a05ed81ab80028727290a3dc2074a41f613b306ba400a1c5ca02a253700650a4b01d2e06fc0e91ee832d90a010828e0061dc1ba75b50a5b479c19b43b206c9000630a4a81d2c06fb81bae00d94350429f80a2e8bc01924063849079a41af20a59decf29b652c10028a806037fdb8f93b041bbe1028bb061c81bfc06b9c31d8c601066bb1fb61a8100287870ba93e418fe065fb1db64ec1b76d93b0428b05b7008ad9378079e01c24079b028ad1f77792a100ca856041b3b063dcb90283e008a570a9c829640a3b01a22400150c1c106f8c18ee0a5fc40a3f428640a1881aab4b06a84b50a69c29790e1005320504ebc1bbccbed65a041cbf06aa01b8297141184e841bb50089533720a5801c20067f8b8c28f808bf0427f26806ed8022448dc419fd36506506606732f06ab829773ac36406fd42ab0007532604293e0a9e8decb951901bfc1ef06ff81bbe0658c3140222067ec1b3d2bd36306306406538293d06ff4f37406a9dee802213cdb819fa36206206306432c06aac29743a90a4c82aab2bf0a4f02a78379 (cond (Nat.blt j 40) 0x10a6bc193606ef4014da81b370a3942a7f0a2dc28e7067b4ebcce729f652c13390659829ad061edbc96f4306c98187c0a18c1b2d37767f5b50a4cc00cda01b353750abecfa028e30a9f428b50a3ec1b7d06dec1d78061e81965070d1bc56f3e58c824142a0ea06cac19ea0a6ad9cc187a06c919f4dd429315b300207d8002780a63e5183e82afe070c423b87e6069c56336071941969065a0d941b7806cc818b9009dc50a4d02abc0a53e40f90abf41901bba00cb956044bc1bbb070bc28f606fb58ec29b307b8c1c6f52354cb93a041ebe0a3dc9841ba00ec540804cec183f2694f9069b57f81ae80a39000a13e037806b44cc429660a38c1ae70aca429b00a5d8706ea81bea07190183613007ec81d6a06ae41b27074c01d2e653940b04de4da4da029a7eca8649041b3d0eca7280485d4c281b65d93b04182673b2b106ffc00652ccac2a2107b3ba0a9ac28bd06b842b230a5c2196e4ec10ed86580429e03f30a69029ee0abfcea41c38063f8193b3ab0a395ea5cd4d94ce0cdc1ab406c941ab5062b01d6406a89684c9d80f406ff028b5a76d94b04024c40413f30a68028303e5864d93b041b3406ce018f667a064d41920642b91b0721b64ec106bdc28b45fa3e107dfc1bf1321b90b06172cca81001c4da0ec42a290a89c29380a2fc287d0a1ec28e9074e9006ff04db217652c1 0x57b080a391df41970141abd06688ed01ba843446207ded7b97b41b2206cc8ecc1b6206b8949d0c2815e90d90e442c10028ef0a494287c7621c02b406ab4292442106ca029ed0a3f02ab636f5e80a8a42a370ada01c39068fc28ee0ad99ca97d4287b06d941b97b50f82b623af3653b006cf828777610a794606fcd79ad0b646c106af41afd068801d72a5cb42a041c6900ac4fc41aaa0a4841c363fe06c9428eb0709029e82029ea0a3e418e2068f02b650a8d02a260ad9dfbddecdf81b6b063c970a6e81f956e30aaccdb1794df4eac1ab43fa6622c18b062336e065a428ff1dc9c28783d167d069997c81d7206d881c685eaa7ecb4a04eac29e14802af06aa0ff01b23069c9d0ee46c162606ae829bfa7ed93a041b2706fb02870075b2d0f646c101350197506ded09d0d41f6e6771c1a60013068d7e590c641f963109041a6b00a9d03e706a8028f73f406bec29e00a3bc28e106fe829be062e01c2c068c82b3b0a8a829fc0acf5f95dc4dd01b61063a0d0a6c01d0b6b90aaa4d896ecdcce841aaa3f06386aa0629828ff075a04c41c3e082b667f906ce01a6a06bc50897a028a45bd424063f81b7300e3cd8c3065c1d6d8ca8107da17ed0bc1b7106dd41933064f5f63907cb803610a3c8f91be8286b632b91b05d4ae46c15bb85cb63a041aeb37c06d86172d0a81874c93b058cff6d08641))) (cond (Nat.blt j 44) (cond (Nat.blt j 42) 0x10a39029a606aa81fb800b981b8183408e902962071bc1a71069841db1066c0187106f9802e506e42506af818330a4d41c6a069c01b3c301f7e1c1be70c2a6c0a8e82a34639321a041f2506ce1ec01f3d3b10638c28e506df818e4377078f419e00678802e306c06b1508c1abc0a4cc1c68069b81b3a281f7c101f7e07fd01a3e0c763280419ac37906f88192300ca752041b77068fc02e0081be21d0801ab90a4c01c65069ac28fa060b85f01b34162066c429f92b33ad062fd1c0fc41b7a063801a3000afc1a0ffc1ab80a4bc1c64069a81b36181f783780a49c2ae137a0a3e42972060b41f7c17b06ccc1c32066c02b730a8d029f80a7d8eb0eadbbc1cb6063c01b7937500a86460429eb0c28a57706b4064d41aa15ff57506dbcd84dac1976a7e864a0429ee06d9cee17d97c58c41a2d068e400652bc0640a3d8182a3fc06ad4292c071841a670c5e019ad3b60acf0ea01b300a8c42a3f06ccc1f753ac652910b05cc41b35066941af23732ae065cccf802ba0633fa06acc292a070fc1a6542a3f80a3d109c1b2e0adc02b6e0a8f42a2f0a7cdfe1e90ed0e9c1b74063ec1803061f41ff907da41db9076cd8c6502c13b506ccc1ae5077e802b80600613f806ac42928070f41a6342506cb02b6c0a8ec2a2d0a7c428f20adb9fd9e88e941b72063e5e3b20a4802aba3730a7841c2b0a50a7bdc (cond (Nat.blt j 43) 0x16634c1bb30a0a4032175184186f3bf0a5f41f620aedc1b24060b429fc0a7d81df80ee0acc0293d071a8036e11417a00aea01e230a8845dc1b7f061e29fb652811e14a442c10a3841cddf42a2327b2fe52c11802fc610f0186a3ba0a5e01f3d0aec81aff060a029f7060e829f1077cc2ae0202a2d0a8ac1c65ec7f94b05dec2ba3077f829fc0cb7528041b79061c96cd4a10c6816a4f94310907f6e0c641528310a0402f507e07d0618d13b30a5c41c7e06a801f360a9a81f6a0a6c02ab90076430041fe306b06adfb1fe5ac10a3c120a7818d19f41ba467e07fe8553700bc81ec186038ec0296e071ec1a7d06da41f330a8ac2a670a9d41f670a79c1de90a6b42ab6342823062d5288c6330a2cc1e41ba30a6fc1ff967c5361c5882a2374cb93a041fe00ec7428041ab30c1a6037567b5a7b74d93b0402ee0c183c28eb0296a07cbc2a71071dc1a79201d428af0a6edefc1bb0245dc2ba4060b0dd96e42865875d93b0402ec060e883aa0a5a01f2d0a9bc1c75069dc60730a2b429b97bd06eb99d829a707d842a6162d06df41ff30adf81f3f7620ae88182a1c1ffd670175064b418770ca7428041ba1077b81ce0069a429fa00c7644071fb612813a00a18028ac769842d91b0429e700b9c1bc1c033a50a6f01dbe060d4296307ca02a3c081ff8062a86066c4aa41be70a7f818720619019ae 0x10ab062fc1e37074065d41abf06eac1ff10aaa42ab707ea429ef1217b40a8cc30a3dcf9876750a3d41be50a884283b6be06a06fa81d2906ac82a63c7ed94a0400bb06106e3f00a6b890ca7508041ee60a3e01e6000ca7540418bb0a0bc32948601065c03077903298ca017bc06fe000b632d061ec1a4fac29a9072d81f6e0a8881e24701f341029b7071f82a640a40a7e02ab00a3a8329cca0106c065b41ab706e8c1fe90aa841fa10a79c29a666d0a3b41bbd0a7e69f618e810a0c8191ad41bed06106f841d2006aa42a3a063002ccca82c8198fa02aee0a7d418780a6981f6b0aab428e7064941cb306ad41ba10af8018680c2ab33b206fa0f981fe3067d1e0a3ac2c57d6df618e8106fac03280b1061d8190f9829a4072c41ab306dfd707f941f690a9f41f7d0a7f41dff0abb029ae0a5902ae33e50c1fe1061e4206a90bec1aa3077cc6a45fcf8003270af061d418cf9429a307da02a600ab88f901a777ec0688019bf3ba3bf739067c428300aee403260af466061d0188f9029a207d9c2bbc06ca42a3f072bc2b350a7ec1dfd0f3060c82a21101a767eb071ccfb1e982bae0a8cc1e290a89ea3b6528106e90187d3480a3a1e900218c4413c2a676361a80a8e403230ab0ac4818717cf84297f072b01aae07d902a7807de0293f0a6f98a080c2a34401ff207a06b99bbd8c6e42c156a76a)) (cond (Nat.blt j 45) 0x157e00ea954059e55dc842a4260a6910d91e15e003faa5413fb070bd083fa4c42416255a10a6a803b64d815f087b540a06d53b4ec10f800ecb560400f22d440da4a10283c0dfc029620759029e767207588cd42a2a0a5801d280a5982abc0afcc1fb60a7ac1fb2141a2f067801b626aa06ef5f902b730a6ec29b9071e828742223fa6f30a5f419345e93b60f65eb00ec654057fcfc4040d9c8443c0ffc207ea0cbccc01fb40a7a4342e074f028240a0881c690719c1c650a5fc19326b76b6068b819350659c04470aff02aa30a9a41cbd2ab064a428330a4fc1b290100ee18fb4fa4fdd1e90f01e3c0d80a58020a0801bfb068f8fe1fac282a064bc1fb20aa881b28072f0283200f3640649c1cbd072ed7dc2aa1330074f4014e3630c2bf306af82bb80a1e0287400a65350419255f5072e4cb82a7f074ec03612022870b0882ae80aad81fa807e897d12d4cb41dae074e829624ae0a4e81eb817e3240020e906edc0081aea0050adfc0102ba00043f7006071b80141c71004071d800d1e80082b6c00cd82fc18a40723f40a7c429b20a5c81f7707eac1cbf0aaac1ae106eb41941ff33429e0076063841e21078e41d290c1fef0629cca4fb8283d06ac819ee06c06ad0ee41d2bc7ea84a042a6400cd02f418c1c0fc829b02c407ba428fb0798c18a2072f41f750a8a41e2b07cec29be072942a6b (cond (Nat.blt j 46) 0x1078653941b0400c1e81d260030aac400c2aea0020b18800740720d807664eac1fec0a1f8dcc1833060c92d81da0070d47bc29e5072f18a0182b1b20ac88009606584006b06a61906d07413258ea570700a6984883c5c0a9d828e64f00aac01d2023d0ab98dc403a54d410affc1d63076841da366e3740a899f981c6a0f29fa56c11aa668072c87ac286867b634075f09802b28074f1f90a01607112f06850e981b530ee0a38d3b41cfd0ab8c1da10a891abc1d7f372182a670aab418c29a30a9cc1d21631930b043f861029b9136065c03b29c2013f1ca4d93b041e3607ca98994dd8c04c028ae62862d72d0018c191206d12b3a20693c1ad00ea0a2fd3a41cf90aafc1d7b00a5402043b2902010afdd9981d7b074eda9c292f00931030429620f8072c0186c06fcc1c3f06de06981d6e0abd8676b061911941cac5b962c0a1808e01d34118a020b0ddea94f54d42af00a6e5ffc037e2c306ddc1d6d08532180430090a9c45ed0e97842a6f00874dec1e3406dd01d6a62453706ff429b56bc1e35b60ab9807c706137a20d892942ab70afc429b60ecb728041c230abe9ed8323272b540a041d2d4a453400414ddc1d7036907eb96a403b2d5011230020600759800938400d40a0b000928406da5580fa48dc50a4d438302bea07ee01fb207eb0286407ee8ce4ce8b7f80a5a81d6a075b0d8c29ef 0x400830630a1800113e40108))))))

theorem ok : empty (outer blk 47 700 48 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 47 700 48 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749]
      cases h 10 11 13 <;> cases h 6 9 11 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 10 11 13 <;> cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2236]
      cases h 8 11 12 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,true)],[(564,true)],[(2749,true)],[(1691,true)],[(1110,false)],[(2236,false)]]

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
  (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1064321804013e05432180403c3b6dc201004e8290c8201004e0190c8201004d8150c8201004d010c8420100300edca0040000008f0400001bc100edba4040480372e54101e00ecb85040700372e14101a00dcb8304010f0034800c600224050000017c100cba8404044032ea0410153c032e61010000000fc100ba9840404802ea5cc10029803661d4101b00ba96304010032e19410000002fc100cb8630402403e6194100700d986504015000b986504014e00b97650400ba07500987650400b80730098763040071009875504006f00987530401002e5950100000027c100b96520400b000b76540400ae00b76500400ac00a76540400aa00a76500400a800876500400a300876450400a700b65450400a500a65410400a300965450400a1009654104007f008654504007d008654104007b00765410400730087635040071008763304007200765320400730065437040071006543504006f0065433040000001f040261c94100190021d88c10019401d9488100198019509c1001900195094100188019508c10018c0290c901001840250c88101f00943200407401d0c90101b0064324040640190c8810170054324040540150c881013005432004020021d84c100f004321604034010c848100000003c10087603040000002f0401d940810000002bc10065403040000007f04010c8101 (cond (Nat.blt j 2) 0x48a261d8c2410089a61d0c241006c26190c241001a7fb648241005d01bb72e482410098c7fa61d88241006a2619482410069a619082410098e59508241007da61cc824100682618c8241019fed91090405ffb584241008cc7ba61d84241007b261d44241007aa61d04241005d261904241008c6595042410079261cc4241005ba618c42410078261c84241005aa618842410089d95084241003e83ec3fb6ea01004a03fb2ea010040f90030fc0020fd0048da0edcba80400f10f20edba780400ef0f00edba680401640ee0edb968040483b729601003a43a83b6e9601003a03b6dd601003983b6d9601007ac3b1d9601007a432dd96010079c3a9d960100794329d960100000013c10edca480400b80b90edba480400b70edb7480400b50edb5480400b30edb7280400b10edb6280400af0edb5280400b80a965280401b20a765280400a90edb4280400b20a964280400ee0b973280400ad0a973280400ac0a963280401a607653280401aa0cb43280401a80b943280401a60a943280401a40b843280401a20a843280401a00b7432804017e0a7432804017c0b6432804017a0a64328040178086432804017607643280401740a5432804017207543280400630edb7180401680a7651804006a0a964180400670a9731804016207652180401660a4321804016409432180401620743218040160 0x133898764390401a4dcb54390401a0dc85439040332987543904037bf965439040379d9654390403772b89865439040171fed96290402aa176dcb862904036b172dc87629040369324d987629040276170dcb9429040320d9874290402aae9864290402fc9875429040365d9654290403632a4986542904013dfed9329040268162dcb932904013edc873290402f0d987329040139dc96329040138dc8632904032f2ea9876329040134dc853290402e6987532904012bfed9619040264130dcb861904026efd9761904032312adc876190403212bcd98761904022e128dcb94190402b8d9874190402b698754190402ffd9654190402fd23e98654190400f7fed93190402220fcdcb93190400f8dc873190402aad9873190400effed63190400f2dc86319040230d9863190402e72a298763190402a0987531904027e987431904022898643190400e1fed92190401ec0e6dcb92190400e2dc86219040220d98621904027298752190400bcdc8421904026e98742190401f898642190402b5f6542190402b396542190400adfed32190400afdc9321904026298732190400b2ba632190401ea98632190400b4ba532190400a1fed96090401ba0a6dcb86090401e4fd976090402790a0dc87609040277232d987609040077fed9409040075fed93090401a007adcb9309040071fed630904026d)) (cond (Nat.blt j 4) 0x100ffd0ae5868100fca18e506c1012a51921da4c6c10118a1d64c6c100fb21924c6c1012a59524c6c1010f21ca4c6c100f9a18a4c6c1010e21d2486c100f8a192486c1011fd952486c100efa18e486c1010c21e4c8681011e55098c6c1011dd518c8681010aa1ce582c1010a21d6502c100eca18e502c100ec21964c2c100eba1924c2c1011ad9524c2c100eaa18a4c2c100ea21864c2c101195952482c100e9218e482c101185952442c100e8218e442c100fca1e484281010ed518c8281010e55188428100de88cffb65da4100de3fb25da4100323800ba87104042b368234dcb87690404293e4fd987690404273e222ddc98769040227fed964904036022cdcb864904022adcb7649040368fd976490403fd224dc876490403fb3b6f9876490403f93b4d9876490401f9fed95490403321fedcb85490403aef9875490403f71f3fed65490403f5ed965490401effed96390401edfed86390403261f2dcb86390401f0dcb763904032efd976390403e31eadc876390403e137cd9876390402fc1e8dcb85390401e6dcb75390401e2dc87539040374f987539040372d9875390401b7fed94390402e21bcdcb94390402ee1badcb84390401b6dc87439040368f987439040366d9874390401abfed64390401b0dcb64390401abdc964390401aadc864390402e8f9864390402e6d98643904037d (cond (Nat.blt j 5) 0x69dae4ec100fb2996e4ec100fa29d2e4ec100fa2992e4ec100fb2952e4ec1016f5952e0ec1013e0fe692e60e81013d992e60e81013d152e60e8100694f8a96e1ce810068cfc692e1ce810068552e1ce81013ecfb692e58e81013e5d2e58e81013dd52e58e8100f9e92e18e8100ed296dd8e8100f8e92dd8e8100f8692e14e81015ed4da1da60ec1014d21d660ec1012fa19660ec1014c21d260ec1012ea19260ec1015dd95260ec1014aa1d658ec1014a21d258ec1015c595258ec1015a54921da50ec10148a1d650ec1012b219650ec100db32db64ac1013f261f50ac100d9b21f4cac100da29dae4ac100dba94ee4ac1012acdf692e58a8100d8a9ee18a8100da296e18a8100dde92e18a8100d9296dd8a8100dce92dd8a8100dc692dd4a8100cfa96e50a8100cf296e10a8100cea96dd0a8100cc29ed90a8100cda96d90a8100cb29ee0ca8100cb29ae0ca8100cc296e0ca8100cfe92e0ca8100cf692dcca8100cee92d8ca81013f8ca296d0ca81013f1d6d0ca81013e996d0ca81013bd2aa1da50ac1012a21d650ac1013ad29a1da4cac1012921d64cac1010ba1964cac1012821d24cac1010aa1924cac10139d9524cac10109a18e4cac1013991e21e50ca810139108a1a50ca8101389d650ca81013819650ca81012f92d5da10ca81012f1d610ca81012e951d0ca81012e12d55190ca81 0x5b8c04a3425417630a0551d8c6810a5410804062aecbf98b0406284f4dcbf98b040626cbed98a0405efcaed98a0405e1caedb7a0404e5ed9fd6b0406e167c987fd6b0404e1ed8f96b0404bfed7f96b0406bbd87f96b0405f6cb8ed6b0406b7c87ed6b0406b5670987ed6b0405f0cb8e96b0405adcaedb6a0405aba7edb6a0405ea4b6cb8d96b0404b4cb7d96b0406a94b0c87d96b0404a9ed9f65b040660987e65b0405e04accb8d95b0404a8c87d65b04063a987d65b0404a6cbd975a0404a4cbd875a0404a2cbd965a04047fb8d965a04047ecbd865a04067647ccbd765a0405aeb8c965a0405e1579a8b965a0405bf478a7b965a040476a7b865a04066f965ed4b040563a6edb4a0405a246ecb8d94b04046ccb7d94b0405fc987d94b040468cb6d94b04063d876d94b040661965d94b040462cbd964a040460cbd954a040460a76b94b04043ea75b94b04043ca75b84b04063543ca65b84b040570460a5b984a04022143ea5b874a04057b434a7b964a04057943aa5b964a040430a7b864a040436a5b864a040434a5b764a0405ba875964b0403ffed8f93b0403fded9f63b040536422cb8d93b040420cb7d93b0405b0987d93b0403fccb6d93b0403f8c86d93b040536986d93b0405ed876d93b0403f4cb4d93b0405ef654d93b0403f0cb7d83b0405a0987d63b0403eac85d63b0403ec))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x11bc570a5cb42a06d0b646c101dd18dcfc45bc29d8ca014bc5f473a63a1702d3b3e50c42410a7520805498c428100dc9cd9dcc5e0de83c85f02ac5d0b0b753280445ff2e323723547f2690a8752804bc9d527631a04076906421080539d8b4f9cf94594d5eb5b41376232734b7694990c68100dad48cf8ccb4aec8bc2a1c8601217630a0405a17695f262c0e800ba86106df659681b75d94b04ef4aec8b42a194a01016a832dd42015a3322b76d94b053e403fc3f612200a754204063e636622215430a0660c842411380a75218049fdd6e0ca81ed93209045b400cb75480432dd4a014224ac054210804294842014b023e013dcf8c85d90281217430a04bdedd364ec14ea00cbcd8d7bdbbd0ec03594d41b5ed63a072fb596810ba0cb5328042a1d4e01532761b04032806c6755ea3e20e800a7546056fcea42a1d06016a13724324bc3620b4541885b9c0a8732804695be17d4c85d82c10a4210805509d86c10b954280432d50a01954d63b072fb65681019d12dd0d61464c2c12a20a7510804056a2f66be3aa0b43ac0aa00ba54105d5258ec133807a0ac0b7641805a9cebc19f2fb5d681754d93b052bd0b59064c2c127e4c02f30a87548059a4eb82d029d50a010a754180402e1950100b8542045854931b051dd09552d8ca81126005cd52e18e8100d9633041a400086435042e18ca01 (cond (Nat.blt j 8) 0x133507642080401ef3f14791f516b1691f31568d2ecebcccc2e01d908601350864c2c1b7d942a0407386201eb3ed4751f11671651ef0fe06900db933047e072380ed865805aec2a0bcc32948601a5cb74a042bc61edf64ca811f006501cc8794f9c4fc7a4281afcc8c29e19364ec16b646e1ea1605a20f706213ca7ed86a051117f829828979418832dc86011ecb7d832a04072d1e03e213a07b7b91e40f379d6d90a8107c5350a5006f8f804e07883c54901e4150c42015bd0054314051987884e15e9da0fb05800150840107952b53100a7524043e9d4a0107e0a764280429c84201a7fdb6a041a5899cae1468172b631a042cad9364ec11e70cb642804042317363d4251ab7a876f66b66766f1a31711a5629593c460c181486610c42415d801bf044236691a15f476d66d1a367f6a77a41af3b11291b30e2356e41bcbb41c4c1bd097a83c4b8c1c101eb3c1b95fdd07649101bec342066217666817867e76c1ae3b01281b20e1306a8185b72a06606d5eb172cbed87a058f46dd5a4918801be4ff99805d19985d99f06b0eb84986c02fca7383bc1301a872e00b8750043b61d60100b86520579179960630685ea16d639565216430a042dd886010cb621804b8adb60ca81106bc06f167467c7791a43a60fe1a80b7009863504197e4c842411b040b0692ac0e42b4832910b043fb29601 0x12fe54b763a057edb9555f122500cb54405bf0c17f87d965a043a4667342b731a05bbad3618e81b4d963a046ebe58c424100a0a43108056c50edd86810a75328059854c9842c1017947e401d50d41542731b0401d4c8c16661380a5310806d7658e81b53d91b058ca442c1634005b44f859002726fe3f60a54208045ad098c428116163e13b52b731a06d5364ec16b200182a36b2b75bd006e01a432dd0a010ff5af0694807674346f64f07e22db912b07f0c1f6343c5bc13917b95b1498fe8ef0df8186500654210429d5020100a54240539c3f838949d9068101e89d89bc53adef466bf4a71f71c7c44a5b9ca4376eb4bf2c50042103065908424162b0b76428046b8e0fd0fa5e607106606701df9cf9bb539dee402a591816ba4a21f200b8645047ac48db8402a190c10a8651804026190c142e6e22e04b6008764005e0a54218040219094136d62d4f50065211048d81943cc6e8182df6196810cb52180491c313f6205fe12a0cb741804684000654110551d8868120ebaddb64ac1569002fc1fd52e0ca8122966d10012900b7540043859ac5e430bc07cb5d832a0489806e53b12a34f301bd8fb83c95fbfa4c8641b62d91b04ca32dba4ec1a4cb62a0401f53f716f06d63247f1fb1b71f91281dbc42f15e4bcc4b76d93b0418951d8ca812f70b9569007c8fd05b07d87b16992fa10a4c2c1)) (cond (Nat.blt j 10) 0x14f00618c18f15ba00b875205cb818bc197ac18ee0aa0075423051a9fb99e07919d802950d410097613048917b9a0018ec062e00194c841063a418aa72f29ee0da0dc92e00218c9416af6ad6f13b90edb73d92b054dd886810cb731804291ba004e37a71f21ad062955fc183a0e31f52a50b86518042c481c1ac29d4c60107b00653110594c842417af36f369853910b0618f646c16b300de8a4fc6761774a401ef421762928c1d59d4901ef13e96f95e0cf8d80de0eb9ed8032dd1010731b7765f653209054ca586c143723d737b4d953a0407b7777571061dc8d42e190a01276548d839c280417e16fb75d93b06594c864106c008cc8c5ecddcdd6e1928100cb754045003210704a082ac6b038818a16383380109d8c6811ab6b21ad1e3008b48addb437a70631d50dd86c100ca4ccd8bd8cc32dcca010bc06e1d09cc428147bb73d91b059f006be22513f7670619d9feddb646c17d9e85e840a86328042dd1dc1a509d8c281008858ac1906e0189bd404a076253c2202627a2061891f1b9cad81a80295098117d16c30183917b2ff2fd3210b7630805de9bc81897f88c8f72a146b45f59e0018c404161d173b5d973a05e732910b059c402fa7762f87fa008753504b4029d4c201b4d873a04014c40416f667242b751a0404746bb2aa7365301f4236060d97e82dcc8201616e42dd8ca01320 (cond (Nat.blt j 11) 0x53a5ab5d964a044c1ef909d8428152b861a054b80175785d19e58cd3bd28c1d8842010002dd50410cb5408048f82a54dc5c59d5a8d3ad3dd0dc8ec0062c5ff97e0bf88d9fd01eb6dd50e410ad7a2063dc9d0f949c9d2e18e81064b48ec4988e02a88e58f81c40062b81997209c89d0d8c2aa58c84241f63210905fe42a4888efcda48b5eac3e1b94025d80c1321960b05485d82c1b5d932a044d00062950003210305de002618cc11b46ba1e67365701f52f81f01ec7f00a21fb1ef063ec193e185906ec7884162062e13d0021d49416e97371713630ea7218050e800ff12a07a1210a2b7d964a043e0052b1eb7eb6eb13e521630b05b917f04ad3b91b058890fc077421630b044989471224104b9ccd8864c2c116d7658a8177b0099432d506012152e18a814ee0148d076a064b1fedfe5fd5fcc85bf57b3ad13b00a75410429d086011599d7fc4d0018c84014bc6ba5f20b86218048f93a518519d05d882811f90019267ef5757f37f55b928014c84811340f97ec3a00a5321805fbc4bcb6ef557b5c947b03f44547321a0505cc828123801cfc44e86be0fe4c3f6972dce810ca5418040188c87234408cd98d2ac04f673b063dc18f50638d1c001d509415bf062d42c0c00753210465f07331547e23765320096323049c579578c937b3651e20076302043c832dcc20122c288b98f48b52940 0x12f2c76d94b0403b2dd017f50019ac23a473060b4186f5e1061ac894bbe9bb2d2810ecb65804fbd3a405ae7ed0e006191d5e62a6497b0cb0ed019a5074210805c9c19615e32e40608524fb62363b6f7007642604029d91010743108041a5eb8b5366e26e03fa0ea64280432990a0108dd0f812b87e47d802e71fa1f93233210fea7580403fb2901eafdc6a04b8b19364ec100ecb64043b190a010168045be2fe7bf0b27f447600b8622051cc9a9fd47b47987bc7c3f6d90e412a01f13b6015f5fc402e1c8814ea7ec009643704ffcdf41831015e15e8767e5a22f8065f418365a05b86365b6064e0df8df11b0ce0183a060c108020bf2760ac2a72770ea27901eb15dc62f75b757f37d060e4ffdfacfec18675b53377ff5a1060d41937725727066880372ddc10600b82730623a8130272064c75d93b050cd4cc032dd581225521730b045d00102019060d42bd8b4182933300a754404056f1c2060cc9f88c007be061c063782a76f81fd3740096433057957f5ae4dbc9d5ed0036dd941228308dc8ac8e0197a6e86e613809c99a914c13d05f84f401bf23c475527431a048dc0062f0186b7b0063dc182b060958957e4cac98c18210a73ce69bcd6a4216513613423a0018bb3595a8061a9bc8182a62432a26206080298e0ecb758042e5eb82d091c4b44dc8d020b323801c819f990a4c2c1)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x1965210904b9c606395af58fce849fc18645e97bb4356b9065b15b52f4cc9307500cb65404d808843063c08b16f0e89a0a96cda03fb2920100b8c894b949e0ba005fd060c8cb0b8e1d764ac106381ae019be32d4364e6256e00194c8c174b632a05d6d8ca8127e1b3061acb8c2902943b1d5201108d89cb61be4ec1ecfd87a0418260018b96b16371fe3ad1f6004b9df9ff888029d8860100b76230407ff060a8f1e05b97ab42544c85dc43c4c89fcc29d042015be7b65e27e67ac53c062d12b0dc1ab09b818330ca7548043a9d52010629803fb65415f29f65ac143836e060e41d4183e0b374b862a05d2e0ca8118abdfd018ba076321805d2d88681b63d92b06932d8e814b00018e72e31f276f4fba7ecb6a04ff800ce8c029d514162006298d899f8e9003e55e93610819653a3299f418a1062941d4eed8ec0064cd788f917a0d80fa0be499019725f636a0712ba119c1cb1e9002190cc13eb5d8ecd841a018b90608002e1c0810f26746aa2282a17e45b44caa9cb90b9ce92b9be01841fd5b007fc2b73e1065bd7ccd9c02ea14415e4066e4187c061d850629099d2818d08dcea877762e00094303042a144201516430a0407f15ba00ba76104ebcce58c418149c182d7800609818765e82f8066ccac0193c00ba7410418207fe26047962d37fca7d94b0418b8183fa9960147abf71e81 (cond (Nat.blt j 14) 0x152032712b37d091d89a81e50062d03acbf4f90af07c4182213932806e5a601984307f371068c0dc1fedccc0258c0c15a4137326001f48b8196163931fa4333d068c94cd3a7b65886413be018f4a064fcdb019b407b36d07d00a87460418f06b898542190402e1500110600d963405dc58ca4c6c1018dc1d4d9ded4ef4d999ddced3d550a586c15b61f042c062d868018e21a10019ed063d4193709efcdbce0732f7075063b4ed4fa43f030629c684063407222362e064d8d3640689418f8067d8bd8d8c1d018bc699d07b8ed0fa1df0dbc376c151b8d895a83b2d52013311b45ed3b5060e42f060629456800096313056fd7ad4accbc06302419ad0a4062e19c0ec0daccfc1b818f4067c961ea77836006884bc81c11906c4ec82e418a21158819ccb829d082015e9425310a04183400183b066818b58bc18a30b4067cccf01ac18f1067bd31e76a11819aa0a136d7cdd4f0cb63280418b466c3ac3670098637047e988c186e33b7c0260c8412b0060808ded8f646c15e30018ec6e40662ea3381f7699997c17e9ea0ea1f89ff8a990f0186b18192a622326237067ed4894e87c92ca18b646c1832d91b051b1ec02bd4f0db91803b295201236cad865a0418710018c184ccde8c48c7c97c5fa57adef5984e8d356f0639d2fd39419f20c21ccf92b43b018f3018881807c57c1fa0cc4cc819f1 0x1499e8e32f0da99af8fa0182c4a416f0649bf58c8641168169064fc59cecc5a8e992bc18f142d16b27e019f8c1b0062f449506783fc3fe2c193e26e1e90d0b90b10c0e941a2c16527022b2794bc754932b05db4067a67c3fa286b818bb1233fc249b079c193c32b069942e8193238b068e06f0dc04060e85c45c89ec9dc35bc2fa54b762a0418ed173167172060cc067a67820ca41a631ac062e4484fe87064e82e01930309068d86e8db82060e05bc9e54a853f826a1e576a0c0226227160063ac8e004aa060d92d85b83b61d20127227c019d19d8fd041a8062d43f4fd832661e1325068fc2d0192c53452c13d223060d05ac5b09d49c45d16f1d992a21d364ec127a2f00019a40b21019222ed47e722019c419a30b1064a450075437042b802a5d181063fdb9d40648dbac021d514147c724522060c19d81930332331334067c018af5b20f72f33f047a6fe064a0b9d0f0388066d0ab064c4df01a2f3c26ad4f152b064f489c6bc066c3819419e9062bcdec19e30aa32e37d07e0ac3ec42220193c2786284f64fc3ee061806983d41aa0061d818be3b4068cad965a0418b8141f0010c4001415320a06614c424176a1a8019a402e1d08107f5f67b40a05300a1001978665374787dcfe4f9429428cdd47061c45941a34066f019290689ca063e5b8518c02a595811a60a95328047f402614dc1)) (cond (Nat.blt j 16) 0x16be07606206509ba9c89f99e813a07e56d819a43e056a3eb3e13e34720019f36e16e30610640751210a6065d5cf52fc1cc1971739065e5184e4e34eb060add84fe908cd064dc19221f577732b0639c77ad7b33ad060f4183b0ca7428048250a0cc03b2996013324f933428197f065ec4a329b652c1064f04c018fb37312c3ab12da5c742a071d364ec100192b6bb6bd43b21394fd03ec19734bd060941bc7063f07bddc4c9418e1064c4187d0a0065bdcdcf8c02e151c169d0f86246220ea742804029d090132832a5fc3bc36532b4f232d0c1978526430a04480193501d98ca8c950d00095604f8d910ddd9538406b66b44345170686b0069881976065c1da9d907a0d9418f513d4362a91c1f0186e7ec7a62a163807d5f60b76108056c56bd9fcec4e810ae18681171642931b05d4a4c6c1064a92911805b43b2d0a011710019e06b00638c1a3c065a9cf818819707641e2063bc4dd0c0a8c3b8180193e72647800b7640050b5da4efcd41aa538c8b89dc18bd0ecb64804ea88b9398de4923c064801e80372d5c143d43b43fc54d93b065d5086417610ec5428042e150a013f9ecfd85a0615364ec101fa93914ad8c6814350ecb5280406a3541979065dc19717377315255211b56e1063884a908cab54bd03ab3e07e777f416320a0468418723200b73218057852d5dc4067e067c419f3 (cond (Nat.blt j 17) 0x5084fe8073407306bd197b64e8106ca81b2800d94350464ba7418265a47f87e200764220463263a01ab1ac0a874280504b2a7ed96a053ed2bd1cc9f07a5eecdc8db5fac19f35290ea7528046a8dd93f0072f06c7bd06ad49841885065c0e843009642204c84e84c4ae38798072d06a06006acc3065b8dfc27f536e58da4072a72c0697c1ab200b8650050e01988067aca1505ad432067e5900d97350419f4066b801cc8441424064bc18bd062ec18b90ec8728051a98064d80725727064239065990d019e72cfd81a720ed963804d1803b661012f77ce80c8129558ccdd6c47b019f3014a14b0036591414a101c81c89f068894e88d0196142f0678863f168ff8a88fb45464cbed96a04182b754f403658dc13fd57a3f70eb542804fbc06fc6fe069bdb230064f50ac01d50cc13ec40192b5c1e0a0f100d96350663b64e810ed9648043b65960147b47900ed98607e5908641061d462a437246706fec8f96b04187e07054c863a041b81b006f244192742157a3fb065983b65d60106706810fc1ff5fedfe43b21d601ecfd98a0406f0068fcd22200b97560402e1d5013ec06606500d95450615258ec1ecfd95a043b6616016ec001aba2b15fd56b4fd061c7a58c86410ecb748055bd0fc00db901a2a0e5653b90a019a6061e9fc003660d415214fb3fa53b3bf3e406ad819b33e03e23e1001a37 0x765908641d96310904fb07dd7a4406b8df853dc1823066b5a9da951a8fb50bdca18c68142d7f2875c93b042b41d80066cc2e50d169003aa19010609c1823eafd98a052f07d419a8a7ec86a042a400b506b8d3e93d92e819a60a80a70c182c061881a384625a0063c8f947c01a3abf65a811f2001a384a4363060c018f476e0ec8658051c418e566d014c95b01a36060b8182c5344f2002c01b6606da01b315a57c1814e41953e41f1e6c1afd60ebced01c01a330609d6d53fd3f52d47956aca094c54cd58d3c407700af069c92d019a006ba48852801a28201e81c01dd45f4630f653219041b62069ac1803b21d20146c3290a0fd961090765fd96c1742961b043b65d201001a6b53b063a53a519c1b3c67f5f3063cc00a75a206cf57067068a96b13d92b019787fe593c01cd5f0f3a606cd4d101a380b63218057ac1b81c539d4a57c51e168e18f64ac16fa20907800290197106ce940640689d6a53cd2a419750ed983805fe95e0024c84c12a54286750ea42180403a95101141847a41ad3848a8584193147c52356913357d00ea754043b219201441c458ff6484241001f01aed0664fd0642f75fb001d50860146b32f4fb06bac007906c9c1aee060a9fd97c01926064a018b6320426068ca97b652813fe0ea5208059a0056b00b8640056c192e0ca813a9378062c419783735ab060941a2d))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x5013f004914a43dc19f500183a57237e5c006bd8489f8c1bba062a41c818b76374bd069ec3b41ae50659d8c46810061942d070974f2060e55c4df5601f88182606df818a206eac18e806f9c1b2a0a9542804e9cef89fccd819b9535537067c7b23f5ac108590964ce92f018fe0138589c3dd5321ce81137003f1f8def52dc1a75060fc2b81aff060841b790e706afd306ba41c019ed253b113a33ba512332061c43b26160100ec85405ee44d15325ce81d973219052d588418f533377f58c424154c963a07b27f5ac1007103003cded1fe12b81a6c0be06ad93e03b419e40e62484e31803258d412e1f2596811b8758632a042b0190dacff9d218ca81063e108068951a350066f66d06236953bd6532190407f106da418b306ec81aaf4ac3e14ab141ba063101eb1fc01b68061b01b754a6069901aae00a875604dc4ded2ec2a150a01477061803850ec2ef658c864143b0609c01d8c801301e5290c8818e400399e9c30b15c506aa41929064ac706df8186d58187b5f906df0183706ea01ba6069a4d851cd6b4a22f964ed3b0483f52203f05f234a06bb1fa9480182c066d9ac1ab91ccfd90e0b4377fc302e028407a506de9500d9431040364c8c106a94192500ed435041926fd93219041b780619d0061d57cc183106d841b31565009653504bbcce8b060e8186ed964319041a6146b3e9 (cond (Nat.blt j 20) 0x1548070b41afc06be01af40a64218059dda9da8c406dc0186f0629418fb23b4fe0a7321804f32a00a7534055801877328530004fc182206080406bc1a900258c9c167f063cc1af366f06bdd9cc1bf6063942b8456320ccd4b8ae426c4c018695a3061f418f5237313e8c98c9d4f8013d063cb64c8424106bd59c41aed00d9325042fff64c8241084955f5ebd495aa54e818f917c001aea67e13f6590a417b506b8d4e05e8013706ba19f01af0062b94a5ed03502eff658ca417ab121019e818f0062c829018f26a0062d95d818b0d96210907658c82415b0063548621a05a8c2983b215201748621a0418f12221a901fc01b63068a44bc1be7062d81fc19828018e406ec01af2070932d61b041ac026194c10f80686624e806a98c4a8141f031270818a40604fe3bd0667e836c0658019306e87a84ec01fb41aef4fc0fe063dc18af060dc186b2ae0be064fdb9d3ad3b0d88190192f12452806501fb1fc81a2106be019fc06bb818818f8062c01838061b892ad0bd4fb06581b993a93acd8418c1930062805527523491064069805945896c54d63b05616f001afd7f07ea06f8418b0079062f98f93901aa206bb01818e069c03b261011418f5062b41835061ac62aa0ba4f8064f5b8d39d3a0cf893af060064b4a9f66150e415234ff067801813a55814fb2fa61681067dc916b5334bb3e61681 0x1063a44e19a5191698ef1f0eb006941868061981aee4818e00f55770bc5c1c2626c4200635aa17f6163f51c01d50c4100543150418fa3784f52fe5e61118568d0d02714c43a13d800618c181d3330e73b8134063845d01fd1fd96309041ae433a0199d98cf062fc1f45c8017f0618818600c7632804fb93a968c1a6f06b9cb062e43b9c641b216656610639ca00cb7670578018e430380d07a4a80e21d4881b2c5247a47a20ec0eb8758045b818e7062ed99d4b6e3b25a814f387c932a05ca7b27f4ec1fd3210904006aa0183800ba641058f454e206fdc8f41abf0c18b10e63f15230ba76173f2b15244a70be4e9061ed3a02f018a913200183817506be18f002590c41062bc39122ef24da4af1de53ed2884a049c03a9d941fd96439042d76590c2410b947c4f6061d82d92882dc0170060c418333829c2a150601169854932b055cd58018bf06fac19ef061cc0190c0c10ddc818e44f447b06bc13c91e98e98e11f81874066a83b2dca0147c2b46797b90659c0060b8182c16b065c80190c4c1061d419eb56f21db43b64ca01062e8cf92ec4ecb901981870061c98d8ffdc984e909d5a4c88010c40814f6fd93109045e40060a4599da41aff06be41af7009321405ef818a06aa1f600b8712042d0cd4c981aeb23d7e14a5061c54d8186b5692eb2bf001824062d01bfb063e018ea6760b40b3)) (cond (Nat.blt j 22) 0x41c418ff1340fb4d05e91be0da9d59c02a150816b07ec066d8ee56e0ee019be33e6f8063a819400628c1af31e20718caa41b2b06f063f44c83e42a14ca01063c10066e05e8d5e62f6064a01b01fc1e41932106b1fb81aa4060b0015085014670ea5428051cc5844ac5c81e53bd4ad19c19e6006f81c3f2a506c9c1ac18f912e43906d85b579286e0d07c07611f9c18fd37f2710c021d51811af5b20ba07706c201b20465001933067956b49c01837121006ec187e061f0a066c01af81d7801c3c2a206c901a018f612b436079064b08dc5b46e05b018ec0df8018ee562007542005dec4b82dc568183537257900187a1b97bc0f35760715a90c19e0063906ac2d818e21aa220754931b050fc1c91800061e05a41b205b64acfd96319043ed0f42ccfc44a819b3001876101afe062063c04941cdee03bd5c81c01c3606f8c18e20b3066d02a1d46015a40075411056c92a019a40f81656763ee43a006c81875061cc1c3327906bedf063b44890b41c01a803658c4106c0648968cd06efc18be064802bd29948d6301b3467867467c171063e870f4061064e818f406ee81bb85c18f6329063e17981aa2fec94390454aa53d0074212065934cac15265c03f58d41542bd417f00186d06ee8036590c10ef77653953cd9421090548a1f250a8173617bfd42109042a803f59141001867062cc1bb40c4 (cond (Nat.blt j 23) 0x100c063ec02c18fc00a063f40241c7200b06ea40281baa009073980281b6c00a061840241b7e00806dfc01c1ba000606ed40141bbc0040728400c1cb7002072e00062e87e41c7a0b70b458fa8f544edeb9b819e99e01b7c387cc7c450d6e0ff0e911d197787245e90e95e30f61ea069b365fd8ec15b606cf40062e07dc530f0b550fa136bc06dc1de06a41c781396780b2742931b041a35245b81c3012916c0f3007d4a0b348f9916ba06db81c761376762dea86cc2c0c23a5b400fd9650470f1127002c5025ea02b825b21ca001be61f21ca0b03cf8ce6b706dac1c731346730ad068ec02a58d810a9320805cd46b82a01a2f0c1c2a12376f0ed46b0aa16646c469168165743961b040062bc7b83182b0b3bf29ad41b715be5b81bf5ae066e419b71e00eb007b42aca3be25ad01b700879c7941c6e12f66c0de89cc82a02941cb55ac4663f00a7343a9be02f40062b44071b42a893bd12e66d009632105e802981a62066e03a56ed6ad6ab58c842415a86f35a7007a429c63ba15ac01b6c732071a84ad9a1fe04856ac784206ae968c391888006af81bbc1e80a614ee446af06dac1c6912a6671201e01e2062b428c1a3100a6535049943a1cc01afc1fe088b16a82f87808840062b429033b7009643505ab01b680719849d9903f46f43ad7c83c43843c07fc00629479018a70a2064d41b2d 0x10040d62f650c42410033115ea003402897c000db5e7002697fc044506008187806ab818b20ee066d1894183c0027c1aaf004075429bb212810022730730610024ce8400c1a8d1bb004069dc010193000ea874040101d16e400c1b7600206ea80081b1c8c00819a400221fbc009e2390027c58c02651c19280649966d8067381b41934236201cae43a5b75a30b8652804efc18796f5064c4197ffd9430907f650c641256e018610609568d7c168800de4bc0020729c06d54dbe9b88197a7e801b06023e1c1992e5f9419796f706da0406ede9fb6528100fd9430435a7060f578c035875506311f588edb2c34b67e2065d9bd01b6506de81ca223e06af89996a4183c06183f65086411212078c8f8da47901b3836a23f2600024c1a7401778d38969b608e1794019084815bd3fa0ed8328041869065c5bbcc941ae1061bc183900d8431043e803650dc1729a6ed94a0418220ea6208040258d00248c07bc0208bd8d801c8b98cc0281b7800a07180b8c03018f6)))))

theorem ok : empty (outer blk 24 700 25 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 24 700 25 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v2749 : CC8.value h 2749 = h 10 11 13 := CC8.value_turn h 10 11 13
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2749]
      cases h 10 11 13 <;> cases h 6 9 11 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 10 11 13 <;> cases h 6 9 11 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2236]
      cases h 8 11 12 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_case3Proof
