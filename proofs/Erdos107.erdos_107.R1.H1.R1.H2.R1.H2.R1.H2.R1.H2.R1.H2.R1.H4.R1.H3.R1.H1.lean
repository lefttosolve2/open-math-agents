import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1

-- Credit: @seanm27lol. Codex working for Sean generated the packet clauses for this case,
-- extracted a fresh Glucose 4 resolution certificate with drat-trim, and checked its replay.
-- @fastnormal1 wrote the CC8 checker; @ajghergich reused it in the neighboring proof #220078,
-- which supplied this checker and the witness-to-clause argument. The case is from the merged
-- Erdős 107 reduction. This file proves only the indicated named step.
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
  [[(1656,true)],[(1929,true)],[(18,true)],[(291,false)],[(564,false)],[(1110,false)],[(2475,true)],[(1144,false)],[(3021,true)],[(1691,true)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x43c83ce1d0c86410e20f70f90633c021d04c112c12e0fd0fdb96805f12e12c00a87620432a1da010fefedca89072ea106410dca76805b0f4536ebfa2c14bfa1d06410a1dbae87b07fb7206410ba7438069d3206c1002e02e42e82ec2f02f83803843902a61da010e40e50e60e80074215043b83c1120014c84c10fa0f90065324041c83db210c86410730f3659843a041d002a610c10e60e7edba849043b02ac00af0b00b20b30b40b60b70b80b90620ba0bb0630bf0650660e00e10e20670e30680e706906b0610f2b95c84b043bc1bc1b83b81cbfb21d2410ac06f176ebb22c10e80a738ffedba49041e03d43d165d8641d216e90e816da07e002a42a82b02b42b82bc2c02c42c82cdc0b40b57c1802942e82f0184036ea5010bd0680edb9680436e59601965a84b0419c03b72d010600e45839c1c8032e91c100ba841072d0c8641fedb849043a4b301b0d07b381a72a195241b9ca85a048074edbfc4b041ca176d0e81edfca8a043b61da010ed852804987db43a041c01c419c007707807a07c07d07e07f0a00a12828828cd381cc2a02a8f0e0cb87549041b4261d4e0106d532741b041b42614ca01062b85c43b0614a906c10db852804006f0700720730740750760770780790087644041e41e81ec261d960100432150401d950410086541041981ec1f72e6152410af652741b0428019c2e594a010a1ca965490402619401cb975490429ae5f212c1009752207290c86410a1fedc8490659690ec10dca958043721da01952a41b072e5486410db953806a54c86410653208054a5d4681c875219065aa1d68143ea19524107e07d2036e90e01cba410904010c40c128194c42012001d4c441cb8731904034e41155661e06006600fca4507f10c8641b87c43b04261cca01327410a07f290424100c34e0dcba98041932ea1d2410620dba86805c00000003c1000001f0400000bc1000003f04000013c1000005f0400001bc1000007f04000023c1000009f04021d91810c98768042e61da010098762040261d901004321306190c86410dcb968042e590e0100cb98704025950410dba9680402a618010ba965807fb6e6241edbfcab0436e5da01fedba89042ea1da01a87421907f2a1d2410dca86807fb729241b95ca4b06e5f292c10db952805965d0a810652108054a5d0681cb8741907ea1d06410db876807b6fea2c1 (cond (Nat.blt j 2) 0x401ea1eb1ed1ee1f01f11f21f31f41f717e1251fa0691fc128784a41a99680372a1c10ec68381b06b0a4072077325d2a06c1b5ca43a0657290e8107607807a06e07307d0ec9658041fc03e1d14107c06b07996a843a041c801e21e91220fa1210fb22a1a60f90078478879079479c7a07a47b47b83f01806f43982b8390032a11c10fe1fc5c4882d437290e01432a81b0402a10c81cba8109050ca086c1432810b07fb20864100ca7450418c025d0d010973208069cf20ac100a74300401b31b41b61b71b91ba1bb1bc1bd1bf1671e31af1e517307a0ef12e07700b9654042e594e017653219042e54ca01765a43b04c1ee0b30f007b0da8768047a43b834c3d4032904c10f21c5c090c40fa181c88006ac6b86bc6c86d06d43986ec6f41b039c5b8d00c874507f21d064100c841307b6bf22c1fedc419043b6a5601a96dc4b0401a31a41a61a71a91aa1ab1ac1ad1af1b00be1b30ba9768046d03b72d601b9edc8a042f01dc1d6a721da810720edca98041b9900a8745041bfb2be12c10bb00a741307e10c8641ecafd8b07fb2a064196a743a0402a5d0c15ed7210e81fd8741906592a06c10b9632804325d0e0100ca952042d4c82010063213043b725601326410a0658a906c1c9d876a07e1d042410ec962807b27e1ec10059859c5a45a85b05b45b85bc5c82845883b2a56010eca7680403b728c107f0feca98043b2a5a0195a743a043fb72e011b29f612c10eb965807610c86414256a10e81201f05dc013a13b13d13e13f16016116216316516613616b16d0b60761a1a8432190402a104c1079cb98419043ae1da011720a517ea874109072a1d0641ec9fa8b041b42b580690edcb6804b00ca84107f7290641feca41907fb210641b9eca8a043b21da010feb96807721d0641ebfdc8a04012812912b12c12d12f1301310bb1341350987638044d82f44e2e63292c1b65ca4b06597292c10a00ec9768042d94ca010b653080436d94e0100b653404032a114100db96405cb9dca8a044e65d7292c1a96541904c95042810b63208058c9d06c10ec9638058e5d0a81639842a072e5d0641dc97419065d3286c10b97538043b725a01edca109054dd08281842a10b0400eb0f2edcfa8b07fb7286410ad874ca1b0400e70e80ea0eb0ec0ed0ee0ef0f0 0x12ab2ac2ad2ae2af2b51e312717f2691ee12a0a10651f0432c81b04af83c550630a10d65328042881cbfb720241a94c81b0430e113c12b36a7210e813402a22a32a52a62a82a92af2371bd12106c0ba95180403fb714100edca5043ec2ac0372a481da9741904ad2a5f10ec1601d81e3b73e1ec1a9dc74a05d07202c1269329410a049a42ea4ca01009531106a7710e81a93c41b043bc027327627727a27b27c2a21ae2a4532971b042e5d0e0106cb97c81b0721d086411b5233009b89bc9c49c89cc9d09d49dc9e09e49f8a80a886a8707a0dca968043aea5a0106fa95c84b044e03904f82fca9c58038c588396ebb7228148396a57712c1009a09a49ac9b09b49b89bc9c09c49c86c868c9e09e89f01d06901a89fc29c4dc1a42f069c2804fc4f43f21da0113a00fec87041913659743a0459059d30ba95380772a552411230ec954a81b056632981b040194c981169168d874109043dffa1042411e5edf876a0403b610c10ed652806a57612c10eda96807fb6a0241edaf87b05d06a02c165da74a04023423523a2610b306d342f43d0023323423623723823923a23b23c23d23f17d2601e726216e1ea0b222f2641eb0098532047e94ca606c10a2dca8749054ca106c100a97550402a604c10a12690097532042d7b72a06410630700075323046dc3983e4486a5cc8641ca97419043f4025d0c01539742a043e42ea50e01742810b06d97212c1ca94219054e5082811210088088488c89089489889c8a08a46cc8ac8b08b48b88bc6d88c48f4290e0ec2680ef13c303b43a03a43b83a88d82ea58e0123600ca987043b2a1a0116c0ef0fb0eda86807b7ea1a8100ca962043d84b03f03e43b594e01128125122121a87541905953686c11a3354c9d02c12c01f51f61f81f91fc1fd1fe1ff0d98768047fc8806a03b88908984c02ec5bc2e019019418944c1d01d43ac3a439cb07823c0e0da87419042ec387b67ea2c1b9eda8a041f43b6596010a2325b210e8107e0a4632740b06593686c1874a10b07fb684241)) (cond (Nat.blt j 4) 0x4da4dacdb0db4db8dbcdc0261d8a012fa3742fb2f12322380a00ad06922316a27506012bfeda749049588a1e2a11c2908fadb2a1681008753705b232853a41b049627531a04a07d36db214a813a22ed00cf0cf4cf8cfcd80d88d90d94d9cda0bc0db402dd944123ac98d43b042dd4ca01659873a04a9c02a1cd412322f7229feca40904be11832a41b061ce906c106f0987528059660ca810720b65208041c149cc4281629831a060c6902c100cb4cb8cc0cc4cc8cd0cd4cd8cdcb80ce889ccf4b8ccf8cfcd845fc888a82e721d6811ff2682361bb0096531042983254ca010f630efec95490489f725d524106f75a843a061d690ec1feca84904990032432532732832932a32b32c32d32e2b73313342ba1a3335336338da97549076a595241eda954906a5750ec11e006706c172feca749043b69da01b9ca75a069d750ec100becbf0bf4bf8bfcc80c84c88c8cc90c94ab8ca07d4ac4ac85e81994feca979045f08907a541ef00edca60543300ba63280550e042a5f212c1dca974906a5f712c11e86418f710c8641681e50a6c853a04395aa6c873a05cca106c1659732a042e994a01334a6c875a05d4e106c148ab02ea54a01a95c43b058a54c6812524c02e92ea2eb2ec2ed2ee2ef2f02f12f327c2f61e32f827f2a0168ca97549045a88cc7c80321d8811bc1b60ba962804bf43b71da01fec8549058a5d06813270b6210804c9c02d9490100b632406db21d6810bdb6c853a046c7b23f52c10af752841b07f50c8641097532806db1d4a81c75d43b0402b72b82ba2bb2bc2bd2be2e02e42e51f213600ba966047c83881ac02a5d8012eb2ec06e2f40691f71a20ae1292f10710ba65380419c406b0edca68046aa997212c11a71a500ac4ac8ad0ad4adcae0af89984c121ed0bd0aa441b9f27a289d44a321d042411292a012b2a16c4a04a81e046aa4f706c16c6432c10b0402b02b12b32b41e8329740a0550f60a60a8874c10b07fb704241a94dc1b0402a82a9 (cond (Nat.blt j 5) 0x13a41390ba643804029950412700602ae26c2bb2f600c9843047a4acc9e89dc1804b01884a81901b4e90e94ce8ba8de0ddcbf1a6c7ec7ebfb69524170188180acd4ca906c1725b694e810ed96280403e63e73e83e93ea3eb3ec3ed3ee3ef3f03793f23303f32e037c37d2653f700b976004df4372dda013322b32b926f12eec8fa4b0449c01d504c12ec0e8fa432190449c9c0990ad3fb2102410fd74cb0db46c8db25b214e81122b7c853a0448cbc03fcb9c3f4b99a00532050490f8629851a04f32c2b70b80a72ae2fb875a41b0402a1d541851a40b04c9d44281005310104ebc2dcc42010a300ed4ed8edcee0ee8ef0ef4ef8da0788f80f84f88abcdacf987cc037261c10b02f300dca84049ff6a1d5241063fa8754904aef727aa2c127223027f1bf0ed9768049f49a099552aa3f1629841a043ae5da012a01bd239b6c843a07fb69064100b6322065d7692c100b5326042e5d4a0126a1d4864100e94e98ea0ea4ea8eaceb0eb4eb8ebcce018cb80ceccf0e8498c9909949849e9122f26754cfd63212e43e126d2a860b98d95a1770803a43a53a63a73ab3ac3ad33834890b807cc2e59420133d0a91f5657210a0595d0428133a2242670952108042d48420100b532406d721ca81b5c873a046d82b37290424195a732a061ca906c134adcae08d81d4037837937a37b37d37f3a03a13a23a427258cbcea4cc0c9899ccf0ad321750ec12a107d2261fa50ce4bccb909d8ef02e49cc2f020732692b65c1c9932769b0b600dd8ddcde0de4de8decdf0df4df8dfce80ca5432c32d3723a723407e26b00765210402a58d41a96d43b043b6a4a0100eca8604cafaa1d52412ec2ae2af3ac96a873a048b01c89cb2ea152412af07eca7d43b04cb65aa14e8100a973104cb44f42e5cca013270b107e06f33b96a752a05cc6102c100b9624064a9cc6810b92108040364365366367 0x12e20b60b72bd100210c5412fa2f72b9008410304ad4dbd1b49d89d09acad8bb8bd004304314324334344354364374384393e33e432a43f36b3e646117a2b0302d4ac8c94decce8af078025d042012b2009742404af7b21042413ea0972108049a8ad84f05cc5c05c82e803b21141fec4109041a01a89909fc2c8da09f8da519bfb6a124112512c2a52e612e0bd0b00aa3e23e30b23f5eba8409045b403aea5010bf0eb962804042542642742842942b42c42d42e4323b92a42a52f43a216f2fa37f12b2a8484e8788c2e11f81fa3b23242b62b934d90aa4bb420a33bf0a40a53be0a70a80a92b10ad0630ab06523f0109109509909d0a10a90ad0b10b50bd0c10c4a8d0d43b4aa0de04ac3b8bb06f8dcc6fda2ffb98dc4b0403b210c12f40ed12f00fe845043b43bae6310ec1fe43219043baa1f90ec146306f529731a04f894a60c6812ebb97c43b06db2a56811ed0ed0740ea0eb00fe4fe8fecff0ff4ffd081084d8d098eb49e03d49e49a858cda4a888f024303682be2a0248d89f89d46f48ccb07c281ec6fcec803f83f93fa3fb3fc3fd3fe4204213624253ac2f22773741b532223b1ec3b22a71e83b123607a3662bde843219049f81e848472313ba27300dca430772ba12c11cadc03f43f53f63f73f83f93fa3fb3fc3fd3fe3a74213a84243aa2734254264282742e327f13e0fa2773cd9c7c8ec8733233300ca843065d6a12c132337f2f12642b82b7279a97d84b04ad08b8ab86d49d89e88d08ac1d01ccea8eac6dcdb597690e811b8edaf84b0403ee3ef3f03f13f23f33f43f53f63f73f83a11fb3f93fa3fb3a22e83fe))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x51ed1f11f51f91fd2812850a928cdc529d0b50b92a12a50bd2ad2f10c41a4ce403b721814b23a04bc3251ab208accd9322d2341ac53fb504241fdc8749048ebfdcaa04ffcda5081084b943f6e7b616810ec85280614b506c1011bd1d11d90890950eea5b10ec12e2dc8754904bc0a94046c46d46e46f4704714724734744754763ff47836647b3a742242346847d4244303611b63e93b73763e62fb3e5305d05c8cb1a4283e816b0fb0681fc788a12c10a52c43f3aa195241ea841090402a1d80126d07700ca87304037211414a34330f91740fa1ac0fc2391ae17b438324a75c43b043f82e9d4a010600ff7c486ea3b52c177b50c86410fcba7d43b043f4046146246346446546646746846946a46b3f426e46d33b47037c4713f71ac0750763c6accc1d3ac36b1fd4a52f014cf4d80684d8cfb86803ad8ca013ec17e00eb964045e8eecd88df82b82bc9bc9b81d81e41e2597692c10760b4010f50f90fd18118518918d19119519919cfc09a91a51a8cdd1b11b4fccaf06a01c41c8ff7b2bf52c132e1631a633128cad81a22bf3a73664a03cbad28514a21711272e12e31802a1d04132400a84030421363790e20c5e4bc150e33e70723e60a90aa26a269071074073010e50ed0f10f50f90fd1a05d0be44d4e90b305dcde0e178b6c872a045e0380cd02f8043743843943a43b43c43d43e4604613eb3314671a206b06c24d84fc0b989d45c8bdc5d7fb295241175176b6ca52a048cd4aa1068120043343443543643743943a43b43c3e732d3e836e42f46a0b13ed2a317d2b32b50b33ec2a433d2b60b5 (cond (Nat.blt j 8) 0x12784fa0700713b910cd47e47e035282a41f41acc8732190404e14e24e44e64e84ea47447547747a183941d51ec946d1aa46e4aa0138138538938d39139539d3a13a53a91ccee93c11d93c53c93d10cccbc02e594413b4edc8749041c81e0ed4e80eb41a51a87acfa2d9710ec106c46a27e4a6522401ec59c1981b52d41b92d81a404bc4bd4e34e8529871a042fcccb21f506c1dc87319052c52c8196e63b52c12372104241012d92dd2e12e52e92ed2f12f52f92fd3811a53893913953991b11b52c939d3a11b93a82a01f01846f9084de00261d041712c8e26a4eb4ec3752b92ba4f9ca87549072a1042412a4a87dc4b053dd0f94a6106811be43e1e643f1e7a85c43b04c882ea14a010dc74e96e57b52c175a7c04ad4ae4b24b44b54b64b74b94644be46532e3713a34696c3b721a0100c86550614b106c1fdc41090404a84a94aa4ab4ac4ad4ae4af4b04b14b243b4b34b43a24b73e34b843e43f4b91f34bb4600bc0bd4e53773b223807a337465381a8db0df81a51909913b118cea93b4cace902cc9e44b91a0037291411672ab1b4437da865490562044311a13711ed37e0befdca54906db294e810128d2912992a12a92ad2b12b52b92bd0e92d12d90ec5c50bdd4a906c142fb6ca75a050bd0c3f729d2413780c047f4a04a24a34a44a64a74a84a94324aa4ab4354364b04b24374d0ad0b10b50b84a43ae14a011e4ebfda8a0403f69141011ed1f11f91fd28929cbf0dbcbc89b152fe1a838047a47b47d47e4a04a34a63744a94b63e53a4ba8dc4b04ca069834bd33d4b00732fa12b5b21f50ec158047747847947a 0x548148548948d49149549949d4a12c4cad4a94acfe14b92d14bc9a44c84cd3885acdfd0a0fb48803a4f88eb4032a1dc143c42f3fa96ca73a0403b291413ed732a41b07b10c86414f10fa87ca53a047947884c079079d4f43cc5b12d43f88fd8a5cc681875c43b048d47908d81d41d804f54f64f74f84f94fa4fb4fc4fd4fe4ff4a83225215223ef4ab4ac5264ad3e43ff0bb06034588dd909cee45a4facfc92cae5f712c12210b60eb96080659710ec12b35370b33f40cfdcdd52b4a9caa54baa1f10ec1793a51f51f91fd2e81893a818c19404f04f14f24f34f44f54f64f74f84f94fa4a34fb4fc4fe3ea5204a64a752123b5234a812412532800b965204fe52bcac0d8d2ad4d0eb4dc07dc2c4bd02c14951c46bc6098520804217406c4791e923512606b3b906a3e6013b53b93c93d13d53d92813e128d3f948149d0428196a410a046e51d8ed8f8cef004ea4eb4ec4ed4ef4f14f24f347d4f53e44a04fb4fd3f42ab52f47a3bb1703e23b54754e14764e24774e34b3013a53a93ad3b13b53b93bd3c13c53c93cd1f13d53d8f8d1f91fd280da13e9284707d147d0ee0fcd1d4261d4601da4321904e9cdd91d040a93ab13b3bd0a84a34b34a95293e92a84b052c2b81a72eb062091dc5b52dd3812e12fd2e4f013a53a93b41d8cf721f692c107f1f20670139139539d3a13a93ad3c0ee0cec1f87c41dcd9cad54805d81b42882842f804e34e44e54e64e74e84e94ea4eb4ec4ed4764ef4f03bd47947a3624f447b3663ed33a07737207d46f1f0470076268471)) (cond (Nat.blt j 10) 0x14af350fc2c2db72568143b354bd4e06a94dfaa1cc641db9ea8b072e7aa2c10fedb68043fb2da015434724fe873ca1b04053853953d53e53f5635653b74ca88b253e51bc8fc808ef12d11dcbb11e0053753853953a53b53c53e53f5605614ea5625644315674ed56856956b3ff1650dc9768051812a45b12951d4bdea1fe92c11a557a1754e14e24fe3a74253700dc9528055e82915dbea10424152c1ea97c843a04053153253453553753853a53c42b46c568309effb72624143a0dc965804ef8d84ee4fdc8c4ecd1b51b91c51bc052e52f5315325345355374284694380714ef3bddceca8a051b43984ed1ad1bd1cca9c719590380edcdaced3b73e12c196dc43a04cf3b7f2a681ca7f84b04052852952b52c52d52e52f5354633a74a42e43e82320149d4a14a54a94ad4b14b54b94c14c54d10854dce994e54ecddd0c528cba0f9d5b0af48c48f15b4052652752852952a52b52c52d52e52f5304705334205363a553853a3e82704303b50bb37d47a4740cea91d8d911955894f403b2a1414743e52e656a2ba2bc0632e323a56b2300149149549949d4a14a54a94ad4b14b52dd4c12e12e94d43a8fb09b82e51e0e90fcd2851f91f502261c1802e1e4b04b108ffccf908069d08c6991cd2f52f8052352452552652752852a52b52c52d52f4b74ba5344bb4e33f50663fa4771d2c4e8c3a032690b30ac4fb2ad729ce811a51a44bb4b24bc1e21eb421014854894914954994a14a54a94ad4b14c54c94cd4d7214c864100c9857046a4994391580ce8dc404fe4ff (cond (Nat.blt j 11) 0x53ccafffb710241edc4219050ac6dae5f10ac1424b97c41b0468e1cb106c1659872a057c492e1182de1d7106c12f2329751a04df14cb106c133323ea9dc53a04dc005a827557336f752c41b06a771d6810169169569d6a96b16b56c16d46a03a95a6e63106c1873c41b04cfcff95e89acdc9156b871c40b04ca5c428132aa9dc73a04057e57f5a05a15a25a54785ad5bb4a80978ccfd78899c2ac2b8aac057d57e5a05a25a45305330ea52952a0c38d78ea1f106c10a93f7015ed5f15f95fd68168968d691694ea169d4bd4c16ad4c96b16b54cd6bc63ff468534edc4319055c11f54d03a4da87fc4b054e54d4facea13ecdfbb6bf12c14257690e81015d95dd5e55ed5f15f55f95fd6816894a94b55c969d4b8298aacfe95cd6d118d4bd4915b86914c00321d04123efedc749054f55b43943986edc4109043a9ccb106c1b9dc85a04f8ca9c1a0995dc73a04056f57257357457557657857957f5a15a3b95dc4b04a8cf80a9019461c056d56e56f57057157257457557657752037a57946757d52357e57f5a14ac4720b04773e43f15ad1ba4bb5ae468312f13e4cb93e96c8efd4d92950cb286c1fedca090425ad5b160e986ac55c437a0c056a56b56d56e57257337757657b4652eb4c6dca379142e970ed952804e9257710e811a8edcfa4b04056656756956a56b56c56d56e56f4f95725734fa4fb4fc3e5562577430edc8419052cd5fd4a6107282c15341e453d1e253c1fb4b397a843a054d12915fc1cd1a11ed68cb875ca4b054d01ec056156256456556656856956a4f456d56e4f54f64f757217d17e1b1350f11915ed0a53e93b46851993ed3b8df2df290e81 0x49d03982881a02b88d25b290e810a06334f85b695a872a044898c17a83a428508e5b71ce81017c17c57c97cd7d17d57d97dd7e57e968d4e97f53a98816991bd8898913e939519d4f81f01f42903b0c4745601ff56c0ae46453f4b03b163528c952d854623370a32fd0fb46b06a00eda8507fb61d241b9d875a0405ec5ed5ef5f05f15f25f35f55f657f5fc5a25a35fe6205794635786bf21d524169194ecce8d19818d190ca610681374063017b13e95d90ec02e5d5010179d7a17a57a97b17b57b97c17d13851990f90dd3c5688ea18b04dd8b51811883d0bcd3e09f8ebd5d11856c1783f21042410179579979d7a17a57ad7b17c57c92fd5e94811912b4c4e85a94ef5a548dd4a0d8a8e9969cab94d0de4492e63692c127b36906b5ba2f006d3ac0178d79179979d7a17a95d95e52ad398a084c15bc3f15c060178978d7957997a17a57a97bd1856f90d97f90e46e85a81b8bbd0f41beea3106c1436952a81b0568cd950a97c41b05c016f96fd7857897a95cc49018d0e46f14b44b969c4b16b96dd6bd6d96c32a1cc641016f16f56f96fd78578978d7955bd2d95c8bc48f56813991ac2129568569062016ed6f16f56f96fd78178578978d7917955b97a09e55c55c90e96dd0bd3e97dd0cbb72a12411b226d1624fb0662e7435067500321d5412fe0e41302332f236d26e853c41b049ec018841010b96208065aa14a81016d16d56d96dd6e16e56e96ed6f16f56f959d2b978d5a95ad6c17955c52dd2f87895e118c032150417ffb7152417d54265ee1aa26513a)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x15a40705a90693e95275e40640fdca980419d2d91fd2e54f882ec35cca086c1e873219057b32ba1da8126d7298e8100dc841058caa06c14ed449acd912f5489916030f0198198598d99199999d9a19a59a99b14e8bf99c18f19cbb6a592414e10076321055e8f84f81480199f06006253446e46c67aa96d84b07fb6106415e33fed87321904b813b51b98c9c42c14ef00874050539c021c404147d018dd8e18e98ed8f18f98fd9817ad5c93851d56cd1bdf4fc2614be4a752e612a12e534f63d1f4e5befed8219045339a74d81b04e47c4e7657320a044ce9cf60ac1018d58d98e58e979d5b7fb6a06413fa263652ed1d258ea06c13fb44ec58803f72da0100edca4042d8c4201238b6ca43a04062b62c62d62e62f6316326336345bf5255e05666275356622a95e547b5696674d2e8aa8aad7911f0c4b52bd2ad1cab864691fa4f02354b21fb00d87450729fa12c146e5b046cfed8109051888cc8e8cac7a72d81b04062662962a62c62d62e62217462338cd91e871fe203f72d601328243faea6011e11e21b02b24a02aba72d41b06d729ca812b6018858898918958a18a58a98b54f138c03fb71c100fdcb2043f710e0100fecb6053cd1f86dd1d0cdc3fb1da01c7edc4a04031d0c81017e57e97ed7f17f57fd8818890998956b53cd6b83d0d8d48d2a03896f51c15b559d5895cd5c8a6302775b34372795b227a4bd186858d45a10a455ef0ae0a20a142842a96da43a056e00290c5414fa00a4103053ed4a405f55f65f85f95fb5fc42262162c3761a80be2620e70eb4264240ec0e12350c5bd3e98cc05f45f55f65f75f85fa5fb5fd4216205a832162b27237546b1371a727333e0a0261 (cond (Nat.blt j 14) 0x54842e54882c82cc2b5b0b55a7617c14d49dd5e5a2d6a12fdbe55f54dd385380c9d388207428cd958d39159939939d39406b06b16b36b46b56b76b86b96bc66453f00db960049c97ac2dd600dcb620565d7b7b21d064196d843a041c58cc2d61d3686c14e1432a10b056cc1dedb21ce81a8732190406a76a86a96aa6ab6ae6af6b06b26b363b3276600af3265e64aa3290a842852b06132a0a90a30a726d56f0ab57d52857bb5ca82a054c819464b636574694532a32e0b1eca4109052ed2fe1cb686c162b2e4ed8fa4b0406a26a36a46a56a66a76a96aa6ab6356ae6366386b34f92365791e5357d97c08f18b98bd590e22e0a32a4101d01f8f67a1a94f757d57e5a15f163c63b3243254bc1bc1be01a85a89a8da91a95aa1aa5aa9ab5ac1ac82a42890881f42876a1c86413242c8b0037104c100c421506e6310ac1098210806a0b506c1019e99ed9f59f9a81a85a89a8da995d03ee596016b00a107a3fab9fec8a041eae7f7228107b56d193b95bb21fb52c15e45a000fed45054909dd2cf21f90ec11b1326eca874904067267367467567667867967a67b67c6265ad6a266e6a422b6a94e162c4e25b04e66ae4e34e41ce9cbcc2e54820153262a652740b058652710b0584b44fd526410a050e50dcdc769d04241019b19b59b99bd9c19c99cd9d19d59d99e588159969d9f19a19f8aa0aa4895a8cba92f01d16a9381aa13b92f41b4606852b0625a85ad593ec54d1fd4552c53e9487a1d0424152330b2092ee2ed0ac4e743443543600dca73056c4032e9c41019a19a59ad9b19b59b99bd9c19c4c9968d9913e8b 0x16304b44b201ba1ba5badbb1bb5bb9bbdbc1bc5bc99edbd18c9bd5bdd88dbe19f959db91be5be9bf1ab03c186240e95b20ba0ea0ec5be353e13d9c918a4bdd9913a92c11b14c92913893905112a17d57d12f14b5397721086414e55e74e74a44ae0ac66ed8742190406e56e66e86e96ea6eb6ec6ed6ee6ef6786f16f26f46206f567b5646e16f74306f9152fc3b50c8c90b4e10e6291a76a5086410b60e60e85ba4f44f2720529cb654190578d78b6a55064147f4bd4e24bf01b85b91b95b99ba59d83a5ac5ac83891882cc38426578d2fd08c2802999a054285e952c0a701b81b8db91b95ba19d436d8ca015e86af6b04979d0996fad97612c14200a3d8753190599006bc6bd6bf6e06e16e26e36e46e56266e95f753b4275f80e4302f50f42b82f035300ee2b40ac0a16384b04f507b4be47c4784ba4295be5bb654a81b0579178c06ba6bb6bd6be6bf6e16e26e36e466d6e56e66706716eb67253e5a7ea874190438495f55a15a24bc17e0ba6755a362832f0731a02e45b55bb5b87210d1e9789786a19506414e16644e34ed4be47e4e24ee01addae1ae9aedaf1af9afdb819a9391b8db916c4dd5b999b5ba01e97842fc75f30b84385a100fdcb4042a02a57cc56f353a6fe3d5fd394dfccb0ca0b849e4cb96c96d96d58883b658e014755e2639752a04cbd9817a17a53aae63686c101ac9acdad5addae17f149822aa0a262e4a64b447201ac5ac9ad1ad5ae1ae5ae9aed2f9af59956acdbdb85b8d932f66b)) (cond (Nat.blt j 16) 0x172a72b72c72d72f7307317326bb6227376be6bf7393a2130462744a52a44b58c83e84a84a11a51c04b02a82831d7b52c15fd0aa4370b31793292fcb6c732a04bbee7b71e81c75e43b051ad3da1cb506c1c7d853a05aa7fb61524101c81c85c89c8dc95c99c9dca1ca5ca9acdcb1cb57e9ad9add5fdcc5ae17fd8858818884a18a9ab53c98918a44852856bd185ab13bcf12212000b9631050f92f048cdc8d917d72e6102415f913b2672aa0a05733365b421398ff2a57506c1629751a05d46102c1365329510a042e4c42014a3a93d41b0406f76f86fa6fb6fc6fd6fe6ff7207217237245f17276ae7284623336af32b33432c2ef32efeda40905395a9055bf0fe56a0098536058c43d91d8cf0cecf9d7fc39c3a0cf4037294c1271b7ca53a057f0cf1bacef4f80f98cf806f26f36f56f66f76f86f96fa6fb6fc6a54ff6fe7226a86a96ee43d32632742d0fa0623a70f33a50f472e0f63613625e852252132932c32b32a3682b501bc5bc9bcdbd1bd9bddbe1be5be9beda913f9bf5bf97ada9daa1bb5c89aa43e41857ec3c91c9ab52c838c3cc3d579d5cb721952410fec86804b8d3b57b90bd9f10b99ec36305b823d72b5e333e33633f06b4ffa853219053f4d912f4d80ac4ca10b1cc0498d9806ed6ee6f26f36f46f56f66a06fa6a356c6fe2fc6694e242812542b6ab01bb1bb5bbdbc1bc5bc9bcdbd1bd5bd98d9be589dbf15adba1bf8ca1c80ca58a17843d1c0ed0be156e0289d06042c12bf0ea8768054f9c983fa1da0152e4e72a04ac4bd5226654a55e84b94a647f0a34ab6704ae5a14b04b14b30a00a1 (cond (Nat.blt j 17) 0x176976a6f46ab76e63b6f75e05b147b07616916666b1625221337a607109ac4dc1af51f0ed128128528d2992a5b2ed68076076176276376476576676776876976a76c63a7706f77714ab6f837437563507516866a0701614e15211327a50614a263c7201cce0ddd1a04cd6d02f003b290c136a06c3a543a3a606a6ef00eda47043a8d80347d47f4222bbc85e43b04dd5bac073c73d73f7617637647657667687693fa6f376d3786f43793ff5eb1643fe13d4bd52b6ea12e13e06837416063200da855055ad6bc4b81a0ae19901a90b4e80e8ce91ccd0a10950b8e981a4073a73b73c73d73e73f7607617627637646ed7666346f06f173606f5aa16206a6646c4ed2ed7a53ec2944b04f04e9dfd9dd1f18d84f9acd1fdbe98c15a8ea59e1dd90f44dcbdcbe0b982f16bcfb4ccc73f44751a53f63ec3ef1a446a52c092851b9cacfcd0e50fcbd8be4fd4fa4073973a73e73f7607617626ec7663f76ef5b876a975a43b05bd4fecfbd4c6102c1973a41b0589cc428101cd1cd5cd9cddce1ce5ce9cedcf1cf5cf9b9dd81d858b9ba9bad6cdcc1d944f01a51e44d52d58f84984d84d178c4e11858a9590e8d9c9dc10dcf9eea310ec1251b1bc002ea5d812ee0ec00da755050bd3e4f9979e5aa0ca8152246f96a532a0694b506c1832d41b0729760ec12f801cadcb1cb5cb9cc1cc5cc9ccdcd1cd5cdd895b89cf1b8dba841336676ef46046a12c63540dc17843f56e914f342c46243f4724fd097530807217506c146c2d8c8dcd1492cd0340728729 0x177877977a77b77c7286bf7a272966f72b5f45f96e53a40e50aa217a4261042016f03b367e3f4366094f0e918e48c9b8c2d0077377477577677777877977a77b77c72677f6bd7a07277295f27a41a5eda8749058f0fc0e845e8695eb9bb85cd3cc3eea5a0116316d171164bafdc8a0403721cc1084fd6c958c4d04b9cb55b469d4fd9b9af8fa57d8a910fdca0fc4fc96a4de8e84076e76f77077177277377477577677777a77b7226a95ed76a77f6631760be0a316f16a396fd4a8a098e0d88cf9af51e18d98cd7d57c9ba8df9ea94894d96cce816c4de56a0fc4fc1c9d6acdfd4c94d0076d76e7707717727737747757767777796b777a0987618059990a9c85c8d7addf5c91aa05d02f19d85b53b5ca10d57ec4f85b85b11f11885c11e5988db4ac194e106c142e33a6ba6bb06e6662b472b3292f772d4a643d0076211042d5a9c69d306f0ec5bf972a41b04025cc8014f20d4c0646947927247d438421529310a041c0076676776976a76e76f77277733e16e0b65ba4e74334303ac16643243447336743543643743907101d95d99d9dda1da5daddb5db9dc5abddc9be9791dd92905b42d45993990b84dc59c5945a51c98ecd98aa52950d17e129802d94d810cccd1d1acd1d5ad18fcab5c90c88bc1c9aa5f50ec10e552b5b833b42f5b742d01d89d8dd95d99d9dda1da5da9daddb9dbd9f5785dcd8b05a82c93f9ac458d8a9ac189d7a44f9799af91b0dc96d93d94a84c8dd1694db55f00761762763764766767768))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x4c8ea772168100edc85059b46cc70bd1361373ad1387a3732d41b0444e946ea95d73b057ecce8ce007a97aa7ad7ae72466e4e35fa629871a04cd9398ce11ac07a67a77a87a97aa7ab7ad7ae7af7b07397b273c73d7b773e1ae0f60869d49dd886a05e06a99f189c2dd9f5833a0b81b94747321311b87331325fa3a862a13336c77e46f6a56f376f6a27eb77f4ae1341223f432532646513d01e95e99ea1ea5ea9eadeb1eb5eb9ebdce1ec59fdce9ed5cedcf1ed93c1cf4ee4ee86b43d469949869c5dc6a59ed161dd42e9abc694f912c8317837d5f933e3bc08ba5a85195dd82c8ec0fed19dccdab4ef5ab8c8807a47a57a67a77a87a97ab7ac7ad7ae7b073846273973b7b573c38df06b03d19b1dd17d51b5bcd7e1495cc91b99fc6905ddd912c4ebce94fe91c11c51cd3911d138d1d51c8fad1fd19919c07a37a47a67a77a87a97aa7ab7ac7367af7b067d4617396227b45b33e26ad632627410a047b4d3d9f5d8842e646b478764738410a052c55a4ba8cfd2892d9f4b2529730a051c0077f7a07a27a37a47a57a67a77a87a97327ab7ac7347357365fe77b7b073725aecc76f4e17704b3005410207f2d952413ec7b906b0985108072ea146410dd91389dd0ca1042814b373706b52e4315624fc618f0ce0688b8c5f99c0077977a77c77f7a65f86a156b6a297a853a0578d2a03c0067667967f6a001dd9dddde5de9deddf1df5df9dfdca5e89cb1dc9e9d981add8f9b95ec8f95c892e1c8d9d40775776 (cond (Nat.blt j 20) 0x5dc15e49f81955e95f0af4032a5d4152f0611690a60fed8780546959121b40097322058fd5f8d5397b352952a25ee3b7215241a9c853a057914e4eb5498eb94a54c6db5d4a81d75e43b04fc94e3723f92c1edc754906ebf71e8101fb1fb5fb9fbdfc1fc5fc9fd1fd5e81e854dde6ae2732f753363d6f453927aeda6549048fc9843fb6a6010ef594a5d8edb61ca815cabc07e87eb7ec7ed7ee7ef7f07f177b77d77e7e469aabb61042412a36376ef7ab52e6e6ec8754904a94bc5e989b5386d97712c106084aadc99ce9d85fe807e47e77ec59a993d0a81ea0c8c07e37e47e67e77e87e97ea7eb7ec7ed7ef7f07786fe77a6627f452e77b55a95bfd35bca6d873a05df95fbb619524152e00d87600769950641a65dc4b069971d2c152ca6d875a043fb5da0126200dc741049dbb5d0424177d2f82e46245206e101ee1ee5eedef1ef5ef9efdf81f85f8dc89f95ac9f9dbcd8dd48ca67a6e25785bb6f45b15ac5746e45ae52556a00dca6205499dec9cc07b67b77b97ba7bb7bc7bd7be7bf7e07e17e276a6b047476b7e67b27e8219e18e0036ea4015b877072e13d625b9fed8a058945d803b6e9410fedb58058bc8e4d959845d5af0bc7b61d064152267eb5d873a05fb198978d9945dc5e18f85e57d407af7b07b17b27b37b47b57b67b77b87b97627bb7bc6a976576662e7e07671b70ff76b2d899bf4a1b01a15301b11b36a56305bf36373b0e06a66b973c63e73d0610e11e213a36da85d43b044e8ec01c84ede991dd699ab5beddddfcde9cce91b8bcd38cbd4709de84f0bac07ad7ae7af7b07b17b27b37b47b57b67b77b97647be7654e87e4769575 0x1061841863061901865061981868061b0186d061b81870061f5cddab8eb19dcca40060ec183c060f818600618818630619018652018660619dfc8186c7f30ad6fd1c926d0a831abc78cd6bf7f7421dc9ed8b049280372588173600da86205ee9cf7b729d241edca41904ceccf40060d41836060dc1838060e4183a060ec183c060f4183e060fdfa03a61da0106181fa5fa9fac18657ec0a66f63428403b661c10fed868043ee58e011b90fed96805fb0036e5881965dc4b04c2b53ec5b07330650a486dc85a0619750ec1d963219057b018705ae7e60bbbafed8a0418666f737733a7b606089eddee1fcc18232b82b93a1a85c73b04dec0060a01829060a8182b060b0182e060bc1830060c41834060d5ef5d8da9c183907a6ea5aa7d6ac307407362a060fd3c57914c9dd8195dddbcbb6e612412ed17a4fd5332ae5ac36b53d538513dd4f0186c5b142b0a80a72b55b40e14e012a0018260609c1828060a4182a060ac182c060b4182e060bc18307b9633060c81833060d5eedef1ef5a9418375717be0786e8573676756a1f881c96a5dfd4fc1c42d95858a003b6a1010feda680419819c03b711412742aa3e15a80630712e917606c5e4061a01b6a5f10ac13f706306852b06606030a7ae7af7b07217eb56436546fb6dc85a041d0b8c67f97fa2af2b037826a373952c41b054d54d94dd4fedb614a81d85e43b050829b71ce810ae1807fc7fd7ff0608018210608818230609018257af060a018297b06f67b17b267b06e6beed873190761f90ec17be455f0a841abb61d52417b23fb67006557c57e7233327b32a56fe0643fd6a87eb3290a952e060d54bc2a93bf71ff92c17e97e82a627201fddfe1fe5fe9fedff1ff5ff9ffc182006085ea818247ac7ad7ae6765620696b956406335a)) (cond (Nat.blt j 22) 0x4d881e3b6e5524122b43300ea87504fb1bb818bbea7321904da0195d00187a061ec187c061f4187e061fc18a10628818a306291a9c18a50629818aa060c418ab062b018ad060c818ae0ec73c7b77f51c183e060a1bf81836060a518020dbbc1918b8183d730060fd6e418bd2092917fd062e4b060a90c15f0182b38c361354f8f13e411f00061e4187a061f0187d061f818a00628418a20628c18a5062a418aa062ac18ad062e9dd018bc3e9001878061e4187a061ec187d061fc18a006284182b0629018a5772060b818a90ea73a6ed2f6062c9fcc36e58e011f037e637060d158166387b9062f185db2ee4bd5653f657b062e8ef4ba9a2f8001876061dc1878061e4187a061ec187d061f8187f06281a8c18a10628818a6060b418a7062a018a9060b818aa0e8738060e969818246ea3a853f06095be818325f143c48180183965dca4a058a5ba8183a3c19dec836e58a01062dc195cabb2e55241b95c43b056c43654ca012018b07f4d9eca8a050981820572060876ffb2281336dbfca8a076ffaa28153100fca43044c003fa91c146d00186a061ac186d061bc1870061c41872061cc18747fd061d9ff81820060841866061ec18220bc72c587e1cdcedcde9bb83e418670608dfd818622b106091fdcbe418265330627ec7693bc061a043e17a7d9ec85a076ffb2a817bc001867061a01869061a8186c061b4186e061bc18707fa061cdd85ff418630b972976c3796bb1f57344203b4377530061936fb2a6817703a97f2060f8cb189dfcc28818ab060bc183f2f42f578ee0ef41980061941866061a01869061b0186d061b99c81871061c9cfc18760b7727060a52c8bd87ea4b07a90c86413677a221ae0da8f88029d8d41b9ca73a05594f85e8dacc6d3b729024195ca73a04c94cb0e94ebe1c6902c16018780db932804ac0af80060f0183d060fc1860 (cond (Nat.blt j 23) 0x10610018b7062e018b9062e818bb062f418be062fc18e00638818e3063a04a41f56816b25b21d68121ed4187f7280608d7e25721ce81063e8a9c8a0decde42bc7f7faa1d241a87e84b0418ac46a4235e83a0dc9fe8b0773faa6814b14b3a95e43b040062bc18b0062c818b3062d818b7062e018ba062ec18bc0618c18be06380485dc5c80183b063b0183c7eb77b1f70ff77952037337a20dd5229ebc27b87bb7bf7e27e37bc7e40018ae062bc18b1062c818b3062d018b5062d818b7062e018b9062e818bb06189fa41865062a818bf5f906198481dc1ed8183b6ff061a97ec7d14c9c42c16b82752766f2063a5de87d5b893f8de07d818ec7e07bd7e663d061c7b720424163d654971b040062a818ab062b418ae062bc18b1062c818b36b7062d9e9018b9062ec3f1db0186e4f72fb6fe72172e47011ed1f99dddcc1dd0032108c17b64c37258e017ad7a50730018a7062a018a9062b818af6b4062cc3e5da4186b57006d6fb060cd9a1cac18ec1851fb7e00f77741ef241e180deb0dadee8db5af0ab6d873a05e95ebdac400629418a6062a018a9062a818ac062b418ae062bc18b0062c818b4062d418b6062dc18b8062e43ddd9df8818bf7e1063b018e27297b376e063b9777706398186c6a0620061b917b86ba1fc5fab9ca43a041a00062981830061f0186c0018a20628c18a50629818a7062a018a9062a818ab062b018ad062b81837060e4187e062cd7b4183a0f476406e330061997bc182e6f63293316f95f30b8061fdbec182f060c1e84186b0da94183d32723007a062dc036a58013e73f30725b63f85b76f344cc597be7f56800628018a10628c18a40629418a7062a018a9062a9ab418ac062c01837062c418b2060e018b40f27626f44ed56e466060f0b96d875a06db61d68106f364159 0x16be061f4384182c0a2062d8183b0e0064c028002ea1c415694aafca75490427bf0b807f53b128062c40063b018ed063bc18f0063c418f2063cc18f4063d418f6061fc18f97e60628418fc0628818fd63752052113e7ae2f63f30649979c2ac18a9633060b9493b7295241b9ca53a042b94c0d840063a418ea063ac18ec063b818f0063c418f2063cc187c6f6063d018f57e3061fc18a0063e818a113b7ab00db98705bc54bd5e50d42b96a5db14e4eb1fb43c1adc18764ae00fedb404eb42c418337bd062562008753505ee857f07756277ef6257ee0898829cfb54b0fac452b52f52e0018e50639818e8063a818ec063b418ee063bc1878063c418f2061ec187c063d9484187d5221377a7b75ca4b05efdf8418705ac0dc962804e898854d818a706494dfc7dd3c4182252a1f66b22fb3ae0c00638818e30639c18e9063a81875063b418ee063bc18781347a47fe7ae5b05337667ea3ad7ab0df9ce982b4ea0e85efdd06299facdfa5d7212c1688b800638018e10638c18e40639418e7063a018e9063a9bb418f0063c418f2063d04c9e882c9ff418a77fc0b1060cc192107137c7b2062901c88d00062fc18e00638818e30639818e7063a1bb018ec063b818f01317a1061adccd6a018fc7634a55908ae721ce815b347752c0a8202c1f8818f80629428819210af7bf06f6200818a7061adae5fb00062f418be062fc18e00638418e30639018ea7b77f873c6b5063ddadc36e50e0109f999f41921140062ec18bc062f818bf0638018e20638c18e40639418e7063a818eb063b018ed063bc4b5df5fdde9c88dfa418f873f22e0dcb65805e91e8d98de88e80fb0182937e37f3a17ac063ec18a16b563506662fb94ca1b05fb1bb80062e018b90638018e10639418e912a77a062c418f2063f8d9818fa))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x1dc9e87b0437250e0100c94230421b1060cdb9dbedbf5db1aedc91af5c9db900064981929064a8192b064b0192d064b8192f064c01936064881938064e85e1fa09b1df5bf12fdae819626bc76b6e3726721723001925064a01929064a8192b064b0192d064b8192f064d01935064dd9c019391777e723d06091c9d9c93dc9b418641418317201af6e226bca9541905be9ae000648c1924064981927064a01929064a8192b064b0192d061b41932064cc18ff064d0193566e064dc9061f1fc1c959c018e100e874507a1d0864106194193d52b060b5af0e6f52671ab6ff2f33e8dcafe8b0403b2e9416b36b567d6bc6a96ef063a1aa3b2a506410018fd063f8192006484192306490192a060e1df05bc187606180186100fedb2076e7a1ec121aadcd00063e818fb063f018fd063f818ff0648019210648819230649018640649c1835064a9de4192b064b0192e16c7bc0e61818370a46f21a95ac6f4064d8192f7c7061ac183d061bdbb8186a6ba6bb064fc5edba80904cc08060f49b4183e062f418603b56e4061b018e06e906389a8ae53206c106d329810a040063d818f7063e018f9063e818fb063f018fd063f818ff064801860064981927064a0192a1687b80e20ba0fedb98041832061c01fc69018ed5a75be064c4192aedba819041865061a5ba018646b46b5064e57437268061a1cb030ad6a8464eca9549058a00063c818f3063d418f7063e418fa063ec18a5063fc18a80648c591ed0192c0818b04e63ae063ac18b6062ec4b4187f061f80063c418f4063d418f6063e018f9063e818fb0648419220648c1925064dd38c19344e5061900063c018f1063cc18f4063d418f7063e018f9063e818fd064801921064881924064c4192a064cc1932064d80063bc18f0063c818f3063d018f6063dc18f8063e418a26fc063e818fb063fc18a50629819200648419220629c19231617b176344187a5b01d0f01938 (cond (Nat.blt j 26) 0x59d99fc3f6a5a01a52c41b05ec03898cd091286db694a813edda5fe4b052cd4f84f84fc0064ec193c064f8193f0658019610658819630659019650659c18a5061d818f2065b018f31ad7fd008743005eb81879063a1dc8e857ed1f418aa62f4aa7ac66f060800064e4193a064ec193c064f8193f0658019610658c18ec0628c1966060cc18ef063c1ee06adfec18e672b532941b041930673065bc186206391bd41c058027ac6ec77037f166062a159d6acdc19dd9e42cd9ecff8ca9e644001937064e0193a064ec193c064f4193e064fc19600658418ea065881963065901967063b418ee7b6064cc1968065a418ef065ac6a5fe5ce99c17e12901873062c1c98197336f065a95c41b0580c2c4ff018ab705c7fa1d5241063e5bbdbc058cff19e00064d01935064d81939064e8193b064f0193e0639c193f061f81961063a818eb7b31a67f6120675060f57d5cdd9b59cd2848e569dea018a4eda8409048e4ea418f71611626bd23a001932064cc1935064d81937064e01939064e8193b064f018e5064fc19610658818e87b1064b8196406598691fd03f8186e1a25fb1e1062ac9a41871065b81873561062b9cd0510fb818f676a6e42a66e6060f818a73f80ad060ecbc43db6541904e060c1bb9cb0016916a0b31ba00192f064d9e9826e90c0064b8192f064d01936064edeb4681fc1d9dc91b89c9c0064b4192e064c01931064c81933064d01935064d81937064e4193a064f01868064f4193e064fd5a4196156a17f7ef0f96bd37e061a5fe9e84cfc41672e33bb4ceacfcc9c0182c6fd6ea6e36e1edca8090772ba1ec16f62e3061c80064a8192b064b4192e064bc1930064c41932064cc1934061d01865064e81926064f19d4193e17c7ec6777267ba6ba7f772c0659883f027d728060a4182a18186e 0x10668419a4061c418b20669dfd81973066a5b8819ab1e9060e458c196f799804f5dbdb91dc46b5dcc2a48981f818b6066cc18f000a87320419418a006095cdd8a019bb0f61673d090c064881923061d4a062dc6c0ae4ae10f036d90e010f9063a802d950417e6568060e97a5aa4d9819ba7ff67e72813e075069737941a80b076e7a12c1db5e84b054ae506810db532804372d4a0146d00196d065b81972065d01975065d81977065e41924065f819251bf060bc4e418a9063ecfed1fc7f18b819394dc84c1674332b0b65d94b04600196b065b0196d065b81970065c41972065cc1974065d418fe065dc18b506194192106488197c0648c6f4182d13762c131061d58d01c87e9ce818f91737fa062a819a7728063e17f5a9830e66ac6aa096f818bb3b26ff540065a81970065c41972065984d87e419a6062ac9f9f8c0065a4196a065b0196d065b8196f065c01971065c81973063f019760618c1979063fc19207e8065ec197d1bb060ad0bc197e6a4061cd8a81931171062f818ba2ab1a4578064b4e845dc1bdab1533b06a6fd6ff4d0940065a01969065ac196d065b8196f065c01971065c818fb065d019750618818fe063fdf9c1979064806e8182a0658418e1061c84b81931063d418f462917073753a061c438d0b858818bd062e47d468d5dc192c3a04240649800659c1968065a4196a065ac196c065b4196e065bc1970065c41973062c41861063f018fe065e018ff1b9060a44ccfb818713f51a11f67f60629819a35f91f76a2ed9410904e063d0c6276fa1418b6eda9849044feea3f92c142a566167b6da95a059e5ed58e1298fcd2e8595a88eb19e80065881963065901965065981967065a01969065a8196b065b0196e061f41972063e41973065d1ab418fa065d95d95dc6d0182412e4b2064e8fc59f418f067700c7430056d1889984032a5541)) (cond (Nat.blt j 28) 0x419ab066b819af066c819b3066d019b5066ec19bd1fd061b48060e4cf8cecfb0196e0a14b04aa060e8183d061800066a819ab066b419ae066bc19b0066c419b2066cc19b4063d019b70639419ba060a419bb066f019be1fc061b1e89e9146ba3233661e7063a0b8418e90679818fd060856e0196e764064984066fc1f5d9830b60ef065c418ef0b7063c5fb5df8183077a065cdcca042c10fe0b2063c418eb07e17477412673216d0019ab066b019ad066bc18e35b6064901edd901f00066a419aa066ac19ac066b419ae066bc19b60638819a31f91418e80648db8818f209cddb9419eb0ad6e646d6e72fa7a50019a60669c19a9066a819ab066b019ad066b819af064e418f0066cc193a06384193c0609419b71f8061a1ac0b16c77e5b47a05b506489e89ce81f1df0377a06590ef9dd82064fcf38196f065fc50019a50669819a7066a019a9066a819ab066b419b0066c8187f066d01824066847dc1867171063c419ea6275bb5b3063c018af063c819e96280648418f4060c1abdce56bddecb5b1732a81b05f9c52c61f30eb20de4b9800668c19a40669419a60669c19a8066a819ab066b019ad066c019b2066cc19b4066d419b7066f418fe063b818f60658419e60679c19e9067a000668819a30669019a50669819a7066a019a9066a819ab066b019ad066bc187c062f419b206084197e066cc19b51f4061906f15c818fe2ba063ec032ea041062adf99d91f90446734b8c29c18e639cc418e845aad306185cd4de41d96b5280032e90c13754c39d96e90e8176006790e35000197e065fc19a00668419a20668c19a40669419a6066ac1932062e5ff47c0186016adbe876a04b8373a1da81063e07ac187b7380609da9b69fa12c1060eed769ce813725fd65ca73a057ec37194a01064c40065dc1978065e4197a065ec197c065f4197e065fc19a0 (cond (Nat.blt j 29) 0x4ef913244b42310666331310e112f5e21325e4a96e43b0400678019e30679019e60679c19e8063ec19bc2321ac067f19c8186a4206f037c74be0399e8c8bc19819c0066fc19e00678819e30679019e50679819e7067a019e9067ac1973063e819ef067c019f1067cc8c561a5064c81836064e819f6060bc8bdde41861060c018311cdecdd419230a612b77a0fec95804222f66322d3ba4a2326063f57b02fc18a4066840066f419be066fc19e00678419e30679019e60679c1971067b419ef067d0182c065dc182d060b8182f66006f061bd8fe9d9486410818fb66e3c186b061a818710019bb066f019be066fc19e20678c19e4067946a019e60679c196f062d59e419eb067b48b4187d060fc18a7323063dc1936363060ac18a362c47f228060b12b48a88ac03b261c132e065f91d9fb0186937d33322b061b1fb4186f3a13a20ce8c4bc0066e419ba066f019bd0678019e10678819e3065b418b3067a419eb22b061ec2c5017f060c12ac1934060a48a4197d0bf060a88a03063e0183d06294cc818a122a7eb061ac18687ec061b8e80e86593206c13a112d0019b7066e019b9066e819bb066f019bd066f819bf0678019e106790196b063c819e7060d819e8067a57cc19eb5f4229061e468c18a4386064a8182edae876a0418f4067b4197006098183800da7600418261fb0609c849fb83061958e02b58dcb1fd1fc95c743a05284fd419770aa0a936c77f063ec0066cc19b4066d819b7066e019b9066e819bb066f19c418ee066bc894187517f6818ef00dcb52052c4021d054100a8715041824067b0f8818f1220064b0885ffc02e54c810c1839061c0183e3721ec36b060982941831065c80066b819b1066c819b4066d419b6063a419aa220061c05e9e9019ea063a818f0065c418ef7f3061d0186f075063f1fd7b69d064136806090183f065c54edc821905fe00 0x41860373374241873156d418f966f066a0187e47d6715a267227e088f92cc6a8df418f41b91741754ee354c98f13853d00067b819ef067c419f2067d419f6067e898018b0748fc6d06ac6b018280618d3d53b46e018f3b5da82a06a0b106c10019eb067b019ee067bc19f2067cc19f4067d819f7065fc18e523d062b41927062e0ccc8ec186f06598183b062d129c18f063c4af5b1060f06d819af1b54bd23a23c061f61d3206c10648c18fd3613f8061e4ec5ff4ec8ece0729c28100a71010400679c19e8067a819eb067b419ee067bc19f0067c418e1067dc19e3067e48e418a90688d9e41876063c419232374a3066accedce0193c236238061e4eb9fe8187c3af061d4ec0182c0019e60679c19e8067a419ea067ac19ec067b419ee067bc19f0067cc197a0638019f60619419e2067dc19f8067e88e018a81b2064e4183d7419aa0658419fd4f8664066801836064fc186812d060dc18381418710c1924064941a22097d018f0666065fc1875474668060919e10999a57c0e88182906306c06d2351a106a3be328064a0eed7c800679419e6067ac19f2061908dc1923064901a217fe603c88d000679019e50679819e7067a019eb067b019ed067b819ef065e018be067d019f623606298186833d065f81834062b02060d59a41876667666065f4192032c062c12818d52d9fd818737f7061e4eaceb0d3ad1390019e30679019e60679c19e9067a819eb067b019ee067bc18bd23506294efd2066ec193e067e8186757c2325a9063a129c6b45a0cac4c45a418ed061c93a12d44c978d7944c04cc30019e20678c19e40679419e6067a019e9067a819eb067b41976062f018fd234062901872772060e59064f419f94f4660065f01832129060cc4063b0197b662061c59911c1994306198cec18aa6676377f4))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x14ea556f47915d818614f3001a25068981a28068a81a2b068b01a2d068b81a2f060c81a31068c819b9063fc19bc068841a36661066f59889dc19becb7321905600b753004192d0629c1a20066f419b0062c97a419bf1f61f440196013457d1e2065947081a66115c418ec1b437f001a220688c1a25068981a27068a01a29068a81a2b068b0182f068b41a2e064f41a32066e419fe068cc1a34068d419ba068d81a630629819ff066c17a038819b11b1086c8d5f9065d9c906cc6e87e95e55d00068841a220688c1a24068941a26068a01a29068a81a2b060b81a2c068b41a31068c81a33068d49cc18e30629579c7ac30609019267b51f31ae1f21b237d062ddd806bc19a4066c41a604e86e5066c86d06cc6d96dc6d46dd88cb940068801a21060b41a2b5702959830818231b10678cdf019e5001a24068941a260689c19fb3ad0668419fc067f46e00067f819ff06894182b5f506289791c806bd28c0067f419fe068801a21068881a24068981a27060a81a2d068bc1a3126fca74109041a3800a87330449c1938065d84b1b9019bb06793b1cc82414a900eca75046a959c197b067dc6c97c36ebb12c1d98ec4b07657b12c15661a6068e656e90e810019f4067d419f6067dc19f8067e419fa067ec19fc067f419fe060841a20063b8192f068901a26068a099818b64b817806618db418785377651ee083116ac2ed98418fe0658c6c93f1ed41a395647294e172a060bc6bd5b8e8818f90019f3067d019f6067dc19f9067e819fb067f01820067fc99418b5065b81a2a154d92dd982a1fa92c1a87ec4b0538c6bd3e4ffd6915ac6b018f637f0019f0067c419f3067e419a4670067a4197d66e066e5ae40067bc19f0067c419f2067cc19f5067d819f7067e1ff019fb0668c18e9067f819a40688098418b11bb4761b5460288b0198196a068999b419a9060fc1968 (cond (Nat.blt j 32) 0x1069b819af1f8066060b15dd7b8895bf4182e0669c4ec1935179067ec18a8060c81a715ed6a21e55ae069d81a78060bc1a79067f45945e80068cc1a34068d81a37068e81a3b068f01a3e0698019e7069881a6406998a95f94a8870fdb5380439018a31418b65f8101a6c081a79063fc1960062e01a7b060b45cc0068c41a32068d01a35068d81a37068e01a39068e81a3b06790183e068f01a610679c1a6277c06991995998a8c19be223065f418c8885896ac19bd066f09b15f81a7a1e31e25fc0648d9a437294e01001a2f068c01a32068d01a36067881a3b067953ccdddb8019bc066ec0068b81a2f068c01a31068c81a33068d01a35068dc1a38067841a3a064a01969068f819e4069801a62062881a6a0f5062944d419a71b2228132065fc19a3065c4193826962d7ef066e81a73066ec18a0067dc18f40689dd8dfc55f80068b41a2e068c01a31068cc1a34068d81927065a03d02066a01a64066983069a4197e06688186b3a1062f01937001a2c068b41a2e068bc1a30068c41a32068cc1a35068d81a38065d81967068f01a3e06981bd43cc20628c18a0069a04cc19a51b0226065f419a113907e063c8e8018207fc761065e419f5069c41a2557c620001a2b068b01a2e068bc1a30068c41a32068cc1a34068d41838068d81a37068e01a3a067801966068ec18aa068f01a3d068f81a3f27d063b41a68062bc18a2747c418235f1060944069c818f8373061063dc18b137f069d13bdbd07f819fb064bc1968069945b05c07f019fc064b06f419391bc0609818fd067d1e981a6c0649c6dc36e546011707b51ee1a7b93ca1b04e80193c001a28068a41a2a068ac1a2c068b41a2f068c01a31068c81835068d01a35064881a38068e41a3a664068f19949e818ea064c818ac695ac18b7675146066d5959bc47edfa419f11f9069b44ca73209054b8032a1d411b73a20699c1921137078 0x10698c1a64069941a660699c1a68067c81a6b066a41a6c064e4197a067d418be065f81a7b239126071065a419b85e716c066d018ee66e061f41833069d819ae060801aa4091ddfbc1925060bddd01a28064f96bc1a386330b9060f5da44f90c41a22060885800068f81a3f069801a61069881a63069901a65069981a67069a019f1061ac1a6a064e01979069b819f4067d41a70069c8ac0192056b164065f41a7a125065a05dc19b74f12385e6066cc18ed24187c779069d5df019ad77d7ff77f06a8c1aa47730649018b0067aca6ff27912a068889b17e1e85fd10c1fc84fc0068f41a3e069801a61069881a63069901a660699c19f0061a819a7069a819f1065e01a6d067cc18bc069bc1a712af0cab01bc49018ae062b46062c4197c069e45905d819b64f0217945a99b018a1066e41831060b5fe8b068857ddfcdfc56dc03290c8143f13d0ae2c58019e9474205884a00068ec1a3c068f41a3e068fc1a60069841a620698c1a64069941a660699c19a5069a01976067c818ba069b019f32ad067a43b4424aa84881b418336fc065e81a77067fdfd5cc018355f50ad060dd9c4566906485dc1b810dc8066d05a0182f0c183d069c9fec19aa7fc068901aa05ab081aa1068d02d5d944e9fbdff84f00068f41a3e06984197512d7ea1603f0138001a39068e81a3c068f41a3f069801a620668c1933065d018bb066c81a31120065e01a757f6067f019aa16613a061dc182d063a018290658c197d07513f7e9001a38068e41a3b068f01a3d068fc1a600698419eb061941a64065cc19ee069a4aa818bc18a9c3fc1a97c419fc6a65f2b9c843a0441704fbb87dc4b04df9b9c2e1d4e0117f0678839dae81cc0068d01a35068d81a37068e01a39068e81a3b068f01a3d068f81861069841a63065bc1a64062cc1a65069981a682a6063d88981938)) (cond (Nat.blt j 34) 0x1069d01a75069e01965066981a7b0699c1a7d6a76a82bd064b44c819aa06a9c19a7066b018a9063e8187e432433434062c018f906481ef108418ed068b858458108c1836066c80069a81a6b069b41a6e069bc1a71069c81a73069d01a75069d81964066941a7a068841a7b069f01a222bc064b018ee067e101310c1f019a6064d81937064d019333b26bb2302ba2018fc72b094b94c07b41969066e54f028018e1061f01a2e063e4187d431063fd0c90cc6fc2cc0069a41a6a069b01a6d069b81a70069c41a72069cc1876069d01a79069e81a7b069f01a7d2bb23b06ac08e81ab21fa1aa0c7e01aaa57156f001a68069a41a6a069ac1a6c069b41a6f069c01a71069c81875069d01962069e019ff069e41a7a068801a7c2ba065c81e88b8c18423a0669419e300db954048e01a23066e81aa86215e1068adcc05b818bb063ac182806ab17067d418f972873506980276b066a57997fcf8c19e91f8001a660699c1a69069a81a6b069b01a6d069b81a6f069c01a72069d819fd069881a77069e019fe069e8ae08e019a306784efc1e019b90698c8dc1a2272f620068bc1a2a06506062c06a001a65069981a67069a01a6a069ac1a6c069b41a6e069bc19f8061c81a71069c819f9064fc19fb067f018e4069d819fd2b723117e066f8907722b065bd00c18f4154aca84c89e99e91af1af9b9c19fe067fdcb81964067c9172617d060d018b906a87b6a152415ec6f967377f47c7a2571001a660699c1a6a115af61fb12c12b3001a61069881a63069901a65069981a67069a01a69069a81a6b067d0186e069b419f5069c419f7069cc1a752b30648d4947945e85073303063941c01c5bc87fd5a4db5dc43a0419ed063c9b8c18b2068e5b8819f9067e88e97dd6c1dd5dd87ecfb819655ba061ed4b46a968dab40068fc1a60069841a62 (cond (Nat.blt j 35) 0x49a499c9909067bc8066d41ab25fe067c85a418780609818ba18182a2e609f9ceb01a3a062ed8c0186a060b01866060cc0069d41a76069e01a79069e81a7b069f01a7d069f81a7f066fc1a2906a941a7106a9c1aa92e7066c418e6066d819ee0639419f1168061dc253b067a86881869061941832060ad8bc1a393e9001a74069d41a77069e01a79069e81a7b069f01a7d069f819be068a01aa3066bc1aa4069c01aa606aa0ac01a6c061b818e5065d06061c01ab01ef061cc2066801834061a018b9061c41874060c4182a62e068e01826001a73069d01a75069d81a77069e01a79069e81a7b069f01a7d068981a7e06a801a2706a8819ae06a8c1a29063c81aa57be06a9cb9419357b4063901973061b418767ac7b27e00638cbf4186f068b818727ae37800754110419ae16516d52e068d81824061b4182f16f001a71069c81a74069d41a76069dc1a78069e41a7a066ec1a7e066b1ef1ab5ab8b8c19335eb1660619def818b206194183158edc03721001473171066d05985d90a14d819b73b3060ecbe80069bc1a70069c81a74069d81a7823c069ec1a232e1063cc80c20a10638018bf26226023d1a7064f019745e91e1065b00069b81a6f069c41a72069cc1a75069d81a77069e0187b069e41a7b068881a7d069f81a7f06a801aa106a88b801930260066ac1aa81c223f066a818bf065f01ab506adc5d418e206aac18f2064ec1869064dc7fc1a35067841aaf52a065801a322203e2001a6d069b81a70069c41a73069d01a75069d81a79069e819a8063b01a7e239181fc1865134066a41867064dc18691018e147f4cb063fc2067a05d019bc001a6c069bc1a70069c41a72069cc1a74069d41a760669c1a7c069a01a7e06a80af819e5066ac1aa8066a04cc19ad4ff062f81932084fc1aa3060a0196b2a853206784f801a30060998993001a6b069b01a6e069bc1a71069c81a73 0x41926068815acc061f9dd5ce01ae3067e1ad81a23009753405cf4acc18f11ac060c05c803a1d4c100e875707a14c82412b27e6060dd1d4690006a881aa306a901aa506a981aa706aa01aa906aa81aab06ab01a3506abc1ab1068e01a39064841ab32f426e3418f976c4ea2bf063d9f5212bd42500c853304ca9cd9ce01ab67bc067d96ad59df813ccae59d93d4006a801aa106a8c1aa406a941aa606a9c1aa806aa41aaa068cc18ad06aac1ab0068d81a3706ac41ab206acc1ab42f226c2c18f02732711c19bd1ac066908a819a165ba94a06a50c86411e3cb94109045981a64067c01abe2ba6370075321041a6076a2b74e457d0689c1ae522e088b57a418f006ae19067c5cc41ab1001a7b069f81a7f06a801aa106a881aa406a941aab7e66af6b018fddacd6919980069e81a7b069f01a7d069fc1aa106a881aa3068b418a706a941aa6068b81a302ec064f019e6063a86cc4068cc1941a270660d7d02066e5cadbad4f86d9581ee4ad9ee80069e41a7a069ec1a7c069f41a7e069fc1aa006a841a2c0629819e306a981a2d065cc1a2f063e0bac193b4e0061bd7cc6c819a36a8062f0186d062e8191f801869065067941a324b13ad7b87ba7b946e2b546b53f17a17f165001a78069e41a7a069ec1a7c069f41a7e069fc1aa106a881a2b062941aa406a941aa8068b818f706aa81aac2ea065f46c419f10630645e506ad1881a9c19f4060b1ecc186d060d52c0182e632068f0acc19ed53e2b47b87b75a57b6001a77069e01a7a069ec1a7c069f41a7e069fc1aa006a8419e1066c81aa7069cc1aa906aac19b37e83ad0658c18e7068ec19b606acd8c579418bc067cc18ba061ac5a818790619c1827060d07060b4182b001a76069dc1a79069e81a7b069f01a7d069f81a7f06a8098c19e006a8c1a2a066c41aa6063d41a7206aa01aaa2e8069b82a0186e13d3ca0639c18e6)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x173f1019f2065fdd9022a51e4067c0a909909989a099c9a5ad4b069dd1809959001ab206acc1ab506ad81ab706ae01ab906ae81abb06af01a6506af81ae2069a01a697fd6e66e7324065d1d066dc19f15de81d8d5d95e10947a022e0069d95c419275bb6ea001ab106ac81ab306ad01ab506ad81ab806ae41aba069901abc06af41abe06995dbc1a660699c1ae26ed6ee323065cdc0648925818a8474069addec197d53f53877f06581ac9785d893e5c881a756ff6f81dfc0f907b4192627277e6f36f46fc7a47a31ef001ab006ac41ab206acc1ab406ad41ab606adc1ab806ae41aba0698c1abc06af5db81a65067ac1ae0069981a67064bc1aac06b841ae26ec06b91bb4c88197227c6d4f94dc3894b978150629d1cc18a0064901aec77e064fc186d4e206d37e4f05282b83c1a742be20757642319fbc02dd88410b72108065caa06c1366060dc2061fc19ee569068a418630618468859118c18781a3067d1194006ab01aad06abc1ab006ac81ab306ad01ab5067d81ab976a0679dba1ba4bf8196e2bb53a0be46f064edd85f9c18604f31a1067f1bfc58d18818771a2067cd190006aac1aae06ac01ab206acc1ab506988bf4196d7eb2b9062a559c187d7ec7ee001aaa06aac1aac06abc1ab006ac41a3d06ad819f406addda01a60064a55b81a233c18a146d77873b063f81ae6067ec19fa6b90689857e57611b046011fadfa5bf4584006aa41aaa06ab01aad06ab81aaf06ac01ab106ac81ab306ad9d9c1ab9069801aba06aedfd01abd6bd6be2fb065ac9d5406b8c1a702b746c6af067f01aea064e0ad818f4565060cc9b4187b2b8663cb954190419b0536063f5b806fc6f8183c6f673d5b8065063f0006a9c1aa806ab01aad06ab81aaf068e81ab306ad01a3d (cond (Nat.blt j 38) 0x418b647a437064d418b806be81aa21381b1061b8187a06a9c19bd2fa5a40688c7ac7901a25064844d88cc88c1a26068818e08eca8879c1867001abd06af81ae006b841ae206b8c1ae406b941ae60689c1aea069c419f8064f01aee32f065fc1a0192e064b4b103bcbe9fb418b5479436064d018b7067f01af906a8418b96eb137068e46c01af2061b51e03062e04c81aa5061b018ad061b88c818b1062cc7a81aa05a32f9062eaa5320ac1066f018bc001abb06af81abf06b801ae106b881ae306b901ae5067d81aeb06bb01aed06bbccb4197d068b8192b6e9068dc6b8186b061e01871061bc18b1063f81aa2062f41ac006ae81abb06af41abe06afc1ae006b841ae206b8c1ae4069b41ae706ba81a70064e41ab606bb01aee32c065f027c18b10c19f906bd84069f818ac576067edba41a36069e5fbc1870061b818b0541925061e419e2001ab906ae81abc06af41abe06afc1ae006b841ae206b8c1ae506b99ddc1ae9069c0193806ba81aeb069c41aed32b065eca951f020c1968064b419f8069f418a8061d81d8b9ddb8d88b9819240618c19e1061e018af061b4ba0006ae01ab906aec1abc06af41abf06b801ae1069ac1ae406b941a6c776069b41a6e06ba4ca8197a0637a20819297418af47b7a67690638419e00648d3069d41af257c57e42b671066f4d88bd019b453f2a36b97a414006adc1ab806ae81abb06af01abd06af81abf06b801ae1069a81ae306b901a6b775069b01a6d069b8193606ba01a6f329065e4a8c188192e064a0bd1c062b91e9e9721d50641066f8d80192145fbc1a7306bc15d61f2a5681069f53f4f84260c82015b533d071064a1df9d95e815e09fd5e819b92f05e453b001ab306ad01ab606adc1ab806ae81abb06af01a66063801abe06afddc41a68069a41ae406b98c941975781923514e83955841aaa601afc7a1067fd4c418a3 0x41afa065b01ae972972a33f066bd11ec6f95ae4e217d16e23417f16f068e81b321fe1f35b17a423b068b018e310192752b731a045fc006bac1aec06bb41aee06bbc1af006bc41af206bcc1af406bd81af8069fc1a26065a81afc33d066b4f33a5b1721064b90f818e9067a81a3a0629dbd5bdc1b2d7a2973a81b0401d0c5811380648d97290e8176b76a06a845c4006b9c1ae806ba41aea06bac1aec06bb41aee06bbc1af0069ede941a2206b8cce419a92b32c196b0698d2a8193e068941a625f976506a84197606aac8b9d992d01aa0065c41925064b9da5bc4192c23c76a064a85b4186110cd84dad769ca8106481bc81a28a72c41b055cc298006b901ae706ba01aeb06bb01aed067fccd819a6168065cd0992e5bc01a26061e0196e27f4bc001ae306b901ae506b981ae706ba41aea06bac1aec069dc19bd067f81abf335066941b8743c068841aff143d4c80193a06a9dfcd1fcfec18a66b3238064a0183d064982161067b4197213d06be97d41a7d06594196d22a069f1d95d98290cc859c9f90952ed2e01a256ef001ae206b8c1ae506b981ae706ba01ae906ba81aeb06bb01aef067f41af2065841af306bd01af63342ae1819ae081a35064d81a24064d13d018a70c19647ec06bdc1af9061f819e14255a80689c39c1a29001ae106b881ae406b941ae806ba41aea06bb819fc6fd6fe3330668c6dc6d91e41a28062b0006b8c1ae406b9c19fb068881aa30e506684006afc1ae006b841ae206b8c1ae406b941ae606b9c1ae806ba41a73067e81aef06bc01af106bcccc419a106a0cbf11ed0e1bb41a32064d819fd064c42065841a3b068e9cf41a79068e1cfc3ec186f1e532e12e065bc4c86dd6c44d5d85d884f04b4006af81abf06b841ae206b8c1ae406b941ae606b9c1aeb067e4193d06bbccc019a0069081af3060a81af50f02fb7ee)) (cond (Nat.blt j 40) 0x41b2b06cb81ab4065f41b2f06cc01b3237006780189c069b0193f06af8306ccc18b256572a066881a6e72d5bc065c81b3a06194182f064d9fe01b635ba66166e060cc19e4065c1fcca881863068edae81a610698dbfa1d790ec16ff001afc06bf41afe06bfc1b2006c841b2306c901b2506c98192906ca01ab306cb41ab436e0a7060069e01abe06ae19a81a69067ec1b61069fbb6d9524146d2ec10262b62312b1255bf66b06cf8006be81afb06bf01afd06bf81aff06c801b2106c881b2306c90192706c981b2706ac41af606cac186506ac8db1e068e41b36067f41a3b069ac1aba00dba64041a7206cb91ac1b33069d01abb2ea06ad41a66069ec1b3e08306cf1bfd9a588448c006be01af906be81afb06bf01afd06bf81aff06c801b2106c881aab06c941b2806ab81af406ca41b2a06cb0da819ba0a3709f14fc1b32069cc1ab506ae8183f069941b3d11ac01a3a2a52a81236206286b306cd01ae47b0068e4183d001af706be81afb06bf01afd06bf81aff06c801aaa06ab41b282e30a26c1a735419fa7ae06adc1ab406ae4183e08196b06ccc1ae31e5069a0182b069c01ae806ce9ec1bec006bd81af706be41afa06bf41b220a153a6266fa5fe06ce44996e8006bd41af806be41afb06bf01afd06bf81af106c98b84484a917f43fb6a3b12c1065a01af106bc8006bcc1af406bd41af606bdc1af806be41afa06bec1afc06bf41afe06c81ec41b23065c81b2406c941b2707e5c1a664419654b606689ca5c8431f26fd064c56c419b906ca818a7060a01824069881b38067c9bddbebfa1cc6414e41f3001af106bc81af406bd41af606bdc1af806be41afa06bec1afe7af06c84197006c88d8c19b36ff3c19754b406cb45d8b06c981b280629418e7064d07068d82e9cca0117443200a9737045ee4caa06c117b09be02e16b0ac9e947d0006bb41aee06bbc1af306bd01af506bd81af9 (cond (Nat.blt j 41) 0x1063b8183c06a80006cc41b3206ccc1b3406cd41b3606cdc1b3806ce41b3a06cec1ae406cf81b6106b9c19b006d8c187c06d95d95d98e8c19f32fd0bc075069f81a30061f4186c061a8186306dd91d0db4187836736b5bf17d6a137706199e9018701f2060c47cc7d07d47d9cccd88ce0d84ad01876001b3006cc41b3206ccc1b3406cd41b3606cdc1b3806ce41b3a06b8c1a7a06cf5fb81b6006b9819af06d841b62061ec1b647647653a2067c8bf01d01b93cc19bf0819b406a81cfc1a6e066901877781a7e065b97b8186b06d9c18e4061841968061881b755ec6733666a07a317c06194186f376067d81830066887c81825061d5bf525f63601f43611f5732001b2f06cc01b3106cc81b3306cd01b3506cd81b3706ce01b3b06b8c1ae4061e8e8419f12fb0ba073576068c99f41b5d0638c1af206bbd137e5f55c372a4a0100edba604463d5b4635369068b01aef4b57ab06b9cde9eb01ae60ecca8721905ebad761ca81001b2a06cb01b2d06cb81b2f06cc01b3106cc81b3306af41abf06b801b2606cecdf019ec2f60b506e069a0197e069a41b66068b41a6c1f86b25b15b83f86e726596a0ec106bd41a76068a01b6e061b8197e6e7b6dca5a047ac33f706b94186f060f01af97e1eba754905b99efdf89f85f8c006c981b2806ca41b2a06cb01b2d06cb81b2f06c88bc81a9b881b23065e87d03ee9da011e27276e0061b03061907a55bd5c369790ec13f6001b2306c901b2806ca81b2b06cb01b2d06cbc1aba06cd01abb06706ac4fad5b819b9001b2206c8c1b2406c941b2606ca01b2b06ad8bb92a9e801abc7a106aede9003eea5011be72375e89c7a8da7e43b04006bfc1b2006c881b2306c941b2606ca01b2b7bd0aa069b5d4e2066b82069e81b36069e178c193d069c01b3b62f12f627001afe06bfc1b2006c841b2206c8c1b2406c941b2606c9c1b2806ac41a68 0x4006d801b6106d881b6306d901b6506d981b6706da01b6906bcccb41b6d06bd1ff81af6066fc18ab3b206888cb03ac2901f948c19ef44dac18790629cb0698c1b20ca7654905ab4906dd0187a06dd8706e90fbc18713751ab3a52bf33032d159bc18e4066cc1b7b36c06ac1b9c18e962522d1fc7613703665edda9e43b0436a0060b819b0061d036a54a01761063a9fd8fdc006cf01b3d06cf81b3f06d801b6106d881b6306d901b6506bbc1b6706da5fe81af106bc819bb3280e70a02bf069e12bc18e1061d4193f6a00628c1e99b018704ff066c01b2d067ac1b2c1c8a9fd418a1666061ecdb0006cec1b3c06cf81b3f06d801b6106d881b6306d901b6506bb8196806d981b6706da01af006dac1af1066e81b6d06dbceb419fd0e607f5e266306dc01b72061d0193e6e3165062881b77295fc1836068e99d0ddc1b2d6211641666ab16b5ff06df83654c601166001b3906ce81b3c06cf41b3f065981aa306d9819b83ab32507d06a981b7020186a1f5062f8036a5881660329162001b3706ce01b3906ce81b3b06cf01b3d06cf81b3f06d801b6306badfd41aec3a9067e41af207506ac92fded41af14fa06ac0e91ed81af006799ee5ba96f98fdafc1b731675fb3a630d0f6001b3606cdc1b3a06cec1b3d06cfc1b6106ba81939074081974066e01af1066b5ed04523001b3506cd81b3706cec1b3c069fc1b62066d0e9cc841e41b6a06db019b906a944066a41b7106a8959c1b7a157ec1aaa08186a6a506dedca4183f001b3406cd41b3706ce01b3906ce81b3b06cf01b3d06cf81ae7069f81b6106ba01b6406ba819b306d941b6606da02fc1e0186d066e01aa4061ec1b7006aa418ea728069c01aed06bb8306bf7210c8241067e419a5732060b4adc1a70069d9ccdcd53801828061e17069e1bbc006cc81b3306cd41b3606ce01b3906cfc1a6d066c41aa1))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x419e806acc1b2e141af0064a019ac63006b9c19e6068e9dec006dcc1b7406dd81b7706de41b7a06dec1b7c06af41ba006ca01aae067c81b6f06e91ebdec0f941a350b7069c84442c43064bc1b6306ebc246106b0649c19695ba066d81ae306b89df5dfd8d01bb57be060a82a8006dc81b7306dd41b7606ddc1b7806de41b7a06dec1b7f06c9c1aad067c41ba3062f5eb9ebcf901a345f908192e0d00b006eb81b6267a07a6fa06bb81a32064999e0196806ed019b5060a58cc2a5ef4006dc41b7206dd01b7506dd81b7806de41b7a06c941b263e3068cc3f02d419f55b508f069d16e01b6106cc419250dfbc1b33069c0eb57e1a84006dc01b7106dcc1b7406dd41b7606ddc1b7806de41b24060b81b2506db03ece0ae06d814cc19ff1419f20679c1b2b7ee53d657310a05fbdd0087315056c8021d0441066ac1ba906ab8006db01b6d06db81b6f06dc01b7106dc81b7306dd41aff339065e41ab606de41b2006c8819eb062dcef8ce03dc2c018a706e8ca0aa06e8418b80629418b3142a10420106a9dfacfacfe1306ec02e9942012263a04ccec8b06d8ce05d19c99e819be06e981abb630da8fe4b05dacdc0ebc18ee37a3818396ab066ecfa8187f34006da01b6906dac1b6c06db41b6e06dbc1b7006dc41afb06dd01b7506bf41afe0679c1b793ba068a8cd03cc2b060a6062841b38062bc1a323735c1b3106ce401d4c54106ce56ac19bb06e8d5e4db72a5cc6413730d8b018f006aefb21cc64106ca588418e376f066b0990ae8407606aa8006da41b6c0a84b706cb41a634a72342e706588df4006d8c1b6406d981b6706da01b6906da81b6b06db01b6f060841a7e06cfc1b743b506894cbc29c28549819f2101a7f068bc1a2d06a8419b757507b062d01b274f94792b837d0a306a969cf206c1073cba74190419eb06dd81b78063d41aa64189c1a604a4 (cond (Nat.blt j 44) 0x41b3306eb01bad06cd01b3506cd81bb13f2069884ac3903259991781b705e7064d01aa306d80206ef179127fe06d881b7106dc9ae41831061ed99018e706ee81b3d001b7f06e801ba206e8c1ba406e941ba606e9c1ba806cc81baa06eb01b3406cd41b7b06ec01bb20e306dbc7fc806a881b3f1c1b6106dc01af006b801b7c06be01bb906cf018e6062cc1b6b001b7e06dfc1ba106e881ba306e901ba506e981ba706ea01b3106ba01bab060f01b3306eb81b34067f41baf06ec01bb23f0069804a43881a221cf701bba66406db8606bb9eb540bc561067c93801afa064c819b6065d18e819e10c557006bc419f07a806bb41b6f27f63c168539751a041b6f0ac3aa361060d0a8c006df01b7d06df81b7f06e801ba206e8c1ba406e941ba906cc419fb06eb5ee1ee4fb81a3e066fc535a0ba662064c01b6c27b7a863d2f900b7324043b9f983bd0d0cfca8418320b2001b7d06df81ba23ec068f15bde99e91fbc006de41b7a06df01b7d06dfc1ba006e841ba206e901ba606cb4183706cb819f806ea81bac3eb1f906da41af406ec1fdd8fc2dcb06bc94f01aea068a019b77a327827f060c02c0a98006de01b7906dec1b7c06df81b7f06e801ba106cb0183606cb41ab306dd0fa81a3a1234eb582d81b6853b0689c2201bb4181baf7f6565281ab606889fe0b301ab9066d819fe6019bf0660a9066f419bb067bc1b3c5692ed56c56d3635c1aba001b7706de01b7a06dec1b7c06df41b7e06dfc1ba006e841ba3060d41b2c06cb81b7306ea01b2f3e9068e4d8c2ec1b251d3a885419eb06ecc1b676a93b35fe4ba6bb06da16a5194193c7a1116f81ab8064ac1b63062ac1b603fe538410a0589d4c2814665e0001b7406ddc1b7806de41b7b06df01b7d06df81ba406e941ba606ea0f981a360b8067e0a06b841a734e7 0x1069c44e83cc1b3d401aee063d8187706ad01b6c2ec72963606e985ec51c3ee5da013fb060fd9c99d01871063b41b3eb9fca8a06e7faa2813ae3613627ae3af001bab06eb01bae06ebc1bb006ec81bb306ed01bb506edc1bb806d801b6206ef1f9c1b637e81360ef06ce4c06ba96d4187806df5b9018a6061cc3061b4006ea81bab06eb41bae06ebc1bb106ec81bb306ed01bb606edc1b3f06d841bbb7e606d89f9cff01a6c1350ee06ce0b06ba41b7a1c1aaf14406db01aa906dec3375061dc186c06df2df2a16816e2061c418a4001ba806ea41bab06eb01bad06ebc1bb006ec41b3b06ecc1bb406ed4186606cf81bb97e47e53fa1330ec241ae7521068b15ac1a70068dcb941aa35b606a90187057a4fb0628d9b9b859b19adeacbd81b7a7aa06de5ea01af72f767a001ba706ea01baa06eac1baf06ec01bb206cec186506cf0fe41a69132201ae652056a068d81b7706095966a061d1fe0dc99e56d4006e981ba706ea41baa06eac1bad06eb81baf06ec41bb206ce8186406cec1bb73f8069a04c43a8706b953fc1a2a569069b81a3536406d981aab06dd86d41aa17f766a66c4f906a881aa506bd418246786019b8dc8ea4b041b695724fc06ae19b4006e901ba506e9c1ba806ea41bab06eb01bad06eb81b37066c41bb006ec41bb306ce41abf06ed01b3a06ed41bb606ee0fd81a6612f0e8141ae34fd06f841a28069b0dd81ae106ef81aff06dd0dd41b61335063ac36e582016b908db81be4069f81be517a06bc9dd819ed06dd10f019ee064b8d9cc805ed3e81ab6001ba206e8c1ba506e981ba706ea41baa06eac1bae06ecc398306b841a26069a8206d881a7d06bc4cb818fd001ba106e881ba606ea41baa06eb01bb206ed04b0394206b80187c06d8dfbdae818fc06dc81b6506dcccb41b74741a7306fa8ccc006e801ba106e8c1ba406e941ba706ea01ba9)) (cond (Nat.blt j 46) 0x106f881be306f901be506fa01be906fa81bec06dd50cc1aa316c06206c81acd5a41b7b060c81b7a7e432f0618df8df84cc3aa1c864134006efc1be006f841be206f8c1be606f9c1be806fa81bec06dcc187d06dd1fedff10c41aa116a06006bf94e018a95a2069b818ab21606aad7a5a817b41944c8186709ac559c1b79060c01b787e232d06185f84c7bf32e001bbe06efc1be006f841be206f8c1be506f981be706fa01b7106fa41bea06fac1bee06dd01bef06fc1fe81bf27fb43006a805a4489f06bf418a8069881aa61d506ffcbec1ab906aa81a300629802610d0106cb019f8062e018ac06af03194ca016f5070841ab8edc654904bb16b40372d8016a067e67d7bd32806eb1ef01bab7baea8310904ca1ef9a98006ee01bb906ee81bbb06ef01bbd06efc1be006f841be206dac19e506f8c1be406f941b6d06db81b6f06fa41beb06dc10a858c3f01b66641af7066ec6f8f06de0406af41bf206ccc1b75063fc18b36f106decea81af506dd01b7a06c941bfd06298ea4da54d018a573706ea81ba96be06df41bfb062f3b10c4241feca739041b651b6001bb506ed81bb706ee01bb906ef01bbd06ef81be106da509c1a77160581af43a0301aa10c1b3053d060cc1b6f422060d01b6e060f418370867b77b86794240ab3bc001bb406ed41bbb06ef01be0426069d94f96c1bdc1838001bb306ed01bb506ed81bb706ee01bba06eec1bbc06d981be006da01aee06da41be4425069d44f83dd406bc8306dd4df4df9cb41b2006ac818a063a06fe0206fb41b707b9063e9edc18ae06fd818a1062ddcc8006ec81bb306ed41bb606ee41bba06ef81aed424069d04f5306bc61e9d0e8137c37b0c18ac061fdcc1cc568f72bf92c17b27b3674676523001baf06ec01bb106ec81bb306ed01bb606edc1bb806ee41b6206ee81bbb06ef0186d06d901b6506d981be006f89fac1b677ec421 (cond (Nat.blt j 47) 0x41bfc06ca01bfd06ff81bff070850fc1aaf17806e06cb019f0566070a89066841c240c1c27070bc1c2e070c1f801a377f1066a47912981a38a87310904ec01bbd369065dd58c7901aff001beb06fb01bed06fb81bef06fc01bf106fc81bf306fd01bf506df81bf606fdc1bf806fec1ba106ff01bfd0609c1bff060a10f41aad17612f06c06ca818b5069bc1ab31c1c220c1c2c181c3032806b981a3d062ccf06ce81aea401ae7456f526b16afea8753905ab5fb4ce07e5c8c1bbc06eedfb0ea127ea06895fbcce5adc006fa41bea06fac1bec06fb41bef06fc41bf206fd01bf506df81bfa06ff10ec1aab17406a06ca019ec062cc5065f419247633b4edca43904366f062d41c2d06efcea576818e30b8752805fa01927062dc1926062e018b9062e8006f981be706fa41bea06fb01bed06fb81bef06fc41bf206dec1bf743806aa05c44a819c1b25067a418b0069a81aae08197a06ff41b3306cd41ae17603b166d7e7062c818b5001be506f981be706fa01be906fb01bed06fb81bf006fc41b790628c1bf643706a9c5c01981b2453e069a56a01aad069d043a31f41ce06b81c060d97c01ab10c1b346b706d81aa55b4186306dfc19f706ba81af8434432061901b7e0613a20619c1ba90bb872ca1b04006f8c1be406f941be606f9c1be806fa81beb06fb01bed06fbc1bf006fcc1bf406fd41bf743506a9449c1b3006b888070901c2806afc929aa5a9c1bfd070981c25070a4006f881be306f901be506f981be706fa41bea06fac1bec06dd41bed06fb81bef062801bf206de01bf306fd1ff81bf67ff43406a905b449818c1b2153b062b01a665a506aa81a712d90708cbfc1abd06ab81a34062a86067f418bd6fb6a35f0068135081b3106cbc1ae11c1c2706af885b425aa0bcda99a95f94cc01bb47e406ecdf88a3317e76af001be1 0x4006fbc1bf006fc41bf206fcc1bf506fd81bf706fe01bfa06ff01bfe06e901c2046106ac45e81c01b2e067c95a01c2c2c19a3070985070a42070d01c33064801c317f5769676001bee06fbc1bf106fc81bf306fd41bf606fdc1ba106fe41bfb06e8c1b2906e901bff070851801ab017913206f06cb419f178a06688ee04070a01bab064d427686757f43b91c1be5062ec18e97f2201c3176d063c8006fb41bee06fc01bf106fc81bf306fd01bf506fd81bf706fe01bfa))))))

theorem ok : empty (outer blk 48 355 49 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 48 355 49 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨(1656, true), by simp, ?_⟩
      change CC8.value h 1656 = true
      rw [show CC8.value h 1656 = h 6 7 8 from CC8.value_turn h 6 7 8]
      exact x0
    · refine ⟨(1929, true), by simp, ?_⟩
      change CC8.value h 1929 = true
      rw [show CC8.value h 1929 = h 7 8 9 from CC8.value_turn h 7 8 9]
      exact x1
    · refine ⟨(18, true), by simp, ?_⟩
      change CC8.value h 18 = true
      rw [show CC8.value h 18 = h 0 1 2 from CC8.value_turn h 0 1 2]
      cases h0 : h 0 1 2 <;> cases h1 : h 1 2 3 <;> cases h2 : h 2 3 4 <;> simp_all
    · refine ⟨(291, false), by simp, ?_⟩
      change CC8.value h 291 = false
      rw [show CC8.value h 291 = h 1 2 3 from CC8.value_turn h 1 2 3]
      cases he : h 1 2 3 <;> simp_all
    · refine ⟨(564, false), by simp, ?_⟩
      change CC8.value h 564 = false
      rw [show CC8.value h 564 = h 2 3 4 from CC8.value_turn h 2 3 4]
      cases he : h 2 3 4 <;> simp_all
    · refine ⟨(1110, false), by simp, ?_⟩
      change CC8.value h 1110 = false
      rw [show CC8.value h 1110 = h 4 5 6 from CC8.value_turn h 4 5 6]
      exact x5
    · refine ⟨(2475, true), by simp, ?_⟩
      change CC8.value h 2475 = true
      rw [show CC8.value h 2475 = h 9 10 11 from CC8.value_turn h 9 10 11]
      cases he : h 9 10 11 <;> simp_all
    · refine ⟨(1144, false), by simp, ?_⟩
      change CC8.value h 1144 = false
      rw [show CC8.value h 1144 = h 4 7 8 from CC8.value_turn h 4 7 8]
      cases he : h 4 7 8 <;> simp_all
    · refine ⟨(3021, true), by simp, ?_⟩
      change CC8.value h 3021 = true
      rw [show CC8.value h 3021 = h 11 12 13 from CC8.value_turn h 11 12 13]
      exact x11
    · refine ⟨(1691, true), by simp, ?_⟩
      change CC8.value h 1691 = true
      rw [show CC8.value h 1691 = h 6 9 11 from CC8.value_turn h 6 9 11]
      exact x12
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
