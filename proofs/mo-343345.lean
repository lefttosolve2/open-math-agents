import OMAStatements.S_mo_343345
import Mathlib

namespace Mo343345Proof

open OMA.S_mo_343345 (Grid Peer Valid DigitEquiv)

/-! ### Part 1: Fast kernel enumeration of normalized canonical Sixy Sudoku grids -/

inductive D : Type
  | d0 | d1 | d2 | d3 | d4 | d5
  deriving DecidableEq

def D.beq : D → D → Bool
  | .d0, .d0 => true
  | .d1, .d1 => true
  | .d2, .d2 => true
  | .d3, .d3 => true
  | .d4, .d4 => true
  | .d5, .d5 => true
  | _, _ => false

def D.bne (a b : D) : Bool := !(D.beq a b)

lemma D.beq_iff (a b : D) : D.beq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

lemma D.bne_iff (a b : D) : D.bne a b = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

def D.toFin : D → Fin 6
  | .d0 => 0
  | .d1 => 1
  | .d2 => 2
  | .d3 => 3
  | .d4 => 4
  | .d5 => 5

def D.ofFin : Fin 6 → D
  | ⟨0, _⟩ => .d0
  | ⟨1, _⟩ => .d1
  | ⟨2, _⟩ => .d2
  | ⟨3, _⟩ => .d3
  | ⟨4, _⟩ => .d4
  | ⟨5, _⟩ => .d5

def D.equivFin : D ≃ Fin 6 where
  toFun := D.toFin
  invFun := D.ofFin
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

lemma D.toFin_injective : Function.Injective D.toFin := D.equivFin.injective

lemma D.ofFin_toFin (x : D) : D.ofFin x.toFin = x := D.equivFin.left_inv x

lemma D.toFin_ofFin (x : Fin 6) : (D.ofFin x).toFin = x := D.equivFin.right_inv x

def allD : List D := [.d0, .d1, .d2, .d3, .d4, .d5]

lemma mem_allD (x : D) : x ∈ allD := by
  cases x <;> simp [allD]

lemma nodup_allD : allD.Nodup := by decide

structure Row where
  c0 : D
  c1 : D
  c2 : D
  c3 : D
  c4 : D
  c5 : D
  deriving DecidableEq

def Row.get (r : Row) : D → D
  | .d0 => r.c0
  | .d1 => r.c1
  | .d2 => r.c2
  | .d3 => r.c3
  | .d4 => r.c4
  | .d5 => r.c5

lemma Row.ext_get {r s : Row} (h : ∀ c : D, r.get c = s.get c) : r = s := by
  cases r
  cases s
  have h0 := h .d0
  have h1 := h .d1
  have h2 := h .d2
  have h3 := h .d3
  have h4 := h .d4
  have h5 := h .d5
  simp only [Row.get] at h0 h1 h2 h3 h4 h5
  subst h0; subst h1; subst h2; subst h3; subst h4; subst h5
  rfl

def rowDistinct (r : Row) : Prop :=
  ∀ c c' : D, c ≠ c' → r.get c ≠ r.get c'

lemma rowDistinct_iff (r : Row) :
    rowDistinct r ↔
      r.c1 ≠ r.c0 ∧
      r.c2 ≠ r.c0 ∧ r.c2 ≠ r.c1 ∧
      r.c3 ≠ r.c0 ∧ r.c3 ≠ r.c1 ∧ r.c3 ≠ r.c2 ∧
      r.c4 ≠ r.c0 ∧ r.c4 ≠ r.c1 ∧ r.c4 ≠ r.c2 ∧ r.c4 ≠ r.c3 ∧
      r.c5 ≠ r.c0 ∧ r.c5 ≠ r.c1 ∧ r.c5 ≠ r.c2 ∧ r.c5 ≠ r.c3 ∧ r.c5 ≠ r.c4 := by
  constructor
  · intro h
    refine ⟨h .d1 .d0 (by decide), h .d2 .d0 (by decide), h .d2 .d1 (by decide),
      h .d3 .d0 (by decide), h .d3 .d1 (by decide), h .d3 .d2 (by decide),
      h .d4 .d0 (by decide), h .d4 .d1 (by decide), h .d4 .d2 (by decide), h .d4 .d3 (by decide),
      h .d5 .d0 (by decide), h .d5 .d1 (by decide), h .d5 .d2 (by decide), h .d5 .d3 (by decide),
      h .d5 .d4 (by decide)⟩
  · rintro ⟨h10, h20, h21, h30, h31, h32, h40, h41, h42, h43, h50, h51, h52, h53, h54⟩ c c' hne
    cases c <;> cases c' <;> simp only [Row.get] <;> first
      | exact (hne rfl).elim
      | exact h10 | exact h10.symm | exact h20 | exact h20.symm | exact h21 | exact h21.symm
      | exact h30 | exact h30.symm | exact h31 | exact h31.symm | exact h32 | exact h32.symm
      | exact h40 | exact h40.symm | exact h41 | exact h41.symm | exact h42 | exact h42.symm
      | exact h43 | exact h43.symm | exact h50 | exact h50.symm | exact h51 | exact h51.symm
      | exact h52 | exact h52.symm | exact h53 | exact h53.symm | exact h54 | exact h54.symm

def noCol (r : Row) (c d : D) : Bool :=
  D.bne (r.get c) d

def noBand (r : Row) (c d : D) : Bool :=
  match c with
  | .d0 | .d1 | .d2 => D.bne r.c0 d && D.bne r.c1 d && D.bne r.c2 d
  | .d3 | .d4 | .d5 => D.bne r.c3 d && D.bne r.c4 d && D.bne r.c5 d

def noStack (r : Row) (c d : D) : Bool :=
  match c with
  | .d0 | .d1 => D.bne r.c0 d && D.bne r.c1 d
  | .d2 | .d3 => D.bne r.c2 d && D.bne r.c3 d
  | .d4 | .d5 => D.bne r.c4 d && D.bne r.c5 d

lemma noCol_iff (r : Row) (c d : D) :
    noCol r c d = true ↔ r.get c ≠ d := by
  simp [noCol, D.bne_iff]

lemma noBand_iff (r : Row) (c d : D) :
    noBand r c d = true ↔ ∀ c' : D, (c'.toFin : ℕ) / 3 = (c.toFin : ℕ) / 3 → r.get c' ≠ d := by
  cases c
  · simp only [noBand, D.bne_iff, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩ c' hc'; cases c' <;> simp [Row.get, D.toFin] at hc' ⊢ <;> assumption
    · intro h; exact ⟨⟨h .d0 (by decide), h .d1 (by decide)⟩, h .d2 (by decide)⟩
  · simp only [noBand, D.bne_iff, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩ c' hc'; cases c' <;> simp [Row.get, D.toFin] at hc' ⊢ <;> assumption
    · intro h; exact ⟨⟨h .d0 (by decide), h .d1 (by decide)⟩, h .d2 (by decide)⟩
  · simp only [noBand, D.bne_iff, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩ c' hc'; cases c' <;> simp [Row.get, D.toFin] at hc' ⊢ <;> assumption
    · intro h; exact ⟨⟨h .d0 (by decide), h .d1 (by decide)⟩, h .d2 (by decide)⟩
  · simp only [noBand, D.bne_iff, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨h3, h4⟩, h5⟩ c' hc'; cases c' <;> simp [Row.get, D.toFin] at hc' ⊢ <;> assumption
    · intro h; exact ⟨⟨h .d3 (by decide), h .d4 (by decide)⟩, h .d5 (by decide)⟩
  · simp only [noBand, D.bne_iff, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨h3, h4⟩, h5⟩ c' hc'; cases c' <;> simp [Row.get, D.toFin] at hc' ⊢ <;> assumption
    · intro h; exact ⟨⟨h .d3 (by decide), h .d4 (by decide)⟩, h .d5 (by decide)⟩
  · simp only [noBand, D.bne_iff, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨h3, h4⟩, h5⟩ c' hc'; cases c' <;> simp [Row.get, D.toFin] at hc' ⊢ <;> assumption
    · intro h; exact ⟨⟨h .d3 (by decide), h .d4 (by decide)⟩, h .d5 (by decide)⟩

lemma noStack_iff (r : Row) (c d : D) :
    noStack r c d = true ↔ ∀ c' : D, (c'.toFin : ℕ) / 2 = (c.toFin : ℕ) / 2 → r.get c' ≠ d := by
  cases c
  · simp only [noStack, D.bne_iff, Bool.and_eq_true]
    constructor
    · rintro ⟨h0, h1⟩ c' hc'; cases c' <;> simp [Row.get, D.toFin] at hc' ⊢ <;> assumption
    · intro h; exact ⟨h .d0 (by decide), h .d1 (by decide)⟩
  · simp only [noStack, D.bne_iff, Bool.and_eq_true]
    constructor
    · rintro ⟨h0, h1⟩ c' hc'; cases c' <;> simp [Row.get, D.toFin] at hc' ⊢ <;> assumption
    · intro h; exact ⟨h .d0 (by decide), h .d1 (by decide)⟩
  · simp only [noStack, D.bne_iff, Bool.and_eq_true]
    constructor
    · rintro ⟨h2, h3⟩ c' hc'; cases c' <;> simp [Row.get, D.toFin] at hc' ⊢ <;> assumption
    · intro h; exact ⟨h .d2 (by decide), h .d3 (by decide)⟩
  · simp only [noStack, D.bne_iff, Bool.and_eq_true]
    constructor
    · rintro ⟨h2, h3⟩ c' hc'; cases c' <;> simp [Row.get, D.toFin] at hc' ⊢ <;> assumption
    · intro h; exact ⟨h .d2 (by decide), h .d3 (by decide)⟩
  · simp only [noStack, D.bne_iff, Bool.and_eq_true]
    constructor
    · rintro ⟨h4, h5⟩ c' hc'; cases c' <;> simp [Row.get, D.toFin] at hc' ⊢ <;> assumption
    · intro h; exact ⟨h .d4 (by decide), h .d5 (by decide)⟩
  · simp only [noStack, D.bne_iff, Bool.and_eq_true]
    constructor
    · rintro ⟨h4, h5⟩ c' hc'; cases c' <;> simp [Row.get, D.toFin] at hc' ⊢ <;> assumption
    · intro h; exact ⟨h .d4 (by decide), h .d5 (by decide)⟩

def genRow (p : D → D → Bool) : List Row :=
  let l0 := allD.filter (p .d0)
  let l1 := allD.filter (p .d1)
  let l2 := allD.filter (p .d2)
  let l3 := allD.filter (p .d3)
  let l4 := allD.filter (p .d4)
  let l5 := allD.filter (p .d5)
  l0.flatMap fun x0 =>
  (l1.filter fun x1 => D.bne x1 x0).flatMap fun x1 =>
  (l2.filter fun x2 => D.bne x2 x0 && D.bne x2 x1).flatMap fun x2 =>
  (l3.filter fun x3 => D.bne x3 x0 && D.bne x3 x1 && D.bne x3 x2).flatMap fun x3 =>
  (l4.filter fun x4 => D.bne x4 x0 && D.bne x4 x1 && D.bne x4 x2 && D.bne x4 x3).flatMap fun x4 =>
  (l5.filter fun x5 => D.bne x5 x0 && D.bne x5 x1 && D.bne x5 x2 && D.bne x5 x3 && D.bne x5 x4).map fun x5 =>
    ⟨x0, x1, x2, x3, x4, x5⟩

lemma mem_genRow (p : D → D → Bool) (r : Row) :
    r ∈ genRow p ↔ rowDistinct r ∧ ∀ c : D, p c (r.get c) = true := by
  cases r with | mk c0 c1 c2 c3 c4 c5 =>
  simp only [genRow, List.mem_flatMap, List.mem_map, List.mem_filter, mem_allD, true_and,
    Bool.and_eq_true, D.bne_iff, rowDistinct_iff]
  constructor
  · rintro ⟨x0, hp0, x1, ⟨hp1, h10⟩, x2, ⟨hp2, h20, h21⟩, x3, ⟨hp3, ⟨h30, h31⟩, h32⟩,
      x4, ⟨hp4, ⟨⟨h40, h41⟩, h42⟩, h43⟩, x5, ⟨hp5, ⟨⟨⟨h50, h51⟩, h52⟩, h53⟩, h54⟩, heq⟩
    cases heq
    refine ⟨⟨h10, h20, h21, h30, h31, h32, h40, h41, h42, h43, h50, h51, h52, h53, h54⟩, ?_⟩
    intro c; cases c <;> simp [Row.get, hp0, hp1, hp2, hp3, hp4, hp5]
  · rintro ⟨⟨h10, h20, h21, h30, h31, h32, h40, h41, h42, h43, h50, h51, h52, h53, h54⟩, hp⟩
    refine ⟨c0, hp .d0, c1, ⟨hp .d1, h10⟩, c2, ⟨hp .d2, h20, h21⟩,
      c3, ⟨hp .d3, ⟨h30, h31⟩, h32⟩,
      c4, ⟨hp .d4, ⟨⟨h40, h41⟩, h42⟩, h43⟩,
      c5, ⟨hp .d5, ⟨⟨⟨h50, h51⟩, h52⟩, h53⟩, h54⟩, rfl⟩

lemma nodup_genRow (p : D → D → Bool) : (genRow p).Nodup := by
  unfold genRow
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro x0 _
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro x1 _
      refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · intro x2 _
        refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
        · intro x3 _
          refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
          · intro x4 _
            exact ((nodup_allD.filter _).filter _).map fun a b h => by cases h; rfl
          · exact ((nodup_allD.filter _).filter _).imp fun hne r hr1 hr2 => by
              simp only [List.mem_map] at hr1 hr2
              rcases hr1 with ⟨_, _, rfl⟩
              rcases hr2 with ⟨_, _, heq⟩
              cases heq; exact hne rfl
        · exact ((nodup_allD.filter _).filter _).imp fun hne r hr1 hr2 => by
            simp only [List.mem_flatMap, List.mem_map] at hr1 hr2
            rcases hr1 with ⟨_, _, _, _, rfl⟩
            rcases hr2 with ⟨_, _, _, _, heq⟩
            cases heq; exact hne rfl
      · exact ((nodup_allD.filter _).filter _).imp fun hne r hr1 hr2 => by
          simp only [List.mem_flatMap, List.mem_map] at hr1 hr2
          rcases hr1 with ⟨_, _, _, _, _, _, rfl⟩
          rcases hr2 with ⟨_, _, _, _, _, _, heq⟩
          cases heq; exact hne rfl
    · exact ((nodup_allD.filter _).filter _).imp fun hne r hr1 hr2 => by
        simp only [List.mem_flatMap, List.mem_map] at hr1 hr2
        rcases hr1 with ⟨_, _, _, _, _, _, _, _, rfl⟩
        rcases hr2 with ⟨_, _, _, _, _, _, _, _, heq⟩
        cases heq; exact hne rfl
  · exact (nodup_allD.filter _).imp fun hne r hr1 hr2 => by
      simp only [List.mem_flatMap, List.mem_map] at hr1 hr2
      rcases hr1 with ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
      rcases hr2 with ⟨_, _, _, _, _, _, _, _, _, _, heq⟩
      cases heq; exact hne rfl

def r0 : Row := ⟨.d0, .d1, .d2, .d3, .d4, .d5⟩

lemma rowDistinct_r0 : rowDistinct r0 := by
  intro c c' hne
  cases c <;> cases c' <;> simp [r0, Row.get] at hne ⊢

def p1 (c d : D) : Bool :=
  match c with
  | .d0 => D.beq d .d3
  | .d1 => D.beq d .d4
  | .d2 => D.beq d .d5
  | _ => noBand r0 c d && noStack r0 c d

lemma p1_implies_band_stack (c d : D) (h : p1 c d = true) :
    noBand r0 c d = true ∧ noStack r0 c d = true := by
  cases c <;> cases d <;> simp_all [p1, noBand, noStack, r0, D.beq, D.bne]

def p2 (r1 : Row) (c d : D) : Bool :=
  noStack r0 c d && noStack r1 c d

def p3 (r1 r2 : Row) (c d : D) : Bool :=
  noCol r0 c d && noCol r1 c d && noBand r2 c d

def p4 (r1 r2 r3 : Row) (c d : D) : Bool :=
  noCol r0 c d && noCol r1 c d && noCol r2 c d && noStack r3 c d

def p5 (r1 r2 r3 r4 : Row) (c d : D) : Bool :=
  noCol r0 c d && noCol r1 c d && noCol r2 c d && noStack r3 c d && noBand r4 c d && noStack r4 c d

abbrev Row5 := Row × Row × Row × Row × Row

def allForR1 (r1 : Row) : List (Row × Row × Row × Row) :=
  (genRow (p2 r1)).flatMap fun r2 =>
  (genRow (p3 r1 r2)).flatMap fun r3 =>
  (genRow (p4 r1 r2 r3)).flatMap fun r4 =>
  (genRow (p5 r1 r2 r3 r4)).map fun r5 =>
    (r2, r3, r4, r5)

def allNorm : List Row5 :=
  (genRow p1).flatMap fun r1 =>
    (allForR1 r1).map fun x => (r1, x)

def countForR1 (r1 : Row) : ℕ :=
  ((genRow (p2 r1)).map fun r2 =>
    ((genRow (p3 r1 r2)).map fun r3 =>
      ((genRow (p4 r1 r2 r3)).map fun r4 =>
        (genRow (p5 r1 r2 r3 r4)).length).sum).sum).sum

lemma length_allForR1 (r1 : Row) : (allForR1 r1).length = countForR1 r1 := by
  simp [allForR1, countForR1, List.length_flatMap, List.length_map]

def r1a : Row := ⟨.d3, .d4, .d5, .d0, .d1, .d2⟩
def r1b : Row := ⟨.d3, .d4, .d5, .d0, .d2, .d1⟩
def r1c : Row := ⟨.d3, .d4, .d5, .d1, .d0, .d2⟩
def r1d : Row := ⟨.d3, .d4, .d5, .d1, .d2, .d0⟩

lemma genRow_p1_eq : genRow p1 = [r1a, r1b, r1c, r1d] := rfl

lemma count_r1a : countForR1 r1a = 144 := rfl
lemma count_r1b : countForR1 r1b = 120 := rfl
lemma count_r1c : countForR1 r1c = 120 := rfl
lemma count_r1d : countForR1 r1d = 100 := rfl

lemma length_allNorm : allNorm.length = 484 := by
  simp only [allNorm, genRow_p1_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, List.length_map, length_allForR1,
    count_r1a, count_r1b, count_r1c, count_r1d]

lemma nodup_allForR1 (r1 : Row) : (allForR1 r1).Nodup := by
  unfold allForR1
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro r2 _
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro r3 _
      refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · intro r4 _
        exact (nodup_genRow _).map fun a b h => by cases h; rfl
      · exact (nodup_genRow _).imp fun hne x hx1 hx2 => by
          simp only [List.mem_map] at hx1 hx2
          rcases hx1 with ⟨_, _, rfl⟩
          rcases hx2 with ⟨_, _, heq⟩
          cases heq; exact hne rfl
    · exact (nodup_genRow _).imp fun hne x hx1 hx2 => by
        simp only [List.mem_flatMap, List.mem_map] at hx1 hx2
        rcases hx1 with ⟨_, _, _, _, rfl⟩
        rcases hx2 with ⟨_, _, _, _, heq⟩
        cases heq; exact hne rfl
  · exact (nodup_genRow _).imp fun hne x hx1 hx2 => by
      simp only [List.mem_flatMap, List.mem_map] at hx1 hx2
      rcases hx1 with ⟨_, _, _, _, _, _, rfl⟩
      rcases hx2 with ⟨_, _, _, _, _, _, heq⟩
      cases heq; exact hne rfl

lemma nodup_allNorm : allNorm.Nodup := by
  unfold allNorm
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro r1 _
    exact (nodup_allForR1 r1).map fun a b h => by cases h; rfl
  · exact (nodup_genRow p1).imp fun hne x hx1 hx2 => by
      simp only [List.mem_map] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, heq⟩
      cases heq; exact hne rfl

/-! ### Part 2: Connecting `allNorm` to normalized canonical grids -/

def CanonValid (g : Grid) : Prop :=
  Valid g ∧ ∀ c : Fin 6, g 0 c = c

def NormValid (g : Grid) : Prop :=
  CanonValid g ∧ g 1 0 = 3 ∧ g 1 1 = 4 ∧ g 1 2 = 5

def Row5.getRow (x : Row5) : D → Row
  | .d0 => r0
  | .d1 => x.1
  | .d2 => x.2.1
  | .d3 => x.2.2.1
  | .d4 => x.2.2.2.1
  | .d5 => x.2.2.2.2

def Row5.toGrid (x : Row5) : Grid :=
  fun r c => ((x.getRow (D.ofFin r)).get (D.ofFin c)).toFin

def Grid.toRow5 (g : Grid) : Row5 :=
  let mk (r : Fin 6) : Row :=
    ⟨D.ofFin (g r 0), D.ofFin (g r 1), D.ofFin (g r 2),
     D.ofFin (g r 3), D.ofFin (g r 4), D.ofFin (g r 5)⟩
  (mk 1, mk 2, mk 3, mk 4, mk 5)

lemma Row5.toGrid_injective : Function.Injective Row5.toGrid := by
  intro x y h
  have hrow : ∀ r : D, x.getRow r = y.getRow r := by
    intro r
    apply Row.ext_get
    intro c
    have hc := congrFun (congrFun h r.toFin) c.toFin
    simp only [Row5.toGrid, D.ofFin_toFin] at hc
    exact D.toFin_injective hc
  rcases x with ⟨x1, x2, x3, x4, x5⟩
  rcases y with ⟨y1, y2, y3, y4, y5⟩
  have h1 := hrow .d1
  have h2 := hrow .d2
  have h3 := hrow .d3
  have h4 := hrow .d4
  have h5 := hrow .d5
  simp only [Row5.getRow] at h1 h2 h3 h4 h5
  subst h1; subst h2; subst h3; subst h4; subst h5
  rfl

lemma toGrid_toRow5 {g : Grid} (h0 : ∀ c : Fin 6, g 0 c = c) :
    (Grid.toRow5 g).toGrid = g := by
  funext r c
  fin_cases r
  · fin_cases c <;> simp [Row5.toGrid, Row5.getRow, r0, Row.get, D.ofFin, D.toFin, h0]
  · fin_cases c <;> exact D.toFin_ofFin _
  · fin_cases c <;> exact D.toFin_ofFin _
  · fin_cases c <;> exact D.toFin_ofFin _
  · fin_cases c <;> exact D.toFin_ofFin _
  · fin_cases c <;> exact D.toFin_ofFin _

lemma peer_symm {r c r' c' : Fin 6} (h : Peer r c r' c') : Peer r' c' r c := by
  rcases h with ⟨hne, hr | hc | ⟨h2, h3⟩ | ⟨h3, h2⟩⟩
  · exact ⟨Ne.symm hne, Or.inl hr.symm⟩
  · exact ⟨Ne.symm hne, Or.inr (Or.inl hc.symm)⟩
  · exact ⟨Ne.symm hne, Or.inr (Or.inr (Or.inl ⟨h2.symm, h3.symm⟩))⟩
  · exact ⟨Ne.symm hne, Or.inr (Or.inr (Or.inr ⟨h3.symm, h2.symm⟩))⟩

lemma valid_of_lt {g : Grid}
    (hrow : ∀ r c c' : Fin 6, c ≠ c' → g r c ≠ g r c')
    (hlt : ∀ r r' c c' : Fin 6, r < r' → Peer r c r' c' → g r c ≠ g r' c') :
    Valid g := by
  intro r c r' c' hpeer
  rcases lt_trichotomy r r' with hlt' | rfl | hgt'
  · exact hlt r r' c c' hlt' hpeer
  · apply hrow r c c'
    intro heq
    exact hpeer.1 (by simp [heq])
  · exact (hlt r' r c' c hgt' (peer_symm hpeer)).symm

lemma mem_allNorm_iff (x : Row5) : x ∈ allNorm ↔ NormValid x.toGrid := by
  rcases x with ⟨r1, r2, r3, r4, r5⟩
  simp only [allNorm, allForR1, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨r1', hr1', _, ⟨r2', hr2', r3', hr3', r4', hr4', r5', hr5', rfl⟩, h1eq, h2eq⟩
    subst h1eq
    cases h2eq
    rw [mem_genRow] at hr1' hr2' hr3' hr4' hr5'
    rcases hr1' with ⟨hd1, hp1⟩
    rcases hr2' with ⟨hd2, hp2⟩
    rcases hr3' with ⟨hd3, hp3⟩
    rcases hr4' with ⟨hd4, hp4⟩
    rcases hr5' with ⟨hd5, hp5⟩
    have hp1_bs : ∀ c : D, noBand r0 c (r1'.get c) = true ∧ noStack r0 c (r1'.get c) = true :=
      fun c => p1_implies_band_stack c (r1'.get c) (hp1 c)
    have hvalid : Valid (Row5.toGrid (r1', r2, r3, r4, r5)) := by
      apply valid_of_lt
      · intro r c c' hne
        have hne' : D.ofFin c ≠ D.ofFin c' := fun h => hne (D.equivFin.symm.injective h)
        simp only [Row5.toGrid]
        intro hEq
        have hEq' := D.toFin_injective hEq
        fin_cases r
        · exact rowDistinct_r0 _ _ hne' hEq'
        · exact hd1 _ _ hne' hEq'
        · exact hd2 _ _ hne' hEq'
        · exact hd3 _ _ hne' hEq'
        · exact hd4 _ _ hne' hEq'
        · exact hd5 _ _ hne' hEq'
      · intro r r' c c' hlt hpeer
        obtain ⟨a, rfl⟩ := D.equivFin.surjective c
        obtain ⟨b, rfl⟩ := D.equivFin.surjective c'
        simp only [Row5.toGrid, D.equivFin, Equiv.coe_fn_mk, D.ofFin_toFin]
        intro hEq
        have hEq' := D.toFin_injective hEq
        rcases hpeer with ⟨_, hr | hc | ⟨h2, h3⟩ | ⟨h3, h2⟩⟩
        · exact absurd hr (ne_of_lt hlt)
        · have hab : a = b := D.toFin_injective hc
          subst hab
          fin_cases r <;> fin_cases r' <;> simp at hlt
          · exact ((noBand_iff _ _ _).mp (hp1_bs a).1 a rfl) hEq'
          · exact ((noStack_iff _ _ _).mp (Bool.and_eq_true _ _ |>.mp (hp2 a)).1 a rfl) hEq'
          · exact ((noCol_iff _ _ _).mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (hp3 a)).1).1) hEq'
          · exact ((noCol_iff _ _ _).mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (hp4 a)).1).1).1) hEq'
          · exact ((noCol_iff _ _ _).mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (hp5 a)).1).1).1).1).1) hEq'
          · exact ((noStack_iff _ _ _).mp (Bool.and_eq_true _ _ |>.mp (hp2 a)).2 a rfl) hEq'
          · exact ((noCol_iff _ _ _).mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (hp3 a)).1).2) hEq'
          · exact ((noCol_iff _ _ _).mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (hp4 a)).1).1).2) hEq'
          · exact ((noCol_iff _ _ _).mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (hp5 a)).1).1).1).1).2) hEq'
          · exact ((noBand_iff _ _ _).mp (Bool.and_eq_true _ _ |>.mp (hp3 a)).2 a rfl) hEq'
          · exact ((noCol_iff _ _ _).mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (hp4 a)).1).2) hEq'
          · exact ((noCol_iff _ _ _).mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (hp5 a)).1).1).1).2) hEq'
          · exact ((noStack_iff _ _ _).mp (Bool.and_eq_true _ _ |>.mp (hp4 a)).2 a rfl) hEq'
          · exact ((noStack_iff _ _ _).mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (hp5 a)).1).1).2 a rfl) hEq'
          · exact ((noBand_iff _ _ _).mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (hp5 a)).1).2 a rfl) hEq'
        · fin_cases r <;> fin_cases r' <;> simp at hlt h2
          · exact ((noBand_iff _ _ _).mp (hp1_bs b).1 a h3) hEq'
          · exact ((noBand_iff _ _ _).mp (Bool.and_eq_true _ _ |>.mp (hp3 b)).2 a h3) hEq'
          · exact ((noBand_iff _ _ _).mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (hp5 b)).1).2 a h3) hEq'
        · fin_cases r <;> fin_cases r' <;> simp at hlt h3
          · exact ((noStack_iff _ _ _).mp (hp1_bs b).2 a h2) hEq'
          · exact ((noStack_iff _ _ _).mp (Bool.and_eq_true _ _ |>.mp (hp2 b)).1 a h2) hEq'
          · exact ((noStack_iff _ _ _).mp (Bool.and_eq_true _ _ |>.mp (hp2 b)).2 a h2) hEq'
          · exact ((noStack_iff _ _ _).mp (Bool.and_eq_true _ _ |>.mp (hp4 b)).2 a h2) hEq'
          · exact ((noStack_iff _ _ _).mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp (hp5 b)).1).1).2 a h2) hEq'
          · exact ((noStack_iff _ _ _).mp (Bool.and_eq_true _ _ |>.mp (hp5 b)).2 a h2) hEq'
    refine ⟨⟨hvalid, ?_⟩, ?_, ?_, ?_⟩
    · intro c; fin_cases c <;> rfl
    · have h0 := hp1 .d0; simp only [p1, D.beq_iff, Row.get] at h0
      simp [Row5.toGrid, Row5.getRow, Row.get, D.ofFin, h0, D.toFin]
    · have h1 := hp1 .d1; simp only [p1, D.beq_iff, Row.get] at h1
      simp [Row5.toGrid, Row5.getRow, Row.get, D.ofFin, h1, D.toFin]
    · have h2 := hp1 .d2; simp only [p1, D.beq_iff, Row.get] at h2
      simp [Row5.toGrid, Row5.getRow, Row.get, D.ofFin, h2, D.toFin]
  · rintro ⟨⟨hvalid, _⟩, h10, h11, h12⟩
    have hget : ∀ (r c : D),
        Row5.toGrid (r1, r2, r3, r4, r5) r.toFin c.toFin =
          ((Row5.getRow (r1, r2, r3, r4, r5) r).get c).toFin := by
      intro r c; simp [Row5.toGrid, D.ofFin_toFin]
    have hneq : ∀ (i j c c' : D), Peer i.toFin c.toFin j.toFin c'.toFin →
        (Row5.getRow (r1, r2, r3, r4, r5) i).get c ≠ (Row5.getRow (r1, r2, r3, r4, r5) j).get c' := by
      intro i j c c' hp hEq
      apply hvalid i.toFin c.toFin j.toFin c'.toFin hp
      rw [hget, hget, hEq]
    have hdist : ∀ i : D, rowDistinct (Row5.getRow (r1, r2, r3, r4, r5) i) := by
      intro i c c' hne
      apply hneq i i c c'
      exact ⟨fun h => hne (D.toFin_injective (Prod.mk.inj h).2), Or.inl rfl⟩
    have hcol : ∀ (i j c : D), i ≠ j →
        noCol (Row5.getRow (r1, r2, r3, r4, r5) i) c ((Row5.getRow (r1, r2, r3, r4, r5) j).get c) = true := by
      intro i j c hij
      rw [noCol_iff]
      apply hneq i j c c
      exact ⟨fun h => hij (D.toFin_injective (Prod.mk.inj h).1), Or.inr (Or.inl rfl)⟩
    have hband : ∀ (i j c : D), i ≠ j → (i.toFin : ℕ) / 2 = (j.toFin : ℕ) / 2 →
        noBand (Row5.getRow (r1, r2, r3, r4, r5) i) c ((Row5.getRow (r1, r2, r3, r4, r5) j).get c) = true := by
      intro i j c hij h2
      rw [noBand_iff]
      intro c' hc'
      apply hneq i j c' c
      exact ⟨fun h => hij (D.toFin_injective (Prod.mk.inj h).1), Or.inr (Or.inr (Or.inl ⟨h2, hc'⟩))⟩
    have hstack : ∀ (i j c : D), i ≠ j → (i.toFin : ℕ) / 3 = (j.toFin : ℕ) / 3 →
        noStack (Row5.getRow (r1, r2, r3, r4, r5) i) c ((Row5.getRow (r1, r2, r3, r4, r5) j).get c) = true := by
      intro i j c hij h3
      rw [noStack_iff]
      intro c' hc'
      apply hneq i j c' c
      exact ⟨fun h => hij (D.toFin_injective (Prod.mk.inj h).1), Or.inr (Or.inr (Or.inr ⟨h3, hc'⟩))⟩
    refine ⟨r1, ?_, (r2, r3, r4, r5), ⟨r2, ?_, r3, ?_, r4, ?_, r5, ?_, rfl⟩, rfl, rfl⟩
    · rw [mem_genRow]
      refine ⟨hdist .d1, fun c => ?_⟩
      cases c
      · simp only [p1, D.beq_iff, Row.get]
        exact D.toFin_injective (by simpa [Row5.toGrid, Row5.getRow, Row.get, D.ofFin, D.toFin] using h10)
      · simp only [p1, D.beq_iff, Row.get]
        exact D.toFin_injective (by simpa [Row5.toGrid, Row5.getRow, Row.get, D.ofFin, D.toFin] using h11)
      · simp only [p1, D.beq_iff, Row.get]
        exact D.toFin_injective (by simpa [Row5.toGrid, Row5.getRow, Row.get, D.ofFin, D.toFin] using h12)
      · simp only [p1, Bool.and_eq_true]
        exact ⟨hband .d0 .d1 .d3 (by decide) (by decide), hstack .d0 .d1 .d3 (by decide) (by decide)⟩
      · simp only [p1, Bool.and_eq_true]
        exact ⟨hband .d0 .d1 .d4 (by decide) (by decide), hstack .d0 .d1 .d4 (by decide) (by decide)⟩
      · simp only [p1, Bool.and_eq_true]
        exact ⟨hband .d0 .d1 .d5 (by decide) (by decide), hstack .d0 .d1 .d5 (by decide) (by decide)⟩
    · rw [mem_genRow]
      refine ⟨hdist .d2, fun c => ?_⟩
      simp only [p2, Bool.and_eq_true]
      exact ⟨hstack .d0 .d2 c (by decide) (by decide), hstack .d1 .d2 c (by decide) (by decide)⟩
    · rw [mem_genRow]
      refine ⟨hdist .d3, fun c => ?_⟩
      simp only [p3, Bool.and_eq_true]
      exact ⟨⟨hcol .d0 .d3 c (by decide), hcol .d1 .d3 c (by decide)⟩,
        hband .d2 .d3 c (by decide) (by decide)⟩
    · rw [mem_genRow]
      refine ⟨hdist .d4, fun c => ?_⟩
      simp only [p4, Bool.and_eq_true]
      exact ⟨⟨⟨hcol .d0 .d4 c (by decide), hcol .d1 .d4 c (by decide)⟩,
        hcol .d2 .d4 c (by decide)⟩, hstack .d3 .d4 c (by decide) (by decide)⟩
    · rw [mem_genRow]
      refine ⟨hdist .d5, fun c => ?_⟩
      simp only [p5, Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨hcol .d0 .d5 c (by decide), hcol .d1 .d5 c (by decide)⟩,
        hcol .d2 .d5 c (by decide)⟩, hstack .d3 .d5 c (by decide) (by decide)⟩,
        hband .d4 .d5 c (by decide) (by decide)⟩, hstack .d4 .d5 c (by decide) (by decide)⟩

lemma normValid_ncard : {g : Grid | NormValid g}.ncard = 484 := by
  have hset : {g : Grid | NormValid g} = ↑((allNorm.map Row5.toGrid).toFinset) := by
    ext g
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, List.mem_map]
    constructor
    · intro hg
      refine ⟨Grid.toRow5 g, ?_, toGrid_toRow5 hg.1.2⟩
      rw [mem_allNorm_iff, toGrid_toRow5 hg.1.2]
      exact hg
    · rintro ⟨x, hx, rfl⟩
      exact (mem_allNorm_iff x).mp hx
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup (nodup_allNorm.map Row5.toGrid_injective),
    List.length_map, length_allNorm]

/-! ### Part 3: Column-digit involutions reduce `CanonValid` to `NormValid` (factor 4) -/

def s01 : Equiv.Perm (Fin 6) := Equiv.swap 0 1
def s45 : Equiv.Perm (Fin 6) := Equiv.swap 4 5

def symAct (τ : Equiv.Perm (Fin 6)) (g : Grid) : Grid :=
  fun r c => τ (g r (τ c))

lemma s01_0 : s01 0 = 1 := by decide
lemma s01_1 : s01 1 = 0 := by decide
lemma s01_2 : s01 2 = 2 := by decide
lemma s01_3 : s01 3 = 3 := by decide
lemma s01_4 : s01 4 = 4 := by decide
lemma s01_5 : s01 5 = 5 := by decide

lemma s45_0 : s45 0 = 0 := by decide
lemma s45_1 : s45 1 = 1 := by decide
lemma s45_2 : s45 2 = 2 := by decide
lemma s45_3 : s45 3 = 3 := by decide
lemma s45_4 : s45 4 = 5 := by decide
lemma s45_5 : s45 5 = 4 := by decide

lemma s01_invol (x : Fin 6) : s01 (s01 x) = x := by fin_cases x <;> decide
lemma s45_invol (x : Fin 6) : s45 (s45 x) = x := by fin_cases x <;> decide
lemma s01_div3 (c : Fin 6) : (s01 c : ℕ) / 3 = (c : ℕ) / 3 := by fin_cases c <;> decide
lemma s01_div2 (c : Fin 6) : (s01 c : ℕ) / 2 = (c : ℕ) / 2 := by fin_cases c <;> decide
lemma s45_div3 (c : Fin 6) : (s45 c : ℕ) / 3 = (c : ℕ) / 3 := by fin_cases c <;> decide
lemma s45_div2 (c : Fin 6) : (s45 c : ℕ) / 2 = (c : ℕ) / 2 := by fin_cases c <;> decide
lemma s01_s45_comm (x : Fin 6) : s01 (s45 x) = s45 (s01 x) := by fin_cases x <;> decide

lemma symAct_invol {τ : Equiv.Perm (Fin 6)} (hτ : ∀ x, τ (τ x) = x) (g : Grid) :
    symAct τ (symAct τ g) = g := by
  funext r c
  simp [symAct, hτ]

lemma symAct_s01_s45_comm (g : Grid) :
    symAct s01 (symAct s45 g) = symAct s45 (symAct s01 g) := by
  funext r c
  simp [symAct, s01_s45_comm]

lemma symAct_s01_s45_invol (g : Grid) :
    symAct s01 (symAct s45 (symAct s01 (symAct s45 g))) = g := by
  rw [← symAct_s01_s45_comm (symAct s45 g), symAct_invol s45_invol, symAct_invol s01_invol]

lemma symAct_s45_s01_invol (g : Grid) :
    symAct s45 (symAct s01 (symAct s45 g)) = symAct s01 g := by
  rw [← symAct_s01_s45_comm, symAct_invol s45_invol]

lemma symAct_canonValid {τ : Equiv.Perm (Fin 6)}
    (hτ : ∀ x, τ (τ x) = x)
    (h3 : ∀ c : Fin 6, (τ c : ℕ) / 3 = (c : ℕ) / 3)
    (h2 : ∀ c : Fin 6, (τ c : ℕ) / 2 = (c : ℕ) / 2)
    {g : Grid} (hg : CanonValid g) : CanonValid (symAct τ g) := by
  refine ⟨?_, ?_⟩
  · intro r c r' c' hpeer hEq
    have hpeer' : Peer r (τ c) r' (τ c') := by
      rcases hpeer with ⟨hne, hr | hc | ⟨hb2, hb3⟩ | ⟨hs3, hs2⟩⟩
      · refine ⟨fun h => hne ?_, Or.inl hr⟩
        rcases Prod.mk.inj h with ⟨rfl, hc'⟩
        exact Prod.ext rfl (τ.injective hc')
      · refine ⟨fun h => hne ?_, Or.inr (Or.inl (congrArg τ hc))⟩
        rcases Prod.mk.inj h with ⟨rfl, hc'⟩
        exact Prod.ext rfl (τ.injective hc')
      · refine ⟨fun h => hne ?_, Or.inr (Or.inr (Or.inl ⟨hb2, by rw [h3, h3, hb3]⟩))⟩
        rcases Prod.mk.inj h with ⟨rfl, hc'⟩
        exact Prod.ext rfl (τ.injective hc')
      · refine ⟨fun h => hne ?_, Or.inr (Or.inr (Or.inr ⟨hs3, by rw [h2, h2, hs2]⟩))⟩
        rcases Prod.mk.inj h with ⟨rfl, hc'⟩
        exact Prod.ext rfl (τ.injective hc')
    exact hg.1 r (τ c) r' (τ c') hpeer' (τ.injective hEq)
  · intro c
    simp [symAct, hg.2, hτ]

lemma canonValid_row1_left {g : Grid} (hg : CanonValid g) :
    (g 1 0 = 3 ∧ g 1 1 = 4 ∧ g 1 2 = 5) ∨
    (g 1 0 = 4 ∧ g 1 1 = 3 ∧ g 1 2 = 5) ∨
    (g 1 0 = 3 ∧ g 1 1 = 5 ∧ g 1 2 = 4) ∨
    (g 1 0 = 5 ∧ g 1 1 = 3 ∧ g 1 2 = 4) := by
  have hne : ∀ (c c' : Fin 6), Peer 1 c 0 c' → g 1 c ≠ c' := by
    intro c c' hp
    simpa [hg.2 c'] using hg.1 1 c 0 c' hp
  have h00 : g 1 0 ≠ 0 := hne 0 0 (by unfold Peer; decide)
  have h01 : g 1 0 ≠ 1 := hne 0 1 (by unfold Peer; decide)
  have h02 : g 1 0 ≠ 2 := hne 0 2 (by unfold Peer; decide)
  have h10 : g 1 1 ≠ 0 := hne 1 0 (by unfold Peer; decide)
  have h11 : g 1 1 ≠ 1 := hne 1 1 (by unfold Peer; decide)
  have h12 : g 1 1 ≠ 2 := hne 1 2 (by unfold Peer; decide)
  have h20 : g 1 2 ≠ 0 := hne 2 0 (by unfold Peer; decide)
  have h21 : g 1 2 ≠ 1 := hne 2 1 (by unfold Peer; decide)
  have h22 : g 1 2 ≠ 2 := hne 2 2 (by unfold Peer; decide)
  have h23 : g 1 2 ≠ 3 := hne 2 3 (by unfold Peer; decide)
  have hd01 : g 1 0 ≠ g 1 1 := hg.1 1 0 1 1 (by unfold Peer; decide)
  have hd02 : g 1 0 ≠ g 1 2 := hg.1 1 0 1 2 (by unfold Peer; decide)
  have hd12 : g 1 1 ≠ g 1 2 := hg.1 1 1 1 2 (by unfold Peer; decide)
  generalize g 1 0 = a at *
  generalize g 1 1 = b at *
  generalize g 1 2 = c at *
  fin_cases c <;> try contradiction
  · fin_cases a <;> try contradiction
    · fin_cases b <;> try contradiction
      right; right; left; exact ⟨rfl, rfl, rfl⟩
    · fin_cases b <;> try contradiction
      right; right; right; exact ⟨rfl, rfl, rfl⟩
  · fin_cases a <;> try contradiction
    · fin_cases b <;> try contradiction
      left; exact ⟨rfl, rfl, rfl⟩
    · fin_cases b <;> try contradiction
      right; left; exact ⟨rfl, rfl, rfl⟩

def canonEquivNorm : Bool × Bool × {g : Grid // NormValid g} ≃ {g : Grid // CanonValid g} where
  toFun := fun ⟨b1, b2, ⟨g, hg⟩⟩ =>
    let g1 := if b2 then symAct s45 g else g
    let g2 := if b1 then symAct s01 g1 else g1
    ⟨g2, by
      have hg1 : CanonValid g1 := by
        dsimp only [g1]
        split_ifs
        · exact symAct_canonValid s45_invol s45_div3 s45_div2 hg.1
        · exact hg.1
      dsimp only [g2]
      split_ifs
      · exact symAct_canonValid s01_invol s01_div3 s01_div2 hg1
      · exact hg1⟩
  invFun := fun ⟨g, hg⟩ =>
    let b2 : Bool := decide (g 1 2 = 4)
    let g1 := if b2 then symAct s45 g else g
    let b1 : Bool := decide (g1 1 0 = 4)
    let g0 := if b1 then symAct s01 g1 else g1
    ⟨b1, b2, ⟨g0, by
      have hg1 : CanonValid g1 := by
        dsimp only [g1]
        split_ifs
        · exact symAct_canonValid s45_invol s45_div3 s45_div2 hg
        · exact hg
      have hg0 : CanonValid g0 := by
        dsimp only [g0]
        split_ifs
        · exact symAct_canonValid s01_invol s01_div3 s01_div2 hg1
        · exact hg1
      refine ⟨hg0, ?_⟩
      rcases canonValid_row1_left hg with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · simp [g0, b1, g1, b2, h0, h1, h2]
      · simp [g0, b1, g1, b2, symAct, s01_0, s01_1, s01_2, s01_3, s01_4, s01_5, h0, h1, h2]
      · simp [g0, b1, g1, b2, symAct, s45_0, s45_1, s45_2, s45_3, s45_4, s45_5, h0, h1, h2]
      · simp [g0, b1, g1, b2, symAct, s01_0, s01_1, s01_2, s01_3, s01_4, s01_5,
          s45_0, s45_1, s45_2, s45_3, s45_4, s45_5, h0, h1, h2]⟩⟩
  left_inv := by
    rintro ⟨b1, b2, ⟨g, ⟨hg, h0, h1, h2⟩⟩⟩
    cases b1 <;> cases b2
    · simp [h0, h2]
    · simp only [↓reduceIte, Bool.false_eq_true, Prod.mk.injEq]
      have h2' : symAct s45 g 1 2 = 4 := by simp [symAct, s45_2, h2, s45_5]
      have hinv : symAct s45 (symAct s45 g) = g := symAct_invol s45_invol g
      simp [h2', hinv, h0]
    · simp only [↓reduceIte, Bool.false_eq_true, Prod.mk.injEq]
      have h2' : symAct s01 g 1 2 = 5 := by simp [symAct, s01_2, h2, s01_5]
      have h0' : symAct s01 g 1 0 = 4 := by simp [symAct, s01_0, h1, s01_4]
      have hinv : symAct s01 (symAct s01 g) = g := symAct_invol s01_invol g
      simp [h2', h0', hinv]
    · simp only [↓reduceIte, Prod.mk.injEq]
      have h2' : symAct s01 (symAct s45 g) 1 2 = 4 := by
        simp [symAct, s01_2, s45_2, h2, s45_5, s01_4]
      have h0' : symAct s01 g 1 0 = 4 := by simp [symAct, s01_0, h1, s01_4]
      simp [h2', symAct_s45_s01_invol, h0', symAct_invol s01_invol]
  right_inv := by
    rintro ⟨g, hg⟩
    apply Subtype.ext
    rcases canonValid_row1_left hg with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · simp [h0, h2]
    · simp [h0, h2, symAct_invol s01_invol]
    · have h0' : symAct s45 g 1 0 = 3 := by simp [symAct, s45_0, h0, s45_3]
      simp [h2, h0', symAct_invol s45_invol]
    · have h0' : symAct s45 g 1 0 = 4 := by simp [symAct, s45_0, h0, s45_5]
      simp [h2, h0', symAct_s01_s45_invol]

lemma canonValid_ncard : {g : Grid | CanonValid g}.ncard = 1936 := by
  rw [← Nat.card_coe_set_eq]
  change Nat.card {g : Grid // CanonValid g} = 1936
  rw [← Nat.card_congr canonEquivNorm, Nat.card_prod, Nat.card_prod,
    Nat.card_eq_fintype_card, Fintype.card_bool]
  change 2 * (2 * Nat.card ↑{g : Grid | NormValid g}) = 1936
  rw [Nat.card_coe_set_eq, normValid_ncard]

/-! ### Part 4: Digit-permutation action reduces `Valid` and classes to `CanonValid` -/

def act (σ : Equiv.Perm (Fin 6)) (g : Grid) : Grid :=
  fun r c => σ (g r c)

lemma act_one (g : Grid) : act 1 g = g := rfl

lemma act_mul (σ τ : Equiv.Perm (Fin 6)) (g : Grid) : act (σ * τ) g = act σ (act τ g) := rfl

lemma act_valid {σ : Equiv.Perm (Fin 6)} {g : Grid} (hg : Valid g) : Valid (act σ g) := by
  intro r c r' c' hp hEq
  exact hg r c r' c' hp (σ.injective hEq)

lemma digitEquiv_refl (g : Grid) : DigitEquiv g g :=
  ⟨1, fun _ _ => rfl⟩

lemma digitEquiv_symm {g h : Grid} (hgh : DigitEquiv g h) : DigitEquiv h g := by
  rcases hgh with ⟨σ, hσ⟩
  refine ⟨σ⁻¹, fun r c => ?_⟩
  simp [hσ r c]

lemma digitEquiv_trans {g h k : Grid} (hgh : DigitEquiv g h) (hhk : DigitEquiv h k) :
    DigitEquiv g k := by
  rcases hgh with ⟨σ, hσ⟩
  rcases hhk with ⟨τ, hτ⟩
  refine ⟨τ * σ, fun r c => ?_⟩
  simp [hτ r c, hσ r c]

noncomputable def row0Perm (g : Grid) (hg : Valid g) : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective (g 0) (Finite.injective_iff_bijective.mp fun c c' hEq => by
    by_contra hne
    exact hg 0 c 0 c' ⟨fun h => hne (Prod.mk.inj h).2, Or.inl rfl⟩ hEq)

lemma row0Perm_apply (g : Grid) (hg : Valid g) (c : Fin 6) : row0Perm g hg c = g 0 c := rfl

noncomputable def validEquivCanon :
    Equiv.Perm (Fin 6) × {g : Grid // CanonValid g} ≃ {g : Grid // Valid g} where
  toFun := fun ⟨σ, ⟨g, hg⟩⟩ => ⟨act σ g, act_valid hg.1⟩
  invFun := fun ⟨g, hg⟩ =>
    let σ := row0Perm g hg
    ⟨σ, ⟨act σ⁻¹ g, ⟨act_valid hg, fun c => by
      change σ⁻¹ (g 0 c) = c
      rw [← row0Perm_apply g hg c]
      exact σ.symm_apply_apply c⟩⟩⟩
  left_inv := by
    rintro ⟨σ, ⟨g, hg⟩⟩
    have hσ : row0Perm (act σ g) (act_valid hg.1) = σ := by
      ext c
      simp [row0Perm_apply, act, hg.2 c]
    apply Prod.ext
    · exact hσ
    · apply Subtype.ext
      simp [hσ, ← act_mul, act_one]
  right_inv := by
    rintro ⟨g, hg⟩
    apply Subtype.ext
    simp [← act_mul, act_one]

lemma valid_ncard : {g : Grid | Valid g}.ncard = 1393920 := by
  rw [← Nat.card_coe_set_eq]
  change Nat.card {g : Grid // Valid g} = 1393920
  rw [← Nat.card_congr validEquivCanon, Nat.card_prod,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  change Nat.factorial 6 * Nat.card ↑{g : Grid | CanonValid g} = 1393920
  rw [Nat.card_coe_set_eq, canonValid_ncard]
  norm_num

lemma classes_ncard :
    ((fun g => {h : Grid | Valid h ∧ DigitEquiv g h}) '' {g : Grid | Valid g}).ncard = 1936 := by
  let cls : Grid → Set Grid := fun g => {h : Grid | Valid h ∧ DigitEquiv g h}
  have himg : cls '' {g : Grid | Valid g} = cls '' {g : Grid | CanonValid g} := by
    ext S
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨g, hg, rfl⟩
      let σ := row0Perm g hg
      let g0 := act σ⁻¹ g
      have hg0 : CanonValid g0 := ⟨act_valid hg, fun c => by
        change σ⁻¹ (g 0 c) = c
        rw [← row0Perm_apply g hg c]
        exact σ.symm_apply_apply c⟩
      refine ⟨g0, hg0, ?_⟩
      ext h
      simp only [cls, Set.mem_ofPred_eq]
      have hgg0 : DigitEquiv g g0 := ⟨σ⁻¹, fun _ _ => rfl⟩
      exact ⟨fun ⟨hh, heq⟩ => ⟨hh, digitEquiv_trans hgg0 heq⟩,
        fun ⟨hh, heq⟩ => ⟨hh, digitEquiv_trans (digitEquiv_symm hgg0) heq⟩⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g, hg.1, rfl⟩
  have hinj : Set.InjOn cls {g : Grid | CanonValid g} := by
    intro g1 hg1 g2 hg2 hEq
    have hmem : g2 ∈ cls g1 := by
      rw [hEq]
      exact ⟨hg2.1, digitEquiv_refl g2⟩
    rcases hmem.2 with ⟨σ, hσ⟩
    have hσ1 : ∀ c : Fin 6, σ c = c := by
      intro c
      have := hσ 0 c
      rw [hg1.2 c, hg2.2 c] at this
      exact this.symm
    funext r c
    rw [hσ r c, hσ1]
  change (cls '' {g : Grid | Valid g}).ncard = 1936
  rw [himg, hinj.ncard_image, canonValid_ncard]

theorem main_proof :
    ((fun g => {h : Grid | Valid h ∧ DigitEquiv g h}) '' {g : Grid | Valid g}).ncard = 1936 ∧
      {g : Grid | Valid g}.ncard = 1393920 :=
  ⟨classes_ncard, valid_ncard⟩

end Mo343345Proof

theorem OMA.solution : type_of% @OMA.S_mo_343345.main :=
  Mo343345Proof.main_proof
