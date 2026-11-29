import OMAStatements.S_oeis_a391925
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-! # Comparing ordinary and binary carryless products

A low binary digit determines the next carry in each multiplication.
If the two output digits differ, completing the multiplier cannot make
the products equal. The remaining comparison has the same form.
-/

namespace Conjectures.Carryless


export OMA.S_oeis_a391925 (product)

theorem product_bit (n i : ℕ) (b : Bool) :
    product n (Nat.bit b i)=(if b then n else 0) ^^^ (2*product n i) :=
  Nat.binaryRec_eq b i (Or.inl (by simp))

@[simp] theorem product_even (n i : ℕ) : product n (2*i)=2*product n i := by
  simpa only [Nat.bit_false_apply, Bool.false_eq_true,if_false,Nat.zero_xor] using product_bit n i false

@[simp] theorem product_odd (n i : ℕ) : product n (2*i+1)=n ^^^ (2*product n i) := by
  simpa only [Nat.bit_true_apply,if_true] using product_bit n i true

@[simp] theorem product_zero (n : ℕ) : product n 0=0 := rfl

end Conjectures.Carryless

/-! # Finite certificates for equivalence of two binary multiplication tests

An active state stores the high parts left over by the two products. A
mismatching low digit moves to the dead state. Equality of the two tests
for every input follows by induction on its binary digits from closure
of a finite list of paired states under both digit transitions.
-/

namespace Conjectures.Carryless

abbrev State := Option (ℕ × ℕ)

def rest (x y : ℕ) : State := if x%2=y%2 then some (x/2,y/2) else none

def advance (n m : ℕ) (b : Bool) : State → State
  | none => none
  | some (x,y) => rest (if b then x ^^^ n else x) (if b then y+m else y)

def acceptsSuffix (n m : ℕ) (i : ℕ) : State → Prop
  | none => False
  | some (x,y) => x ^^^ product n i = y+m*i

private theorem split_iff (x y a b : ℕ) :
    x ^^^ (2*a)=y+2*b ↔ x%2=y%2 ∧ x/2 ^^^ a=y/2+b := by
  have hd : (x ^^^ (2*a))/2=x/2 ^^^ a := by simp [Nat.xor_div_two]
  have hm : (x ^^^ (2*a))%2=x%2 := by simp [Nat.xor_mod_two_eq,Nat.add_mod]
  have yd : (y+2*b)/2=y/2+b := by simp [Nat.add_mul_div_left]
  have ym : (y+2*b)%2=y%2 := by omega
  omega

private theorem rest_matches (n m x y i : ℕ) :
    acceptsSuffix n m i (rest x y) ↔ x%2=y%2 ∧ x/2 ^^^ product n i=y/2+m*i := by
  unfold rest;split <;> simp_all [acceptsSuffix]

theorem digit_matches (n m i : ℕ) (b : Bool) (s : State) :
    acceptsSuffix n m (Nat.bit b i) s ↔ acceptsSuffix n m i (advance n m b s) := by
  rcases s with _|⟨x,y⟩
  · rfl
  cases b
  · simp only [Nat.bit_false_apply,acceptsSuffix,product_even,Nat.mul_left_comm m 2,
      advance,Bool.false_eq_true,if_false,rest_matches,split_iff]
    exact (rest_matches n m x y i).symm
  · simp only [Nat.bit_true_apply,acceptsSuffix,product_odd,←Nat.xor_assoc,Nat.mul_add,
      Nat.mul_one,Nat.mul_left_comm m 2,advance,if_true,rest_matches]
    rw [show y+(2*(m*i)+m)=y+m+2*(m*i) by omega,split_iff]
    exact (rest_matches n m (x ^^^ n) (y+m) i).symm

def finish : State → Bool
  | none => false
  | some (x,y) => x==y

private theorem match_zero (n m : ℕ) (s : State) : acceptsSuffix n m 0 s ↔ finish s=true := by
  rcases s with _|⟨x,y⟩ <;> simp [acceptsSuffix,finish]

abbrev Start : State := some (0,0)

def paired (n m N M : ℕ) (b : Bool) (s : State × State) : State × State :=
  (advance n m b s.1,advance N M b s.2)

/-- A finite relation witnessing equality of the two accepted languages. -/
def certificate (n m N M : ℕ) (states : List (State × State)) : Bool :=
  states.contains (Start,Start) && states.all fun s =>
    (finish s.1==finish s.2) && states.contains (paired n m N M false s) &&
    states.contains (paired n m N M true s)

theorem equivalent_of_certificate (n m N M : ℕ) (states : List (State × State))
    (h : certificate n m N M states=true) (i : ℕ) :
    product n i=m*i ↔ product N i=M*i := by
  simp only [certificate,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true,beq_iff_eq] at h
  have all (k : ℕ) (s : State × State) (hs : s∈states) :
      acceptsSuffix n m k s.1 ↔ acceptsSuffix N M k s.2 := by
    induction k using Nat.strong_induction_on generalizing s with
    | h k ih =>
      obtain ⟨⟨eq,hf⟩,ht⟩ := h.2 s hs
      by_cases hz : k=0
      · simp [hz,match_zero,eq]
      by_cases he : k%2=0
      · have e : k=Nat.bit false (k/2) := by rw [Nat.bit_false_apply];omega
        rw [e,digit_matches,digit_matches]
        exact ih (k/2) (by omega) _ hf
      · have e : k=Nat.bit true (k/2) := by rw [Nat.bit_true_apply];omega
        rw [e,digit_matches,digit_matches]
        exact ih (k/2) (by omega) _ ht
  simpa [Start,acceptsSuffix] using all i _ h.1

end Conjectures.Carryless

/-! # The five conjectured carryless row identifications of A391925

Karttunen marks five subsequences with a question mark, in rows 5, 15,
19 and 21. Each equivalence below holds for every multiplier. The first
two also have earlier Lean proofs in the individual entries A115770
and A115801, upstream pull requests 31242 and 31249.
-/

namespace Conjectures.Carryless

private def row5Factor13 : List (State × State) :=
  [(some (0,0),some (0,0)), (some (5,3),some (6,2)),
   (some (2,1),some (3,1)), (some (7,5),some (5,3)),
   (none,some (1,0)), (none,some (7,3)),
   (some (3,2),some (2,1)), (some (6,6),some (4,4)),
   (none,none), (none,some (3,1)),
   (none,some (5,4)), (some (3,3),some (2,2)),
   (some (1,1),some (1,1)), (some (4,5),some (7,3)),
   (some (5,4),some (6,3))]

theorem row5Factor13_iff (i : ℕ) : product 11 i=7*i ↔ product 13 i=5*i :=
  equivalent_of_certificate 11 7 13 5 row5Factor13 (by decide) i

private def row15Factor19 : List (State × State) :=
  [(some (0,0),some (0,0)), (some (12,4),some (9,7)),
   (some (6,2),some (4,3)), (some (10,6),some (13,11)),
   (some (3,1),none), (some (15,5),none),
   (some (5,3),some (6,5)), (some (9,7),some (15,13)),
   (some (1,0),none), (some (13,5),none),
   (some (7,2),none), (some (11,7),none),
   (some (2,1),none), (some (14,6),none),
   (some (4,3),some (7,6)), (some (8,8),some (14,14)),
   (none,none), (some (6,2),none),
   (some (10,7),none), (some (5,3),none),
   (some (9,8),none), (some (7,3),none),
   (some (4,4),some (7,7)), (some (15,6),none),
   (some (2,2),some (3,3)), (some (14,6),some (10,11)),
   (some (1,1),some (1,1)), (some (13,5),some (8,9)),
   (some (12,5),some (9,8))]

theorem row15Factor19_iff (i : ℕ) : product 25 i=9*i ↔ product 19 i=15*i :=
  equivalent_of_certificate 25 9 19 15 row15Factor19 (by decide) i

private def row19Factor23 : List (State × State) :=
  [(some (0,0),some (0,0)), (some (14,6),some (11,9)),
   (some (7,3),some (5,4)), (some (9,9),some (14,14)),
   (some (3,1),none), (some (13,8),none),
   (some (4,4),some (7,7)), (some (10,11),some (12,16)),
   (some (1,0),none), (some (15,7),none),
   (none,none), (some (2,2),some (3,3)),
   (some (12,8),some (8,13)), (none,some (6,8)),
   (none,some (13,17)), (some (7,3),none),
   (some (9,10),none), (some (1,1),some (1,1)),
   (some (15,7),some (10,11)), (some (6,4),none),
   (some (8,10),none), (none,some (3,4)),
   (none,some (8,13)), (none,some (13,18)),
   (some (14,7),some (11,10)), (some (3,2),none),
   (some (4,5),none), (some (10,11),none)]

theorem row19Factor23_iff (i : ℕ) : product 29 i=13*i ↔ product 23 i=19*i :=
  equivalent_of_certificate 29 13 23 19 row19Factor23 (by decide) i

private def row21Factor29 : List (State × State) :=
  [(some (0,0),some (0,0)), (some (11,7),some (14,10)),
   (some (5,3),some (7,5)), (some (14,11),some (9,15)),
   (some (2,1),some (3,2)), (some (9,9),some (13,13)),
   (none,some (4,7)), (none,some (10,18)),
   (none,none), (some (4,4),some (6,6)),
   (some (15,12),some (8,17)), (none,some (5,9)),
   (none,some (11,19)), (some (2,2),some (3,3)),
   (none,some (2,4)), (none,some (12,15)),
   (none,some (11,20)), (some (1,1),some (1,1)),
   (some (10,8),some (15,12)), (none,some (1,2)),
   (none,some (15,12)), (some (11,8),some (14,11)),
   (some (5,4),none), (some (14,11),none)]

theorem row21Factor29_iff (i : ℕ) : product 23 i=15*i ↔ product 29 i=21*i :=
  equivalent_of_certificate 23 15 29 21 row21Factor29 (by decide) i

private def row21Factor61 : List (State × State) :=
  [(some (0,0),some (0,0)), (some (24,8),some (30,10)),
   (some (12,4),some (15,5)), (some (20,12),some (17,15)),
   (some (6,2),some (7,2)), (some (30,10),some (25,13)),
   (some (10,6),some (8,7)), (some (18,14),some (22,18)),
   (some (3,1),none), (some (27,9),none),
   (some (15,5),some (12,6)), (some (23,13),some (18,17)),
   (some (5,3),none), (some (29,11),none),
   (some (9,7),some (11,9)), (some (17,15),some (21,19)),
   (some (1,0),none), (some (25,9),none),
   (some (13,4),none), (some (21,13),none),
   (some (7,2),some (6,3)), (some (31,11),some (24,13)),
   (some (11,6),none), (some (19,15),none),
   (some (2,1),none), (some (26,10),none),
   (some (14,5),none), (some (22,14),none),
   (some (4,3),some (5,4)), (some (28,12),some (27,15)),
   (some (8,7),some (10,9)), (some (16,16),some (20,20)),
   (none,none), (some (12,4),none),
   (some (20,13),none), (some (10,6),none),
   (some (18,15),none), (some (15,5),none),
   (some (23,14),none), (some (9,7),none),
   (some (17,16),none), (some (13,5),none),
   (some (11,7),none), (some (14,6),some (13,7)),
   (some (22,14),some (19,18)), (some (8,8),some (10,10)),
   (some (6,2),none), (some (30,10),none),
   (some (7,2),none), (some (31,11),none),
   (some (4,3),none), (some (28,12),none),
   (some (30,11),none), (some (29,12),none),
   (some (7,3),some (6,3)), (some (31,11),some (24,14)),
   (some (4,4),some (5,5)), (some (23,13),none),
   (some (14,6),none), (some (27,10),none),
   (some (15,5),some (12,7)), (some (23,14),some (18,17)),
   (some (2,2),some (2,2)), (some (26,10),some (28,13)),
   (some (7,3),none), (some (1,1),some (1,1)),
   (some (25,9),some (31,11)), (some (24,9),some (30,11)),
   (some (20,13),some (17,16))]

theorem row21Factor61_iff (i : ℕ) : product 49 i=17*i ↔ product 61 i=21*i :=
  equivalent_of_certificate 49 17 61 21 row21Factor61 (by decide) i

theorem all_five : ∀ i : ℕ,
    (product 11 i=7*i ↔ product 13 i=5*i) ∧
    (product 25 i=9*i ↔ product 19 i=15*i) ∧
    (product 29 i=13*i ↔ product 23 i=19*i) ∧
    (product 23 i=15*i ↔ product 29 i=21*i) ∧
    (product 49 i=17*i ↔ product 61 i=21*i) :=
  fun i => ⟨row5Factor13_iff i, row15Factor19_iff i, row19Factor23_iff i, row21Factor29_iff i, row21Factor61_iff i⟩

end Conjectures.Carryless

theorem OMA.solution : type_of% @OMA.S_oeis_a391925.main := Conjectures.Carryless.all_five
