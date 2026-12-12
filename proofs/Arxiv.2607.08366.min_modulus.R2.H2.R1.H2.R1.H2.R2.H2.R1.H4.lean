import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

-- Source: mod390-nopivot/Check390.lean
section
namespace Mod390.Check

abbrev Row := Nat × Nat

def full : Nat := 2^390 - 1
def rot (m d : Nat) : Nat := ((m <<< d) &&& full) ||| (m >>> (390-d))
def gap (a b : Nat) : Nat := (a+390-b)%390
def extend (m a b : Nat) : Nat := m ||| rot m (gap b a) ||| rot m (gap a b)

/-- Construct the signed-difference row at the proposed new center, checking
for an internal centered collision as each old point is inserted. -/
def fresh (b : Nat) : Nat → List Row → Option Nat
  | m, [] => some m
  | m, (a,_)::rs =>
    if m.testBit (gap a b) then none else fresh b (extend m b a) rs

def next (rs : List Row) (b : Nat) : Option (List Row) := do
  let m ← fresh b 1 rs
  return (b,m) :: rs.map (fun (a,s) => (a,extend s a b))

def forbidden (rs : List Row) := rs.foldl (fun m r => m ||| rot r.2 r.1) 0

def after (p b : Nat) (rs : List Row) : Nat :=
  p &&& (full ^^^ ((2^(b+1)-1) ||| forbidden rs))

def members : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, p =>
    if p = 0 then [] else
    let i := p.log2
    i :: members n (p % 2^i)

def compat : Nat := 919765005030712856721085355831992543759895692124903337577334368513752196342671404169825287925750832346971930971469173

def adj (b : Nat) := rot compat b

def restrictedAfter (p b : Nat) (rs : List Row) := after p b rs &&& adj b

def covered : Nat → List Row → Nat → Bool
  | 0, _, _ => false
  | n+1, rs, pool =>
    (members 390 pool).all (fun b =>
      match next rs b with
      | none => true
      | some t => covered n t (restrictedAfter pool b t))

def base (g : Nat) : List Row := [(0,extend 1 0 g),(g,extend 1 g 0)]
def initialPool (g : Nat) : Nat := full ^^^ forbidden (base g)
def firstPool (g : Nat) := initialPool g &&& adj 0 &&& adj g

def verify (g : Nat) : Bool := covered 7 (base g) (firstPool g)

end Mod390.Check
end

-- Source: mod390-nopivot/Check390Parts.lean
section
namespace Mod390.Check

def checkedPair (g x y : Nat) : Bool :=
  match next (base g) x with
  | none => true
  | some rx =>
    let p := restrictedAfter (firstPool g) x rx
    match next rx y with
    | none => true
    | some ry => covered 5 ry (restrictedAfter p y ry)

def checkedFirst (g x : Nat) : Bool :=
  match next (base g) x with
  | none => true
  | some rx => covered 6 rx (restrictedAfter (firstPool g) x rx)

def secondDomain (g x : Nat) : List Nat :=
  match next (base g) x with
  | none => []
  | some r => members 390 (restrictedAfter (firstPool g) x r)

def Every (P : Nat → Prop) : List Nat → Prop
  | [] => True
  | x::xs => P x ∧ Every P xs

theorem fromEvery {P : Nat → Prop} {xs : List Nat} (h : Every P xs) :
    ∀ x ∈ xs, P x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact ih h.2 x hmem

theorem verify_of_first {g : Nat} (h : ∀ x ∈ members 390 (firstPool g), checkedFirst g x = true) :
    verify g = true := by
  rw [verify, covered]
  apply List.all_eq_true.mpr
  intro x hx
  exact h x hx

theorem first_of_domain {g x : Nat} {ys : List Nat} (he : secondDomain g x = ys)
    (h : Every (fun y => checkedPair g x y = true) ys) : checkedFirst g x = true := by
  cases eqx : next (base g) x with
  | none => simp [checkedFirst,eqx]
  | some rx =>
    simp only [checkedFirst,eqx]
    change covered (5+1) rx (restrictedAfter (firstPool g) x rx) = true
    rw [covered]
    apply List.all_eq_true.mpr
    intro y hy
    have hy' : y ∈ ys := he ▸ (by simpa only [secondDomain,eqx] using hy)
    have h' := fromEvery h y hy'
    cases hn : next rx y <;> simpa only [checkedPair,eqx,hn] using h'

end Mod390.Check
end

-- Source: mod390-nopivot/Triple390.lean
section
namespace Mod390.Check.Triples

def rows (g b : Nat) : List Row := (next (base g) b).getD []

def pool (g b : Nat) : Nat :=
  full &&& adj 0 &&& adj g &&& adj b &&& (full ^^^ forbidden (rows g b))

def verifyTriple (g b : Nat) := covered 6 (rows g b) (pool g b)

def first (g b x : Nat) : Bool :=
  match next (rows g b) x with
  | none => true
  | some rx => covered 5 rx (restrictedAfter (pool g b) x rx)

def second (g b x y : Nat) : Bool :=
  match next (rows g b) x with
  | none => true
  | some rx =>
    let p := restrictedAfter (pool g b) x rx
    match next rx y with
    | none => true
    | some ry => covered 4 ry (restrictedAfter p y ry)

def domain (g b x : Nat) : List Nat :=
  match next (rows g b) x with
  | none => []
  | some rx => members 390 (restrictedAfter (pool g b) x rx)

theorem verify_of_first {g b : Nat} (h : ∀ x ∈ members 390 (pool g b), first g b x = true) :
    verifyTriple g b = true := by
  rw [verifyTriple, covered]
  exact List.all_eq_true.mpr h

theorem first_of_domain {g b x : Nat} {ys : List Nat} (he : domain g b x = ys)
    (h : Every (fun y => second g b x y = true) ys) : first g b x = true := by
  cases hx : next (rows g b) x with
  | none => simp [first,hx]
  | some rx =>
    simp only [first,hx]
    rw [covered]
    apply List.all_eq_true.mpr
    intro y hy
    have mem : y ∈ ys := he ▸ (by simpa only [domain,hx] using hy)
    have result := fromEvery h y mem
    cases hn : next rx y <;> simpa only [second,hx,hn] using result

end Mod390.Check.Triples
end

-- Source: mod130-dec10/Mod130Common.lean
section
namespace Mod130

abbrev V := ZMod 130

def centeredSum (a : V) (S : Finset V) : V := ∑ x ∈ S, (x - a)

def Collision (B : Finset V) : Prop :=
  ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a,
    S ≠ T ∧ centeredSum a S = centeredSum a T

def InternalUnique (B : Finset V) : Prop :=
  ∀ a ∈ B, ∀ S ⊆ B.erase a, ∀ T ⊆ B.erase a,
    centeredSum a S = centeredSum a T → S = T

end Mod130
end

-- Source: mod130-dec10/Coset390.lean
section
namespace Mod390

abbrev V := ZMod 390

def centeredSum (a : V) (S : Finset V) : V := ∑ x ∈ S, (x - a)

def Collision (A : Finset V) : Prop :=
  ∃ a ∈ A, ∃ S ⊆ A.erase a, ∃ T ⊆ A.erase a, S ≠ T ∧ centeredSum a S = centeredSum a T

/-- Identifies the quotient coordinates with the multiples of 3. -/
def triple : Mod130.V →+ V where
  toFun x := ((3*x.val : ℕ) : V)
  map_zero' := by simp
  map_add' x y := by
    change ((3*(x+y).val : ℕ) : V) = ((3*x.val : ℕ) : V) + ((3*y.val : ℕ) : V)
    rw [← Nat.cast_add, ← Nat.mul_add, ZMod.val_add]
    apply ZMod.val_injective 390
    have mod3 (n : ℕ) : (3*n)%390 = 3*(n%130) := Nat.mul_mod_mul_left 3 n 130
    simp only [ZMod.val_natCast, mod3, Nat.mod_mod]

private theorem triple_val (x : Mod130.V) : (triple x).val = 3*x.val := by
  change (((3*x.val : ℕ) : V)).val = _
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := x.val_lt; omega)]

def coset (c : Fin 3) : Mod130.V ↪ V where
  toFun x := triple x + (c.val : V)
  inj' := by
    intro x y h
    have eq := congrArg ZMod.val (add_right_cancel h)
    rw [triple_val, triple_val] at eq
    apply ZMod.val_injective 130
    omega

theorem coset_val (c : Fin 3) (x : Mod130.V) : ((coset c) x).val = 3*x.val+c.val := by
  change (triple x+(c.val : V)).val = _
  rw [ZMod.val_add, triple_val, ZMod.val_natCast, Nat.mod_eq_of_lt (show c.val < 390 by omega),
    Nat.mod_eq_of_lt (by have := x.val_lt; omega)]

theorem coset_range (c : Fin 3) (y : V) : (∃ x, coset c x = y) ↔ y.val%3 = c.val := by
  constructor
  · rintro ⟨x,rfl⟩
    rw [coset_val]
    omega
  · intro hy
    refine ⟨((y.val/3 : ℕ) : Mod130.V), ZMod.val_injective 390 ?_⟩
    rw [coset_val, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := y.val_lt; omega)]
    omega

theorem centered_coset (c : Fin 3) (a : Mod130.V) (S : Finset Mod130.V) :
    centeredSum (coset c a) (S.map (coset c)) = triple (Mod130.centeredSum a S) := by
  simp only [centeredSum, Mod130.centeredSum, Finset.sum_map, map_sum, map_sub]
  apply Finset.sum_congr rfl
  intro x _
  change (triple x + c.val) - (triple a + c.val) = triple x - triple a
  abel

/-- A seven-point collision theorem in Z/130 bounds every residue class mod 3 in Z/390. -/
theorem class_le_six_of_seven
    (seven : ∀ B : Finset Mod130.V, B.card = 7 → Mod130.Collision B)
    (A : Finset V) (hA : ¬ Collision A) (c : Fin 3) :
    (A.filter fun y => y.val%3 = c.val).card ≤ 6 := by
  classical
  let P := Finset.univ.filter fun x : Mod130.V => coset c x ∈ A
  have memP (x : Mod130.V) : x ∈ P ↔ coset c x ∈ A := by simp [P]
  have eq : P.map (coset c) = A.filter fun y => y.val%3 = c.val := by
    ext y
    rw [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(memP x).mp hx, (coset_range c _).mp ⟨x,rfl⟩⟩
    · rintro ⟨hy,hc⟩
      obtain ⟨x,rfl⟩ := (coset_range c _).mpr hc
      exact ⟨x,(memP x).mpr hy,rfl⟩
  rw [← eq, Finset.card_map]
  by_contra! hlarge
  obtain ⟨B, hBP, hB⟩ := Finset.exists_subset_card_eq (show 7 ≤ P.card by omega)
  obtain ⟨a, ha, S, hS, T, hT, hne, hv⟩ := seven B hB
  have sub (U : Finset Mod130.V) (hU : U ⊆ B.erase a) :
      U.map (coset c) ⊆ A.erase (coset c a) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨hn,hxB⟩ := Finset.mem_erase.mp (hU hx)
    exact Finset.mem_erase.mpr ⟨fun e => hn ((coset c).injective e), (memP x).mp (hBP hxB)⟩
  apply hA
  exact ⟨coset c a,(memP a).mp (hBP ha), S.map (coset c), sub S hS, T.map (coset c), sub T hT,
    fun he => hne ((Finset.map_injective (coset c)) he), by simpa only [centered_coset] using congrArg triple hv⟩

/-- The collision in a class containing seven elements supplies the divisor 390
witness in the registered capacity proposition for this modulus. -/
theorem violation_of_heavy_class
    (seven : ∀ B : Finset Mod130.V, B.card = 7 → Mod130.Collision B)
    (A : Finset V) (c : Fin 3) (heavy : 7 ≤ (A.filter fun y => y.val%3 = c.val).card) :
    ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧ d ∣ 390 ∧ ∃ r < d,
      390/d < ((A.erase a).powerset.filter (fun S => (centeredSum a S).val%d = r)).card := by
  classical
  have col : Collision A := by
    by_contra hn
    have cap := class_le_six_of_seven seven A hn c
    omega
  obtain ⟨a,ha,S,hS,T,hT,unequal,same⟩ := col
  refine ⟨a, ha, 390, by decide, by decide, (centeredSum a S).val, (centeredSum a S).val_lt, ?_⟩
  change 1 < _
  apply Finset.one_lt_card.mpr
  refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, Nat.mod_eq_of_lt (centeredSum a S).val_lt⟩,
    T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT, ?_⟩, unequal⟩
  rw [← same, Nat.mod_eq_of_lt (centeredSum a S).val_lt]

end Mod390
end

-- Source: mod390-nopivot/Mod390Common.lean
section
namespace Mod390

def InternalUnique (B : Finset V) : Prop :=
  ∀ a ∈ B, ∀ S ⊆ B.erase a, ∀ T ⊆ B.erase a,
    centeredSum a S = centeredSum a T → S = T

def Nonunit130Pairs (B : Finset V) : Prop :=
  ∀ a ∈ B, ∀ b ∈ B, (b-a).val.gcd 130 ≠ 1

end Mod390
end

-- Source: mod390-nopivot/Check390Bit.lean
section
/- Adapted from the modulo-110 proof in jacklarmer/open-math-agents, commit 3d78218a7eb718b84749c55e53b8e3080a82ba90 (Mod330OriginalH1.zip). -/

namespace Mod390.Bits

open Finset


/-- One bit for every centered subset sum of the current points. -/
def Tracks (m : BitVec 390) (a : V) (X : Finset V) : Prop :=
  ∀ z : V, m.getLsbD z.val = true ↔ ∃ S ⊆ X, centeredSum a S = z

def UniqueSums (a : V) (X : Finset V) : Prop :=
  ∀ ⦃S T : Finset V⦄, S ⊆ X → T ⊆ X → centeredSum a S = centeredSum a T → S = T

theorem rotate_at (m : BitVec 390) (d z : V) :
    (m.rotateLeft d.val).getLsbD z.val = m.getLsbD (z - d).val := by
  rw [BitVec.getLsbD_rotateLeft_of_le d.val_lt]
  by_cases h : z.val < d.val
  · have hd : d ≠ 0 := by intro hd; simp [hd] at h
    let _ : NeZero d := ⟨hd⟩
    rw [sub_eq_add_neg, ZMod.val_add, ZMod.val_neg_of_ne_zero]
    have hz := z.val_lt
    have hd' := d.val_lt
    simp [h, Nat.add_comm, Nat.mod_eq_of_lt (show 390 - d.val + z.val < 390 by omega)]
  · simp [h, z.val_lt, ZMod.val_sub (le_of_not_gt h)]

private theorem split_subset {X S : Finset V} {x : V} (hS : S ⊆ insert x X) :
    S ⊆ X ∨ ∃ T ⊆ X, S = insert x T := by
  have h := mem_powerset.mpr hS
  rw [powerset_insert, mem_union, mem_image] at h
  rcases h with h | ⟨T, ht, hT⟩
  · exact Or.inl (mem_powerset.mp h)
  · exact Or.inr ⟨T, mem_powerset.mp ht, hT.symm⟩

private theorem centered_insert {a x : V} {S X : Finset V} (hx : x ∉ X) (hS : S ⊆ X) :
    centeredSum a (insert x S) = (x-a) + centeredSum a S := by
  have hxS : x ∉ S := fun h => hx (hS h)
  exact sum_insert hxS

theorem tracks_empty (a : V) : Tracks (1#390) a ∅ := by
  intro z
  simp [centeredSum]
  exact eq_comm

theorem tracks_insert {m : BitVec 390} {a x : V} {X : Finset V}
    (hm : Tracks m a X) (hx : x ∉ X) :
    Tracks (m ||| m.rotateLeft (x-a).val) a (insert x X) := by
  intro z
  rw [BitVec.getLsbD_or, Bool.or_eq_true, rotate_at, hm, hm]
  constructor
  · rintro (⟨S, hS, hs⟩ | ⟨S, hS, hs⟩)
    · exact ⟨S, hS.trans (subset_insert _ _), hs⟩
    · refine ⟨insert x S, insert_subset_insert _ hS, ?_⟩
      rw [centered_insert hx hS, hs]
      abel
  · rintro ⟨S, hS, hs⟩
    rcases split_subset hS with hin | ⟨T, hT, rfl⟩
    · exact Or.inl ⟨S, hin, hs⟩
    · rw [centered_insert hx hT] at hs
      exact Or.inr ⟨T, hT, by rw [← hs]; abel⟩

private theorem and_eq_zero_iff (m n : BitVec 390) :
    m &&& n = 0 ↔ ∀ z : V, ¬(m.getLsbD z.val = true ∧ n.getLsbD z.val = true) := by
  constructor
  · rintro he z ⟨hm, hn⟩
    have h := congrArg (fun v : BitVec 390 => v.getLsbD z.val) he
    simp [hm, hn] at h
  · intro h
    refine BitVec.eq_of_getLsbD_eq_iff.mpr fun i hi => ?_
    have hr := h (i : V)
    rw [ZMod.val_natCast_of_lt hi] at hr
    simp_all

theorem unique_insert_iff {m : BitVec 390} {a x : V} {X : Finset V}
    (hm : Tracks m a X) (hx : x ∉ X) :
    UniqueSums a (insert x X) ↔
      UniqueSums a X ∧ m &&& m.rotateLeft (x-a).val = 0 := by
  rw [and_eq_zero_iff]
  have hmask : ∀ z : V, m.getLsbD z.val = true ↔ ∃ S ⊆ X, centeredSum a S = z := hm
  simp only [rotate_at, hmask]
  constructor
  · intro hi
    refine ⟨fun _ _ hS hT => hi (hS.trans (subset_insert _ _))
      (hT.trans (subset_insert _ _)), ?_⟩
    rintro z ⟨⟨S, hS, hs⟩, ⟨T, hT, ht⟩⟩
    have he : centeredSum a S = centeredSum a (insert x T) := by
      rw [centered_insert hx hT, hs, ht]; abel
    have eqs := hi (hS.trans (subset_insert _ _)) (insert_subset_insert x hT) he
    exact hx (hS (eqs ▸ mem_insert_self x T))
  · rintro ⟨hi, hdis⟩ S T hS hT he
    have cross {P Q : Finset V} (hP : P ⊆ X) (hQ : Q ⊆ X)
        (eqs : centeredSum a P = centeredSum a (insert x Q)) : False := by
      apply hdis (centeredSum a P)
      refine ⟨⟨P, hP, rfl⟩, ⟨Q, hQ, ?_⟩⟩
      rw [eqs, centered_insert hx hQ]; abel
    rcases split_subset hS with hs | ⟨P, hP, rfl⟩ <;>
      rcases split_subset hT with ht | ⟨Q, hQ, rfl⟩
    · exact hi hs ht he
    · exact (cross hs hQ he).elim
    · exact (cross ht hP he.symm).elim
    · rw [centered_insert hx hP, centered_insert hx hQ] at he
      rw [hi hP hQ (add_left_cancel he)]

/-- Rotation and support update used by the integer-mask search. -/
def rot (s d : ℕ) : ℕ := ((s <<< d) &&& (2^390 - 1)) ||| (s >>> (390-d))

def extendMask (s d : ℕ) : ℕ := s ||| rot s d

def TracksNat (s : ℕ) (a : V) (X : Finset V) : Prop :=
  s < 2^390 ∧ ∀ z : V, s.testBit z.val = true ↔ ∃ S ⊆ X, centeredSum a S = z

private theorem tracks_toNat_iff (m : BitVec 390) (a : V) (X : Finset V) :
    TracksNat m.toNat a X ↔ Tracks m a X :=
  ⟨fun h => h.2, fun h => ⟨m.isLt, h⟩⟩

theorem rot_toNat (m : BitVec 390) (d : ℕ) (hd : d < 390) :
    rot m.toNat d = (m.rotateLeft d).toNat := by
  simp only [rot, BitVec.toNat_rotateLeft, Nat.mod_eq_of_lt hd, Nat.and_two_pow_sub_one_eq_mod]

theorem tracksNat_empty (a : V) : TracksNat 1 a ∅ :=
  (tracks_toNat_iff (1#390) a ∅).mpr (tracks_empty a)

theorem tracksNat_insert {s : ℕ} {a x : V} {X : Finset V}
    (hs : TracksNat s a X) (hx : x ∉ X) :
    TracksNat (extendMask s (x-a).val) a (insert x X) := by
  let m := BitVec.ofNatLT s hs.1
  have hm : Tracks m a X := hs.2
  have hu := (tracks_toNat_iff _ _ _).mpr (tracks_insert hm hx)
  simpa only [BitVec.toNat_or, ← rot_toNat _ _ (x-a).val_lt, m, BitVec.toNat_ofNatLT,
    extendMask] using hu

theorem unique_insert_nat_iff {s : ℕ} {a x : V} {X : Finset V}
    (hs : TracksNat s a X) (hx : x ∉ X) :
    UniqueSums a (insert x X) ↔ UniqueSums a X ∧ s &&& rot s (x-a).val = 0 := by
  let m := BitVec.ofNatLT s hs.1
  have hm : Tracks m a X := hs.2
  rw [unique_insert_iff hm hx]
  apply and_congr_right
  intro _
  rw [← BitVec.toNat_inj]
  simp only [BitVec.toNat_and, ← rot_toNat _ _ (x-a).val_lt, m, BitVec.toNat_ofNatLT]
  rfl

theorem unique_of_no_collision {A X : Finset V} {a : V}
    (hn : ¬ Collision A) (ha : a ∈ A) (hX : X ⊆ A.erase a) : UniqueSums a X := by
  intro S T hS hT he
  by_contra hne
  exact hn ⟨a, ha, S, hS.trans hX, T, hT.trans hX, hne, he⟩

theorem no_overlap_of_no_collision {A X : Finset V} {a x : V} {s : ℕ}
    (hn : ¬ Collision A) (ha : a ∈ A) (hX : insert x X ⊆ A.erase a)
    (hs : TracksNat s a X) (hx : x ∉ X) : s &&& rot s (x-a).val = 0 :=
  ((unique_insert_nat_iff hs hx).mp (unique_of_no_collision hn ha hX)).2


end Mod390.Bits
end

-- Source: mod390-nopivot/Check390Diff.lean
section
/- Adapted from the modulo-110 proof in jacklarmer/open-math-agents, commit 3d78218a7eb718b84749c55e53b8e3080a82ba90 (Mod330OriginalH1.zip). -/

namespace Mod390.Differences

open Finset Bits


def Difference (a : V) (X : Finset V) (z : V) : Prop :=
  ∃ S ⊆ X, ∃ T ⊆ X, centeredSum a S - centeredSum a T = z

def TracksD (m : ℕ) (a : V) (X : Finset V) : Prop :=
  m < 2^390 ∧ ∀ z : V, m.testBit z.val = true ↔ Difference a X z

theorem testBit_rot (m : ℕ) (hm : m < 2^390) (d z : V) :
    (rot m d.val).testBit z.val = m.testBit (z-d).val := by
  let v := BitVec.ofNatLT m hm
  change (rot v.toNat d.val).testBit z.val = v.getLsbD (z-d).val
  rw [rot_toNat v d.val d.val_lt]
  exact rotate_at v d z

theorem rot_lt (m : ℕ) (hm : m < 2^390) (d : V) : rot m d.val < 2^390 := by
  let v := BitVec.ofNatLT m hm
  change rot v.toNat d.val < 2^390
  rw [rot_toNat v d.val d.val_lt]
  exact BitVec.isLt _

private theorem from_insert {a x : V} {X S : Finset V} (hx : x ∉ X)
    (hs : S ⊆ insert x X) : ∃ U ⊆ X,
      centeredSum a S = centeredSum a U ∨ centeredSum a S = (x-a) + centeredSum a U := by
  have h := mem_powerset.mpr hs
  rw [powerset_insert, mem_union, mem_image] at h
  rcases h with h | ⟨U, hu, rfl⟩
  · exact ⟨S, mem_powerset.mp h, Or.inl rfl⟩
  · have sub := mem_powerset.mp hu
    exact ⟨U, sub, Or.inr (sum_insert (fun h => hx (sub h)))⟩

theorem difference_insert {a x z : V} {X : Finset V} (hx : x ∉ X) :
    Difference a (insert x X) z ↔
      (Difference a X z ∨ Difference a X (z-(x-a))) ∨ Difference a X (z-(a-x)) := by
  constructor
  · rintro ⟨S, hS, T, hT, he⟩
    obtain ⟨U, hU, hsu⟩ := from_insert (a := a) hx hS
    obtain ⟨W, hW, htw⟩ := from_insert (a := a) hx hT
    rcases hsu with hs | hs <;> rcases htw with ht | ht
    · exact Or.inl (Or.inl ⟨U, hU, W, hW, by rw [← he, hs, ht]⟩)
    · exact Or.inr ⟨U, hU, W, hW, by rw [← he, hs, ht]; abel⟩
    · exact Or.inl (Or.inr ⟨U, hU, W, hW, by rw [← he, hs, ht]; abel⟩)
    · exact Or.inl (Or.inl ⟨U, hU, W, hW, by rw [← he, hs, ht]; abel⟩)
  · have hi (S : Finset V) (hS : S ⊆ X) :
        centeredSum a (insert x S) = (x-a) + centeredSum a S :=
      sum_insert (fun h => hx (hS h))
    rintro ((⟨S, hS, T, hT, he⟩ | ⟨S, hS, T, hT, he⟩) | ⟨S, hS, T, hT, he⟩)
    · exact ⟨S, hS.trans (subset_insert _ _), T, hT.trans (subset_insert _ _), he⟩
    · refine ⟨insert x S, insert_subset_insert _ hS, T, hT.trans (subset_insert _ _), ?_⟩
      rw [hi S hS]
      linear_combination he
    · refine ⟨S, hS.trans (subset_insert _ _), insert x T, insert_subset_insert _ hT, ?_⟩
      rw [hi T hT]
      linear_combination he

theorem tracksD_empty (a : V) : TracksD 1 a ∅ := by
  refine ⟨by decide, ?_⟩
  intro z
  simpa [Difference, centeredSum] using (tracksNat_empty a).2 z

theorem tracksD_insert {m : ℕ} {a x : V} {X : Finset V}
    (hm : TracksD m a X) (hx : x ∉ X) :
    TracksD (m ||| rot m (x-a).val ||| rot m (a-x).val) a (insert x X) := by
  refine ⟨Nat.or_lt_two_pow (Nat.or_lt_two_pow hm.1 (rot_lt m hm.1 _)) (rot_lt m hm.1 _), ?_⟩
  intro z
  simp only [Nat.testBit_or, Bool.or_eq_true, testBit_rot _ hm.1, hm.2]
  exact (difference_insert hx).symm

theorem differenceBit_false {m : ℕ} {A X : Finset V} {a b : V} (hn : ¬ Collision A)
    (ha : a ∈ A) (hX : insert b X ⊆ A.erase a) (hm : TracksD m a X) (hb : b ∉ X) :
    m.testBit (b-a).val = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨S, hS, T, hT, he⟩ := (hm.2 _).mp h
  have eqs : centeredSum a S = centeredSum a (insert b T) := by
    have hi : centeredSum a (insert b T) = (b-a) + centeredSum a T :=
      sum_insert (fun h => hb (hT h))
    rw [hi]
    linear_combination he
  have sets := unique_of_no_collision hn ha hX
    (hS.trans (subset_insert _ _)) (insert_subset_insert _ hT) eqs
  exact hb (hS (sets ▸ mem_insert_self b T))

/-- Test the globally indexed candidate bit removed by the rotated difference mask. -/
theorem candidateBit_false {m : ℕ} {A X : Finset V} {a b : V} (hn : ¬ Collision A)
    (ha : a ∈ A) (hX : insert b X ⊆ A.erase a) (hm : TracksD m a X) (hb : b ∉ X) :
    (rot m a.val).testBit b.val = false := by
  rw [testBit_rot m hm.1]
  exact differenceBit_false hn ha hX hm hb


end Mod390.Differences
end

-- Source: mod390-nopivot/Adj390.lean
section
namespace Mod390.Check

theorem adj_hit {x y : V} (h : (y-x).val.gcd 130 ≠ 1) :
    (adj x.val).testBit y.val = true := by
  have mask : ∀ z : Fin 390, z.val.gcd 130 ≠ 1 → compat.testBit z.val = true := by decide +kernel
  have small : compat < 2^390 := by decide +kernel
  change (Bits.rot compat x.val).testBit y.val = true
  rw [Differences.testBit_rot compat small x y]
  exact mask ⟨(y-x).val,(y-x).val_lt⟩ h

end Mod390.Check
end

-- Source: mod390-nopivot/Check390Basic.lean
section
namespace Mod390

theorem internalUnique_iff_noCollision {B : Finset V} :
    InternalUnique B ↔ ¬ Collision B := by
  constructor
  · rintro h ⟨a, ha, S, hS, T, hT, hne, heq⟩
    exact hne (h a ha S hS T hT heq)
  · intro h a ha S hS T hT heq
    by_contra hne
    exact h ⟨a, ha, S, hS, T, hT, hne, heq⟩

end Mod390
end

-- Source: mod390-nopivot/Check390Rows.lean
section
/- Adapted from the modulo-110 proof in jacklarmer/open-math-agents, commit 3d78218a7eb718b84749c55e53b8e3080a82ba90 (Mod330OriginalH1.zip). -/

namespace Mod390.Rows

open Finset Differences

def points (rs : List Check.Row) : Finset V :=
  (rs.map (fun r => (r.1 : V))).toFinset

def OK (rs : List Check.Row) : Prop :=
  (rs.map (fun r => (r.1 : V))).Nodup ∧
    ∀ r ∈ rs, r.1 < 390 ∧ TracksD r.2 (r.1 : V) ((points rs).erase (r.1 : V))

theorem row_mem {rs : List Check.Row} {r : Check.Row} (hr : r ∈ rs) :
    (r.1 : V) ∈ points rs :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)

theorem gap_val (x a : V) : Check.gap x.val a.val = (x-a).val := by
  have bound : a.val ≤ x.val + 390 := by have := a.val_lt; omega
  have h : ((x.val + 390 - a.val : ℕ) : V) = x-a := by
    rw [Nat.cast_sub bound, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [show ((390 : ℕ) : V) = 0 by decide, add_zero]
  rw [← h, ZMod.val_natCast]
  rfl

private theorem extend_sound {m : ℕ} {a x : V} {X : Finset V}
    (hs : TracksD m a X) (hx : x ∉ X) :
    TracksD (Check.extend m a.val x.val) a (insert x X) := by
  rw [Check.extend, gap_val, gap_val]
  exact tracksD_insert hs hx

private theorem fresh_sound {B : Finset V} {b : V} (hn : ¬ Collision B)
    (hb : b ∈ B) (rs : List Check.Row) {X : Finset V} {m : ℕ}
    (hm : TracksD m b X) (hX : X ⊆ B.erase b)
    (hnodup : (rs.map (fun r => (r.1 : V))).Nodup)
    (hr : ∀ r ∈ rs, r.1 < 390 ∧ (r.1 : V) ∈ B.erase b ∧ (r.1 : V) ∉ X) :
    ∃ k, Check.fresh b.val m rs = some k ∧ TracksD k b (X ∪ points rs) := by
  induction rs generalizing X m with
  | nil => exact ⟨m, rfl, by simpa [points] using hm⟩
  | cons r rs ih =>
    have hh := hr r (by simp)
    have hval : (r.1 : V).val = r.1 := ZMod.val_natCast_of_lt hh.1
    have hd := List.nodup_cons.mp hnodup
    have hin := insert_subset hh.2.1 hX
    have hbit := differenceBit_false hn hb hin hm hh.2.2
    have hext := extend_sound hm hh.2.2
    rw [← gap_val, hval] at hbit
    rw [hval] at hext
    obtain ⟨k, hk, htrack⟩ := ih hext hin hd.2 (by
      intro t ht
      have h := hr t (by simp [ht])
      refine ⟨h.1, h.2.1, ?_⟩
      simp only [mem_insert, not_or]
      exact ⟨fun e => hd.1 (List.mem_map.mpr ⟨t, ht, e⟩), h.2.2⟩)
    refine ⟨k, by simpa only [Check.fresh, hbit, Bool.false_eq_true, if_false] using hk, ?_⟩
    have heq : X ∪ points (r :: rs) = insert (r.1 : V) X ∪ points rs := by
      ext z
      simp [points, or_left_comm]
    rwa [heq]

/-- The implementation of a successful step tracks exactly the differences of the
enlarged point set. Internal uniqueness of the ambient set ensures success. -/
theorem next_sound {B : Finset V} {rs : List Check.Row} {b : V}
    (hU : Mod390.InternalUnique B) (hr : OK rs) (hsub : points rs ⊆ B)
    (hb : b ∈ B) (hf : b ∉ points rs) :
    ∃ ts, Check.next rs b.val = some ts ∧ OK ts ∧ points ts = insert b (points rs) := by
  have hn := internalUnique_iff_noCollision.mp hU
  obtain ⟨m, hm, ht⟩ := fresh_sound hn hb rs (tracksD_empty b)
    (empty_subset _) hr.1 (by
      intro r hrmem
      have ha := row_mem hrmem
      exact ⟨(hr.2 r hrmem).1, mem_erase.mpr ⟨fun e => hf (e ▸ ha), hsub ha⟩, notMem_empty _⟩)
  rw [empty_union] at ht
  let update (r : Check.Row) : Check.Row := (r.1, Check.extend r.2 r.1 b.val)
  let ts : List Check.Row := (b.val, m) :: rs.map update
  have hmap : ts.map (fun r => (r.1 : V)) = b :: rs.map (fun r => (r.1 : V)) := by
    simp [ts, update, List.map_map, Function.comp_def]
  have hpts : points ts = insert b (points rs) := by
    simp only [points, hmap, List.toFinset_cons]
  refine ⟨ts, ?_, ⟨?_, ?_⟩, hpts⟩
  · simp only [Check.next, hm]
    rfl
  · rw [hmap, List.nodup_cons]
    exact ⟨fun h => hf (List.mem_toFinset.mpr h), hr.1⟩
  · intro r hrt
    change r ∈ (b.val, m) :: rs.map update at hrt
    rcases List.mem_cons.mp hrt with hnew | hold
    · subst r
      exact ⟨b.val_lt, by simpa [hpts, hf] using ht⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hold
      obtain ⟨hbound, htrack⟩ := hr.2 q hq
      have hval := ZMod.val_natCast_of_lt hbound
      have hne : b ≠ (q.1 : V) := fun e => hf (e ▸ row_mem hq)
      have hext := extend_sound htrack (fun h => hf (mem_erase.mp h).2)
      rw [hval] at hext
      refine ⟨hbound, ?_⟩
      change TracksD (Check.extend q.2 q.1 b.val) (q.1 : V) ((points ts).erase (q.1 : V))
      rwa [hpts, erase_insert_of_ne hne]

end Mod390.Rows
end

-- Source: mod390-nopivot/Check390Base.lean
section
namespace Mod390.Rows

open Differences

theorem base_points (g : ℕ) : points (Check.base g) = ({0, (g : V)} : Finset V) := by
  simp [points, Check.base]

private theorem singleton_row (a x : V) :
    TracksD (Check.extend 1 a.val x.val) a {x} := by
  rw [Check.extend, gap_val, gap_val]
  exact tracksD_insert (tracksD_empty a) (Finset.notMem_empty x)

/-- Each seed row tracks differences of the singleton consisting of the other seed point. -/
theorem base_ok {g : ℕ} (hpos : 0 < g) (hlt : g < 390) : OK (Check.base g) := by
  have hv : (g : V).val = g := ZMod.val_natCast_of_lt hlt
  have hne : (g : V) ≠ 0 := by
    intro he
    rw [he, ZMod.val_zero] at hv
    omega
  refine ⟨by simp [Check.base, hne.symm], ?_⟩
  intro r hr
  simp only [Check.base, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · change 0 < 390 ∧ TracksD _ 0 ((points (Check.base g)).erase 0)
    rw [base_points]
    refine ⟨by decide, ?_⟩
    simpa [hv, hne, hne.symm] using singleton_row 0 (g : V)
  · change g < 390 ∧ TracksD _ (g : V) ((points (Check.base g)).erase (g : V))
    rw [base_points]
    refine ⟨hlt, ?_⟩
    simpa [hv, hne, hne.symm, Finset.erase_insert_of_ne] using singleton_row (g : V) 0


end Mod390.Rows
end

-- Source: mod390-nopivot/Check390Pools.lean
section
namespace Mod390.Pools

private theorem bit_le_log {m x : ℕ} (hm : m ≠ 0) (hx : m.testBit x = true) :
    x ≤ m.log2 := by
  apply (Nat.le_log2 hm).mpr
  exact le_of_not_gt (fun h => by simp [Nat.testBit_lt_two_pow h] at hx)

/-- The descending set-bit iterator enumerates every bit of a bounded mask. -/
theorem mem_members {m x k : ℕ} (hm : m < 2^k) (hbit : m.testBit x = true) :
    x ∈ Check.members k m := by
  induction k generalizing m with
  | zero =>
    have : m = 0 := by simpa using hm
    simp [this] at hbit
  | succ k ih =>
    have hne : m ≠ 0 := fun e => by simp [e] at hbit
    have hi := (Nat.log2_lt hne).mpr hm
    have hx := bit_le_log hne hbit
    rw [Check.members, if_neg hne, List.mem_cons]
    rcases lt_or_eq_of_le hx with hlt | heq
    · right
      apply ih
      · have hmod := Nat.mod_lt m (Nat.two_pow_pos m.log2)
        exact hmod.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      · simpa [Nat.testBit_mod_two_pow, hlt] using hbit
    · exact Or.inl heq

private theorem fold_or_false {α : Type*} (rows : List α) (f : α → ℕ) (j : ℕ)
    (h : ∀ r ∈ rows, (f r).testBit j = false) :
    (rows.foldl (fun m r => m ||| f r) 0).testBit j = false := by
  apply List.foldlRecOn (motive := fun m : ℕ => m.testBit j = false)
  · simp
  · intro m hm r hr
    simp only [Nat.testBit_or, hm, h r hr, Bool.false_or]

private theorem full_bit {y : ℕ} (hy : y < 390) : Check.full.testBit y = true :=
  (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true hy)

theorem forbidden_false {rs : List Check.Row} {y : ℕ}
    (h : ∀ r ∈ rs, (Check.rot r.2 r.1).testBit y = false) :
    (Check.forbidden rs).testBit y = false :=
  fold_or_false rs (fun r => Check.rot r.2 r.1) y h

theorem pool_bound_after (p b : ℕ) (rs : List Check.Row) (hp : p < 2^390) :
    Check.after p b rs < 2^390 :=
  Nat.lt_of_le_of_lt Nat.and_le_left hp

theorem initial_bound {g : ℕ} (hg : g < 390) : Check.initialPool g < 2^390 := by
  have bounded : ∀ i : Fin 390, Check.initialPool i.val < 2^390 := by decide +kernel
  exact bounded ⟨g, hg⟩

/-- The order cutoff and row exclusions retain larger, admissible candidates. -/
theorem after_hit {p b y : ℕ} (rs : List Check.Row) (hy : y < 390) (hby : b < y)
    (hp : p.testBit y = true) (hforb : ∀ r ∈ rs, (Check.rot r.2 r.1).testBit y = false) :
    (Check.after p b rs).testBit y = true := by
  simp only [Check.after, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or,
    Nat.testBit_two_pow_sub_one, full_bit hy, forbidden_false hforb, hp,
    decide_eq_false (show ¬ y < b + 1 by omega)]
  rfl

theorem initial_hit {g y : ℕ} (hy : y < 390)
    (hforb : ∀ r ∈ Check.base g, (Check.rot r.2 r.1).testBit y = false) :
    (Check.initialPool g).testBit y = true := by
  rw [Check.initialPool, Nat.testBit_xor, full_bit hy, forbidden_false hforb]
  rfl

end Mod390.Pools
end

-- Source: mod390-nopivot/Check390Ordered.lean
section
namespace Mod390.Ordered

/-- Extend a partial set by the least unused residue, leaving only larger residues. -/
theorem exists_next_by_val {A W : Finset (ZMod 390)} (hin : W ⊆ A)
    (hcard : W.card < A.card) :
    ∃ x ∈ A, x ∉ W ∧ insert x W ⊆ A ∧ (insert x W).card = W.card + 1 ∧
      ∀ y ∈ A, y ∉ insert x W → x.val < y.val := by
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (A \ W) ZMod.val
    (Finset.sdiff_nonempty_of_card_lt_card hcard)
  obtain ⟨hxA, hxW⟩ := Finset.mem_sdiff.mp hx
  refine ⟨x, hxA, hxW, Finset.insert_subset hxA hin, Finset.card_insert_of_notMem hxW, ?_⟩
  intro y hy hyout
  have hnot : y ∉ W := fun h => hyout (Finset.mem_insert_of_mem h)
  have hne : x.val ≠ y.val := fun h =>
    hyout ((ZMod.val_injective 390 h) ▸ Finset.mem_insert_self x W)
  exact lt_of_le_of_ne (hmin y (Finset.mem_sdiff.mpr ⟨hy, hnot⟩)) hne

end Mod390.Ordered
end

-- Source: mod390-nopivot/Check390Semantics.lean
section
namespace Mod390.Check

/-- For a valid extension, no old center can forbid the next point. -/
theorem forbidden_clear {B : Finset V} {rs : List Row} {y : V}
    (hU : Mod390.InternalUnique B) (hr : Rows.OK rs) (hsub : Rows.points rs ⊆ B)
    (hy : y ∈ B) (hf : y ∉ Rows.points rs) :
    ∀ r ∈ rs, (rot r.2 r.1).testBit y.val = false := by
  intro r h
  obtain ⟨hb, hm⟩ := hr.2 r h
  have ha := Rows.row_mem h
  have hya : y ≠ (r.1 : V) := fun e => hf (e ▸ ha)
  have hnew : insert y ((Rows.points rs).erase (r.1 : V)) ⊆ B.erase (r.1 : V) :=
    Finset.insert_subset (Finset.mem_erase.mpr ⟨hya, hy⟩) (Finset.erase_subset_erase _ hsub)
  have hrow := Differences.candidateBit_false (internalUnique_iff_noCollision.mp hU)
    (hsub ha) hnew hm (fun e => hf (Finset.mem_erase.mp e).2)
  have hval : (r.1 : V).val = r.1 := ZMod.val_natCast_of_lt hb
  simpa only [hval, show rot = Bits.rot from rfl] using hrow

/-- Along the path formed by repeatedly taking the least missing element of B,
every computed row tracks its center and every remaining point stays in the pool. -/
theorem covered_excludes {B : Finset V} (hcard : B.card = 9)
    (hU : Mod390.InternalUnique B) (hnu : Nonunit130Pairs B) :
    ∀ (n : ℕ) (rs : List Row) (pool : ℕ), Rows.OK rs → Rows.points rs ⊆ B →
      (Rows.points rs).card + n = 9 → pool < 2^390 →
      (∀ y ∈ B, y ∉ Rows.points rs → pool.testBit y.val = true) →
      covered n rs pool = true → False := by
  intro n
  induction n with
  | zero =>
    intro rs pool hr hsub _ _ _ hc
    contradiction
  | succ n ih =>
    intro rs pool hr hsub count hp choices hc
    have hlt : (Rows.points rs).card < B.card := by omega
    obtain ⟨b, hb, hnew, hsub', hcount', hleast⟩ := Ordered.exists_next_by_val hsub hlt
    have hchoice := Pools.mem_members hp (choices b hb hnew)
    obtain ⟨ts, hnext, hrows', hpts⟩ := Rows.next_sound hU hr hsub hb hnew
    change (members 390 pool).all _ = true at hc
    have hbranch := List.all_eq_true.mp hc b.val hchoice
    rw [hnext] at hbranch
    have hsubts : Rows.points ts ⊆ B := by simpa only [hpts] using hsub'
    apply ih ts (restrictedAfter pool b.val ts) hrows' hsubts
    · rw [hpts, hcount']
      omega
    · exact Nat.lt_of_le_of_lt Nat.and_le_left (Pools.pool_bound_after pool b.val ts hp)
    · intro y hy hf
      have fresh : y ∉ insert b (Rows.points rs) := by simpa only [hpts] using hf
      rw [restrictedAfter, Nat.testBit_and, Bool.and_eq_true]
      refine ⟨?_, adj_hit (hnu b hb y hy)⟩
      exact Pools.after_hit ts y.val_lt (hleast y hy fresh)
        (choices y hy (fun e => fresh (Finset.mem_insert_of_mem e)))
        (forbidden_clear hU hrows' hsubts hy hf)
    · exact hbranch

/-- If the exhaustive seven-point extension search returns true, a nine-set
containing the two seed points cannot have distinct centered sums at every anchor. -/
theorem verify_sound {g : ℕ} (hg : 0 < g) (hg' : g < 390) (hcheck : verify g = true)
    {B : Finset V} (hcard : B.card = 9) (h0 : 0 ∈ B) (hpiv : (g : V) ∈ B)
    (hU : InternalUnique B) (hnu : Nonunit130Pairs B) : False := by
  have hsub : Rows.points (base g) ⊆ B := by
    rw [Rows.base_points g]
    exact Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr hpiv)
  apply covered_excludes hcard hU hnu 7 (base g) (firstPool g) (Rows.base_ok hg hg') hsub _
    (Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_le_of_lt Nat.and_le_left (Pools.initial_bound hg'))) _ hcheck
  · have hne : (0 : V) ≠ (g : V) := by
      intro he
      have he' := congrArg ZMod.val he
      rw [ZMod.val_zero, ZMod.val_natCast_of_lt hg'] at he'
      omega
    simp [Rows.base_points, hne]
  · intro y hy hf
    have hinit := Pools.initial_hit y.val_lt (forbidden_clear hU (Rows.base_ok hg hg') hsub hy hf)
    have hu0 := adj_hit (hnu 0 h0 y hy)
    have hug := adj_hit (hnu (g : V) hpiv y hy)
    simp only [ZMod.val_zero] at hu0
    rw [ZMod.val_natCast_of_lt hg'] at hug
    simp [firstPool,Nat.testBit_and,hinit,hu0,hug]

end Mod390.Check
end

-- Source: mod390-desk/Affine390.lean
section
namespace Mod390

/- The affine transport and unit normalization adapt the public modulus-330 certificate
at jacklarmer/open-math-agents, commit 3d78218a7eb718b84749c55e53b8e3080a82ba90. -/

def affineEquiv (u : Vˣ) (t : V) : V ≃ V where
  toFun x := (u : V) * (x - t)
  invFun y := (↑u⁻¹ : V) * y + t
  left_inv x := by simp [← mul_assoc]
  right_inv y := by simp [← mul_assoc]

private theorem collision_map_of_difference (e : V ≃ V) (m : V)
    (he : ∀ x a, e x - e a = m * (x-a)) {A : Finset V} (h : Collision A) :
    Collision (A.map e.toEmbedding) := by
  obtain ⟨a,ha,S,hS,T,hT,hne,hs⟩ := h
  have center (X : Finset V) :
      centeredSum (e a) (X.map e.toEmbedding) = m * centeredSum a X := by
    simp only [centeredSum, Finset.sum_map, Equiv.coe_toEmbedding, he, Finset.mul_sum]
  refine ⟨e a, Finset.mem_map_of_mem _ ha, S.map e.toEmbedding, ?_,
    T.map e.toEmbedding, ?_, fun eq => hne (Finset.map_inj.mp eq), ?_⟩
  · simpa only [Finset.map_erase, Equiv.coe_toEmbedding] using
      (Finset.map_subset_map.mpr hS : S.map e.toEmbedding ⊆ (A.erase a).map e.toEmbedding)
  · simpa only [Finset.map_erase, Equiv.coe_toEmbedding] using
      (Finset.map_subset_map.mpr hT : T.map e.toEmbedding ⊆ (A.erase a).map e.toEmbedding)
  · rw [center, center, hs]

theorem collision_affine (u : Vˣ) (t : V) (A : Finset V) :
    Collision (A.map (affineEquiv u t).toEmbedding) ↔ Collision A := by
  let e := affineEquiv u t
  constructor
  · intro h
    have he (x a : V) : e.symm x - e.symm a = (↑u⁻¹ : V) * (x-a) := by
      change _ * x + t - (_ * a + t) = _; ring
    have back := collision_map_of_difference e.symm _ he h
    have restore : (A.map e.toEmbedding).map e.symm.toEmbedding = A := by
      ext x
      simp
    rwa [restore] at back
  · apply collision_map_of_difference e (u : V)
    intro x a
    change _ * (x-t) - _ * (a-t) = _; ring

private theorem gcd_of_val_mod (k n : ℕ) : (k % n).gcd n = k.gcd n :=
  Nat.ModEq.gcd_eq (show k % n ≡ k [MOD n] by simp [Nat.ModEq])

private theorem gcd_preserved (u : Vˣ) (z : V) : ((u : V)*z).val.gcd 390 = z.val.gcd 390 := by
  rw [ZMod.val_mul, gcd_of_val_mod]
  exact Nat.Coprime.gcd_mul_left_cancel z.val (ZMod.val_coe_unit_coprime u)

theorem unit_scale_gcd390 (z : V) : ∃ u : Vˣ, (u : V)*z = (z.val.gcd 390 : V) := by
  obtain ⟨d, hd, _, ⟨u, rfl⟩, hz⟩ := ZMod.eq_unit_mul_divisor z
  have hg : z.val.gcd 390 = d := by
    rw [hz, gcd_preserved, ZMod.val_natCast, gcd_of_val_mod, Nat.gcd_eq_left hd]
  refine ⟨u⁻¹, ?_⟩
  rw [hg, hz, ← mul_assoc]
  simp

end Mod390
end

-- Source: mod390-nopivot/NoPivotTransfer.lean
section
namespace Mod390.NoPivot

open Finset

def Compatible (A : Finset V) : Prop := ∀ x ∈ A, ∀ y ∈ A, (y-x).val.gcd 130 ≠ 1

private abbrev mod2 := ZMod.castHom (by decide : 2 ∣ 390) (ZMod 2)
private abbrev mod13 := ZMod.castHom (by decide : 13 ∣ 390) (ZMod 13)

private theorem generates_nonzero {K : Type*} [Ring K] [Nontrivial K] (f : V →+* K)
    (A : Finset V) (hg : AddSubgroup.closure (A : Set V) = ⊤) : ∃ x ∈ A, f x ≠ 0 := by
  by_contra! none
  have hk : AddSubgroup.closure (A : Set V) ≤ f.toAddMonoidHom.ker :=
    (AddSubgroup.closure_le _).mpr (fun x hx => none x hx)
  rw [hg] at hk
  have bad := hk (show (1 : V) ∈ (⊤ : AddSubgroup V) from trivial)
  change f 1 = 0 at bad
  simp at bad

private theorem cross_pair (A : Finset V) (h0 : 0 ∈ A)
    (hg : AddSubgroup.closure (A : Set V) = ⊤) :
    ∃ a ∈ A, ∃ b ∈ A, mod2 (b-a) ≠ 0 ∧ mod13 (b-a) ≠ 0 := by
  let _ : Nontrivial (ZMod 13) := ⟨⟨0,1,by decide⟩⟩
  obtain ⟨y,hy,hy2⟩ := generates_nonzero mod2 A hg
  obtain ⟨z,hz,hz13⟩ := generates_nonzero mod13 A hg
  by_cases hy13 : mod13 y = 0
  · by_cases hz2 : mod2 z = 0
    · refine ⟨y,hy,z,hz,?_,?_⟩
      · simpa [map_sub,hz2] using hy2
      · simpa [map_sub,hy13] using hz13
    · exact ⟨0,h0,z,hz,by simpa using hz2,by simpa using hz13⟩
  · exact ⟨0,h0,y,hy,by simpa using hy2,by simpa using hy13⟩

private theorem gcd130_scale (u : Vˣ) (x : V) :
    ((u : V)*x).val.gcd 130 = x.val.gcd 130 := by
  have reduce (k : ℕ) : (k%390).gcd 130 = k.gcd 130 := Nat.ModEq.gcd_eq
    (show (k%390) ≡ k [MOD 130] by simp only [Nat.ModEq, Nat.mod_mod_of_dvd _ (by decide : 130 ∣ 390)])
  rw [ZMod.val_mul, reduce]
  exact Nat.Coprime.gcd_mul_left_cancel x.val
    ((ZMod.val_coe_unit_coprime u).of_dvd_right (by decide : 130 ∣ 390))

private theorem pivot_values (z : V) (h2 : mod2 z ≠ 0) (h13 : mod13 z ≠ 0)
    (hc : z.val.gcd 130 ≠ 1) : z.val.gcd 390 ∈ ({5,15} : Finset ℕ) := by
  have check : ∀ i : Fin 390, i.val%2 ≠ 0 → i.val%13 ≠ 0 → i.val.gcd 130 ≠ 1 →
      i.val.gcd 390 ∈ ({5,15} : Finset ℕ) := by decide +kernel
  have nz {k : ℕ} [NeZero k] (hd : k ∣ 390) (h : ZMod.castHom hd (ZMod k) z ≠ 0) :
      z.val%k ≠ 0 := by
    intro hz
    apply h
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_iff_mod_eq_zero.mpr hz
  exact check ⟨z.val,z.val_lt⟩ (nz _ h2) (nz _ h13) hc

/-- A generating nine-set containing zero with every pair difference nonunit
modulo 130 normalizes to one of two affine pivot classes in Z/390. -/
theorem collision_of_two_pivots
    (checked : ∀ g ∈ ({5,15} : Finset ℕ), ∀ B : Finset V, B.card=9 →
      0∈B → (g : V)∈B → Compatible B → Collision B)
    (A : Finset V) (hc : A.card=9) (h0 : 0∈A)
    (hg : AddSubgroup.closure (A : Set V) = ⊤) (hA : Compatible A) : Collision A := by
  obtain ⟨a,ha,b,hb,h2,h13⟩ := cross_pair A h0 hg
  have hp := pivot_values (b-a) h2 h13 (hA a ha b hb)
  obtain ⟨u,hu⟩ := unit_scale_gcd390 (b-a)
  let e := affineEquiv u a
  apply (collision_affine u a A).mp
  apply checked ((b-a).val.gcd 390) hp (A.map e.toEmbedding) (by simpa using hc)
  · exact mem_map.mpr ⟨a,ha,by change (u:V)*(a-a)=0; simp⟩
  · exact mem_map.mpr ⟨b,hb,hu⟩
  · intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hj
    change ((u:V)*(z-a)-(u:V)*(x-a)).val.gcd 130 ≠ 1
    have eq : (u:V)*(z-a)-(u:V)*(x-a) = (u:V)*(z-x) := by ring
    rw [eq, gcd130_scale]
    exact hA x hx z hz

end Mod390.NoPivot
end

-- Source: mod390-nopivot/ThirdPoint390.lean
section
namespace Mod390.NoPivot

/-- The three possible representatives for the third residue after the pivot is fixed. -/
def ThirdSeed (g : ℕ) (b : V) : Prop :=
  (g = 5 ∧ b ∈ ({96, 226, 356} : Finset V)) ∨
  (g = 15 ∧ b ∈ ({106, 236, 366} : Finset V))

private def pivotUnit (i : Fin 4) : Vˣ :=
  match i with
  | 0 => 1
  | 1 => ZMod.unitOfCoprime 79 (by decide)
  | 2 => ZMod.unitOfCoprime 157 (by decide)
  | 3 => ZMod.unitOfCoprime 313 (by decide)

private theorem pivotUnit_fix {g : ℕ} (hg : g ∈ ({5, 15} : Finset ℕ)) (i : Fin 4) :
    (pivotUnit i : V) * (g : V) = (g : V) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl <;> fin_cases i <;> decide

private theorem third_orbit {g : ℕ} (hg : g ∈ ({5, 15} : Finset ℕ)) :
    ∀ z : V, z.val % 5 ≠ 0 → z.val.gcd 130 ≠ 1 → (z - (g : V)).val.gcd 130 ≠ 1 →
      ∃ i : Fin 4, ThirdSeed g ((pivotUnit i : V) * z) ∨
        ThirdSeed g ((pivotUnit i : V) * ((g : V) - z)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl <;> unfold ThirdSeed <;> decide +kernel

/-- Multiplication by a unit fixes the normalized pivot. Composing with reflection
in the midpoint exchanges the two pivot residues and gives the other orientation. -/
theorem normalize_third_point {g : ℕ} (hg : g ∈ ({5, 15} : Finset ℕ))
    {B : Finset V} (h0 : 0 ∈ B) (hp : (g : V) ∈ B) (compatible : Compatible B)
    {z : V} (hz : z ∈ B) (h5 : z.val % 5 ≠ 0) :
    ∃ (u : Vˣ) (t b : V), ThirdSeed g b ∧
      0 ∈ B.map (affineEquiv u t).toEmbedding ∧
      (g : V) ∈ B.map (affineEquiv u t).toEmbedding ∧
      b ∈ B.map (affineEquiv u t).toEmbedding := by
  have hc : z.val.gcd 130 ≠ 1 := by simpa using compatible 0 h0 z hz
  obtain ⟨i, hi | hi⟩ := third_orbit hg z h5 hc (compatible _ hp z hz)
  · let u := pivotUnit i
    refine ⟨u, 0, (u : V) * z, hi, ?_, ?_, ?_⟩
    · exact Finset.mem_map.mpr ⟨0, h0, by simp [affineEquiv]⟩
    · exact Finset.mem_map.mpr ⟨g, hp, by simpa [affineEquiv, u] using pivotUnit_fix hg i⟩
    · exact Finset.mem_map.mpr ⟨z, hz, by simp [affineEquiv]⟩
  · let u := pivotUnit i
    refine ⟨-u, g, (u : V) * ((g : V) - z), hi, ?_, ?_, ?_⟩
    · exact Finset.mem_map.mpr ⟨g, hp, by simp [affineEquiv]⟩
    · exact Finset.mem_map.mpr ⟨0, h0, by simpa [affineEquiv, u] using pivotUnit_fix hg i⟩
    · refine Finset.mem_map.mpr ⟨z, hz, ?_⟩
      change (-u : Vˣ).val * (z - (g : V)) = (u : V) * ((g : V) - z)
      rw [Units.val_neg]
      ring

end Mod390.NoPivot
end

-- Source: mod390-nopivot/Triple390Sound.lean
section
namespace Mod390.Check.Triples

theorem verify_sound {g : ℕ} {b : V} (seed : NoPivot.ThirdSeed g b)
    (closed : verifyTriple g b.val = true) {B : Finset V} (hc : B.card = 9)
    (h0 : 0 ∈ B) (hg : (g : V) ∈ B) (hb : b ∈ B) (hu : InternalUnique B)
    (hp : Nonunit130Pairs B) : False := by
  have bounds : 0 < g ∧ g < 390 ∧ b ∉ Rows.points (base g) ∧
      (insert b (Rows.points (base g))).card + 6 = 9 := by
    rcases seed with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> simp only [Finset.mem_insert,Finset.mem_singleton] at h <;>
      rcases h with rfl | rfl | rfl <;> decide +kernel
  obtain ⟨gpos,glt,fresh,size⟩ := bounds
  have baseSub : Rows.points (base g) ⊆ B := by
    rw [Rows.base_points]
    exact Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr hg)
  obtain ⟨rs,hnext,hr,pts⟩ := Rows.next_sound hu (Rows.base_ok gpos glt) baseSub hb fresh
  have eq : rows g b.val = rs := by simp only [rows,hnext,Option.getD_some]
  rw [← eq] at hr pts
  have incl : Rows.points (rows g b.val) ⊆ B := by rw [pts]; exact Finset.insert_subset hb baseSub
  apply covered_excludes hc hu hp 6 (rows g b.val) (pool g b.val) hr incl (by rw [pts]; exact size) _ _ closed
  · unfold pool
    repeat' apply Nat.lt_of_le_of_lt Nat.and_le_left
    decide +kernel
  · intro y hy hf
    have hfor := Pools.forbidden_false (forbidden_clear hu hr incl hy hf)
    have hfull : full.testBit y.val = true :=
      (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true y.val_lt)
    have a0 := adj_hit (hp 0 h0 y hy)
    have ag := adj_hit (hp (g : V) hg y hy)
    have ab := adj_hit (hp b hb y hy)
    simp only [ZMod.val_zero] at a0
    rw [ZMod.val_natCast_of_lt glt] at ag
    simp only [pool, Nat.testBit_and, Nat.testBit_xor, hfull, a0, ag, ab, hfor]
    rfl

end Mod390.Check.Triples
end

-- Source: mod390-nopivot/triple_certificate/Tri5_96_0of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_96_382 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_382 : first 5 96 382 = true := by
  apply first_of_domain (ys := ys5_96_382) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_290 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 300]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_290 : first 5 96 290 = true := by
  apply first_of_domain (ys := ys5_96_290) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_220 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270, 260, 252, 250, 240, 230, 226]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_220 : first 5 96 220 = true := by
  apply first_of_domain (ys := ys5_96_220) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_130 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278, 252, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150, 148, 140]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_130 : first 5 96 130 = true := by
  apply first_of_domain (ys := ys5_96_130) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_30 : List Nat := [382, 380, 356, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 90, 80, 70, 50, 44, 40]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_30 : first 5 96 30 = true := by
  apply first_of_domain (ys := ys5_96_30) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_96_1of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_96_380 : List Nat := [382]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_380 : first 5 96 380 = true := by
  apply first_of_domain (ys := ys5_96_380) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_280 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 300, 290]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_280 : first 5 96 280 = true := by
  apply first_of_domain (ys := ys5_96_280) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_210 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_210 : first 5 96 210 = true := by
  apply first_of_domain (ys := ys5_96_210) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_122 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 300, 290, 280, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160, 150, 140, 135, 130]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_122 : first 5 96 122 = true := by
  apply first_of_domain (ys := ys5_96_122) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_20 : List Nat := [382, 360, 356, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 90, 80, 70, 60, 50, 44, 30]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_20 : first 5 96 20 = true := by
  apply first_of_domain (ys := ys5_96_20) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_96_2of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_96_370 : List Nat := [382, 380]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_370 : first 5 96 370 = true := by
  apply first_of_domain (ys := ys5_96_370) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_278 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 300, 290, 280]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_278 : first 5 96 278 = true := by
  apply first_of_domain (ys := ys5_96_278) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_200 : List Nat := [380, 370, 360, 356, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_200 : first 5 96 200 = true := by
  apply first_of_domain (ys := ys5_96_200) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_120 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 300, 290, 278, 260, 252, 250, 230, 226, 220, 210, 200, 190, 180, 170, 160, 150, 148, 140, 135, 130, 122]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_120 : first 5 96 120 = true := by
  apply first_of_domain (ys := ys5_96_120) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_18 : List Nat := [380, 370, 360, 356, 350, 340, 320, 310, 300, 290, 280, 278, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 180, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 90, 80, 70, 60, 50, 44, 40, 30, 20]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_18 : first 5 96 18 = true := by
  apply first_of_domain (ys := ys5_96_18) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_96_3of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_96_360 : List Nat := [382, 380, 370]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_360 : first 5 96 360 = true := by
  apply first_of_domain (ys := ys5_96_360) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_270 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_270 : first 5 96 270 = true := by
  apply first_of_domain (ys := ys5_96_270) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_190 : List Nat := [382, 370, 360, 356, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_190 : first 5 96 190 = true := by
  apply first_of_domain (ys := ys5_96_190) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_110 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 300, 278, 270, 265, 260, 252, 250, 240, 230, 226, 210, 200, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_110 : first 5 96 110 = true := by
  apply first_of_domain (ys := ys5_96_110) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_96_4of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_96_356 : List Nat := [382, 380, 370, 360]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_356 : first 5 96 356 = true := by
  apply first_of_domain (ys := ys5_96_356) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_265 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_265 : first 5 96 265 = true := by
  apply first_of_domain (ys := ys5_96_265) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_180 : List Nat := [382, 380, 370, 356, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 200, 190]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_180 : first 5 96 180 = true := by
  apply first_of_domain (ys := ys5_96_180) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_100 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_100 : first 5 96 100 = true := by
  apply first_of_domain (ys := ys5_96_100) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_96_5of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_96_351 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_351 : first 5 96 351 = true := by
  apply first_of_domain (ys := ys5_96_351) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_260 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_260 : first 5 96 260 = true := by
  apply first_of_domain (ys := ys5_96_260) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_174 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 300, 290, 280, 278, 250, 240, 230, 220, 210, 200, 190, 180]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_174 : first 5 96 174 = true := by
  apply first_of_domain (ys := ys5_96_174) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_90 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 290, 280, 278, 270, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_90 : first 5 96 90 = true := by
  apply first_of_domain (ys := ys5_96_90) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_96_6of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_96_350 : List Nat := [382, 380, 370, 360, 356]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_350 : first 5 96 350 = true := by
  apply first_of_domain (ys := ys5_96_350) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_252 : List Nat := [382, 380, 370, 360, 356, 350, 340, 320, 310, 300, 290, 280, 278, 260]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_252 : first 5 96 252 = true := by
  apply first_of_domain (ys := ys5_96_252) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_170 : List Nat := [382, 380, 370, 360, 356, 350, 330, 320, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 226, 210, 200, 190, 180, 174]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_170 : first 5 96 170 = true := by
  apply first_of_domain (ys := ys5_96_170) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_80 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 180, 174, 170, 150, 148, 140, 135, 130, 122, 120, 110, 100, 90]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_80 : first 5 96 80 = true := by
  apply first_of_domain (ys := ys5_96_80) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_96_7of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_96_340 : List Nat := [382, 380, 370, 360, 356, 350]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_340 : first 5 96 340 = true := by
  apply first_of_domain (ys := ys5_96_340) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_250 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270, 265, 260, 252]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_250 : first 5 96 250 = true := by
  apply first_of_domain (ys := ys5_96_250) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_160 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250, 226, 220, 210, 200, 190, 180, 174, 170]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_160 : first 5 96 160 = true := by
  apply first_of_domain (ys := ys5_96_160) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_70 : List Nat := [382, 380, 370, 360, 356, 350, 340, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160, 150, 148, 130, 120, 110, 100, 90, 80]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_70 : first 5 96 70 = true := by
  apply first_of_domain (ys := ys5_96_70) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_96_8of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_96_330 : List Nat := [382, 380, 370, 360, 356, 350, 340]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_330 : first 5 96 330 = true := by
  apply first_of_domain (ys := ys5_96_330) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_240 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_240 : first 5 96 240 = true := by
  apply first_of_domain (ys := ys5_96_240) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_150 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 290, 280, 278, 270, 265, 260, 252, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_150 : first 5 96 150 = true := by
  apply first_of_domain (ys := ys5_96_150) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_60 : List Nat := [382, 380, 370, 360, 356, 350, 320, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 110, 100, 90, 80, 70]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_60 : first 5 96 60 = true := by
  apply first_of_domain (ys := ys5_96_60) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_96_9of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_96_320 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_320 : first 5 96 320 = true := by
  apply first_of_domain (ys := ys5_96_320) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_230 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_230 : first 5 96 230 = true := by
  apply first_of_domain (ys := ys5_96_230) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_148 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270, 265, 260, 250, 240, 230, 226, 220, 210, 190, 180, 174, 170, 160, 150]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_148 : first 5 96 148 = true := by
  apply first_of_domain (ys := ys5_96_148) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_50 : List Nat := [382, 380, 370, 360, 356, 330, 320, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 90, 80, 70, 60]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_50 : first 5 96 50 = true := by
  apply first_of_domain (ys := ys5_96_50) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_96_10of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_96_310 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_310 : first 5 96 310 = true := by
  apply first_of_domain (ys := ys5_96_310) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_226 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278, 252, 250, 240, 230]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_226 : first 5 96 226 = true := by
  apply first_of_domain (ys := ys5_96_226) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_140 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 278, 270, 252, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_140 : first 5 96 140 = true := by
  apply first_of_domain (ys := ys5_96_140) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_44 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278, 252, 240, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160, 150, 122, 120, 110, 100, 90, 80, 70, 60, 50]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_44 : first 5 96 44 = true := by
  apply first_of_domain (ys := ys5_96_44) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_96_11of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_96_300 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_300 : first 5 96 300 = true := by
  apply first_of_domain (ys := ys5_96_300) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_221 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_221 : first 5 96 221 = true := by
  apply first_of_domain (ys := ys5_96_221) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_135 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278, 252, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_135 : first 5 96 135 = true := by
  apply first_of_domain (ys := ys5_96_135) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_96_40 : List Nat := [382, 380, 370, 356, 340, 330, 320, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 90, 70, 60, 50, 44]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_96_40 : first 5 96 40 = true := by
  apply first_of_domain (ys := ys5_96_40) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_226_0of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_226_382 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_382 : first 5 226 382 = true := by
  apply first_of_domain (ys := ys5_226_382) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_300 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 304]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_300 : first 5 226 300 = true := by
  apply first_of_domain (ys := ys5_226_300) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_210 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 220]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_210 : first 5 226 210 = true := by
  apply first_of_domain (ys := ys5_226_210) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_120 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 304, 300, 290, 278, 260, 252, 250, 230, 220, 210, 200, 190, 180, 170, 160, 150, 148, 140, 135, 130, 122]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_120 : first 5 226 120 = true := by
  apply first_of_domain (ys := ys5_226_120) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_30 : List Nat := [382, 380, 356, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 96, 90, 80, 70, 50, 44, 40]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_30 : first 5 226 30 = true := by
  apply first_of_domain (ys := ys5_226_30) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_226_1of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_226_380 : List Nat := [382]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_380 : first 5 226 380 = true := by
  apply first_of_domain (ys := ys5_226_380) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_290 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 304, 300]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_290 : first 5 226 290 = true := by
  apply first_of_domain (ys := ys5_226_290) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_200 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 250, 240, 230, 220, 210]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_200 : first 5 226 200 = true := by
  apply first_of_domain (ys := ys5_226_200) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_110 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 304, 300, 278, 270, 265, 260, 252, 250, 240, 230, 210, 200, 190, 180, 170, 160, 150, 148, 140, 135, 130, 122, 120]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_110 : first 5 226 110 = true := by
  apply first_of_domain (ys := ys5_226_110) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_20 : List Nat := [382, 360, 356, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 96, 90, 80, 70, 60, 50, 44, 30]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_20 : first 5 226 20 = true := by
  apply first_of_domain (ys := ys5_226_20) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_226_2of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_226_370 : List Nat := [382, 380]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_370 : first 5 226 370 = true := by
  apply first_of_domain (ys := ys5_226_370) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_280 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 304, 300, 290]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_280 : first 5 226 280 = true := by
  apply first_of_domain (ys := ys5_226_280) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_190 : List Nat := [382, 370, 360, 356, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 220]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_190 : first 5 226 190 = true := by
  apply first_of_domain (ys := ys5_226_190) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_100 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 304, 280, 278, 270, 265, 260, 252, 250, 240, 230, 220, 210, 190, 180, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_100 : first 5 226 100 = true := by
  apply first_of_domain (ys := ys5_226_100) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_18 : List Nat := [380, 370, 360, 356, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 260, 252, 250, 240, 230, 220, 210, 190, 180, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 96, 90, 80, 70, 60, 50, 40, 30, 20]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_18 : first 5 226 18 = true := by
  apply first_of_domain (ys := ys5_226_18) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_226_3of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_226_360 : List Nat := [382, 380, 370]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_360 : first 5 226 360 = true := by
  apply first_of_domain (ys := ys5_226_360) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_278 : List Nat := [382, 380, 370, 360, 356, 350, 340, 320, 310, 304, 300, 290, 280]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_278 : first 5 226 278 = true := by
  apply first_of_domain (ys := ys5_226_278) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_180 : List Nat := [382, 380, 370, 356, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 200, 190]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_180 : first 5 226 180 = true := by
  apply first_of_domain (ys := ys5_226_180) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_96 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278, 252, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150, 148, 122, 120, 110, 100]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_96 : first 5 226 96 = true := by
  apply first_of_domain (ys := ys5_226_96) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_226_4of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_226_356 : List Nat := [382, 380, 370, 360]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_356 : first 5 226 356 = true := by
  apply first_of_domain (ys := ys5_226_356) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_270 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_270 : first 5 226 270 = true := by
  apply first_of_domain (ys := ys5_226_270) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_170 : List Nat := [382, 380, 370, 360, 356, 350, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 210, 200, 190, 180]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_170 : first 5 226 170 = true := by
  apply first_of_domain (ys := ys5_226_170) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_91 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_91 : first 5 226 91 = true := by
  apply first_of_domain (ys := ys5_226_91) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_226_5of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_226_351 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_351 : first 5 226 351 = true := by
  apply first_of_domain (ys := ys5_226_351) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_265 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_265 : first 5 226 265 = true := by
  apply first_of_domain (ys := ys5_226_265) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_160 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 220, 210, 200, 190, 180, 170]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_160 : first 5 226 160 = true := by
  apply first_of_domain (ys := ys5_226_160) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_90 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 304, 290, 280, 278, 270, 260, 252, 250, 240, 230, 220, 210, 200, 190, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 96]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_90 : first 5 226 90 = true := by
  apply first_of_domain (ys := ys5_226_90) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_226_6of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_226_350 : List Nat := [382, 380, 370, 360, 356]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_350 : first 5 226 350 = true := by
  apply first_of_domain (ys := ys5_226_350) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_260 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_260 : first 5 226 260 = true := by
  apply first_of_domain (ys := ys5_226_260) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_150 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 304, 290, 280, 278, 270, 265, 260, 252, 230, 220, 210, 200, 190, 180, 170, 160]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_150 : first 5 226 150 = true := by
  apply first_of_domain (ys := ys5_226_150) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_80 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 220, 210, 200, 190, 180, 170, 150, 148, 140, 135, 130, 122, 120, 110, 100, 96, 90]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_80 : first 5 226 80 = true := by
  apply first_of_domain (ys := ys5_226_80) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_226_7of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_226_340 : List Nat := [382, 380, 370, 360, 356, 350]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_340 : first 5 226 340 = true := by
  apply first_of_domain (ys := ys5_226_340) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_252 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 304, 300, 290, 280, 270, 265, 260]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_252 : first 5 226 252 = true := by
  apply first_of_domain (ys := ys5_226_252) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_148 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270, 265, 260, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_148 : first 5 226 148 = true := by
  apply first_of_domain (ys := ys5_226_148) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_70 : List Nat := [380, 370, 360, 356, 350, 340, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150, 148, 130, 122, 120, 110, 100, 96, 90, 80]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_70 : first 5 226 70 = true := by
  apply first_of_domain (ys := ys5_226_70) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_226_8of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_226_330 : List Nat := [382, 380, 370, 360, 356, 350, 340]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_330 : first 5 226 330 = true := by
  apply first_of_domain (ys := ys5_226_330) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_250 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270, 265, 260, 252]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_250 : first 5 226 250 = true := by
  apply first_of_domain (ys := ys5_226_250) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_140 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 278, 270, 252, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_140 : first 5 226 140 = true := by
  apply first_of_domain (ys := ys5_226_140) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_60 : List Nat := [382, 380, 370, 360, 356, 350, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150, 148, 140, 135, 130, 122, 110, 100, 96, 90, 80, 70]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_60 : first 5 226 60 = true := by
  apply first_of_domain (ys := ys5_226_60) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_226_9of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_226_320 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_320 : first 5 226 320 = true := by
  apply first_of_domain (ys := ys5_226_320) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_240 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_240 : first 5 226 240 = true := by
  apply first_of_domain (ys := ys5_226_240) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_135 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278, 252, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_135 : first 5 226 135 = true := by
  apply first_of_domain (ys := ys5_226_135) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_50 : List Nat := [382, 380, 370, 360, 356, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 96, 90, 80, 70, 60]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_50 : first 5 226 50 = true := by
  apply first_of_domain (ys := ys5_226_50) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_226_10of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_226_310 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_310 : first 5 226 310 = true := by
  apply first_of_domain (ys := ys5_226_310) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_230 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_230 : first 5 226 230 = true := by
  apply first_of_domain (ys := ys5_226_230) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_130 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278, 252, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150, 148, 140]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_130 : first 5 226 130 = true := by
  apply first_of_domain (ys := ys5_226_130) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_44 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150, 148, 122, 110, 100, 96, 90, 80, 70, 60, 50]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_44 : first 5 226 44 = true := by
  apply first_of_domain (ys := ys5_226_44) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_226_11of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_226_304 : List Nat := [380, 370, 360, 356, 350, 340, 330, 320, 310]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_304 : first 5 226 304 = true := by
  apply first_of_domain (ys := ys5_226_304) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_220 : List Nat := [382, 380, 370, 360, 356, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 260, 252, 250, 240, 230]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_220 : first 5 226 220 = true := by
  apply first_of_domain (ys := ys5_226_220) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_122 : List Nat := [382, 380, 370, 360, 356, 350, 340, 320, 310, 304, 300, 290, 280, 270, 265, 260, 252, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150, 148, 130]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_122 : first 5 226 122 = true := by
  apply first_of_domain (ys := ys5_226_122) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_226_40 : List Nat := [382, 380, 370, 356, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 96, 90, 70, 60, 50, 44]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_226_40 : first 5 226 40 = true := by
  apply first_of_domain (ys := ys5_226_40) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_356_0of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_356_382 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_382 : first 5 356 382 = true := by
  apply first_of_domain (ys := ys5_356_382) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_280 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 300, 290]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_280 : first 5 356 280 = true := by
  apply first_of_domain (ys := ys5_356_280) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_210 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_210 : first 5 356 210 = true := by
  apply first_of_domain (ys := ys5_356_210) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_122 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 300, 290, 280, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_122 : first 5 356 122 = true := by
  apply first_of_domain (ys := ys5_356_122) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_30 : List Nat := [382, 380, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 96, 90, 80, 70, 50, 40]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_30 : first 5 356 30 = true := by
  apply first_of_domain (ys := ys5_356_30) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_356_1of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_356_380 : List Nat := [382]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_380 : first 5 356 380 = true := by
  apply first_of_domain (ys := ys5_356_380) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_278 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 300, 290, 280]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_278 : first 5 356 278 = true := by
  apply first_of_domain (ys := ys5_356_278) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_200 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_200 : first 5 356 200 = true := by
  apply first_of_domain (ys := ys5_356_200) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_120 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 278, 260, 252, 250, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_120 : first 5 356 120 = true := by
  apply first_of_domain (ys := ys5_356_120) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_20 : List Nat := [382, 360, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 96, 90, 80, 70, 60, 50, 30]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_20 : first 5 356 20 = true := by
  apply first_of_domain (ys := ys5_356_20) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_356_2of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_356_370 : List Nat := [382, 380]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_370 : first 5 356 370 = true := by
  apply first_of_domain (ys := ys5_356_370) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_270 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_270 : first 5 356 270 = true := by
  apply first_of_domain (ys := ys5_356_270) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_190 : List Nat := [382, 370, 360, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_190 : first 5 356 190 = true := by
  apply first_of_domain (ys := ys5_356_190) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_110 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 300, 278, 270, 265, 260, 252, 250, 240, 230, 226, 210, 200, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_110 : first 5 356 110 = true := by
  apply first_of_domain (ys := ys5_356_110) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_18 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 96, 90, 80, 60, 50, 40, 30, 20]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_18 : first 5 356 18 = true := by
  apply first_of_domain (ys := ys5_356_18) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_356_3of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_356_360 : List Nat := [382, 380, 370]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_360 : first 5 356 360 = true := by
  apply first_of_domain (ys := ys5_356_360) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_265 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_265 : first 5 356 265 = true := by
  apply first_of_domain (ys := ys5_356_265) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_180 : List Nat := [382, 380, 370, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 200, 190]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_180 : first 5 356 180 = true := by
  apply first_of_domain (ys := ys5_356_180) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_100 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_100 : first 5 356 100 = true := by
  apply first_of_domain (ys := ys5_356_100) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_356_4of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_356_350 : List Nat := [382, 380, 370, 360]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_350 : first 5 356 350 = true := by
  apply first_of_domain (ys := ys5_356_350) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_260 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_260 : first 5 356 260 = true := by
  apply first_of_domain (ys := ys5_356_260) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_174 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 252, 240, 230, 220, 210, 200, 190, 180]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_174 : first 5 356 174 = true := by
  apply first_of_domain (ys := ys5_356_174) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_96 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278, 252, 250, 240, 230, 220, 210, 200, 190, 180, 174, 170, 160, 150, 148, 122, 120, 110, 100]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_96 : first 5 356 96 = true := by
  apply first_of_domain (ys := ys5_356_96) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_356_5of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_356_340 : List Nat := [382, 380, 370, 360, 350]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_340 : first 5 356 340 = true := by
  apply first_of_domain (ys := ys5_356_340) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_252 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_252 : first 5 356 252 = true := by
  apply first_of_domain (ys := ys5_356_252) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_170 : List Nat := [382, 380, 370, 360, 350, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 226, 210, 200, 190, 180, 174]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_170 : first 5 356 170 = true := by
  apply first_of_domain (ys := ys5_356_170) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_91 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_91 : first 5 356 91 = true := by
  apply first_of_domain (ys := ys5_356_91) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_356_6of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_356_330 : List Nat := [380, 370, 360, 350, 340]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_330 : first 5 356 330 = true := by
  apply first_of_domain (ys := ys5_356_330) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_250 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_250 : first 5 356 250 = true := by
  apply first_of_domain (ys := ys5_356_250) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_160 : List Nat := [382, 380, 370, 360, 350, 340, 330, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 226, 220, 210, 200, 190, 180, 174, 170]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_160 : first 5 356 160 = true := by
  apply first_of_domain (ys := ys5_356_160) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_90 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 290, 280, 278, 270, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 96]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_90 : first 5 356 90 = true := by
  apply first_of_domain (ys := ys5_356_90) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_356_7of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_356_320 : List Nat := [382, 380, 370, 360, 350, 340, 330]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_320 : first 5 356 320 = true := by
  apply first_of_domain (ys := ys5_356_320) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_240 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_240 : first 5 356 240 = true := by
  apply first_of_domain (ys := ys5_356_240) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_150 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 290, 280, 278, 270, 265, 260, 252, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_150 : first 5 356 150 = true := by
  apply first_of_domain (ys := ys5_356_150) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_80 : List Nat := [382, 380, 370, 360, 350, 340, 330, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 180, 174, 170, 150, 148, 140, 135, 130, 122, 120, 110, 100, 96, 90]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_80 : first 5 356 80 = true := by
  apply first_of_domain (ys := ys5_356_80) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_356_8of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_356_310 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_310 : first 5 356 310 = true := by
  apply first_of_domain (ys := ys5_356_310) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_230 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_230 : first 5 356 230 = true := by
  apply first_of_domain (ys := ys5_356_230) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_148 : List Nat := [382, 380, 370, 360, 350, 340, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 250, 240, 230, 226, 220, 210, 200, 190, 180, 170, 160, 150]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_148 : first 5 356 148 = true := by
  apply first_of_domain (ys := ys5_356_148) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_70 : List Nat := [382, 380, 370, 360, 350, 340, 310, 304, 300, 290, 280, 278, 270, 265, 260, 250, 240, 230, 226, 220, 210, 200, 190, 180, 170, 160, 150, 148, 130, 122, 120, 110, 100, 96, 90, 80]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_70 : first 5 356 70 = true := by
  apply first_of_domain (ys := ys5_356_70) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_356_9of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_356_304 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_304 : first 5 356 304 = true := by
  apply first_of_domain (ys := ys5_356_304) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_226 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 252, 250, 240, 230]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_226 : first 5 356 226 = true := by
  apply first_of_domain (ys := ys5_356_226) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_140 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 278, 270, 252, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_140 : first 5 356 140 = true := by
  apply first_of_domain (ys := ys5_356_140) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_60 : List Nat := [382, 380, 370, 360, 350, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 110, 100, 96, 90, 80, 70]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_60 : first 5 356 60 = true := by
  apply first_of_domain (ys := ys5_356_60) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_356_10of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_356_300 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_300 : first 5 356 300 = true := by
  apply first_of_domain (ys := ys5_356_300) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_221 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_221 : first 5 356 221 = true := by
  apply first_of_domain (ys := ys5_356_221) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_135 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278, 252, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_135 : first 5 356 135 = true := by
  apply first_of_domain (ys := ys5_356_135) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_50 : List Nat := [382, 380, 370, 360, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 96, 90, 80, 70, 60]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_50 : first 5 356 50 = true := by
  apply first_of_domain (ys := ys5_356_50) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri5_356_11of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys5_356_290 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 300]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_290 : first 5 356 290 = true := by
  apply first_of_domain (ys := ys5_356_290) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_220 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270, 260, 252, 250, 240, 230, 226]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_220 : first 5 356 220 = true := by
  apply first_of_domain (ys := ys5_356_220) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_130 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 280, 278, 252, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150, 148, 140]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_130 : first 5 356 130 = true := by
  apply first_of_domain (ys := ys5_356_130) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5_356_40 : List Nat := [382, 380, 370, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 220, 210, 200, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 96, 90, 70, 60, 50]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes5_356_40 : first 5 356 40 = true := by
  apply first_of_domain (ys := ys5_356_40) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_106_0of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_106_380 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_380 : first 15 106 380 = true := by
  apply first_of_domain (ys := ys15_106_380) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_288 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 290]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_288 : first 15 106 288 = true := by
  apply first_of_domain (ys := ys15_106_288) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_210 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_210 : first 15 106 210 = true := by
  apply first_of_domain (ys := ys15_106_210) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_130 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 288, 280, 270, 262, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 158, 150, 140, 132]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_130 : first 15 106 130 = true := by
  apply first_of_domain (ys := ys15_106_130) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_20 : List Nat := [380, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 100, 90, 80, 70, 60, 54, 50, 28]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_20 : first 15 106 20 = true := by
  apply first_of_domain (ys := ys15_106_20) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_106_1of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_106_370 : List Nat := [380]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_370 : first 15 106 370 = true := by
  apply first_of_domain (ys := ys15_106_370) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_280 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_280 : first 15 106 280 = true := by
  apply first_of_domain (ys := ys15_106_280) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_200 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 210]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_200 : first 15 106 200 = true := by
  apply first_of_domain (ys := ys15_106_200) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_120 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 290, 288, 280, 275, 262, 260, 250, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_120 : first 15 106 120 = true := by
  apply first_of_domain (ys := ys15_106_120) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_10 : List Nat := [370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 100, 90, 80, 70, 60, 54, 50, 40, 28]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_10 : first 15 106 10 = true := by
  apply first_of_domain (ys := ys15_106_10) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_106_2of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_106_366 : List Nat := [380, 370]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_366 : first 15 106 366 = true := by
  apply first_of_domain (ys := ys15_106_366) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_275 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 288, 280]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_275 : first 15 106 275 = true := by
  apply first_of_domain (ys := ys15_106_275) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_190 : List Nat := [370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 220, 210]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_190 : first 15 106 190 = true := by
  apply first_of_domain (ys := ys15_106_190) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_110 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 300, 290, 288, 275, 270, 262, 260, 250, 240, 236, 230, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_110 : first 15 106 110 = true := by
  apply first_of_domain (ys := ys15_106_110) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_2 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 280, 270, 262, 260, 250, 240, 236, 230, 220, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 100, 90, 80, 70, 60, 54, 50, 40, 20, 10]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_2 : first 15 106 2 = true := by
  apply first_of_domain (ys := ys15_106_2) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_106_3of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_106_360 : List Nat := [380, 370, 366]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_360 : first 15 106 360 = true := by
  apply first_of_domain (ys := ys15_106_360) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_270 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_270 : first 15 106 270 = true := by
  apply first_of_domain (ys := ys15_106_270) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_184 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 288, 280, 270, 250, 240, 230, 220, 210, 200, 190]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_184 : first 15 106 184 = true := by
  apply first_of_domain (ys := ys15_106_184) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_100 : List Nat := [380, 370, 366, 360, 350, 340, 330, 310, 300, 288, 280, 270, 262, 260, 250, 240, 236, 230, 220, 210, 190, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_100 : first 15 106 100 = true := by
  apply first_of_domain (ys := ys15_106_100) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_106_4of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_106_351 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_351 : first 15 106 351 = true := by
  apply first_of_domain (ys := ys15_106_351) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_262 : List Nat := [380, 370, 366, 360, 350, 330, 320, 310, 300, 288, 280, 270]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_262 : first 15 106 262 = true := by
  apply first_of_domain (ys := ys15_106_262) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_180 : List Nat := [380, 370, 366, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 236, 230, 220, 200, 190, 184]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_180 : first 15 106 180 = true := by
  apply first_of_domain (ys := ys15_106_180) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_90 : List Nat := [380, 370, 366, 360, 350, 340, 320, 310, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 100]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_90 : first 15 106 90 = true := by
  apply first_of_domain (ys := ys15_106_90) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_106_5of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_106_350 : List Nat := [380, 370, 366, 360]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_350 : first 15 106 350 = true := by
  apply first_of_domain (ys := ys15_106_350) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_260 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 270, 262]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_260 : first 15 106 260 = true := by
  apply first_of_domain (ys := ys15_106_260) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_170 : List Nat := [380, 370, 366, 360, 350, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 240, 236, 230, 210, 200, 190, 184, 180]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_170 : first 15 106 170 = true := by
  apply first_of_domain (ys := ys15_106_170) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_80 : List Nat := [380, 370, 366, 360, 350, 330, 320, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 158, 150, 140, 130, 120, 110, 100, 90]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_80 : first 15 106 80 = true := by
  apply first_of_domain (ys := ys15_106_80) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_106_6of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_106_340 : List Nat := [380, 370, 366, 360, 350]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_340 : first 15 106 340 = true := by
  apply first_of_domain (ys := ys15_106_340) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_250 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_250 : first 15 106 250 = true := by
  apply first_of_domain (ys := ys15_106_250) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_160 : List Nat := [380, 370, 360, 350, 340, 330, 310, 300, 290, 288, 280, 270, 262, 250, 240, 220, 210, 200, 190, 180, 170]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_160 : first 15 106 160 = true := by
  apply first_of_domain (ys := ys15_106_160) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_70 : List Nat := [380, 370, 366, 360, 340, 330, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 132, 130, 120, 110, 100, 90, 80]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_70 : first 15 106 70 = true := by
  apply first_of_domain (ys := ys15_106_70) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_106_7of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_106_330 : List Nat := [380, 370, 366, 360, 350, 340]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_330 : first 15 106 330 = true := by
  apply first_of_domain (ys := ys15_106_330) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_240 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_240 : first 15 106 240 = true := by
  apply first_of_domain (ys := ys15_106_240) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_158 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 260, 250, 240, 236, 230, 220, 200, 190, 184, 180, 170]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_158 : first 15 106 158 = true := by
  apply first_of_domain (ys := ys15_106_158) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_60 : List Nat := [380, 370, 366, 350, 340, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 110, 100, 90, 80, 70]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_60 : first 15 106 60 = true := by
  apply first_of_domain (ys := ys15_106_60) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_106_8of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_106_320 : List Nat := [380, 370, 366, 360, 350, 340, 330]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_320 : first 15 106 320 = true := by
  apply first_of_domain (ys := ys15_106_320) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_236 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 288, 280, 270, 262, 250, 240]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_236 : first 15 106 236 = true := by
  apply first_of_domain (ys := ys15_106_236) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_150 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 290, 288, 280, 275, 262, 260, 250, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_150 : first 15 106 150 = true := by
  apply first_of_domain (ys := ys15_106_150) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_54 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 288, 280, 270, 262, 250, 240, 236, 220, 210, 200, 190, 184, 180, 170, 150, 140, 132, 120, 110, 100, 90, 80, 70, 60]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_54 : first 15 106 54 = true := by
  apply first_of_domain (ys := ys15_106_54) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_106_9of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_106_310 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_310 : first 15 106 310 = true := by
  apply first_of_domain (ys := ys15_106_310) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_230 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_230 : first 15 106 230 = true := by
  apply first_of_domain (ys := ys15_106_230) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_145 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 288, 280, 270, 262, 250, 240, 220, 210, 200, 190, 180, 170, 150]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_145 : first 15 106 145 = true := by
  apply first_of_domain (ys := ys15_106_145) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_50 : List Nat := [380, 366, 360, 350, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 90, 80, 70, 60, 54]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_50 : first 15 106 50 = true := by
  apply first_of_domain (ys := ys15_106_50) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_106_10of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_106_300 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_300 : first 15 106 300 = true := by
  apply first_of_domain (ys := ys15_106_300) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_221 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_221 : first 15 106 221 = true := by
  apply first_of_domain (ys := ys15_106_221) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_140 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 275, 270, 262, 260, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_140 : first 15 106 140 = true := by
  apply first_of_domain (ys := ys15_106_140) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_40 : List Nat := [370, 366, 360, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 100, 90, 70, 60, 54, 50]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_40 : first 15 106 40 = true := by
  apply first_of_domain (ys := ys15_106_40) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_106_11of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_106_290 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_290 : first 15 106 290 = true := by
  apply first_of_domain (ys := ys15_106_290) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_220 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_220 : first 15 106 220 = true := by
  apply first_of_domain (ys := ys15_106_220) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_132 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 280, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 150, 145, 140]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_132 : first 15 106 132 = true := by
  apply first_of_domain (ys := ys15_106_132) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_106_28 : List Nat := [380, 370, 366, 360, 350, 330, 320, 310, 300, 288, 280, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 100, 90, 80, 70, 60, 54, 50, 40]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_106_28 : first 15 106 28 = true := by
  apply first_of_domain (ys := ys15_106_28) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_236_0of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_236_380 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_380 : first 15 236 380 = true := by
  apply first_of_domain (ys := ys15_236_380) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_290 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_290 : first 15 236 290 = true := by
  apply first_of_domain (ys := ys15_236_290) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_200 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 230, 210]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_200 : first 15 236 200 = true := by
  apply first_of_domain (ys := ys15_236_200) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_110 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314, 300, 290, 288, 275, 270, 262, 260, 250, 240, 230, 210, 200, 190, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_110 : first 15 236 110 = true := by
  apply first_of_domain (ys := ys15_236_110) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_20 : List Nat := [380, 366, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 100, 90, 80, 70, 60, 54, 50, 28]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_20 : first 15 236 20 = true := by
  apply first_of_domain (ys := ys15_236_20) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_236_1of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_236_370 : List Nat := [380]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_370 : first 15 236 370 = true := by
  apply first_of_domain (ys := ys15_236_370) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_288 : List Nat := [380, 370, 366, 360, 350, 330, 320, 314, 310, 300, 290]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_288 : first 15 236 288 = true := by
  apply first_of_domain (ys := ys15_236_288) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_190 : List Nat := [370, 366, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 220, 210]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_190 : first 15 236 190 = true := by
  apply first_of_domain (ys := ys15_236_190) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_106 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 288, 280, 270, 262, 250, 240, 230, 220, 210, 200, 190, 180, 170, 158, 150, 140, 132, 120, 110]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_106 : first 15 236 106 = true := by
  apply first_of_domain (ys := ys15_236_106) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_10 : List Nat := [370, 366, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 100, 90, 80, 70, 60, 54, 50, 40, 28]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_10 : first 15 236 10 = true := by
  apply first_of_domain (ys := ys15_236_10) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_236_2of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_236_366 : List Nat := [380, 370]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_366 : first 15 236 366 = true := by
  apply first_of_domain (ys := ys15_236_366) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_280 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_280 : first 15 236 280 = true := by
  apply first_of_domain (ys := ys15_236_280) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_180 : List Nat := [380, 370, 366, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 230, 220, 200, 190]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_180 : first 15 236 180 = true := by
  apply first_of_domain (ys := ys15_236_180) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_100 : List Nat := [380, 370, 366, 360, 350, 340, 330, 314, 310, 300, 288, 280, 270, 262, 260, 250, 240, 230, 220, 210, 190, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_100 : first 15 236 100 = true := by
  apply first_of_domain (ys := ys15_236_100) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_2 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 230, 220, 210, 200, 190, 180, 170, 150, 140, 132, 130, 120, 110, 106, 100, 90, 70, 60, 54, 50, 40, 20, 10]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_2 : first 15 236 2 = true := by
  apply first_of_domain (ys := ys15_236_2) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_236_3of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_236_360 : List Nat := [380, 370, 366]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_360 : first 15 236 360 = true := by
  apply first_of_domain (ys := ys15_236_360) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_275 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 288, 280]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_275 : first 15 236 275 = true := by
  apply first_of_domain (ys := ys15_236_275) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_170 : List Nat := [380, 370, 366, 360, 350, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 240, 230, 210, 200, 190, 180]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_170 : first 15 236 170 = true := by
  apply first_of_domain (ys := ys15_236_170) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_91 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_91 : first 15 236 91 = true := by
  apply first_of_domain (ys := ys15_236_91) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_236_4of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_236_351 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_351 : first 15 236 351 = true := by
  apply first_of_domain (ys := ys15_236_351) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_270 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_270 : first 15 236 270 = true := by
  apply first_of_domain (ys := ys15_236_270) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_160 : List Nat := [380, 370, 360, 350, 340, 330, 310, 300, 290, 288, 280, 270, 262, 250, 240, 220, 210, 200, 190, 180, 170]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_160 : first 15 236 160 = true := by
  apply first_of_domain (ys := ys15_236_160) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_90 : List Nat := [380, 370, 366, 360, 350, 340, 320, 314, 310, 290, 288, 280, 275, 270, 262, 260, 250, 240, 230, 220, 210, 200, 190, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 100]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_90 : first 15 236 90 = true := by
  apply first_of_domain (ys := ys15_236_90) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_236_5of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_236_350 : List Nat := [380, 370, 366, 360]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_350 : first 15 236 350 = true := by
  apply first_of_domain (ys := ys15_236_350) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_262 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314, 310, 300, 290, 280, 275, 270]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_262 : first 15 236 262 = true := by
  apply first_of_domain (ys := ys15_236_262) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_158 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 260, 250, 240, 230, 220, 210, 200, 190, 180, 170]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_158 : first 15 236 158 = true := by
  apply first_of_domain (ys := ys15_236_158) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_80 : List Nat := [380, 370, 366, 360, 350, 330, 320, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 230, 220, 210, 200, 190, 180, 170, 158, 150, 140, 132, 130, 120, 110, 106, 100, 90]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_80 : first 15 236 80 = true := by
  apply first_of_domain (ys := ys15_236_80) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_236_6of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_236_340 : List Nat := [380, 370, 366, 360, 350]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_340 : first 15 236 340 = true := by
  apply first_of_domain (ys := ys15_236_340) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_260 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 270, 262]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_260 : first 15 236 260 = true := by
  apply first_of_domain (ys := ys15_236_260) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_150 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314, 310, 290, 288, 280, 275, 262, 260, 250, 230, 220, 210, 200, 190, 180, 170, 160, 158]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_150 : first 15 236 150 = true := by
  apply first_of_domain (ys := ys15_236_150) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_70 : List Nat := [380, 370, 366, 360, 340, 330, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 158, 150, 145, 132, 130, 120, 110, 106, 100, 90, 80]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_70 : first 15 236 70 = true := by
  apply first_of_domain (ys := ys15_236_70) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_236_7of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_236_330 : List Nat := [380, 370, 366, 360, 350, 340]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_330 : first 15 236 330 = true := by
  apply first_of_domain (ys := ys15_236_330) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_250 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_250 : first 15 236 250 = true := by
  apply first_of_domain (ys := ys15_236_250) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_145 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 288, 280, 270, 262, 250, 240, 220, 210, 200, 190, 180, 170, 150]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_145 : first 15 236 145 = true := by
  apply first_of_domain (ys := ys15_236_145) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_60 : List Nat := [380, 370, 366, 350, 340, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 158, 150, 145, 140, 132, 130, 110, 106, 100, 90, 80, 70]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_60 : first 15 236 60 = true := by
  apply first_of_domain (ys := ys15_236_60) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_236_8of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_236_320 : List Nat := [380, 370, 366, 360, 350, 340, 330]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_320 : first 15 236 320 = true := by
  apply first_of_domain (ys := ys15_236_320) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_240 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_240 : first 15 236 240 = true := by
  apply first_of_domain (ys := ys15_236_240) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_140 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 275, 270, 262, 260, 240, 230, 220, 210, 200, 190, 180, 170, 160, 158, 150, 145]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_140 : first 15 236 140 = true := by
  apply first_of_domain (ys := ys15_236_140) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_54 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 288, 280, 270, 250, 240, 230, 220, 210, 200, 190, 180, 170, 158, 150, 140, 132, 120, 110, 106, 90, 80, 70, 60]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_54 : first 15 236 54 = true := by
  apply first_of_domain (ys := ys15_236_54) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_236_9of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_236_314 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_314 : first 15 236 314 = true := by
  apply first_of_domain (ys := ys15_236_314) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_230 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_230 : first 15 236 230 = true := by
  apply first_of_domain (ys := ys15_236_230) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_132 : List Nat := [380, 370, 366, 360, 350, 330, 320, 314, 310, 300, 290, 280, 275, 270, 262, 260, 250, 240, 230, 220, 210, 200, 190, 180, 170, 158, 150, 140]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_132 : first 15 236 132 = true := by
  apply first_of_domain (ys := ys15_236_132) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_50 : List Nat := [380, 366, 360, 350, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 90, 80, 70, 60, 54]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_50 : first 15 236 50 = true := by
  apply first_of_domain (ys := ys15_236_50) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_236_10of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_236_310 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_310 : first 15 236 310 = true := by
  apply first_of_domain (ys := ys15_236_310) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_220 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 230]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_220 : first 15 236 220 = true := by
  apply first_of_domain (ys := ys15_236_220) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_130 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 288, 280, 270, 262, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 158, 150, 140, 132]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_130 : first 15 236 130 = true := by
  apply first_of_domain (ys := ys15_236_130) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_40 : List Nat := [370, 366, 360, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 100, 90, 70, 60, 54, 50]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_40 : first 15 236 40 = true := by
  apply first_of_domain (ys := ys15_236_40) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_236_11of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_236_300 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314, 310]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_300 : first 15 236 300 = true := by
  apply first_of_domain (ys := ys15_236_300) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_210 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 260, 250, 240, 230, 220]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_210 : first 15 236 210 = true := by
  apply first_of_domain (ys := ys15_236_210) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_120 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314, 310, 290, 288, 280, 275, 262, 260, 250, 230, 220, 210, 200, 190, 180, 170, 160, 158, 150, 145, 140, 132, 130]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_120 : first 15 236 120 = true := by
  apply first_of_domain (ys := ys15_236_120) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_236_28 : List Nat := [380, 370, 366, 360, 350, 340, 330, 320, 314, 310, 300, 288, 280, 270, 262, 260, 250, 240, 230, 220, 200, 190, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 100, 90, 80, 70, 60, 50, 40]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_236_28 : first 15 236 28 = true := by
  apply first_of_domain (ys := ys15_236_28) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_366_0of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_366_380 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_380 : first 15 366 380 = true := by
  apply first_of_domain (ys := ys15_366_380) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_280 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_280 : first 15 366 280 = true := by
  apply first_of_domain (ys := ys15_366_280) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_200 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 210]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_200 : first 15 366 200 = true := by
  apply first_of_domain (ys := ys15_366_200) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_120 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 290, 288, 280, 275, 262, 260, 250, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_120 : first 15 366 120 = true := by
  apply first_of_domain (ys := ys15_366_120) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_20 : List Nat := [380, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 100, 90, 80, 70, 60, 50, 28]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_20 : first 15 366 20 = true := by
  apply first_of_domain (ys := ys15_366_20) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_366_1of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_366_370 : List Nat := [380]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_370 : first 15 366 370 = true := by
  apply first_of_domain (ys := ys15_366_370) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_275 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 288, 280]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_275 : first 15 366 275 = true := by
  apply first_of_domain (ys := ys15_366_275) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_190 : List Nat := [370, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 220, 210]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_190 : first 15 366 190 = true := by
  apply first_of_domain (ys := ys15_366_190) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_110 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 300, 290, 288, 275, 270, 262, 260, 250, 240, 236, 230, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_110 : first 15 366 110 = true := by
  apply first_of_domain (ys := ys15_366_110) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_10 : List Nat := [370, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 100, 90, 80, 70, 60, 50, 40, 28]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_10 : first 15 366 10 = true := by
  apply first_of_domain (ys := ys15_366_10) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_366_2of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_366_360 : List Nat := [380, 370]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_360 : first 15 366 360 = true := by
  apply first_of_domain (ys := ys15_366_360) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_270 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_270 : first 15 366 270 = true := by
  apply first_of_domain (ys := ys15_366_270) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_184 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 288, 280, 270, 262, 250, 240, 220, 210, 200, 190]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_184 : first 15 366 184 = true := by
  apply first_of_domain (ys := ys15_366_184) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_106 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 288, 280, 270, 262, 250, 240, 230, 220, 210, 200, 190, 184, 180, 170, 158, 150, 140, 132, 120, 110]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_106 : first 15 366 106 = true := by
  apply first_of_domain (ys := ys15_366_106) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_2 : List Nat := [380, 370, 360, 350, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 100, 90, 80, 70, 60, 50, 40, 20, 10]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_2 : first 15 366 2 = true := by
  apply first_of_domain (ys := ys15_366_2) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_366_3of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_366_350 : List Nat := [380, 370, 360]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_350 : first 15 366 350 = true := by
  apply first_of_domain (ys := ys15_366_350) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_262 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_262 : first 15 366 262 = true := by
  apply first_of_domain (ys := ys15_366_262) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_180 : List Nat := [380, 370, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 236, 230, 220, 200, 190, 184]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_180 : first 15 366 180 = true := by
  apply first_of_domain (ys := ys15_366_180) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_100 : List Nat := [380, 370, 360, 350, 340, 330, 310, 300, 288, 280, 270, 262, 260, 250, 240, 236, 230, 220, 210, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_100 : first 15 366 100 = true := by
  apply first_of_domain (ys := ys15_366_100) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_366_4of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_366_340 : List Nat := [380, 370, 360, 350]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_340 : first 15 366 340 = true := by
  apply first_of_domain (ys := ys15_366_340) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_260 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 290, 288, 280, 270, 262]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_260 : first 15 366 260 = true := by
  apply first_of_domain (ys := ys15_366_260) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_170 : List Nat := [380, 370, 360, 350, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 240, 236, 230, 210, 200, 190, 184, 180]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_170 : first 15 366 170 = true := by
  apply first_of_domain (ys := ys15_366_170) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_91 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_91 : first 15 366 91 = true := by
  apply first_of_domain (ys := ys15_366_91) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_366_5of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_366_330 : List Nat := [380, 370, 360, 350, 340]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_330 : first 15 366 330 = true := by
  apply first_of_domain (ys := ys15_366_330) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_250 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_250 : first 15 366 250 = true := by
  apply first_of_domain (ys := ys15_366_250) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_160 : List Nat := [380, 370, 360, 350, 340, 330, 310, 300, 290, 288, 280, 270, 262, 250, 240, 220, 210, 200, 190, 180, 170]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_160 : first 15 366 160 = true := by
  apply first_of_domain (ys := ys15_366_160) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_90 : List Nat := [380, 370, 360, 350, 340, 320, 314, 310, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 100]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_90 : first 15 366 90 = true := by
  apply first_of_domain (ys := ys15_366_90) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_366_6of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_366_320 : List Nat := [380, 370, 360, 350, 340, 330]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_320 : first 15 366 320 = true := by
  apply first_of_domain (ys := ys15_366_320) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_240 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_240 : first 15 366 240 = true := by
  apply first_of_domain (ys := ys15_366_240) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_158 : List Nat := [380, 370, 360, 350, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 260, 250, 240, 236, 230, 220, 210, 200, 190, 180, 170]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_158 : first 15 366 158 = true := by
  apply first_of_domain (ys := ys15_366_158) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_80 : List Nat := [380, 370, 360, 350, 330, 320, 314, 300, 290, 288, 280, 275, 270, 260, 250, 240, 236, 230, 220, 210, 200, 190, 180, 170, 158, 150, 140, 132, 130, 120, 110, 106, 100, 90]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_80 : first 15 366 80 = true := by
  apply first_of_domain (ys := ys15_366_80) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_366_7of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_366_314 : List Nat := [380, 370, 360, 350, 340, 330, 320]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_314 : first 15 366 314 = true := by
  apply first_of_domain (ys := ys15_366_314) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_236 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 288, 280, 270, 262, 250, 240]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_236 : first 15 366 236 = true := by
  apply first_of_domain (ys := ys15_366_236) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_150 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 290, 288, 280, 275, 262, 260, 250, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_150 : first 15 366 150 = true := by
  apply first_of_domain (ys := ys15_366_150) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_70 : List Nat := [380, 370, 360, 340, 330, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 132, 130, 120, 110, 106, 100, 90, 80]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_70 : first 15 366 70 = true := by
  apply first_of_domain (ys := ys15_366_70) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_366_8of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_366_310 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_310 : first 15 366 310 = true := by
  apply first_of_domain (ys := ys15_366_310) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_230 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_230 : first 15 366 230 = true := by
  apply first_of_domain (ys := ys15_366_230) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_145 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 288, 280, 270, 262, 250, 240, 220, 210, 200, 190, 180, 170, 150]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_145 : first 15 366 145 = true := by
  apply first_of_domain (ys := ys15_366_145) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_60 : List Nat := [380, 370, 350, 340, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 110, 106, 100, 90, 80, 70]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_60 : first 15 366 60 = true := by
  apply first_of_domain (ys := ys15_366_60) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_366_9of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_366_300 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_300 : first 15 366 300 = true := by
  apply first_of_domain (ys := ys15_366_300) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_221 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_221 : first 15 366 221 = true := by
  apply first_of_domain (ys := ys15_366_221) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_140 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 275, 270, 262, 260, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_140 : first 15 366 140 = true := by
  apply first_of_domain (ys := ys15_366_140) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_50 : List Nat := [380, 360, 350, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 90, 80, 70, 60]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_50 : first 15 366 50 = true := by
  apply first_of_domain (ys := ys15_366_50) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_366_10of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_366_290 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_290 : first 15 366 290 = true := by
  apply first_of_domain (ys := ys15_366_290) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_220 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_220 : first 15 366 220 = true := by
  apply first_of_domain (ys := ys15_366_220) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_132 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 290, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_132 : first 15 366 132 = true := by
  apply first_of_domain (ys := ys15_366_132) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_40 : List Nat := [370, 360, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 100, 90, 70, 60, 50]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_40 : first 15 366 40 = true := by
  apply first_of_domain (ys := ys15_366_40) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/Tri15_366_11of12.lean
section
namespace Mod390.Check.Triples.Numeric
private def ys15_366_288 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 290]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_288 : first 15 366 288 = true := by
  apply first_of_domain (ys := ys15_366_288) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_210 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 220]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_210 : first 15 366 210 = true := by
  apply first_of_domain (ys := ys15_366_210) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_130 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 288, 280, 270, 262, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 158, 150, 140, 132]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_130 : first 15 366 130 = true := by
  apply first_of_domain (ys := ys15_366_130) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15_366_28 : List Nat := [380, 370, 360, 350, 340, 330, 320, 310, 300, 288, 280, 270, 262, 260, 250, 240, 236, 230, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 100, 90, 70, 60, 50, 40]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
def yes15_366_28 : first 15 366 28 = true := by
  apply first_of_domain (ys := ys15_366_28) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod390.Check.Triples.Numeric
end

-- Source: mod390-nopivot/triple_certificate/TripleClosed.lean
section
namespace Mod390.Check.Triples.Numeric
private def xs5_96 : List Nat := [382, 380, 370, 360, 356, 351, 350, 340, 330, 320, 310, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 221, 220, 210, 200, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 90, 80, 70, 60, 50, 44, 40, 30, 20, 18]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem domain5_96 : members 390 (pool 5 96) = xs5_96 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem closed5_96 : verifyTriple 5 96 = true := by
  apply verify_of_first
  rw [domain5_96]
  apply fromEvery
  exact ⟨yes5_96_382,yes5_96_380,yes5_96_370,yes5_96_360,yes5_96_356,yes5_96_351,yes5_96_350,yes5_96_340,yes5_96_330,yes5_96_320,yes5_96_310,yes5_96_300,yes5_96_290,yes5_96_280,yes5_96_278,yes5_96_270,yes5_96_265,yes5_96_260,yes5_96_252,yes5_96_250,yes5_96_240,yes5_96_230,yes5_96_226,yes5_96_221,yes5_96_220,yes5_96_210,yes5_96_200,yes5_96_190,yes5_96_180,yes5_96_174,yes5_96_170,yes5_96_160,yes5_96_150,yes5_96_148,yes5_96_140,yes5_96_135,yes5_96_130,yes5_96_122,yes5_96_120,yes5_96_110,yes5_96_100,yes5_96_90,yes5_96_80,yes5_96_70,yes5_96_60,yes5_96_50,yes5_96_44,yes5_96_40,yes5_96_30,yes5_96_20,yes5_96_18, True.intro⟩
private def xs5_226 : List Nat := [382, 380, 370, 360, 356, 351, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 96, 91, 90, 80, 70, 60, 50, 44, 40, 30, 20, 18]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem domain5_226 : members 390 (pool 5 226) = xs5_226 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem closed5_226 : verifyTriple 5 226 = true := by
  apply verify_of_first
  rw [domain5_226]
  apply fromEvery
  exact ⟨yes5_226_382,yes5_226_380,yes5_226_370,yes5_226_360,yes5_226_356,yes5_226_351,yes5_226_350,yes5_226_340,yes5_226_330,yes5_226_320,yes5_226_310,yes5_226_304,yes5_226_300,yes5_226_290,yes5_226_280,yes5_226_278,yes5_226_270,yes5_226_265,yes5_226_260,yes5_226_252,yes5_226_250,yes5_226_240,yes5_226_230,yes5_226_220,yes5_226_210,yes5_226_200,yes5_226_190,yes5_226_180,yes5_226_170,yes5_226_160,yes5_226_150,yes5_226_148,yes5_226_140,yes5_226_135,yes5_226_130,yes5_226_122,yes5_226_120,yes5_226_110,yes5_226_100,yes5_226_96,yes5_226_91,yes5_226_90,yes5_226_80,yes5_226_70,yes5_226_60,yes5_226_50,yes5_226_44,yes5_226_40,yes5_226_30,yes5_226_20,yes5_226_18, True.intro⟩
private def xs5_356 : List Nat := [382, 380, 370, 360, 350, 340, 330, 320, 310, 304, 300, 290, 280, 278, 270, 265, 260, 252, 250, 240, 230, 226, 221, 220, 210, 200, 190, 180, 174, 170, 160, 150, 148, 140, 135, 130, 122, 120, 110, 100, 96, 91, 90, 80, 70, 60, 50, 40, 30, 20, 18]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem domain5_356 : members 390 (pool 5 356) = xs5_356 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem closed5_356 : verifyTriple 5 356 = true := by
  apply verify_of_first
  rw [domain5_356]
  apply fromEvery
  exact ⟨yes5_356_382,yes5_356_380,yes5_356_370,yes5_356_360,yes5_356_350,yes5_356_340,yes5_356_330,yes5_356_320,yes5_356_310,yes5_356_304,yes5_356_300,yes5_356_290,yes5_356_280,yes5_356_278,yes5_356_270,yes5_356_265,yes5_356_260,yes5_356_252,yes5_356_250,yes5_356_240,yes5_356_230,yes5_356_226,yes5_356_221,yes5_356_220,yes5_356_210,yes5_356_200,yes5_356_190,yes5_356_180,yes5_356_174,yes5_356_170,yes5_356_160,yes5_356_150,yes5_356_148,yes5_356_140,yes5_356_135,yes5_356_130,yes5_356_122,yes5_356_120,yes5_356_110,yes5_356_100,yes5_356_96,yes5_356_91,yes5_356_90,yes5_356_80,yes5_356_70,yes5_356_60,yes5_356_50,yes5_356_40,yes5_356_30,yes5_356_20,yes5_356_18, True.intro⟩
private def xs15_106 : List Nat := [380, 370, 366, 360, 351, 350, 340, 330, 320, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 221, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 100, 90, 80, 70, 60, 54, 50, 40, 28, 20, 10, 2]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem domain15_106 : members 390 (pool 15 106) = xs15_106 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem closed15_106 : verifyTriple 15 106 = true := by
  apply verify_of_first
  rw [domain15_106]
  apply fromEvery
  exact ⟨yes15_106_380,yes15_106_370,yes15_106_366,yes15_106_360,yes15_106_351,yes15_106_350,yes15_106_340,yes15_106_330,yes15_106_320,yes15_106_310,yes15_106_300,yes15_106_290,yes15_106_288,yes15_106_280,yes15_106_275,yes15_106_270,yes15_106_262,yes15_106_260,yes15_106_250,yes15_106_240,yes15_106_236,yes15_106_230,yes15_106_221,yes15_106_220,yes15_106_210,yes15_106_200,yes15_106_190,yes15_106_184,yes15_106_180,yes15_106_170,yes15_106_160,yes15_106_158,yes15_106_150,yes15_106_145,yes15_106_140,yes15_106_132,yes15_106_130,yes15_106_120,yes15_106_110,yes15_106_100,yes15_106_90,yes15_106_80,yes15_106_70,yes15_106_60,yes15_106_54,yes15_106_50,yes15_106_40,yes15_106_28,yes15_106_20,yes15_106_10,yes15_106_2, True.intro⟩
private def xs15_236 : List Nat := [380, 370, 366, 360, 351, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 230, 220, 210, 200, 190, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 100, 91, 90, 80, 70, 60, 54, 50, 40, 28, 20, 10, 2]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem domain15_236 : members 390 (pool 15 236) = xs15_236 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem closed15_236 : verifyTriple 15 236 = true := by
  apply verify_of_first
  rw [domain15_236]
  apply fromEvery
  exact ⟨yes15_236_380,yes15_236_370,yes15_236_366,yes15_236_360,yes15_236_351,yes15_236_350,yes15_236_340,yes15_236_330,yes15_236_320,yes15_236_314,yes15_236_310,yes15_236_300,yes15_236_290,yes15_236_288,yes15_236_280,yes15_236_275,yes15_236_270,yes15_236_262,yes15_236_260,yes15_236_250,yes15_236_240,yes15_236_230,yes15_236_220,yes15_236_210,yes15_236_200,yes15_236_190,yes15_236_180,yes15_236_170,yes15_236_160,yes15_236_158,yes15_236_150,yes15_236_145,yes15_236_140,yes15_236_132,yes15_236_130,yes15_236_120,yes15_236_110,yes15_236_106,yes15_236_100,yes15_236_91,yes15_236_90,yes15_236_80,yes15_236_70,yes15_236_60,yes15_236_54,yes15_236_50,yes15_236_40,yes15_236_28,yes15_236_20,yes15_236_10,yes15_236_2, True.intro⟩
private def xs15_366 : List Nat := [380, 370, 360, 350, 340, 330, 320, 314, 310, 300, 290, 288, 280, 275, 270, 262, 260, 250, 240, 236, 230, 221, 220, 210, 200, 190, 184, 180, 170, 160, 158, 150, 145, 140, 132, 130, 120, 110, 106, 100, 91, 90, 80, 70, 60, 50, 40, 28, 20, 10, 2]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem domain15_366 : members 390 (pool 15 366) = xs15_366 := by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem closed15_366 : verifyTriple 15 366 = true := by
  apply verify_of_first
  rw [domain15_366]
  apply fromEvery
  exact ⟨yes15_366_380,yes15_366_370,yes15_366_360,yes15_366_350,yes15_366_340,yes15_366_330,yes15_366_320,yes15_366_314,yes15_366_310,yes15_366_300,yes15_366_290,yes15_366_288,yes15_366_280,yes15_366_275,yes15_366_270,yes15_366_262,yes15_366_260,yes15_366_250,yes15_366_240,yes15_366_236,yes15_366_230,yes15_366_221,yes15_366_220,yes15_366_210,yes15_366_200,yes15_366_190,yes15_366_184,yes15_366_180,yes15_366_170,yes15_366_160,yes15_366_158,yes15_366_150,yes15_366_145,yes15_366_140,yes15_366_132,yes15_366_130,yes15_366_120,yes15_366_110,yes15_366_106,yes15_366_100,yes15_366_91,yes15_366_90,yes15_366_80,yes15_366_70,yes15_366_60,yes15_366_50,yes15_366_40,yes15_366_28,yes15_366_20,yes15_366_10,yes15_366_2, True.intro⟩
end Mod390.Check.Triples.Numeric
end

namespace Mod390.NoPivot

theorem checked_third_seed {g : ℕ} {b : V} (seed : ThirdSeed g b) :
    Check.Triples.verifyTriple g b.val = true := by
  rcases seed with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;>
    simp only [Finset.mem_insert,Finset.mem_singleton] at h <;> rcases h with rfl | rfl | rfl
  · exact Check.Triples.Numeric.closed5_96
  · exact Check.Triples.Numeric.closed5_226
  · exact Check.Triples.Numeric.closed5_356
  · exact Check.Triples.Numeric.closed15_106
  · exact Check.Triples.Numeric.closed15_236
  · exact Check.Triples.Numeric.closed15_366

end Mod390.NoPivot

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1.H4 := by
  intro g b seed B nine zero pivot third compatible
  change Mod390.Collision B
  by_contra unique
  exact Mod390.Check.Triples.verify_sound seed (Mod390.NoPivot.checked_third_seed seed)
    nine zero pivot third (Mod390.internalUnique_iff_noCollision.mpr unique) compatible
