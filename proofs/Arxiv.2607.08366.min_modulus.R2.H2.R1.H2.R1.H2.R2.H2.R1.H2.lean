import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Mathlib.Tactic.LinearCombination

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

-- Source: mod130-dec10/Check130Bit.lean
section
/- Adapted from the modulo-110 proof in jacklarmer/open-math-agents, commit 3d78218a7eb718b84749c55e53b8e3080a82ba90 (Mod330OriginalH1.zip). -/

namespace Mod130.Bits

open Finset


/-- One bit for every centered subset sum of the current points. -/
def Tracks (m : BitVec 130) (a : V) (X : Finset V) : Prop :=
  ∀ z : V, m.getLsbD z.val = true ↔ ∃ S ⊆ X, centeredSum a S = z

def UniqueSums (a : V) (X : Finset V) : Prop :=
  ∀ ⦃S T : Finset V⦄, S ⊆ X → T ⊆ X → centeredSum a S = centeredSum a T → S = T

theorem rotate_at (m : BitVec 130) (d z : V) :
    (m.rotateLeft d.val).getLsbD z.val = m.getLsbD (z - d).val := by
  rw [BitVec.getLsbD_rotateLeft_of_le d.val_lt]
  by_cases h : z.val < d.val
  · have hd : d ≠ 0 := by intro hd; simp [hd] at h
    let _ : NeZero d := ⟨hd⟩
    rw [sub_eq_add_neg, ZMod.val_add, ZMod.val_neg_of_ne_zero]
    have hz := z.val_lt
    have hd' := d.val_lt
    simp [h, Nat.add_comm, Nat.mod_eq_of_lt (show 130 - d.val + z.val < 130 by omega)]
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

theorem tracks_empty (a : V) : Tracks (1#130) a ∅ := by
  intro z
  simp [centeredSum]
  exact eq_comm

theorem tracks_insert {m : BitVec 130} {a x : V} {X : Finset V}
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

private theorem and_eq_zero_iff (m n : BitVec 130) :
    m &&& n = 0 ↔ ∀ z : V, ¬(m.getLsbD z.val = true ∧ n.getLsbD z.val = true) := by
  constructor
  · rintro he z ⟨hm, hn⟩
    have h := congrArg (fun v : BitVec 130 => v.getLsbD z.val) he
    simp [hm, hn] at h
  · intro h
    refine BitVec.eq_of_getLsbD_eq_iff.mpr fun i hi => ?_
    have hr := h (i : V)
    rw [ZMod.val_natCast_of_lt hi] at hr
    simp_all

theorem unique_insert_iff {m : BitVec 130} {a x : V} {X : Finset V}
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
def rot (s d : ℕ) : ℕ := ((s <<< d) &&& (2^130 - 1)) ||| (s >>> (130-d))

def extendMask (s d : ℕ) : ℕ := s ||| rot s d

def TracksNat (s : ℕ) (a : V) (X : Finset V) : Prop :=
  s < 2^130 ∧ ∀ z : V, s.testBit z.val = true ↔ ∃ S ⊆ X, centeredSum a S = z

private theorem tracks_toNat_iff (m : BitVec 130) (a : V) (X : Finset V) :
    TracksNat m.toNat a X ↔ Tracks m a X :=
  ⟨fun h => h.2, fun h => ⟨m.isLt, h⟩⟩

theorem rot_toNat (m : BitVec 130) (d : ℕ) (hd : d < 130) :
    rot m.toNat d = (m.rotateLeft d).toNat := by
  simp only [rot, BitVec.toNat_rotateLeft, Nat.mod_eq_of_lt hd, Nat.and_two_pow_sub_one_eq_mod]

theorem tracksNat_empty (a : V) : TracksNat 1 a ∅ :=
  (tracks_toNat_iff (1#130) a ∅).mpr (tracks_empty a)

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


end Mod130.Bits
end

-- Source: mod130-dec10/Check130Diff.lean
section
/- Adapted from the modulo-110 proof in jacklarmer/open-math-agents, commit 3d78218a7eb718b84749c55e53b8e3080a82ba90 (Mod330OriginalH1.zip). -/

namespace Mod130.Differences

open Finset Bits


def Difference (a : V) (X : Finset V) (z : V) : Prop :=
  ∃ S ⊆ X, ∃ T ⊆ X, centeredSum a S - centeredSum a T = z

def TracksD (m : ℕ) (a : V) (X : Finset V) : Prop :=
  m < 2^130 ∧ ∀ z : V, m.testBit z.val = true ↔ Difference a X z

theorem testBit_rot (m : ℕ) (hm : m < 2^130) (d z : V) :
    (rot m d.val).testBit z.val = m.testBit (z-d).val := by
  let v := BitVec.ofNatLT m hm
  change (rot v.toNat d.val).testBit z.val = v.getLsbD (z-d).val
  rw [rot_toNat v d.val d.val_lt]
  exact rotate_at v d z

theorem rot_lt (m : ℕ) (hm : m < 2^130) (d : V) : rot m d.val < 2^130 := by
  let v := BitVec.ofNatLT m hm
  change rot v.toNat d.val < 2^130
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


end Mod130.Differences
end

-- Source: mod390-desk/Same390.lean
section
namespace Mod390

private theorem zero_map_sub {A : Finset V} {B S : Finset Mod130.V} {a : Mod130.V}
    (hB : ∀ x ∈ B, coset 0 x ∈ A) (hS : S ⊆ B.erase a) :
    S.map (coset 0) ⊆ A.erase (coset 0 a) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨hn, hxB⟩ := Finset.mem_erase.mp (hS hx)
  exact Finset.mem_erase.mpr ⟨fun e => hn ((coset 0).injective e), hB x hxB⟩

/-- A collision-free nine-set with exactly three outsiders has six internally
unique mod-130 coordinates in the zero class. The normalized pair 0,3 maps to 0,1. -/
theorem six_zero_part {A : Finset V} (hc : A.card = 9) (h0 : 0 ∈ A) (h3 : 3 ∈ A)
    (hfree : ¬ Collision A) (hthree : (A.filter fun y => y.val%3 ≠ 0).card = 3) :
    ∃ B : Finset Mod130.V, B.card = 6 ∧ 0 ∈ B ∧ 1 ∈ B ∧ Mod130.InternalUnique B ∧
      ∀ x ∈ B, coset 0 x ∈ A := by
  classical
  let B := Finset.univ.filter fun x : Mod130.V => coset 0 x ∈ A
  have m (x : Mod130.V) : x ∈ B ↔ coset 0 x ∈ A := by simp [B]
  have sub (x : Mod130.V) (hx : x ∈ B) := (m x).mp hx
  have image_eq : B.map (coset 0) = A.filter fun y => y.val%3 = 0 := by
    ext y
    rw [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨sub x hx, (coset_range 0 _).mp ⟨x,rfl⟩⟩
    · rintro ⟨hy,h⟩
      obtain ⟨x,rfl⟩ := (coset_range 0 _).mpr h
      exact ⟨x, (m x).mpr hy, rfl⟩
  have count := A.card_filter_add_card_filter_not (fun y => y.val%3 = 0)
  rw [← image_eq, Finset.card_map, hthree, hc] at count
  refine ⟨B, by omega, (m 0).mpr (by exact h0), (m 1).mpr (by exact h3), ?_, sub⟩
  intro a ha S hS T hT hsum
  by_contra hne
  apply hfree
  refine ⟨coset 0 a, sub a ha, S.map (coset 0), zero_map_sub sub hS,
    T.map (coset 0), zero_map_sub sub hT, fun h => hne (Finset.map_inj.mp h), ?_⟩
  rw [centered_coset, centered_coset, hsum]

private theorem nonzero_coset_separate {c : Fin 3} (hc : c ≠ 0) (x y : Mod130.V) :
    coset c x ≠ coset 0 y := by
  intro eq
  have e := congrArg ZMod.val eq
  rw [coset_val, coset_val] at e
  have hcn : c.val ≠ 0 := fun h => hc (Fin.ext h)
  have bound := c.isLt
  change 3*x.val + c.val = 3*y.val + 0 at e
  omega

/-- Distinct outsiders in one residue class force their quotient-coordinate
difference to be absent from every signed centered-sum difference set. -/
theorem same_class_missing {A : Finset V} {B : Finset Mod130.V} (hfree : ¬ Collision A)
    (hB : ∀ x ∈ B, coset 0 x ∈ A) {c : Fin 3} (hc : c ≠ 0)
    {u v : Mod130.V} (hu : coset c u ∈ A) (hv : coset c v ∈ A) (hne : u ≠ v) :
    ∀ a ∈ B, ¬ Mod130.Differences.Difference a (B.erase a) (v-u) := by
  rintro a ha ⟨S,hS,T,hT,hDiff⟩
  have notmap (x : Mod130.V) (U : Finset Mod130.V) : coset c x ∉ U.map (coset 0) := by
    intro h
    obtain ⟨y,_,eq⟩ := Finset.mem_map.mp h
    exact nonzero_coset_separate hc x y eq.symm
  have diff : centeredSum (coset 0 a) (S.map (coset 0)) -
      centeredSum (coset 0 a) (T.map (coset 0)) = coset c v - coset c u := by
    rw [centered_coset, centered_coset, ← map_sub, hDiff, map_sub]
    change triple v - triple u = (triple v + c.val) - (triple u + c.val)
    abel
  apply hfree
  refine ⟨coset 0 a, hB a ha, insert (coset c u) (S.map (coset 0)),
    Finset.insert_subset (Finset.mem_erase.mpr ⟨nonzero_coset_separate hc u a,hu⟩) (zero_map_sub hB hS),
    insert (coset c v) (T.map (coset 0)),
    Finset.insert_subset (Finset.mem_erase.mpr ⟨nonzero_coset_separate hc v a,hv⟩) (zero_map_sub hB hT), ?_,?_⟩
  · intro eq
    have hm : coset c u ∈ insert (coset c v) (T.map (coset 0)) :=
      eq ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp hm).elim (fun h => hne ((coset c).injective h)) (notmap u T)
  · simp only [centeredSum, Finset.sum_insert (notmap u S), Finset.sum_insert (notmap v T)]
    change (coset c u - coset 0 a) + centeredSum (coset 0 a) (S.map (coset 0)) =
      (coset c v - coset 0 a) + centeredSum (coset 0 a) (T.map (coset 0))
    linear_combination diff

end Mod390
end

-- Source: mod390-desk/Monochrome.lean
section
namespace Mod390

/-- An unoriented difference of size `d` in an additive group. -/
def SignedStep {R : Type*} [AddGroup R] (d h : R) : Prop := h = d ∨ h = -d

/-- A signed triangle forces `d = 0` or `3*d = 0`. The three signed
differences are `y-x`, `z-y`, and `z-x`. -/
theorem signed_triangle_obstruction {R : Type*} [CommRing R] {x y z d : R}
    (hd : d ≠ 0) (h3 : 3*d ≠ 0)
    (hxy : SignedStep d (y-x)) (hyz : SignedStep d (z-y))
    (hxz : SignedStep d (z-x)) : False := by
  rcases hxy with a | a <;> rcases hyz with b | b <;> rcases hxz with c | c
  · exact hd (by linear_combination c - a - b)
  · exact h3 (by linear_combination c - a - b)
  · exact hd (by linear_combination a + b - c)
  · exact hd (by linear_combination c - a - b)
  · exact hd (by linear_combination a + b - c)
  · exact hd (by linear_combination c - a - b)
  · exact h3 (by linear_combination a + b - c)
  · exact hd (by linear_combination a + b - c)

/-- In `Z/130` multiplication by 3 has inverse multiplication by 87. -/
theorem no_monochrome_triple_130 {x y z d : ZMod 130} (hd : d ≠ 0)
    (hxy : SignedStep d (y-x)) (hyz : SignedStep d (z-y))
    (hxz : SignedStep d (z-x)) : False := by
  apply signed_triangle_obstruction hd _ hxy hyz hxz
  intro h
  apply hd
  have inv : (87 : ZMod 130) * 3 = 1 := by decide
  calc
    d = (87 * 3) * d := by rw [inv, one_mul]
    _ = 0 := by rw [mul_assoc, h, mul_zero]

private theorem no_three_torsion_in_multiples :
    ∀ d : ZMod 390, d ≠ 0 → d.val % 3 = 0 → 3*d ≠ 0 := by decide +kernel

/-- In `Z/390`, a nonzero difference divisible by 3 cannot occur up to
sign on all three edges. This applies to any three points in one coset mod 3. -/
theorem no_monochrome_triple_390 {x y z d : ZMod 390} (hd : d ≠ 0)
    (hd3 : d.val % 3 = 0)
    (hxy : SignedStep d (y-x)) (hyz : SignedStep d (z-y))
    (hxz : SignedStep d (z-x)) : False :=
  signed_triangle_obstruction hd (no_three_torsion_in_multiples d hd hd3) hxy hyz hxz

end Mod390
end

-- Source: mod390-desk/OutsideThree.lean
section
namespace Mod390

/-- Three outsiders use both nonzero residue classes, or a single class contains
three distinct quotient coordinates. -/
theorem outside_three_alternatives {A : Finset V}
    (hthree : (A.filter fun x => x.val % 3 ≠ 0).card = 3) :
    (∃ u ∈ A, ∃ v ∈ A, u.val % 3 = 1 ∧ v.val % 3 = 2) ∨
    (∃ c : Fin 3, c ≠ 0 ∧ ∃ x y z : Mod130.V, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      coset c x ∈ A ∧ coset c y ∈ A ∧ coset c z ∈ A) := by
  classical
  by_cases both : ∃ u ∈ A, ∃ v ∈ A, u.val % 3 = 1 ∧ v.val % 3 = 2
  · exact Or.inl both
  right
  let O := A.filter fun x => x.val % 3 ≠ 0
  obtain ⟨a, ha, b, hb, e, he, hab, hae, hbe⟩ :=
    Finset.two_lt_card.mp (show 2 < O.card by change 2 < (A.filter _).card; omega)
  have same (u v : V) (hu : u ∈ O) (hv : v ∈ O) : u.val % 3 = v.val % 3 := by
    obtain ⟨huA, hu0⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvA, hv0⟩ := Finset.mem_filter.mp hv
    change u.val % 3 ≠ 0 at hu0
    change v.val % 3 ≠ 0 at hv0
    by_contra differ
    rcases (show (u.val % 3 = 1 ∧ v.val % 3 = 2) ∨ (v.val % 3 = 1 ∧ u.val % 3 = 2) by omega) with h | h
    · exact both ⟨u, huA, v, hvA, h⟩
    · exact both ⟨v, hvA, u, huA, h⟩
  let c : Fin 3 := ⟨a.val % 3, Nat.mod_lt _ (by decide)⟩
  have ca : a.val % 3 = c.val := rfl
  obtain ⟨x, hx⟩ := (coset_range c a).mpr ca
  obtain ⟨y, hy⟩ := (coset_range c b).mpr (same b a hb ha)
  obtain ⟨z, hz⟩ := (coset_range c e).mpr (same e a he ha)
  have cn : c ≠ 0 := fun hc => (Finset.mem_filter.mp ha).2 (show a.val % 3 = 0 from congrArg Fin.val hc)
  refine ⟨c, cn, x, y, z, ?_, ?_, ?_, hx ▸ (Finset.mem_filter.mp ha).1, hy ▸ (Finset.mem_filter.mp hb).1, hz ▸ (Finset.mem_filter.mp he).1⟩
  · exact fun h => hab (hx.symm.trans ((congrArg (coset c) h).trans hy))
  · exact fun h => hbe (hy.symm.trans ((congrArg (coset c) h).trans hz))
  · exact fun h => hae (hx.symm.trans ((congrArg (coset c) h).trans hz))

/-- Independently of whether both classes occur, some two outsiders give distinct
coordinates in one nonzero coset. -/
theorem outside_three_pair {A : Finset V}
    (hthree : (A.filter fun x => x.val % 3 ≠ 0).card = 3) :
    ∃ c : Fin 3, c ≠ 0 ∧ ∃ x y : Mod130.V, x ≠ y ∧ coset c x ∈ A ∧ coset c y ∈ A := by
  classical
  let O := A.filter fun x => x.val % 3 ≠ 0
  have small : ({1, 2} : Finset ℕ).card < O.card := by rw [show O.card = 3 from hthree]; decide
  have hits : Set.MapsTo (fun x : V => x.val % 3) (O : Set V) (({1, 2} : Finset ℕ) : Set ℕ) := by
    intro x hx
    have hn : x.val % 3 ≠ 0 := (Finset.mem_filter.mp hx).2
    change x.val % 3 ∈ ({1, 2} : Finset ℕ)
    rw [Finset.mem_insert, Finset.mem_singleton]
    omega
  obtain ⟨u, hu, v, hv, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to small hits
  let c : Fin 3 := ⟨u.val % 3, Nat.mod_lt _ (by decide)⟩
  obtain ⟨x, hx⟩ := (coset_range c u).mpr rfl
  obtain ⟨y, hy⟩ := (coset_range c v).mpr heq.symm
  refine ⟨c, (fun h => (Finset.mem_filter.mp hu).2 (show u.val % 3 = 0 from congrArg Fin.val h)),
    x, y, (fun h => hne (hx.symm.trans ((congrArg (coset c) h).trans hy))),
    hx ▸ (Finset.mem_filter.mp hu).1, hy ▸ (Finset.mem_filter.mp hv).1⟩

end Mod390
end

-- Source: mod390-desk/Mixed390.lean
section
namespace Mod390

theorem outside_zero_coset {u : V} (h : u.val % 3 ≠ 0) (b : Mod130.V) : u ≠ coset 0 b := by
  intro e
  exact h ((coset_range 0 u).mp ⟨b,e.symm⟩)

theorem outside_zero_map {u : V} (h : u.val % 3 ≠ 0) (S : Finset Mod130.V) :
    u ∉ S.map (coset 0) := by
  intro hu
  obtain ⟨b,_,e⟩ := Finset.mem_map.mp hu
  exact outside_zero_coset h b e.symm

theorem zero_subset_map {A : Finset V} {B : Finset Mod130.V}
    (hB : ∀ x ∈ B, coset 0 x ∈ A) {a : Mod130.V} {S : Finset Mod130.V} (hS : S ⊆ B.erase a) :
    S.map (coset 0) ⊆ A.erase (coset 0 a) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨hn,hxB⟩ := Finset.mem_erase.mp (hS hx)
  exact Finset.mem_erase.mpr ⟨fun e => hn ((coset 0).injective e), hB _ hxB⟩

theorem mixed_outsider_collision {A : Finset V} {B : Finset Mod130.V}
    (hB : ∀ x ∈ B, coset 0 x ∈ A) {u v : V} (hu : u ∈ A) (hv : v ∈ A)
    (h1 : u.val % 3 = 1) (h2 : v.val % 3 = 2)
    (cover : ∀ s : Mod130.V, ∃ a ∈ B, Mod130.Differences.Difference a (B.erase a) (s-2*a)) : Collision A := by
  classical
  have hsum : (u+v).val % 3 = 0 := by rw [ZMod.val_add]; omega
  obtain ⟨s,hs⟩ := (coset_range 0 (u+v)).mpr hsum
  change triple s + (0 : Fin 3).val = u+v at hs
  simp only [Fin.val_zero, Nat.cast_zero, add_zero] at hs
  obtain ⟨a,ha,S,hS,T,hT,hd⟩ := cover s
  have h1' : u.val % 3 ≠ 0 := by omega
  have h2' : v.val % 3 ≠ 0 := by omega
  have huv : u ≠ v := by intro h; subst v; omega
  have vout := outside_zero_map h2' T
  have uout : u ∉ insert v (T.map (coset 0)) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨huv,outside_zero_map h1' T⟩
  have zeroapply (b : Mod130.V) : coset 0 b = triple b := by
    change triple b + ((0 : Fin 3).val : V) = triple b
    simp
  have eq := congrArg (fun z => triple z) hd
  simp only [map_sub, two_mul, map_add, hs] at eq
  refine ⟨coset 0 a,hB a ha, S.map (coset 0), zero_subset_map hB hS,
    insert u (insert v (T.map (coset 0))),
    Finset.insert_subset (Finset.mem_erase.mpr ⟨outside_zero_coset h1' a,hu⟩)
      (Finset.insert_subset (Finset.mem_erase.mpr ⟨outside_zero_coset h2' a,hv⟩) (zero_subset_map hB hT)),?_,?_⟩
  · intro e
    exact outside_zero_map h1' S (e ▸ Finset.mem_insert_self u _)
  · change centeredSum (coset 0 a) (S.map (coset 0)) = ∑ z ∈ insert u (insert v (T.map (coset 0))), (z-coset 0 a)
    rw [Finset.sum_insert uout, Finset.sum_insert vout]
    change centeredSum (coset 0 a) (S.map (coset 0)) = (u-coset 0 a)+((v-coset 0 a)+centeredSum (coset 0 a) (T.map (coset 0)))
    rw [centered_coset, centered_coset, zeroapply]
    linear_combination eq

end Mod390
end

-- Source: mod390-desk/ThreeOutside390.lean
section
namespace Mod390

/-- On a collision-free six-set, one globally missing difference determines the
only two possible missing differences. In that case the two-outsider mixed shifts
are all covered. These are the finite facts needed from the mod-130 enumeration. -/
def SixCriterion : Prop := ∀ B : Finset Mod130.V,
  B.card = 6 → 0 ∈ B → 1 ∈ B → Mod130.InternalUnique B →
  ∀ d : Mod130.V, d ≠ 0 →
  (∀ a ∈ B, ¬ Mod130.Differences.Difference a (B.erase a) d) →
  (∀ j : Mod130.V, (∀ a ∈ B, ¬ Mod130.Differences.Difference a (B.erase a) j) →
    SignedStep d j) ∧
  (∀ s : Mod130.V, ∃ a ∈ B, Mod130.Differences.Difference a (B.erase a) (s-2*a))

/-- The finite quotient criterion precludes a normalized nine-set with three
outsiders. In the mixed case the sum of two outsiders gives a collision; in the
single-coset case three outsiders would form a signed monochromatic triangle. -/
theorem three_outside_of_six_certificate (certificate : SixCriterion)
    {A : Finset V} (hcard : A.card = 9) (h0 : 0 ∈ A) (h3 : 3 ∈ A)
    (hthree : (A.filter fun x => x.val%3 ≠ 0).card = 3) : Collision A := by
  by_contra hfree
  obtain ⟨B, hBcard, hB0, hB1, hunique, hB⟩ := six_zero_part hcard h0 h3 hfree hthree
  obtain ⟨c,hc,x,y,hne,hx,hy⟩ := outside_three_pair hthree
  have hd : y-x ≠ 0 := sub_ne_zero.mpr hne.symm
  obtain ⟨single,cover⟩ := certificate B hBcard hB0 hB1 hunique (y-x) hd
    (same_class_missing hfree hB hc hx hy hne)
  rcases outside_three_alternatives hthree with mixed | mono
  · obtain ⟨u,hu,v,hv,h1,h2⟩ := mixed
    exact hfree (mixed_outsider_collision hB hu hv h1 h2 cover)
  · obtain ⟨t,ht,i,j,k,hij,hjk,hik,hi,hj,hk⟩ := mono
    exact no_monochrome_triple_130 hd
      (single (j-i) (same_class_missing hfree hB ht hi hj hij))
      (single (k-j) (same_class_missing hfree hB ht hj hk hjk))
      (single (k-i) (same_class_missing hfree hB ht hi hk hik))

end Mod390
end

-- Source: mod130-dec10/Check130.lean
section
namespace Mod130.Check

abbrev Row := Nat × Nat

def full : Nat := 2^130 - 1
def rot (m d : Nat) : Nat := ((m <<< d) &&& full) ||| (m >>> (130-d))
def gap (a b : Nat) : Nat := (a+130-b)%130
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

def covered : Nat → List Row → Nat → Bool
  | 0, _, _ => false
  | n+1, rs, pool =>
    (members 130 pool).all (fun b =>
      match next rs b with
      | none => true
      | some t => covered n t (after pool b t))

def base (g : Nat) : List Row := [(0,extend 1 0 g),(g,extend 1 g 0)]
def initialPool (g : Nat) : Nat := full ^^^ forbidden (base g)
def verify (g : Nat) : Bool := covered 5 (base g) (initialPool g)

end Mod130.Check
end

-- Source: mod130-dec10/Check130Basic.lean
section
namespace Mod130

theorem internalUnique_iff_noCollision {B : Finset V} :
    InternalUnique B ↔ ¬ Collision B := by
  constructor
  · rintro h ⟨a, ha, S, hS, T, hT, hne, heq⟩
    exact hne (h a ha S hS T hT heq)
  · intro h a ha S hS T hT heq
    by_contra hne
    exact h ⟨a, ha, S, hS, T, hT, hne, heq⟩

end Mod130
end

-- Source: mod130-dec10/Check130Rows.lean
section
/- Adapted from the modulo-110 proof in jacklarmer/open-math-agents, commit 3d78218a7eb718b84749c55e53b8e3080a82ba90 (Mod330OriginalH1.zip). -/

namespace Mod130.Rows

open Finset Differences

def points (rs : List Check.Row) : Finset V :=
  (rs.map (fun r => (r.1 : V))).toFinset

def OK (rs : List Check.Row) : Prop :=
  (rs.map (fun r => (r.1 : V))).Nodup ∧
    ∀ r ∈ rs, r.1 < 130 ∧ TracksD r.2 (r.1 : V) ((points rs).erase (r.1 : V))

theorem row_mem {rs : List Check.Row} {r : Check.Row} (hr : r ∈ rs) :
    (r.1 : V) ∈ points rs :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)

theorem gap_val (x a : V) : Check.gap x.val a.val = (x-a).val := by
  have bound : a.val ≤ x.val + 130 := by have := a.val_lt; omega
  have h : ((x.val + 130 - a.val : ℕ) : V) = x-a := by
    rw [Nat.cast_sub bound, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [show ((130 : ℕ) : V) = 0 by decide, add_zero]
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
    (hr : ∀ r ∈ rs, r.1 < 130 ∧ (r.1 : V) ∈ B.erase b ∧ (r.1 : V) ∉ X) :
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
    (hU : Mod130.InternalUnique B) (hr : OK rs) (hsub : points rs ⊆ B)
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

end Mod130.Rows
end

-- Source: mod130-dec10/Check130Base.lean
section
namespace Mod130.Rows

open Differences

theorem base_points (g : ℕ) : points (Check.base g) = ({0, (g : V)} : Finset V) := by
  simp [points, Check.base]

private theorem singleton_row (a x : V) :
    TracksD (Check.extend 1 a.val x.val) a {x} := by
  rw [Check.extend, gap_val, gap_val]
  exact tracksD_insert (tracksD_empty a) (Finset.notMem_empty x)

/-- Each seed row tracks differences of the singleton consisting of the other seed point. -/
theorem base_ok {g : ℕ} (hpos : 0 < g) (hlt : g < 130) : OK (Check.base g) := by
  have hv : (g : V).val = g := ZMod.val_natCast_of_lt hlt
  have hne : (g : V) ≠ 0 := by
    intro he
    rw [he, ZMod.val_zero] at hv
    omega
  refine ⟨by simp [Check.base, hne.symm], ?_⟩
  intro r hr
  simp only [Check.base, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · change 0 < 130 ∧ TracksD _ 0 ((points (Check.base g)).erase 0)
    rw [base_points]
    refine ⟨by decide, ?_⟩
    simpa [hv, hne, hne.symm] using singleton_row 0 (g : V)
  · change g < 130 ∧ TracksD _ (g : V) ((points (Check.base g)).erase (g : V))
    rw [base_points]
    refine ⟨hlt, ?_⟩
    simpa [hv, hne, hne.symm, Finset.erase_insert_of_ne] using singleton_row (g : V) 0


end Mod130.Rows
end

-- Source: mod130-dec10/Check130Pools.lean
section
namespace Mod130.Pools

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

private theorem full_bit {y : ℕ} (hy : y < 130) : Check.full.testBit y = true :=
  (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true hy)

theorem forbidden_false {rs : List Check.Row} {y : ℕ}
    (h : ∀ r ∈ rs, (Check.rot r.2 r.1).testBit y = false) :
    (Check.forbidden rs).testBit y = false :=
  fold_or_false rs (fun r => Check.rot r.2 r.1) y h

theorem pool_bound_after (p b : ℕ) (rs : List Check.Row) (hp : p < 2^130) :
    Check.after p b rs < 2^130 :=
  Nat.lt_of_le_of_lt Nat.and_le_left hp

theorem initial_bound {g : ℕ} (hg : g < 130) : Check.initialPool g < 2^130 := by
  have bounded : ∀ i : Fin 130, Check.initialPool i.val < 2^130 := by decide +kernel
  exact bounded ⟨g, hg⟩

/-- The order cutoff and row exclusions retain larger, admissible candidates. -/
theorem after_hit {p b y : ℕ} (rs : List Check.Row) (hy : y < 130) (hby : b < y)
    (hp : p.testBit y = true) (hforb : ∀ r ∈ rs, (Check.rot r.2 r.1).testBit y = false) :
    (Check.after p b rs).testBit y = true := by
  simp only [Check.after, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or,
    Nat.testBit_two_pow_sub_one, full_bit hy, forbidden_false hforb, hp,
    decide_eq_false (show ¬ y < b + 1 by omega)]
  rfl

theorem initial_hit {g y : ℕ} (hy : y < 130)
    (hforb : ∀ r ∈ Check.base g, (Check.rot r.2 r.1).testBit y = false) :
    (Check.initialPool g).testBit y = true := by
  rw [Check.initialPool, Nat.testBit_xor, full_bit hy, forbidden_false hforb]
  rfl

end Mod130.Pools
end

-- Source: mod130-dec10/Check130Ordered.lean
section
namespace Mod130.Ordered

/-- Extend a partial set by the least unused residue, leaving only larger residues. -/
theorem exists_next_by_val {A W : Finset (ZMod 130)} (hin : W ⊆ A)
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
    hyout ((ZMod.val_injective 130 h) ▸ Finset.mem_insert_self x W)
  exact lt_of_le_of_ne (hmin y (Finset.mem_sdiff.mpr ⟨hy, hnot⟩)) hne

end Mod130.Ordered
end

-- Source: mod130-dec10/Check130Semantics.lean
section
namespace Mod130.Check

/-- For a valid extension, no old center can forbid the next point. -/
theorem forbidden_clear {B : Finset V} {rs : List Row} {y : V}
    (hU : Mod130.InternalUnique B) (hr : Rows.OK rs) (hsub : Rows.points rs ⊆ B)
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
theorem covered_excludes {B : Finset V} (hcard : B.card = 7)
    (hU : Mod130.InternalUnique B) :
    ∀ (n : ℕ) (rs : List Row) (pool : ℕ), Rows.OK rs → Rows.points rs ⊆ B →
      (Rows.points rs).card + n = 7 → pool < 2^130 →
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
    change (members 130 pool).all _ = true at hc
    have hbranch := List.all_eq_true.mp hc b.val hchoice
    rw [hnext] at hbranch
    have hsubts : Rows.points ts ⊆ B := by simpa only [hpts] using hsub'
    apply ih ts (after pool b.val ts) hrows' hsubts
    · rw [hpts, hcount']
      omega
    · exact Pools.pool_bound_after pool b.val ts hp
    · intro y hy hf
      have fresh : y ∉ insert b (Rows.points rs) := by simpa only [hpts] using hf
      exact Pools.after_hit ts y.val_lt (hleast y hy fresh)
        (choices y hy (fun e => fresh (Finset.mem_insert_of_mem e)))
        (forbidden_clear hU hrows' hsubts hy hf)
    · exact hbranch

/-- If the exhaustive five-point extension search returns true, a seven-set
containing the two seed points cannot have distinct centered sums at every anchor. -/
theorem verify_sound {g : ℕ} (hg : 0 < g) (hg' : g < 130) (hcheck : verify g = true)
    {B : Finset V} (hcard : B.card = 7) (h0 : 0 ∈ B) (hpiv : (g : V) ∈ B)
    (hU : InternalUnique B) : False := by
  have hsub : Rows.points (base g) ⊆ B := by
    rw [Rows.base_points g]
    exact Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr hpiv)
  apply covered_excludes hcard hU 5 (base g) (initialPool g) (Rows.base_ok hg hg') hsub _
    (Pools.initial_bound hg') _ hcheck
  · have hne : (0 : V) ≠ (g : V) := by
      intro he
      have he' := congrArg ZMod.val he
      rw [ZMod.val_zero, ZMod.val_natCast_of_lt hg'] at he'
      omega
    simp [Rows.base_points, hne]
  · intro y hy hf
    exact Pools.initial_hit y.val_lt (forbidden_clear hU (Rows.base_ok hg hg') hsub hy hf)

end Mod130.Check
end

-- Source: mod390-exception-complete/ExceptionCheck.lean
section
namespace Mod130.Except

open Check

def unionRows (rs : List Row) : Nat := rs.foldl (fun m r => m ||| r.2) 0

def shiftedRows (rs : List Row) : Nat :=
  rs.foldl (fun m r => m ||| rot r.2 ((2*r.1)%130)) 0

/-- Either every difference occurs, or all missing differences have one
absolute residue and every residue occurs after shifting each row by twice its center. -/
def leaf (rs : List Row) : Bool :=
  let u := unionRows rs
  let m := (full ^^^ u).log2
  u == full || (((u ||| (1 <<< m) ||| (1 <<< (130-m))) == full) && (shiftedRows rs == full))

def covered : Nat → List Row → Nat → Bool
  | 0, rs, _ => leaf rs
  | n+1, rs, pool =>
    unionRows rs == full || (members 130 pool).all (fun b =>
      match next rs b with
      | none => true
      | some t => covered n t (after pool b t))

def verify := covered 4 (base 1) (initialPool 1)

end Mod130.Except
end

-- Source: mod390-exception-complete/ExceptionSound.lean
section
namespace Mod130.Except

/-- A difference absent from a six-set is absent from the union of the tracked rows
for any valid partial subset. -/
theorem missing_bit_false {B : Finset V} {d : V} {rs : List Check.Row}
    (hmissing : ∀ a ∈ B, ¬ Differences.Difference a (B.erase a) d)
    (hr : Rows.OK rs) (hsub : Rows.points rs ⊆ B) :
    (unionRows rs).testBit d.val = false := by
  unfold unionRows
  apply List.foldlRecOn (motive := fun m : ℕ => m.testBit d.val = false)
  · simp
  · intro m hm r hrmem
    have row : r.2.testBit d.val = false := by
      apply Bool.eq_false_iff.mpr
      intro bit
      obtain ⟨S, hS, T, hT, he⟩ := ((hr.2 r hrmem).2.2 d).mp bit
      exact hmissing _ (hsub (Rows.row_mem hrmem))
        ⟨S,hS.trans (Finset.erase_subset_erase _ hsub),
          T,hT.trans (Finset.erase_subset_erase _ hsub),he⟩
    simp only [Nat.testBit_or,hm,row,Bool.false_or]

theorem missing_not_full {B : Finset V} {d : V} {rs : List Check.Row}
    (hmissing : ∀ a ∈ B, ¬ Differences.Difference a (B.erase a) d)
    (hr : Rows.OK rs) (hsub : Rows.points rs ⊆ B) : unionRows rs ≠ Check.full := by
  intro h
  have absent := missing_bit_false hmissing hr hsub
  have bit : Check.full.testBit d.val = true :=
    (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true d.val_lt)
  rw [h, bit] at absent
  contradiction

private theorem covered_sound {B : Finset V} {d : V} (hcard : B.card = 6)
    (hU : InternalUnique B) (hmissing : ∀ a ∈ B, ¬ Differences.Difference a (B.erase a) d) :
    ∀ (n : ℕ) (rs : List Check.Row) (pool : ℕ), Rows.OK rs → Rows.points rs ⊆ B →
      (Rows.points rs).card + n = 6 → pool < 2^130 →
      (∀ y ∈ B, y ∉ Rows.points rs → pool.testBit y.val = true) →
      covered n rs pool = true →
      ∃ ts : List Check.Row, Rows.OK ts ∧ Rows.points ts = B ∧
        leaf ts = true ∧ unionRows ts ≠ Check.full := by
  intro n
  induction n with
  | zero =>
    intro rs pool hr hsub count _ _ hc
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact ⟨rs,hr,heq,hc,missing_not_full hmissing hr hsub⟩
  | succ n ih =>
    intro rs pool hr hsub count hp choices hc
    have hlt : (Rows.points rs).card < B.card := by omega
    obtain ⟨b,hb,hnew,hsub',hcount',hleast⟩ := Ordered.exists_next_by_val hsub hlt
    have hchoice := Pools.mem_members hp (choices b hb hnew)
    obtain ⟨ts,hnext,hrows',hpts⟩ := Rows.next_sound hU hr hsub hb hnew
    simp only [covered, Bool.or_eq_true, beq_iff_eq] at hc
    have hbranch := List.all_eq_true.mp (hc.resolve_left (missing_not_full hmissing hr hsub)) b.val hchoice
    rw [hnext] at hbranch
    have hsubts : Rows.points ts ⊆ B := by simpa only [hpts] using hsub'
    apply ih ts (Check.after pool b.val ts) hrows' hsubts
    · rw [hpts, hcount']; omega
    · exact Pools.pool_bound_after pool b.val ts hp
    · intro y hy hf
      have fresh : y ∉ insert b (Rows.points rs) := by simpa only [hpts] using hf
      exact Pools.after_hit ts y.val_lt (hleast y hy fresh)
        (choices y hy (fun e => fresh (Finset.mem_insert_of_mem e)))
        (Check.forbidden_clear hU hrows' hsubts hy hf)
    · exact hbranch

/-- The least-unused-point search visits a terminal state whose rows track exactly
the six given points whenever they omit a centered difference at every anchor. -/
theorem verify_sound {B : Finset V} (hcheck : verify = true) (hcard : B.card = 6)
    (h0 : 0 ∈ B) (h1 : 1 ∈ B) (hU : InternalUnique B) {d : V}
    (hmissing : ∀ a ∈ B, ¬ Differences.Difference a (B.erase a) d) :
    ∃ rs : List Check.Row, Rows.OK rs ∧ Rows.points rs = B ∧
      leaf rs = true ∧ unionRows rs ≠ Check.full := by
  have hsub : Rows.points (Check.base 1) ⊆ B := by
    simpa [Rows.base_points, Finset.insert_subset_iff] using And.intro h0 h1
  have hrows : Rows.OK (Check.base 1) := Rows.base_ok (by decide) (by decide)
  apply covered_sound hcard hU hmissing 4 (Check.base 1) (Check.initialPool 1)
    hrows hsub _ (Pools.initial_bound (by decide)) _ hcheck
  · rw [Rows.base_points]; decide
  · intro y hy hf
    exact Pools.initial_hit y.val_lt (Check.forbidden_clear hU hrows hsub hy hf)

end Mod130.Except
end

-- Source: mod390-exception-complete/ExceptionLeaf.lean
section
namespace Mod130.Except

private theorem zero_bit_of_rows {rs : List Check.Row} (f : Check.Row → ℕ) (i : ℕ)
    (h : ∀ r ∈ rs, (f r).testBit i = false) :
    (rs.foldl (fun m r => m ||| f r) 0).testBit i = false := by
  apply List.foldlRecOn (motive := fun m : ℕ => m.testBit i = false)
  · simp
  · intro m hm r hr
    simp only [Nat.testBit_or, hm, h r hr, Bool.false_or]

private theorem full_on (z : V) : Check.full.testBit z.val = true :=
  (Nat.testBit_two_pow_sub_one 130 z.val).trans (decide_eq_true z.val_lt)

private theorem union_bound {rs : List Check.Row} (hr : Rows.OK rs) : unionRows rs < 2^130 := by
  unfold unionRows
  apply List.foldlRecOn (motive := fun m : ℕ => m < 2^130)
  · decide
  · intro m hm r h
    exact Nat.or_lt_two_pow hm (hr.2 r h).2.1

/-- A passing exceptional leaf omits at most one pair of opposite differences,
and the union of all the rows translated by twice their individual centers is full. -/
theorem leaf_sound {rs : List Check.Row} {B : Finset V} (hr : Rows.OK rs)
    (heq : Rows.points rs = B) (hcheck : leaf rs = true) (hnf : unionRows rs ≠ Check.full) :
    ∃ g : V,
      (∀ d : V, (∀ a ∈ B, ¬ Differences.Difference a (B.erase a) d) → d = g ∨ d = -g) ∧
      (∀ z : V, ∃ a ∈ B, Differences.Difference a (B.erase a) (z-2*a)) := by
  subst B
  let m := (Check.full ^^^ unionRows rs).log2
  change ((unionRows rs == Check.full) ||
    (((unionRows rs ||| (1 <<< m) ||| (1 <<< (130-m))) == Check.full) &&
      (shiftedRows rs == Check.full))) = true at hcheck
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, hnf, false_or] at hcheck
  have hm : m < 130 := by
    by_cases hz : (Check.full ^^^ unionRows rs) = 0
    · simp [m, hz]
    · exact (Nat.log2_lt hz).mpr (Nat.xor_lt_two_pow (by decide : Check.full < 2^130) (union_bound hr))
  refine ⟨(m : V), ?_, ?_⟩
  · intro d hmissing
    have hbit : (unionRows rs).testBit d.val = false := by
      apply zero_bit_of_rows Prod.snd
      intro r h
      exact Bool.eq_false_iff.mpr fun hb =>
        hmissing (r.1 : V) (Rows.row_mem h) (((hr.2 r h).2.2 d).mp hb)
    have holes := congrArg (fun n : ℕ => n.testBit d.val) hcheck.1
    change (unionRows rs ||| (1 <<< m) ||| (1 <<< (130-m))).testBit d.val = _ at holes
    rw [full_on] at holes
    simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, hbit, Bool.false_or,
      Bool.or_eq_true, decide_eq_true_eq] at holes
    rcases holes with h | h
    · left
      apply ZMod.val_injective
      rw [ZMod.val_natCast_of_lt hm]
      omega
    · right
      calc d = (d.val : V) := (ZMod.natCast_zmod_val d).symm
           _ = ((130-m : ℕ) : V) := congrArg (fun n : ℕ => (n : V)) h.symm
           _ = -(m : V) := by rw [Nat.cast_sub (by omega),show ((130:ℕ) : V)=0 by decide,zero_sub]
  · intro z
    have hbit : (shiftedRows rs).testBit z.val = true := by rw [hcheck.2, full_on]
    by_contra! hmiss
    have clear : (shiftedRows rs).testBit z.val = false := by
      apply zero_bit_of_rows (fun r => Check.rot r.2 ((2*r.1)%130))
      intro r h
      let a : V := r.1
      have spec := (hr.2 r h).2
      have value : (2*a).val = (2*r.1)%130 := by
        rw [show 2*a = ((2*r.1 : ℕ) : V) by simp [a], ZMod.val_natCast]
      change (Bits.rot r.2 ((2*r.1)%130)).testBit z.val = false
      rw [← value, Differences.testBit_rot _ spec.1]
      exact Bool.eq_false_iff.mpr fun hb => hmiss a (Rows.row_mem h) ((spec.2 _).mp hb)
    simp_all


end Mod130.Except
end

-- Source: mod390-desk/ThreeOutsideKernel.lean
section
namespace Mod390

theorem sixCriterion_of_checked (hc : Mod130.Except.verify = true) : SixCriterion := by
  intro B hB h0 h1 hU d _ missing
  obtain ⟨rs, hrows, hpoints, hleaf, hnf⟩ := Mod130.Except.verify_sound hc hB h0 h1 hU missing
  obtain ⟨g, signs, shifted⟩ := Mod130.Except.leaf_sound hrows hpoints hleaf hnf
  refine ⟨?_, shifted⟩
  intro j missj
  rcases signs d missing with eq | eq <;> rw [eq]
  · exact signs j missj
  · simpa only [SignedStep, neg_neg, or_comm] using signs j missj

/-- The exact normalized three-outsider theorem follows from a closed Boolean
computation on anchored six-sets in `Z/130`. -/
theorem three_outside_of_checked (hc : Mod130.Except.verify = true)
    {A : Finset V} (hcard : A.card = 9) (h0 : 0 ∈ A) (h3 : 3 ∈ A)
    (hthree : (A.filter fun x => x.val%3 ≠ 0).card = 3) : Collision A :=
  three_outside_of_six_certificate (sixCriterion_of_checked hc) hcard h0 h3 hthree

end Mod390
end

-- Source: mod130-dec10/Check130Parts.lean
section
namespace Mod130.Check

def checkedPair (g x y : Nat) : Bool :=
  match next (base g) x with
  | none => true
  | some rx =>
    let p := after (initialPool g) x rx
    match next rx y with
    | none => true
    | some ry => covered 3 ry (after p y ry)

def checkedFirst (g x : Nat) : Bool :=
  match next (base g) x with
  | none => true
  | some rx => covered 4 rx (after (initialPool g) x rx)

def secondDomain (g x : Nat) : List Nat :=
  match next (base g) x with
  | none => []
  | some r => members 130 (after (initialPool g) x r)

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

theorem verify_of_first {g : Nat} (h : ∀ x ∈ members 130 (initialPool g), checkedFirst g x = true) :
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
    change covered (3+1) rx (after (initialPool g) x rx) = true
    rw [covered]
    apply List.all_eq_true.mpr
    intro y hy
    have hy' : y ∈ ys := he ▸ (by simpa only [secondDomain,eqx] using hy)
    have h' := fromEvery h y hy'
    cases hn : next rx y <;> simpa only [checkedPair,eqx,hn] using h'

end Mod130.Check
end

-- Source: mod390-exception-complete/ExceptionParts.lean
section
namespace Mod130.Except

open Check

def checkedPair (x y : Nat) : Bool :=
  match next (base 1) x with
  | none => true
  | some rx =>
    let p := after (initialPool 1) x rx
    match next rx y with
    | none => true
    | some ry => Except.covered 2 ry (after p y ry)

def checkedFirst (x : Nat) : Bool :=
  match next (base 1) x with
  | none => true
  | some rx => Except.covered 3 rx (after (initialPool 1) x rx)

theorem verify_of_first (h : ∀ x ∈ members 130 (initialPool 1), Except.checkedFirst x = true) :
    Except.verify = true := by
  rw [Except.verify, Except.covered, Bool.or_eq_true_iff]
  apply Or.inr (List.all_eq_true.mpr ?_)
  intro x hx
  exact h x hx

theorem first_of_domain {x : Nat} {ys : List Nat} (he : secondDomain 1 x = ys)
    (h : Every (fun y => Except.checkedPair x y = true) ys) : Except.checkedFirst x = true := by
  cases eqx : next (base 1) x with
  | none => simp [Except.checkedFirst,eqx]
  | some rx =>
    simp only [Except.checkedFirst,eqx]
    change Except.covered (2+1) rx (after (initialPool 1) x rx) = true
    rw [Except.covered, Bool.or_eq_true_iff]
    apply Or.inr (List.all_eq_true.mpr ?_)
    intro y hy
    have h' := fromEvery h y (he ▸ (by simpa only [secondDomain,eqx] using hy))
    cases hn : next rx y <;> simpa only [Except.checkedPair,eqx,hn] using h'

end Mod130.Except
end

-- Source: mod390-exception-complete/ExceptionSector0.lean
section
namespace Mod130.Except.Cert
private def ys128 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok128 : checkedFirst 128 = true := by
  apply first_of_domain (ys := ys128) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys104 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok104 : checkedFirst 104 = true := by
  apply first_of_domain (ys := ys104) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys80 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok80 : checkedFirst 80 = true := by
  apply first_of_domain (ys := ys80) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys56 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok56 : checkedFirst 56 = true := by
  apply first_of_domain (ys := ys56) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys32 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 96, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok32 : checkedFirst 32 = true := by
  apply first_of_domain (ys := ys32) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys8 : List Nat := [128, 127, 126, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 22, 21, 20, 19, 18, 17, 14, 13, 12, 11, 10]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok8 : checkedFirst 8 = true := by
  apply first_of_domain (ys := ys8) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Except.Cert
end

-- Source: mod390-exception-complete/ExceptionSector1.lean
section
namespace Mod130.Except.Cert
private def ys127 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok127 : checkedFirst 127 = true := by
  apply first_of_domain (ys := ys127) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys103 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok103 : checkedFirst 103 = true := by
  apply first_of_domain (ys := ys103) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys79 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok79 : checkedFirst 79 = true := by
  apply first_of_domain (ys := ys79) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys55 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok55 : checkedFirst 55 = true := by
  apply first_of_domain (ys := ys55) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys31 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 97, 96, 95, 94, 93, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok31 : checkedFirst 31 = true := by
  apply first_of_domain (ys := ys31) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys7 : List Nat := [128, 127, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 19, 18, 17, 16, 15, 12, 11, 10, 9]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok7 : checkedFirst 7 = true := by
  apply first_of_domain (ys := ys7) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Except.Cert
end

-- Source: mod390-exception-complete/ExceptionSector2.lean
section
namespace Mod130.Except.Cert
private def ys126 : List Nat := [128]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok126 : checkedFirst 126 = true := by
  apply first_of_domain (ys := ys126) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys102 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok102 : checkedFirst 102 = true := by
  apply first_of_domain (ys := ys102) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys78 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok78 : checkedFirst 78 = true := by
  apply first_of_domain (ys := ys78) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys54 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok54 : checkedFirst 54 = true := by
  apply first_of_domain (ys := ys54) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys30 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 98, 97, 96, 95, 94, 93, 92, 91, 90, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok30 : checkedFirst 30 = true := by
  apply first_of_domain (ys := ys30) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys6 : List Nat := [128, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 16, 15, 14, 13, 10, 9, 8]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok6 : checkedFirst 6 = true := by
  apply first_of_domain (ys := ys6) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Except.Cert
end

-- Source: mod390-exception-complete/ExceptionSector3.lean
section
namespace Mod130.Except.Cert
private def ys125 : List Nat := [128, 127]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok125 : checkedFirst 125 = true := by
  apply first_of_domain (ys := ys125) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys101 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok101 : checkedFirst 101 = true := by
  apply first_of_domain (ys := ys101) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys77 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok77 : checkedFirst 77 = true := by
  apply first_of_domain (ys := ys77) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys53 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok53 : checkedFirst 53 = true := by
  apply first_of_domain (ys := ys53) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys29 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok29 : checkedFirst 29 = true := by
  apply first_of_domain (ys := ys29) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys5 : List Nat := [123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 13, 12, 11, 8, 7]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok5 : checkedFirst 5 = true := by
  apply first_of_domain (ys := ys5) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Except.Cert
end

-- Source: mod390-exception-complete/ExceptionSector4.lean
section
namespace Mod130.Except.Cert
private def ys124 : List Nat := [128, 127, 126]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok124 : checkedFirst 124 = true := by
  apply first_of_domain (ys := ys124) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys100 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok100 : checkedFirst 100 = true := by
  apply first_of_domain (ys := ys100) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys76 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok76 : checkedFirst 76 = true := by
  apply first_of_domain (ys := ys76) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys52 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok52 : checkedFirst 52 = true := by
  apply first_of_domain (ys := ys52) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys28 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok28 : checkedFirst 28 = true := by
  apply first_of_domain (ys := ys28) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys4 : List Nat := [124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 10, 9, 6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok4 : checkedFirst 4 = true := by
  apply first_of_domain (ys := ys4) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Except.Cert
end

-- Source: mod390-exception-complete/ExceptionSector5.lean
section
namespace Mod130.Except.Cert
private def ys123 : List Nat := [128, 127, 126, 125]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok123 : checkedFirst 123 = true := by
  apply first_of_domain (ys := ys123) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys99 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok99 : checkedFirst 99 = true := by
  apply first_of_domain (ys := ys99) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys75 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok75 : checkedFirst 75 = true := by
  apply first_of_domain (ys := ys75) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys51 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok51 : checkedFirst 51 = true := by
  apply first_of_domain (ys := ys51) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys27 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok27 : checkedFirst 27 = true := by
  apply first_of_domain (ys := ys27) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys3 : List Nat := [125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 7]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok3 : checkedFirst 3 = true := by
  apply first_of_domain (ys := ys3) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Except.Cert
end

-- Source: mod390-exception-complete/ExceptionSector6.lean
section
namespace Mod130.Except.Cert
private def ys122 : List Nat := [128, 127, 126, 125, 124]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok122 : checkedFirst 122 = true := by
  apply first_of_domain (ys := ys122) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys98 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok98 : checkedFirst 98 = true := by
  apply first_of_domain (ys := ys98) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys74 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok74 : checkedFirst 74 = true := by
  apply first_of_domain (ys := ys74) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys50 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok50 : checkedFirst 50 = true := by
  apply first_of_domain (ys := ys50) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys26 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok26 : checkedFirst 26 = true := by
  apply first_of_domain (ys := ys26) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Except.Cert
end

-- Source: mod390-exception-complete/ExceptionSector7.lean
section
namespace Mod130.Except.Cert
private def ys121 : List Nat := [128, 127, 126, 125, 124, 123]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok121 : checkedFirst 121 = true := by
  apply first_of_domain (ys := ys121) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys97 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok97 : checkedFirst 97 = true := by
  apply first_of_domain (ys := ys97) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys73 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok73 : checkedFirst 73 = true := by
  apply first_of_domain (ys := ys73) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys49 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok49 : checkedFirst 49 = true := by
  apply first_of_domain (ys := ys49) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys25 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok25 : checkedFirst 25 = true := by
  apply first_of_domain (ys := ys25) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Except.Cert
end

-- Source: mod390-exception-complete/ExceptionSector8.lean
section
namespace Mod130.Except.Cert
private def ys120 : List Nat := [128, 127, 126, 125, 124, 123, 122]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok120 : checkedFirst 120 = true := by
  apply first_of_domain (ys := ys120) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys96 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok96 : checkedFirst 96 = true := by
  apply first_of_domain (ys := ys96) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys72 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok72 : checkedFirst 72 = true := by
  apply first_of_domain (ys := ys72) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys48 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 94, 93, 92, 91, 90, 89, 88, 87, 86, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok48 : checkedFirst 48 = true := by
  apply first_of_domain (ys := ys48) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys24 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok24 : checkedFirst 24 = true := by
  apply first_of_domain (ys := ys24) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Except.Cert
end

-- Source: mod390-exception-complete/ExceptionSector9.lean
section
namespace Mod130.Except.Cert
private def ys119 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok119 : checkedFirst 119 = true := by
  apply first_of_domain (ys := ys119) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys95 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok95 : checkedFirst 95 = true := by
  apply first_of_domain (ys := ys95) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys71 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 81, 80, 79, 78, 77, 76, 75, 74, 73]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok71 : checkedFirst 71 = true := by
  apply first_of_domain (ys := ys71) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys47 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 92, 91, 90, 89, 88, 87, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok47 : checkedFirst 47 = true := by
  apply first_of_domain (ys := ys47) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys23 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok23 : checkedFirst 23 = true := by
  apply first_of_domain (ys := ys23) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Except.Cert
end

-- Source: mod390-exception-complete/ExceptionSector10.lean
section
namespace Mod130.Except.Cert
private def ys118 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok118 : checkedFirst 118 = true := by
  apply first_of_domain (ys := ys118) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys94 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok94 : checkedFirst 94 = true := by
  apply first_of_domain (ys := ys94) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys70 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 78, 77, 76, 75, 74, 73, 72]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok70 : checkedFirst 70 = true := by
  apply first_of_domain (ys := ys70) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys46 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 90, 89, 88, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok46 : checkedFirst 46 = true := by
  apply first_of_domain (ys := ys46) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys22 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok22 : checkedFirst 22 = true := by
  apply first_of_domain (ys := ys22) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Except.Cert
end

-- Source: mod390-exception-complete/ExceptionSector11.lean
section
namespace Mod130.Except.Cert
private def ys117 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok117 : checkedFirst 117 = true := by
  apply first_of_domain (ys := ys117) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys93 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok93 : checkedFirst 93 = true := by
  apply first_of_domain (ys := ys93) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys69 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 75, 74, 73, 72, 71]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok69 : checkedFirst 69 = true := by
  apply first_of_domain (ys := ys69) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys45 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok45 : checkedFirst 45 = true := by
  apply first_of_domain (ys := ys45) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys21 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok21 : checkedFirst 21 = true := by
  apply first_of_domain (ys := ys21) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Except.Cert
end

-- Source: mod390-exception-complete/ExceptionSector12.lean
section
namespace Mod130.Except.Cert
private def ys116 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok116 : checkedFirst 116 = true := by
  apply first_of_domain (ys := ys116) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys92 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok92 : checkedFirst 92 = true := by
  apply first_of_domain (ys := ys92) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys68 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 72, 71, 70]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok68 : checkedFirst 68 = true := by
  apply first_of_domain (ys := ys68) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys44 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok44 : checkedFirst 44 = true := by
  apply first_of_domain (ys := ys44) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys20 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok20 : checkedFirst 20 = true := by
  apply first_of_domain (ys := ys20) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Except.Cert
end

-- Source: mod390-exception-complete/ExceptionSector13.lean
section
namespace Mod130.Except.Cert
private def ys115 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok115 : checkedFirst 115 = true := by
  apply first_of_domain (ys := ys115) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys91 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok91 : checkedFirst 91 = true := by
  apply first_of_domain (ys := ys91) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys67 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 69]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok67 : checkedFirst 67 = true := by
  apply first_of_domain (ys := ys67) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys43 : List Nat := [127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok43 : checkedFirst 43 = true := by
  apply first_of_domain (ys := ys43) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys19 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok19 : checkedFirst 19 = true := by
  apply first_of_domain (ys := ys19) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Except.Cert
end

-- Source: mod390-exception-complete/ExceptionSector14.lean
section
namespace Mod130.Except.Cert
private def ys114 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok114 : checkedFirst 114 = true := by
  apply first_of_domain (ys := ys114) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys90 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok90 : checkedFirst 90 = true := by
  apply first_of_domain (ys := ys90) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys66 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok66 : checkedFirst 66 = true := by
  apply first_of_domain (ys := ys66) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys42 : List Nat := [128, 127, 126, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 86, 85, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok42 : checkedFirst 42 = true := by
  apply first_of_domain (ys := ys42) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys18 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok18 : checkedFirst 18 = true := by
  apply first_of_domain (ys := ys18) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Except.Cert
end

-- Source: mod390-exception-complete/ExceptionSector15.lean
section
namespace Mod130.Except.Cert
private def ys113 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok113 : checkedFirst 113 = true := by
  apply first_of_domain (ys := ys113) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys89 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok89 : checkedFirst 89 = true := by
  apply first_of_domain (ys := ys89) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys65 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok65 : checkedFirst 65 = true := by
  apply first_of_domain (ys := ys65) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys41 : List Nat := [128, 127, 126, 125, 124, 123, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 87, 86, 85, 84, 83, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok41 : checkedFirst 41 = true := by
  apply first_of_domain (ys := ys41) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys17 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok17 : checkedFirst 17 = true := by
  apply first_of_domain (ys := ys17) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Except.Cert
end

-- Source: mod390-exception-complete/ExceptionSector16.lean
section
namespace Mod130.Except.Cert
private def ys112 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok112 : checkedFirst 112 = true := by
  apply first_of_domain (ys := ys112) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys88 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok88 : checkedFirst 88 = true := by
  apply first_of_domain (ys := ys88) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys64 : List Nat := [126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok64 : checkedFirst 64 = true := by
  apply first_of_domain (ys := ys64) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys40 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 88, 87, 86, 85, 84, 83, 82, 81, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok40 : checkedFirst 40 = true := by
  apply first_of_domain (ys := ys40) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys16 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok16 : checkedFirst 16 = true := by
  apply first_of_domain (ys := ys16) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Except.Cert
end

-- Source: mod390-exception-complete/ExceptionSector17.lean
section
namespace Mod130.Except.Cert
private def ys111 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok111 : checkedFirst 111 = true := by
  apply first_of_domain (ys := ys111) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys87 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok87 : checkedFirst 87 = true := by
  apply first_of_domain (ys := ys87) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys63 : List Nat := [128, 127, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 65]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok63 : checkedFirst 63 = true := by
  apply first_of_domain (ys := ys63) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys39 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok39 : checkedFirst 39 = true := by
  apply first_of_domain (ys := ys39) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys15 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok15 : checkedFirst 15 = true := by
  apply first_of_domain (ys := ys15) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Except.Cert
end

-- Source: mod390-exception-complete/ExceptionSector18.lean
section
namespace Mod130.Except.Cert
private def ys110 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok110 : checkedFirst 110 = true := by
  apply first_of_domain (ys := ys110) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys86 : List Nat := [128, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok86 : checkedFirst 86 = true := by
  apply first_of_domain (ys := ys86) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys62 : List Nat := [128, 127, 126, 125, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 66, 65, 64]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok62 : checkedFirst 62 = true := by
  apply first_of_domain (ys := ys62) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys38 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok38 : checkedFirst 38 = true := by
  apply first_of_domain (ys := ys38) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys14 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok14 : checkedFirst 14 = true := by
  apply first_of_domain (ys := ys14) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Except.Cert
end

-- Source: mod390-exception-complete/ExceptionSector19.lean
section
namespace Mod130.Except.Cert
private def ys109 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok109 : checkedFirst 109 = true := by
  apply first_of_domain (ys := ys109) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys85 : List Nat := [128, 127, 126, 125, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok85 : checkedFirst 85 = true := by
  apply first_of_domain (ys := ys85) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys61 : List Nat := [128, 127, 126, 125, 124, 123, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 67, 66, 65, 64, 63]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok61 : checkedFirst 61 = true := by
  apply first_of_domain (ys := ys61) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys37 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok37 : checkedFirst 37 = true := by
  apply first_of_domain (ys := ys37) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys13 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok13 : checkedFirst 13 = true := by
  apply first_of_domain (ys := ys13) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Except.Cert
end

-- Source: mod390-exception-complete/ExceptionSector20.lean
section
namespace Mod130.Except.Cert
private def ys108 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok108 : checkedFirst 108 = true := by
  apply first_of_domain (ys := ys108) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys84 : List Nat := [128, 127, 126, 125, 124, 123, 122, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok84 : checkedFirst 84 = true := by
  apply first_of_domain (ys := ys84) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys60 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 68, 67, 66, 65, 64, 63, 62]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok60 : checkedFirst 60 = true := by
  apply first_of_domain (ys := ys60) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys36 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 106, 105, 104, 103, 102, 101, 100, 99, 98, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok36 : checkedFirst 36 = true := by
  apply first_of_domain (ys := ys36) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys12 : List Nat := [128, 127, 126, 125, 124, 123, 122, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 22, 21, 20, 19, 18, 17, 16, 15, 14]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok12 : checkedFirst 12 = true := by
  apply first_of_domain (ys := ys12) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Except.Cert
end

-- Source: mod390-exception-complete/ExceptionSector21.lean
section
namespace Mod130.Except.Cert
private def ys107 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok107 : checkedFirst 107 = true := by
  apply first_of_domain (ys := ys107) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys83 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok83 : checkedFirst 83 = true := by
  apply first_of_domain (ys := ys83) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys59 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 69, 68, 67, 66, 65, 64, 63, 62, 61]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok59 : checkedFirst 59 = true := by
  apply first_of_domain (ys := ys59) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys35 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 103, 102, 101, 100, 99, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok35 : checkedFirst 35 = true := by
  apply first_of_domain (ys := ys35) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys11 : List Nat := [128, 127, 126, 125, 124, 123, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 31, 30, 29, 28, 27, 26, 25, 24, 23, 20, 19, 18, 17, 16, 15, 14, 13]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok11 : checkedFirst 11 = true := by
  apply first_of_domain (ys := ys11) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Except.Cert
end

-- Source: mod390-exception-complete/ExceptionSector22.lean
section
namespace Mod130.Except.Cert
private def ys106 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok106 : checkedFirst 106 = true := by
  apply first_of_domain (ys := ys106) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys82 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok82 : checkedFirst 82 = true := by
  apply first_of_domain (ys := ys82) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys58 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok58 : checkedFirst 58 = true := by
  apply first_of_domain (ys := ys58) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys34 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 100, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok34 : checkedFirst 34 = true := by
  apply first_of_domain (ys := ys34) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys10 : List Nat := [128, 127, 126, 125, 124, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 28, 27, 26, 25, 24, 23, 22, 21, 18, 17, 16, 15, 14, 13, 12]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok10 : checkedFirst 10 = true := by
  apply first_of_domain (ys := ys10) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Except.Cert
end

-- Source: mod390-exception-complete/ExceptionSector23.lean
section
namespace Mod130.Except.Cert
private def ys105 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok105 : checkedFirst 105 = true := by
  apply first_of_domain (ys := ys105) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys81 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok81 : checkedFirst 81 = true := by
  apply first_of_domain (ys := ys81) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys57 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok57 : checkedFirst 57 = true := by
  apply first_of_domain (ys := ys57) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys33 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok33 : checkedFirst 33 = true := by
  apply first_of_domain (ys := ys33) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys9 : List Nat := [128, 127, 126, 125, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 25, 24, 23, 22, 21, 20, 19, 16, 15, 14, 13, 12, 11]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok9 : checkedFirst 9 = true := by
  apply first_of_domain (ys := ys9) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Except.Cert
end

-- Source: mod390-exception-complete/ExceptionClosed.lean
section
namespace Mod130.Except.Cert
private def xs : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3]
set_option maxRecDepth 50000 in
theorem closed : Except.verify = true := by
  apply verify_of_first
  have domain : Check.members 130 (Check.initialPool 1) = xs := by decide +kernel
  rw [domain]
  apply Check.fromEvery
  exact ⟨ok128,ok127,ok126,ok125,ok124,ok123,ok122,ok121,ok120,ok119,ok118,ok117,ok116,ok115,ok114,ok113,ok112,ok111,ok110,ok109,ok108,ok107,ok106,ok105,ok104,ok103,ok102,ok101,ok100,ok99,ok98,ok97,ok96,ok95,ok94,ok93,ok92,ok91,ok90,ok89,ok88,ok87,ok86,ok85,ok84,ok83,ok82,ok81,ok80,ok79,ok78,ok77,ok76,ok75,ok74,ok73,ok72,ok71,ok70,ok69,ok68,ok67,ok66,ok65,ok64,ok63,ok62,ok61,ok60,ok59,ok58,ok57,ok56,ok55,ok54,ok53,ok52,ok51,ok50,ok49,ok48,ok47,ok46,ok45,ok44,ok43,ok42,ok41,ok40,ok39,ok38,ok37,ok36,ok35,ok34,ok33,ok32,ok31,ok30,ok29,ok28,ok27,ok26,ok25,ok24,ok23,ok22,ok21,ok20,ok19,ok18,ok17,ok16,ok15,ok14,ok13,ok12,ok11,ok10,ok9,ok8,ok7,ok6,ok5,ok4,ok3, True.intro⟩
end Mod130.Except.Cert
end

-- Source: mod390-desk/ThreeOutsideClosed.lean
section
namespace Mod390

/-- Every normalized nine-set with precisely three entries outside the multiples
of three has a centered subset-sum collision modulo 390. -/
theorem normalized_three_outside {A : Finset V} (hcard : A.card = 9) (h0 : 0 ∈ A)
    (h3 : 3 ∈ A) (hthree : (A.filter fun x => x.val%3 ≠ 0).card = 3) : Collision A :=
  three_outside_of_checked Mod130.Except.Cert.closed hcard h0 h3 hthree

end Mod390
end

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1.H2 :=
  fun B size zero three outside => @Mod390.normalized_three_outside B size zero three outside
