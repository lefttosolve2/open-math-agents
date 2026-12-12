import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib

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

-- Source: mod130-dec10/Normalize.lean
section
namespace Mod130

open Finset

/- The affine transport and the unit-times-gcd decomposition are adapted from
the public modulus-330 certificate in jacklarmer/open-math-agents at commit
3d78218a7eb718b84749c55e53b8e3080a82ba90 (Mod330OriginalH1.zip). -/

private def affineEquiv (u : Vˣ) (t : V) : V ≃ V where
  toFun x := (u : V) * (x - t)
  invFun y := (↑u⁻¹ : V) * y + t
  left_inv x := by simp [← mul_assoc]
  right_inv y := by simp [← mul_assoc]

private theorem affine_unique {A : Finset V} (hU : InternalUnique A) (u : Vˣ) (t : V) :
    InternalUnique (A.map (affineEquiv u t).toEmbedding) := by
  let e := affineEquiv u t
  have restore : (A.map e.toEmbedding).map e.symm.toEmbedding = A := by ext; simp
  intro y hy S hS T hT heq
  have hy' : e.symm y ∈ A := by simpa using (mem_map_of_mem e.symm.toEmbedding hy)
  have pull (X : Finset V) (hX : X ⊆ (A.map e.toEmbedding).erase y) :
      X.map e.symm.toEmbedding ⊆ A.erase (e.symm y) := by
    have h : X.map e.symm.toEmbedding ⊆ ((A.map e.toEmbedding).erase y).map e.symm.toEmbedding :=
      map_subset_map.mpr hX
    simpa only [map_erase, restore, Equiv.coe_toEmbedding] using h
  have eq (X : Finset V) : centeredSum (e.symm y) (X.map e.symm.toEmbedding) =
      (↑u⁻¹ : V) * centeredSum y X := by
    have diff (z : V) : e.symm z - e.symm y = (↑u⁻¹ : V)*(z-y) := by
      change _ * z + t - (_ * y + t) = _
      ring
    simp only [centeredSum, sum_map, Equiv.coe_toEmbedding, diff, mul_sum]
  exact map_inj.mp (hU _ hy' _ (pull _ hS) _ (pull _ hT) (by rw [eq, eq, heq]))

private theorem scale_to_gcd {n : ℕ} [NeZero n] (z : ZMod n) :
    ∃ u : (ZMod n)ˣ, (u : ZMod n)*z = (z.val.gcd n : ZMod n) := by
  have cancel (k : ℕ) : (k % n).gcd n = k.gcd n :=
    Nat.ModEq.gcd_eq (show k % n ≡ k [MOD n] by simp [Nat.ModEq])
  have preserved (w : (ZMod n)ˣ) (x : ZMod n) :
      ((w : ZMod n)*x).val.gcd n = x.val.gcd n := by
    rw [ZMod.val_mul, cancel]
    exact Nat.Coprime.gcd_mul_left_cancel x.val (ZMod.val_coe_unit_coprime w)
  obtain ⟨d, hd, _, ⟨u, rfl⟩, hz⟩ := ZMod.eq_unit_mul_divisor z
  have h : z.val.gcd n = d := by
    rw [hz, preserved, ZMod.val_natCast, cancel, Nat.gcd_eq_left hd]
  refine ⟨u⁻¹, ?_⟩
  rw [h, hz, ←mul_assoc]
  simp

private def p5 : V →+* ZMod 5 := ZMod.castHom (by decide : 5 ∣ 130) (ZMod 5)
private def p13 : V →+* ZMod 13 := ZMod.castHom (by decide : 13 ∣ 130) (ZMod 13)

/-- A whole seven-set cannot be confined to a coset of a subgroup with fewer
than 64 elements: at any center its 64 subset sums would all lie in that subgroup. -/
private theorem not_single_coordinate {d : ℕ} (p : V →+* ZMod d) [NeZero d]
    (hsmall : (univ.filter fun z : V => p z = 0).card < 64)
    {A : Finset V} (hA : A.card = 7) (hu : InternalUnique A)
    (a : V) (ha : a ∈ A) : ¬ ∀ x ∈ A, p x = p a := by
  intro same
  have bound := card_le_card_of_injOn (s := (A.erase a).powerset)
    (t := univ.filter fun z : V => p z = 0) (fun S : Finset V => centeredSum a S) (by
      intro S hS
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change p (∑ x ∈ S, (x - a)) = 0
      rw [map_sum]
      apply sum_eq_zero
      intro z hz
      rw [map_sub, same z (mem_erase.mp ((mem_powerset.mp hS) hz)).2, sub_self]) (by
      intro S hS T hT h
      exact hu a ha _ (mem_powerset.mp hS) _ (mem_powerset.mp hT) h)
  rw [card_powerset, card_erase_of_mem ha, hA] at bound
  omega

private theorem small_pair {A : Finset V} (hA : A.card = 7) (hu : InternalUnique A) :
    ∃ a ∈ A, ∃ b ∈ A, (b-a).val.gcd 130 = 1 ∨ (b-a).val.gcd 130 = 2 := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have few5 : (univ.filter fun z : V => p5 z = 0).card < 64 := by decide +kernel
  have few13 : (univ.filter fun z : V => p13 z = 0).card < 64 := by decide +kernel
  have some5 := not_single_coordinate p5 few5 hA hu a ha
  have some13 := not_single_coordinate p13 few13 hA hu a ha
  push Not at some5 some13
  obtain ⟨b,hb,hb5⟩ := some5
  obtain ⟨c,hc,hc13⟩ := some13
  have pair {u v : V} (non5 : p5 v ≠ p5 u) (non13 : p13 v ≠ p13 u) :
      (v-u).val.gcd 130 = 1 ∨ (v-u).val.gcd 130 = 2 := by
    have finite : ∀ z : V, p5 z ≠ 0 → p13 z ≠ 0 → z.val.gcd 130 = 1 ∨ z.val.gcd 130 = 2 := by
      decide +kernel
    exact finite _ (by simpa only [map_sub, ne_eq, sub_eq_zero] using non5)
      (by simpa only [map_sub, ne_eq, sub_eq_zero] using non13)
  by_cases hb13 : p13 b = p13 a
  · by_cases hc5 : p5 c = p5 a
    · exact ⟨b,hb,c,hc,pair (by rwa [hc5,ne_comm]) (by rwa [hb13])⟩
    · exact ⟨a,ha,c,hc,pair hc5 hc13⟩
  · exact ⟨a,ha,b,hb,pair hb5 hb13⟩

/-- For seven points it suffices to check two pair types, represented by the
residues `(0,1)` and `(0,2)`. -/
theorem normalize_to_one_or_two {A : Finset V} (hA : A.card = 7) (hu : InternalUnique A) :
    ∃ B : Finset V, B.card = 7 ∧ InternalUnique B ∧ 0 ∈ B ∧ ((1 : V) ∈ B ∨ (2 : V) ∈ B) := by
  obtain ⟨a, ha, b, hb, hg⟩ := small_pair hA hu
  obtain ⟨u, h⟩ := scale_to_gcd (b-a)
  let e := affineEquiv u a
  have hm : (((b-a).val.gcd 130 : ℕ) : V) ∈ A.map e.toEmbedding :=
    mem_map.mpr ⟨b, hb, h⟩
  refine ⟨A.map e.toEmbedding, by simpa using hA, affine_unique hu u a,
    mem_map.mpr ⟨a,ha,by simp [e,affineEquiv]⟩, ?_⟩
  rcases hg with h1 | h2
  · left; simpa [h1] using hm
  · right; simpa [h2] using hm

/-- No two of the points differ by a unit in the residue ring. -/
def NonunitPairs (B : Finset V) : Prop := ∀ a ∈ B, ∀ b ∈ B, ¬ IsUnit (b-a)

private theorem affine_nonunits {B : Finset V} (h : NonunitPairs B) (u : Vˣ) (t : V) :
    NonunitPairs (B.map (affineEquiv u t).toEmbedding) := by
  rintro x hx y hy hunit
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
  change IsUnit ((u : V)*(b-t) - (u : V)*(a-t)) at hunit
  rw [show (u : V)*(b-t) - (u : V)*(a-t) = (u : V)*(b-a) by ring] at hunit
  exact h a ha b hb (isUnit_of_mul_isUnit_right hunit)

private theorem missing_units_pair {z : V} (hodd : z.val % 2 = 1) (h0 : ¬IsUnit z)
    (h2 : ¬IsUnit (z-2)) : z = 15 ∨ z = 117 := by
  have classify : ∀ x : V, x.val % 2 = 1 → ¬ x.val.Coprime 130 →
      ¬ (x-2).val.Coprime 130 → x = 15 ∨ x = 117 := by decide +kernel
  apply classify z hodd
  · intro h
    exact h0 (by simpa using (ZMod.isUnit_iff_coprime z.val 130).2 h)
  · intro h
    exact h2 (by simpa using (ZMod.isUnit_iff_coprime (z-2).val 130).2 h)

/-- A mixed-parity seven-set without unit differences normalizes to a fixed
triple. The two admissible odd points with anchors 0,2 are negatives of one
another about the midpoint 1. -/
theorem normalize_to_one_or_triple_of_odd
    (odd_point : ∀ {B : Finset V}, B.card = 7 → InternalUnique B → 0 ∈ B →
      ∃ z ∈ B, z.val % 2 = 1)
    {A : Finset V} (hA : A.card = 7) (hu : InternalUnique A) :
    ∃ B : Finset V, B.card = 7 ∧ InternalUnique B ∧ 0 ∈ B ∧
      ((1 : V) ∈ B ∨ ((2 : V) ∈ B ∧ (15 : V) ∈ B ∧ NonunitPairs B)) := by
  obtain ⟨B,hc,hB,h0,h1|h2⟩ := normalize_to_one_or_two hA hu
  · exact ⟨B,hc,hB,h0,Or.inl h1⟩
  by_cases h : NonunitPairs B
  · obtain ⟨z,hz,ho⟩ := odd_point hc hB h0
    have hz0 : ¬IsUnit z := by simpa only [sub_zero] using h 0 h0 z hz
    obtain hz15|hz117 := missing_units_pair ho hz0 (h 2 h2 z hz)
    · exact ⟨B,hc,hB,h0,Or.inr ⟨h2, hz15 ▸ hz, h⟩⟩
    let e := affineEquiv (-1) 2
    have e0 : e 0 = 2 := by decide +kernel
    have e2 : e 2 = 0 := by decide +kernel
    have e117 : e 117 = 15 := by decide +kernel
    exact ⟨B.map e.toEmbedding, by simpa using hc, affine_unique hB _ _,
      mem_map.mpr ⟨2,h2,e2⟩, Or.inr ⟨mem_map.mpr ⟨0,h0,e0⟩,
        mem_map.mpr ⟨117,hz117 ▸ hz,e117⟩,affine_nonunits h _ _⟩⟩
  · unfold NonunitPairs at h
    push Not at h
    obtain ⟨a,ha,b,hb,w,hw⟩ := h
    let e := affineEquiv w⁻¹ a
    have hit : e b = 1 := by
      change (↑w⁻¹ : V)*(b-a) = 1
      rw [←hw]
      simp
    exact ⟨B.map e.toEmbedding, by simpa using hc, affine_unique hB _ _,
      mem_map.mpr ⟨a,ha,by simp [e,affineEquiv]⟩,Or.inl (mem_map.mpr ⟨b,hb,hit⟩)⟩

end Mod130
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

-- Source: mod130-dec10/Check130Mixed.lean
section
namespace Mod130.Check

/-- The residues sharing a nonunit difference with each of 0, 2, and 15. -/
def mixedAllowed : ℕ := 1496761968000829045703691377969234949

def mixedRows : List Row := (next (base 2) 15).getD []

def mixedPool : ℕ := mixedAllowed &&& (full ^^^ forbidden mixedRows)

private theorem allowed_hit : ∀ y : V, ¬ y.val.Coprime 130 →
    ¬ (y-2).val.Coprime 130 → ¬ (y-15).val.Coprime 130 →
    mixedAllowed.testBit y.val = true := by decide +kernel

private theorem not_coprime {x : V} (hu : ¬ IsUnit x) : ¬ x.val.Coprime 130 := by
  intro hc
  exact hu (by simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime x.val 130).mpr hc)

/-- Kernel evaluation after fixing three points leaves at most sixteen nonseed candidates. -/
theorem mixed_checked : covered 4 mixedRows mixedPool = true := by decide +kernel

/-- Seven internally collision-free points containing the mixed seed force some unit difference. -/
theorem mixed_excludes {B : Finset V} (hcard : B.card = 7) (h0 : 0 ∈ B)
    (h2 : 2 ∈ B) (h15 : 15 ∈ B) (hU : InternalUnique B)
    (hnu : ∀ x ∈ B, ∀ y ∈ B, ¬ IsUnit (y-x)) : False := by
  have baseOK := Rows.base_ok (g := 2) (by decide) (by decide)
  have baseSub : Rows.points (base 2) ⊆ B := by
    rw [Rows.base_points]
    exact Finset.insert_subset h0 (Finset.singleton_subset_iff.mpr h2)
  have fresh : (15 : V) ∉ Rows.points (base 2) := by decide +kernel
  obtain ⟨rs, hnext, hrows, hpoints⟩ := Rows.next_sound hU baseOK baseSub h15 fresh
  have hsame : rs = mixedRows := by
    unfold mixedRows
    simpa only [show (15 : V).val = 15 by decide, hnext] using
      (show rs = (next (base 2) (15 : V).val).getD [] by simp [hnext])
  subst rs
  have incl : Rows.points mixedRows ⊆ B := by
    rw [hpoints]
    exact Finset.insert_subset h15 baseSub
  apply covered_excludes hcard hU 4 mixedRows mixedPool hrows incl (by decide +kernel)
    (by decide +kernel) _ mixed_checked
  intro y hy hf
  have ha := allowed_hit y (not_coprime (by simpa using hnu 0 h0 y hy))
    (not_coprime (hnu 2 h2 y hy)) (not_coprime (hnu 15 h15 y hy))
  have hfor := Pools.forbidden_false (forbidden_clear hU hrows incl hy hf)
  have hfull : full.testBit y.val = true :=
    (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true y.val_lt)
  simp only [mixedPool, Nat.testBit_and, Nat.testBit_xor, ha, hfull, hfor]
  rfl


end Mod130.Check
end

-- Source: mod130-dec10/EvenObstruction.lean
section
open Finset

namespace Mod130.Parity

/- The zero-block estimate below reuses jacklarmer's modulo-330 proof, commit 3d78218a7eb718b84749c55e53b8e3080a82ba90. -/
private theorem recover_left {α : Type*} [DecidableEq α] {U V B C : Finset α}
    (hu : U ⊆ B) (hv : V ⊆ C) (hd : Disjoint B C) : (U ∪ V) ∩ B = U := by
  ext x
  simp only [mem_inter, mem_union]
  constructor
  · rintro ⟨h | h, hx⟩
    · exact h
    · exact (disjoint_left.mp hd hx (hv h)).elim
  · exact fun h => ⟨Or.inl h, hu h⟩

/-- Adding any subset of zero-weight elements preserves the fiber. -/
theorem zero_block_fiber {α G : Type*} [DecidableEq α] [AddCommMonoid G] [DecidableEq G]
    (B C : Finset α) (hd : Disjoint B C) (w : α → G) (hz : ∀ x ∈ B, w x = 0) (r : G) :
    2 ^ B.card * (C.powerset.filter (fun S => ∑ x ∈ S, w x = r)).card ≤
      ((B ∪ C).powerset.filter (fun S => ∑ x ∈ S, w x = r)).card := by
  classical
  let F := C.powerset.filter (fun S => ∑ x ∈ S, w x = r)
  have h := card_le_card_of_injOn (s := B.powerset ×ˢ F)
    (t := (B ∪ C).powerset.filter (fun S => ∑ x ∈ S, w x = r))
    (fun uv : Finset α × Finset α => uv.1 ∪ uv.2) (by
      rintro ⟨U, V⟩ huv
      obtain ⟨hu, hv⟩ := mem_product.mp huv
      have subU := mem_powerset.mp hu
      obtain ⟨hvC, hev⟩ := mem_filter.mp hv
      have subV := mem_powerset.mp hvC
      refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset_union subU subV), ?_⟩
      rw [sum_union (hd.mono subU subV), sum_eq_zero (fun x hx => hz x (subU hx)), zero_add]
      exact hev) (by
      rintro ⟨U, V⟩ huv ⟨U', V'⟩ hu'v' he
      obtain ⟨hu, hv⟩ := mem_product.mp huv
      obtain ⟨hu', hv'⟩ := mem_product.mp hu'v'
      have hU := mem_powerset.mp hu
      have hV := mem_powerset.mp (mem_filter.mp hv).1
      have hU' := mem_powerset.mp hu'
      have hV' := mem_powerset.mp (mem_filter.mp hv').1
      change U ∪ V = U' ∪ V' at he
      have he' : V ∪ U = V' ∪ U' := by simpa only [union_comm V U, union_comm V' U'] using he
      exact Prod.ext
        ((recover_left hU hV hd).symm.trans ((congrArg (· ∩ B) he).trans (recover_left hU' hV' hd)))
        ((recover_left hV hU hd.symm).symm.trans ((congrArg (· ∩ C) he').trans (recover_left hV' hU' hd.symm))))
  simpa only [card_product, card_powerset, F] using h

/-- If the remaining subsets outnumber the rounded-down capacities,
some projected sum exceeds its prescribed capacity. -/
theorem overflow_of_zero_block {α G : Type*} [DecidableEq α] [AddCommMonoid G]
    [DecidableEq G] [Fintype G] (X B : Finset α) (hB : B ⊆ X)
    (w : α → G) (hz : ∀ x ∈ B, w x = 0) (cap : ℕ)
    (hsize : Fintype.card G * (cap / (2 ^ B.card)) < 2 ^ (X.card - B.card)) :
    ∃ r : G, cap < (X.powerset.filter (fun S => ∑ x ∈ S, w x = r)).card := by
  classical
  let C := X \ B
  have size : (univ : Finset G).card * (cap / 2 ^ B.card) < C.powerset.card := by
    simpa [C, card_sdiff_of_subset hB] using hsize
  obtain ⟨r, _, hr⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun S : Finset α => ∑ x ∈ S, w x) (fun _ _ => mem_univ _) size
  have hd : Disjoint B C := disjoint_sdiff_self_right
  have hfill : B ∪ C = X := union_sdiff_of_subset hB
  have hb := zero_block_fiber B C hd w hz r
  rw [hfill] at hb
  refine ⟨r, lt_of_lt_of_le ?_ hb⟩
  rw [Nat.mul_comm]
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mp hr

private def pi2 : V →+* ZMod 2 := ZMod.castHom (by decide) _
private def pi5 : V →+* ZMod 5 := ZMod.castHom (by decide) _

private theorem pi2_val (x : V) : (pi2 x).val = x.val % 2 := by
  rw [pi2, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

set_option maxRecDepth 4096 in
private theorem fiber_cap : ∀ r : ZMod 5,
    ((univ : Finset V).filter (fun z => pi2 z = 0 ∧ pi5 z = r)).card = 13 := by
  decide +kernel

/-- Every internally unique seven-point set occupies both parity classes.
At a repeated residue modulo five, the centered subsets occur in pairs with
the same reduction modulo five. When every point has one parity, a single
such fiber has just thirteen available residues. -/
theorem mixed {B : Finset V} (hc : B.card = 7) (hu : InternalUnique B) :
    ∃ a ∈ B, ∃ b ∈ B, a.val % 2 ≠ b.val % 2 := by
  classical
  by_contra! same
  have hrange : (univ : Finset (ZMod 5)).card < B.card := by simp [hc]
  obtain ⟨a, ha, b, hb, hab, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hrange
    (f := fun x : V => pi5 x) (fun _ _ => mem_univ _)
  have hin : {b} ⊆ B.erase a := singleton_subset_iff.mpr (mem_erase.mpr ⟨hab.symm, hb⟩)
  let w : V → ZMod 5 := fun x => pi5 (x-a)
  have zero : ∀ x ∈ ({b} : Finset V), w x = 0 := by
    simp [w, map_sub, heq]
  have capacity : Fintype.card (ZMod 5) * (13 / 2 ^ ({b} : Finset V).card) <
      2 ^ ((B.erase a).card - ({b} : Finset V).card) := by
    simp [card_erase_of_mem ha, hc]
  obtain ⟨r, hlarge⟩ := overflow_of_zero_block (B.erase a) {b} hin w zero 13 capacity
  let F := (B.erase a).powerset.filter (fun S => ∑ x ∈ S, w x = r)
  have hs (S : Finset V) (h : S ∈ F) : S ⊆ B.erase a := mem_powerset.mp (mem_filter.mp h).1
  have bound := card_le_card_of_injOn (s := F)
    (t := (univ : Finset V).filter (fun z => pi2 z = 0 ∧ pi5 z = r))
    (centeredSum a) (by
      intro S hS
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · simp only [centeredSum, map_sum]
        apply sum_eq_zero
        intro x hx
        rw [map_sub, sub_eq_zero]
        apply ZMod.val_injective 2
        simpa only [pi2_val] using same x (mem_erase.mp (hs S hS hx)).2 a ha
      · simpa only [centeredSum, map_sum, w] using (mem_filter.mp hS).2) (by
      intro S hS T hT he
      exact hu a ha S (hs S hS) T (hs T hT) he)
  rw [fiber_cap] at bound
  exact (Nat.not_lt_of_ge bound) hlarge

theorem exists_odd {B : Finset V} (hc : B.card = 7) (hu : InternalUnique B) :
    ∃ x ∈ B, x.val % 2 = 1 := by
  obtain ⟨a, ha, b, hb, h⟩ := mixed hc hu
  by_cases hodd : a.val % 2 = 1
  · exact ⟨a, ha, hodd⟩
  · exact ⟨b, hb, by omega⟩

end Mod130.Parity
end

-- Source: mod130-dec10/SixWitness.lean
section
namespace Mod130

/-- Each of the six anchors has 32 distinct centered subset sums. -/
def sixWitness : Finset V := {0, 1, 3, 7, 15, 31}

theorem sixWitness_size_and_unique : sixWitness.card = 6 ∧ InternalUnique sixWitness := by
  have cards : ∀ a ∈ sixWitness,
      (((sixWitness.erase a).powerset.image (centeredSum a)).card =
        (sixWitness.erase a).powerset.card) := by decide +kernel
  refine ⟨by decide +kernel, ?_⟩
  intro a ha S hS T hT h
  exact (Finset.card_image_iff.mp (cards a ha))
    (Finset.mem_powerset.mpr hS) (Finset.mem_powerset.mpr hT) h

end Mod130
end

-- Source: mod130-dec10/SharpBound.lean
section
namespace Mod130

theorem internalUnique_subset {A B : Finset V} (h : InternalUnique B) (hs : A ⊆ B) :
    InternalUnique A := by
  intro a ha S hS T hT
  exact h a (hs ha) S (hS.trans (Finset.erase_subset_erase a hs)) T
    (hT.trans (Finset.erase_subset_erase a hs))

theorem upper_of_no_seven (seven : ∀ B : Finset V, B.card = 7 → ¬ InternalUnique B)
    {A : Finset V} (hA : InternalUnique A) : A.card ≤ 6 := by
  by_contra! large
  obtain ⟨B, hsub, hsize⟩ := Finset.exists_subset_card_eq (show 7 ≤ A.card by omega)
  exact seven B hsize (internalUnique_subset hA hsub)

theorem sharp_of_no_seven (seven : ∀ B : Finset V, B.card = 7 → ¬ InternalUnique B) :
    IsGreatest {n : ℕ | ∃ A : Finset V, A.card = n ∧ InternalUnique A} 6 := by
  refine ⟨⟨sixWitness, sixWitness_size_and_unique⟩, ?_⟩
  rintro n ⟨A, rfl, hA⟩
  exact upper_of_no_seven seven hA

end Mod130
end

-- Source: mod130-dec10/SevenReduction.lean
section
namespace Mod130

/-- Every nonunit configuration has already been excluded. Only the normalized pair
`{0,1}` enters the remaining closed computation. -/
theorem no_seven_of_unit_check (check : Check.verify 1 = true)
    (A : Finset V) (hc : A.card = 7) : ¬ InternalUnique A := by
  intro hu
  obtain ⟨B, hB, hU, h0, h1 | ⟨h2, h15, hnu⟩⟩ :=
    normalize_to_one_or_triple_of_odd (fun hcard huniq _ => Parity.exists_odd hcard huniq) hc hu
  · exact Check.verify_sound (by decide) (by decide) check hB h0 h1 hU
  · exact Check.mixed_excludes hB h0 h2 h15 hU hnu


end Mod130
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

-- Source: mod130-dec10/certificate/Segment1_0of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_128 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_128 : checkedFirst 1 128 = true := by
  apply first_of_domain (ys := ys1_128) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_96 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_96 : checkedFirst 1 96 = true := by
  apply first_of_domain (ys := ys1_96) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_64 : List Nat := [126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_64 : checkedFirst 1 64 = true := by
  apply first_of_domain (ys := ys1_64) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_32 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 96, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_32 : checkedFirst 1 32 = true := by
  apply first_of_domain (ys := ys1_32) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_1of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_127 : List Nat := []
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_127 : checkedFirst 1 127 = true := by
  apply first_of_domain (ys := ys1_127) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_95 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_95 : checkedFirst 1 95 = true := by
  apply first_of_domain (ys := ys1_95) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_63 : List Nat := [128, 127, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 65]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_63 : checkedFirst 1 63 = true := by
  apply first_of_domain (ys := ys1_63) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_31 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 97, 96, 95, 94, 93, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_31 : checkedFirst 1 31 = true := by
  apply first_of_domain (ys := ys1_31) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_2of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_126 : List Nat := [128]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_126 : checkedFirst 1 126 = true := by
  apply first_of_domain (ys := ys1_126) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_94 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_94 : checkedFirst 1 94 = true := by
  apply first_of_domain (ys := ys1_94) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_62 : List Nat := [128, 127, 126, 125, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 66, 65, 64]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_62 : checkedFirst 1 62 = true := by
  apply first_of_domain (ys := ys1_62) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_30 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 98, 97, 96, 95, 94, 93, 92, 91, 90, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_30 : checkedFirst 1 30 = true := by
  apply first_of_domain (ys := ys1_30) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_3of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_125 : List Nat := [128, 127]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_125 : checkedFirst 1 125 = true := by
  apply first_of_domain (ys := ys1_125) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_93 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_93 : checkedFirst 1 93 = true := by
  apply first_of_domain (ys := ys1_93) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_61 : List Nat := [128, 127, 126, 125, 124, 123, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 67, 66, 65, 64, 63]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_61 : checkedFirst 1 61 = true := by
  apply first_of_domain (ys := ys1_61) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_29 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_29 : checkedFirst 1 29 = true := by
  apply first_of_domain (ys := ys1_29) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_4of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_124 : List Nat := [128, 127, 126]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_124 : checkedFirst 1 124 = true := by
  apply first_of_domain (ys := ys1_124) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_92 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_92 : checkedFirst 1 92 = true := by
  apply first_of_domain (ys := ys1_92) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_60 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 68, 67, 66, 65, 64, 63, 62]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_60 : checkedFirst 1 60 = true := by
  apply first_of_domain (ys := ys1_60) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_28 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_28 : checkedFirst 1 28 = true := by
  apply first_of_domain (ys := ys1_28) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_5of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_123 : List Nat := [128, 127, 126, 125]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_123 : checkedFirst 1 123 = true := by
  apply first_of_domain (ys := ys1_123) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_91 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_91 : checkedFirst 1 91 = true := by
  apply first_of_domain (ys := ys1_91) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_59 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 69, 68, 67, 66, 65, 64, 63, 62, 61]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_59 : checkedFirst 1 59 = true := by
  apply first_of_domain (ys := ys1_59) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_27 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_27 : checkedFirst 1 27 = true := by
  apply first_of_domain (ys := ys1_27) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_6of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_122 : List Nat := [128, 127, 126, 125, 124]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_122 : checkedFirst 1 122 = true := by
  apply first_of_domain (ys := ys1_122) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_90 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_90 : checkedFirst 1 90 = true := by
  apply first_of_domain (ys := ys1_90) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_58 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_58 : checkedFirst 1 58 = true := by
  apply first_of_domain (ys := ys1_58) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_26 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_26 : checkedFirst 1 26 = true := by
  apply first_of_domain (ys := ys1_26) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_7of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_121 : List Nat := [128, 127, 126, 125, 124, 123]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_121 : checkedFirst 1 121 = true := by
  apply first_of_domain (ys := ys1_121) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_89 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_89 : checkedFirst 1 89 = true := by
  apply first_of_domain (ys := ys1_89) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_57 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_57 : checkedFirst 1 57 = true := by
  apply first_of_domain (ys := ys1_57) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_25 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_25 : checkedFirst 1 25 = true := by
  apply first_of_domain (ys := ys1_25) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_8of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_120 : List Nat := [128, 127, 126, 125, 124, 123, 122]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_120 : checkedFirst 1 120 = true := by
  apply first_of_domain (ys := ys1_120) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_88 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_88 : checkedFirst 1 88 = true := by
  apply first_of_domain (ys := ys1_88) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_56 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_56 : checkedFirst 1 56 = true := by
  apply first_of_domain (ys := ys1_56) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_24 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_24 : checkedFirst 1 24 = true := by
  apply first_of_domain (ys := ys1_24) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_9of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_119 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_119 : checkedFirst 1 119 = true := by
  apply first_of_domain (ys := ys1_119) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_87 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_87 : checkedFirst 1 87 = true := by
  apply first_of_domain (ys := ys1_87) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_55 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_55 : checkedFirst 1 55 = true := by
  apply first_of_domain (ys := ys1_55) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_23 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_23 : checkedFirst 1 23 = true := by
  apply first_of_domain (ys := ys1_23) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_10of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_118 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_118 : checkedFirst 1 118 = true := by
  apply first_of_domain (ys := ys1_118) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_86 : List Nat := [128, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_86 : checkedFirst 1 86 = true := by
  apply first_of_domain (ys := ys1_86) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_54 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_54 : checkedFirst 1 54 = true := by
  apply first_of_domain (ys := ys1_54) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_22 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_22 : checkedFirst 1 22 = true := by
  apply first_of_domain (ys := ys1_22) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_11of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_117 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_117 : checkedFirst 1 117 = true := by
  apply first_of_domain (ys := ys1_117) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_85 : List Nat := [128, 127, 126, 125, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_85 : checkedFirst 1 85 = true := by
  apply first_of_domain (ys := ys1_85) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_53 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_53 : checkedFirst 1 53 = true := by
  apply first_of_domain (ys := ys1_53) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_21 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_21 : checkedFirst 1 21 = true := by
  apply first_of_domain (ys := ys1_21) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_12of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_116 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_116 : checkedFirst 1 116 = true := by
  apply first_of_domain (ys := ys1_116) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_84 : List Nat := [128, 127, 126, 125, 124, 123, 122, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_84 : checkedFirst 1 84 = true := by
  apply first_of_domain (ys := ys1_84) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_52 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_52 : checkedFirst 1 52 = true := by
  apply first_of_domain (ys := ys1_52) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_20 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_20 : checkedFirst 1 20 = true := by
  apply first_of_domain (ys := ys1_20) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_13of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_115 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_115 : checkedFirst 1 115 = true := by
  apply first_of_domain (ys := ys1_115) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_83 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_83 : checkedFirst 1 83 = true := by
  apply first_of_domain (ys := ys1_83) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_51 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_51 : checkedFirst 1 51 = true := by
  apply first_of_domain (ys := ys1_51) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_19 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_19 : checkedFirst 1 19 = true := by
  apply first_of_domain (ys := ys1_19) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_14of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_114 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_114 : checkedFirst 1 114 = true := by
  apply first_of_domain (ys := ys1_114) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_82 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_82 : checkedFirst 1 82 = true := by
  apply first_of_domain (ys := ys1_82) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_50 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_50 : checkedFirst 1 50 = true := by
  apply first_of_domain (ys := ys1_50) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_18 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_18 : checkedFirst 1 18 = true := by
  apply first_of_domain (ys := ys1_18) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_15of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_113 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_113 : checkedFirst 1 113 = true := by
  apply first_of_domain (ys := ys1_113) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_81 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_81 : checkedFirst 1 81 = true := by
  apply first_of_domain (ys := ys1_81) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_49 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_49 : checkedFirst 1 49 = true := by
  apply first_of_domain (ys := ys1_49) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_17 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_17 : checkedFirst 1 17 = true := by
  apply first_of_domain (ys := ys1_17) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_16of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_112 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_112 : checkedFirst 1 112 = true := by
  apply first_of_domain (ys := ys1_112) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_80 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_80 : checkedFirst 1 80 = true := by
  apply first_of_domain (ys := ys1_80) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_48 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 94, 93, 92, 91, 90, 89, 88, 87, 86, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_48 : checkedFirst 1 48 = true := by
  apply first_of_domain (ys := ys1_48) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_16 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_16 : checkedFirst 1 16 = true := by
  apply first_of_domain (ys := ys1_16) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_17of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_111 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_111 : checkedFirst 1 111 = true := by
  apply first_of_domain (ys := ys1_111) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_79 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_79 : checkedFirst 1 79 = true := by
  apply first_of_domain (ys := ys1_79) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_47 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 92, 91, 90, 89, 88, 87, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_47 : checkedFirst 1 47 = true := by
  apply first_of_domain (ys := ys1_47) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_15 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_15 : checkedFirst 1 15 = true := by
  apply first_of_domain (ys := ys1_15) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_18of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_110 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_110 : checkedFirst 1 110 = true := by
  apply first_of_domain (ys := ys1_110) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_78 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_78 : checkedFirst 1 78 = true := by
  apply first_of_domain (ys := ys1_78) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_46 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 90, 89, 88, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_46 : checkedFirst 1 46 = true := by
  apply first_of_domain (ys := ys1_46) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_14 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_14 : checkedFirst 1 14 = true := by
  apply first_of_domain (ys := ys1_14) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_19of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_109 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_109 : checkedFirst 1 109 = true := by
  apply first_of_domain (ys := ys1_109) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_77 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_77 : checkedFirst 1 77 = true := by
  apply first_of_domain (ys := ys1_77) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_45 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_45 : checkedFirst 1 45 = true := by
  apply first_of_domain (ys := ys1_45) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_13 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_13 : checkedFirst 1 13 = true := by
  apply first_of_domain (ys := ys1_13) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_20of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_108 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_108 : checkedFirst 1 108 = true := by
  apply first_of_domain (ys := ys1_108) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_76 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_76 : checkedFirst 1 76 = true := by
  apply first_of_domain (ys := ys1_76) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_44 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_44 : checkedFirst 1 44 = true := by
  apply first_of_domain (ys := ys1_44) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_12 : List Nat := [128, 127, 126, 125, 124, 123, 122, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 22, 21, 20, 19, 18, 17, 16, 15, 14]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_12 : checkedFirst 1 12 = true := by
  apply first_of_domain (ys := ys1_12) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_21of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_107 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_107 : checkedFirst 1 107 = true := by
  apply first_of_domain (ys := ys1_107) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_75 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_75 : checkedFirst 1 75 = true := by
  apply first_of_domain (ys := ys1_75) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_43 : List Nat := [127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_43 : checkedFirst 1 43 = true := by
  apply first_of_domain (ys := ys1_43) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_11 : List Nat := [128, 127, 126, 125, 124, 123, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 31, 30, 29, 28, 27, 26, 25, 24, 23, 20, 19, 18, 17, 16, 15, 14, 13]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_11 : checkedFirst 1 11 = true := by
  apply first_of_domain (ys := ys1_11) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_22of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_106 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_106 : checkedFirst 1 106 = true := by
  apply first_of_domain (ys := ys1_106) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_74 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_74 : checkedFirst 1 74 = true := by
  apply first_of_domain (ys := ys1_74) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_42 : List Nat := [128, 127, 126, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 86, 85, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_42 : checkedFirst 1 42 = true := by
  apply first_of_domain (ys := ys1_42) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_10 : List Nat := [128, 127, 126, 125, 124, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 28, 27, 26, 25, 24, 23, 22, 21, 18, 17, 16, 15, 14, 13, 12]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_10 : checkedFirst 1 10 = true := by
  apply first_of_domain (ys := ys1_10) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_23of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_105 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_105 : checkedFirst 1 105 = true := by
  apply first_of_domain (ys := ys1_105) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_73 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_73 : checkedFirst 1 73 = true := by
  apply first_of_domain (ys := ys1_73) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_41 : List Nat := [128, 127, 126, 125, 124, 123, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 87, 86, 85, 84, 83, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_41 : checkedFirst 1 41 = true := by
  apply first_of_domain (ys := ys1_41) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_9 : List Nat := [128, 127, 126, 125, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 25, 24, 23, 22, 21, 20, 19, 16, 15, 14, 13, 12, 11]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_9 : checkedFirst 1 9 = true := by
  apply first_of_domain (ys := ys1_9) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_24of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_104 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_104 : checkedFirst 1 104 = true := by
  apply first_of_domain (ys := ys1_104) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_72 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_72 : checkedFirst 1 72 = true := by
  apply first_of_domain (ys := ys1_72) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_40 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 88, 87, 86, 85, 84, 83, 82, 81, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_40 : checkedFirst 1 40 = true := by
  apply first_of_domain (ys := ys1_40) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_8 : List Nat := [128, 127, 126, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 22, 21, 20, 19, 18, 17, 14, 13, 12, 11, 10]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_8 : checkedFirst 1 8 = true := by
  apply first_of_domain (ys := ys1_8) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_25of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_103 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_103 : checkedFirst 1 103 = true := by
  apply first_of_domain (ys := ys1_103) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_71 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 81, 80, 79, 78, 77, 76, 75, 74, 73]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_71 : checkedFirst 1 71 = true := by
  apply first_of_domain (ys := ys1_71) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_39 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_39 : checkedFirst 1 39 = true := by
  apply first_of_domain (ys := ys1_39) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_7 : List Nat := [128, 127, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 19, 18, 17, 16, 15, 12, 11, 10, 9]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_7 : checkedFirst 1 7 = true := by
  apply first_of_domain (ys := ys1_7) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_26of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_102 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_102 : checkedFirst 1 102 = true := by
  apply first_of_domain (ys := ys1_102) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_70 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 78, 77, 76, 75, 74, 73, 72]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_70 : checkedFirst 1 70 = true := by
  apply first_of_domain (ys := ys1_70) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_38 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_38 : checkedFirst 1 38 = true := by
  apply first_of_domain (ys := ys1_38) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_6 : List Nat := [128, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 16, 15, 14, 13, 10, 9, 8]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_6 : checkedFirst 1 6 = true := by
  apply first_of_domain (ys := ys1_6) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_27of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_101 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_101 : checkedFirst 1 101 = true := by
  apply first_of_domain (ys := ys1_101) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_69 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 75, 74, 73, 72, 71]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_69 : checkedFirst 1 69 = true := by
  apply first_of_domain (ys := ys1_69) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_37 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_37 : checkedFirst 1 37 = true := by
  apply first_of_domain (ys := ys1_37) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_5 : List Nat := [123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 13, 12, 11, 8, 7]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_5 : checkedFirst 1 5 = true := by
  apply first_of_domain (ys := ys1_5) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_28of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_100 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_100 : checkedFirst 1 100 = true := by
  apply first_of_domain (ys := ys1_100) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_68 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 72, 71, 70]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_68 : checkedFirst 1 68 = true := by
  apply first_of_domain (ys := ys1_68) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_36 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 106, 105, 104, 103, 102, 101, 100, 99, 98, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_36 : checkedFirst 1 36 = true := by
  apply first_of_domain (ys := ys1_36) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_4 : List Nat := [124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 10, 9, 6]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_4 : checkedFirst 1 4 = true := by
  apply first_of_domain (ys := ys1_4) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_29of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_99 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_99 : checkedFirst 1 99 = true := by
  apply first_of_domain (ys := ys1_99) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_67 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 69]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_67 : checkedFirst 1 67 = true := by
  apply first_of_domain (ys := ys1_67) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_35 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 103, 102, 101, 100, 99, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_35 : checkedFirst 1 35 = true := by
  apply first_of_domain (ys := ys1_35) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_3 : List Nat := [125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 7]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_3 : checkedFirst 1 3 = true := by
  apply first_of_domain (ys := ys1_3) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_30of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_98 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_98 : checkedFirst 1 98 = true := by
  apply first_of_domain (ys := ys1_98) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_66 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_66 : checkedFirst 1 66 = true := by
  apply first_of_domain (ys := ys1_66) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_34 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 100, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_34 : checkedFirst 1 34 = true := by
  apply first_of_domain (ys := ys1_34) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/Segment1_31of32.lean
section
namespace Mod130.Check.SevenCert
private def ys1_97 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_97 : checkedFirst 1 97 = true := by
  apply first_of_domain (ys := ys1_97) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_65 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_65 : checkedFirst 1 65 = true := by
  apply first_of_domain (ys := ys1_65) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
private def ys1_33 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem ok1_33 : checkedFirst 1 33 = true := by
  apply first_of_domain (ys := ys1_33) (by decide +kernel)
  repeat' apply And.intro
  all_goals first | exact True.intro | as_aux_lemma => decide +kernel
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/certificate/SevenClosed1.lean
section
namespace Mod130.Check.SevenCert
private def xs1 : List Nat := [128, 127, 126, 125, 124, 123, 122, 121, 120, 119, 118, 117, 116, 115, 114, 113, 112, 111, 110, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3]
set_option maxRecDepth 50000 in
private theorem rootDomain1 : members 130 (initialPool 1) = xs1 := by decide +kernel
set_option maxRecDepth 50000 in
theorem closed1 : verify 1 = true := by
  apply verify_of_first
  rw [rootDomain1]
  apply fromEvery
  exact ⟨ok1_128,ok1_127,ok1_126,ok1_125,ok1_124,ok1_123,ok1_122,ok1_121,ok1_120,ok1_119,ok1_118,ok1_117,ok1_116,ok1_115,ok1_114,ok1_113,ok1_112,ok1_111,ok1_110,ok1_109,ok1_108,ok1_107,ok1_106,ok1_105,ok1_104,ok1_103,ok1_102,ok1_101,ok1_100,ok1_99,ok1_98,ok1_97,ok1_96,ok1_95,ok1_94,ok1_93,ok1_92,ok1_91,ok1_90,ok1_89,ok1_88,ok1_87,ok1_86,ok1_85,ok1_84,ok1_83,ok1_82,ok1_81,ok1_80,ok1_79,ok1_78,ok1_77,ok1_76,ok1_75,ok1_74,ok1_73,ok1_72,ok1_71,ok1_70,ok1_69,ok1_68,ok1_67,ok1_66,ok1_65,ok1_64,ok1_63,ok1_62,ok1_61,ok1_60,ok1_59,ok1_58,ok1_57,ok1_56,ok1_55,ok1_54,ok1_53,ok1_52,ok1_51,ok1_50,ok1_49,ok1_48,ok1_47,ok1_46,ok1_45,ok1_44,ok1_43,ok1_42,ok1_41,ok1_40,ok1_39,ok1_38,ok1_37,ok1_36,ok1_35,ok1_34,ok1_33,ok1_32,ok1_31,ok1_30,ok1_29,ok1_28,ok1_27,ok1_26,ok1_25,ok1_24,ok1_23,ok1_22,ok1_21,ok1_20,ok1_19,ok1_18,ok1_17,ok1_16,ok1_15,ok1_14,ok1_13,ok1_12,ok1_11,ok1_10,ok1_9,ok1_8,ok1_7,ok1_6,ok1_5,ok1_4,ok1_3, True.intro⟩
end Mod130.Check.SevenCert
end

-- Source: mod130-dec10/Sharp130.lean
section
namespace Mod130

theorem no_seven (B : Finset V) (hcard : B.card = 7) : ¬ InternalUnique B :=
  no_seven_of_unit_check Check.SevenCert.closed1 B hcard

theorem collision_of_seven {B : Finset V} (hcard : 7 ≤ B.card) : Collision B := by
  by_contra hn
  have hU := internalUnique_iff_noCollision.mpr hn
  have small := upper_of_no_seven no_seven hU
  omega

theorem maximum_six :
    IsGreatest {n : ℕ | ∃ B : Finset V, B.card = n ∧ InternalUnique B} 6 :=
  sharp_of_no_seven no_seven


end Mod130
end

-- Source: mod130-dec10/SevenClass390.lean
section
namespace Mod390

/-- Every residue class modulo three in a collision-free set contains at most six points. -/
theorem class_le_six (A : Finset V) (hA : ¬ Collision A) (c : Fin 3) :
    (A.filter fun y => y.val%3 = c.val).card ≤ 6 :=
  class_le_six_of_seven (fun _ h => Mod130.collision_of_seven h.ge) A hA c

/-- An unconditional special case of the registered modulus-390 capacity statement. -/
theorem capacity_of_seven_in_class (A : Finset V) (c : Fin 3)
    (heavy : 7 ≤ (A.filter fun y => y.val%3 = c.val).card) :
    ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧ d ∣ 390 ∧ ∃ r < d,
      390/d < ((A.erase a).powerset.filter (fun S => (centeredSum a S).val%d = r)).card :=
  violation_of_heavy_class (fun _ h => Mod130.collision_of_seven h.ge) A c heavy

end Mod390
end

-- Source: mod390-official/children/ChildOne390.lean
section
namespace Mod390

/-- At most two outside residues leave at least seven in the zero class.
Every collision-free set has at most six in each class modulo three. -/
theorem small_outside_collision (B : Finset V) (size : B.card = 9)
    (outside : (B.filter fun x => x.val % 3 ≠ 0).card ≤ 2) : Collision B := by
  by_contra unique
  have inside := class_le_six B unique 0
  change (B.filter fun x => x.val % 3 = 0).card ≤ 6 at inside
  have total := B.card_filter_add_card_filter_not (fun x => x.val % 3 = 0)
  change (B.filter fun x => x.val % 3 = 0).card +
    (B.filter fun x => x.val % 3 ≠ 0).card = B.card at total
  omega

end Mod390
end

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1.H1 :=
  Mod390.small_outside_collision
