import OMAStatements.S_oeis_a140444
import Mathlib

open Polynomial OMA.S_oeis_a140444

namespace L0

theorem L1 (R : Type*) [CommRing R] :
    shiftedQuotient R = taylor 1 (cyclotomic 7 R) := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [cyclotomic_prime, taylor_apply, shiftedQuotient]
  simp

theorem irr : Irreducible (shiftedQuotient ℚ) := by
  rw [L1]
  exact (MulEquiv.irreducible_iff (taylorEquiv (1 : ℚ))).mpr (cyclotomic.irreducible_rat (by decide))

theorem L3 (p : ℕ) (a : ZMod p) :
    (shiftedQuotient (ZMod p)).eval a =
      ∑ j ∈ Finset.range 7, (a+1)^j := by
  simp [shiftedQuotient, Polynomial.eval_finsetSum]

theorem L4 (p : ℕ) [Fact p.Prime] [NeZero (7 : ZMod p)] :
    (Finset.univ.filter (fun a : ZMod p => (shiftedQuotient (ZMod p)).eval a = 0)).card =
      (primitiveRoots 7 (ZMod p)).card := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h (a : ZMod p) : (shiftedQuotient (ZMod p)).eval a = 0 ↔
      a+1 ∈ primitiveRoots 7 (ZMod p) := by
    rw [mem_primitiveRoots (by decide : 0 < 7), ← Polynomial.isRoot_cyclotomic_iff]
    simp [Polynomial.IsRoot.def, Polynomial.cyclotomic_prime, L3, Polynomial.eval_finsetSum]
  exact Finset.card_equiv (Equiv.addRight 1) (fun a => by simpa using h a)

theorem L5 : 7 % 14 = 1 ↔
    (Finset.univ.filter (fun a : ZMod 7 => (∑ j ∈ Finset.range 7, (a+1)^j) = 0)).card = 6 := by
  decide

theorem L6 : 2 % 14 = 1 ↔
    (Finset.univ.filter (fun a : ZMod 2 => (∑ j ∈ Finset.range 7, (a+1)^j) = 0)).card = 6 := by
  decide

theorem L7 (p : ℕ) [hp : Fact p.Prime] : p % 14 = 1 ↔
    (Finset.univ.filter (fun a : ZMod p => (shiftedQuotient (ZMod p)).eval a = 0)).card = 6 := by
  by_cases same : p = 7
  · subst p
    simp_rw [L3]
    exact L5
  by_cases two : p = 2
  · subst p
    simp_rw [L3]
    exact L6
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.out.odd_of_ne_two two)
  have hp0 := hp.out.pos
  have hnp : ¬ p ∣ 7 := fun hd =>
    same (((show Nat.Prime 7 by decide).eq_one_or_self_of_dvd p hd).resolve_left hp.out.ne_one)
  letI : NeZero (7 : ZMod p) := ⟨fun h => hnp ((ZMod.natCast_eq_zero_iff 7 p).mp h)⟩
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [L4]
  constructor
  · intro hmod
    have hd : 7 ∣ Fintype.card (ZMod p)ˣ := by rw [ZMod.card_units]; omega
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 7 hd
    have hprim : IsPrimitiveRoot (u : ZMod p) 7 :=
      IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hu)
    rw [hprim.card_primitiveRoots, Nat.totient_prime (by decide : Nat.Prime 7)]
  · intro hcard
    have hpos : 0 < (primitiveRoots 7 (ZMod p)).card := by omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    have hprim := (mem_primitiveRoots (by decide : 0 < 7)).mp hz
    have hu := hprim.isUnit_unit (by decide : 7 ≠ 0)
    have hd := ZMod.orderOf_units_dvd_card_sub_one (hprim.isUnit (by decide)).unit
    rw [← hu.eq_orderOf] at hd
    omega

end L0

theorem OMA.solution : type_of% @OMA.S_oeis_a140444.main :=
  ⟨L0.irr, fun p _ => L0.L7 p⟩
