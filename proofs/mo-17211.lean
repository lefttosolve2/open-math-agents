import OMAStatements.S_mo_17211
import Mathlib

/-!
# Proof of mo-17211

Proves all three Witt vector statements:
1. `IsDiscreteValuationRing (WittVector p k)` via typeclass inference.
2. Surjectivity of `WittVector.map (Ideal.Quotient.mk P)` via `WittVector.map_surjective`
   and `IsDomain (WittVector p (R ⧸ P))` from `Ideal.Quotient.isDomain` and `CharP (R ⧸ P) p`.
3. `Infinite (WittVector p (ZMod p))` from `CharZero (WittVector p (ZMod p))`.
-/

namespace OMA.P_mo_17211

open OMA.S_mo_17211

theorem main_proof :
    (∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p],
      IsDiscreteValuationRing (WittVector p k)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [CharP R p] [PerfectRing R p]
      (P : Ideal R), P.IsPrime →
        Function.Surjective (WittVector.map (p := p) (Ideal.Quotient.mk P)) ∧
          IsDomain (WittVector p (R ⧸ P))) ∧
    (∀ (p : ℕ) [Fact p.Prime], Infinite (WittVector p (ZMod p))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p _ k _ _ _
    infer_instance
  · intro p hp R _ _ _ P _
    refine ⟨WittVector.map_surjective _ Ideal.Quotient.mk_surjective, ?_⟩
    have : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
    have : CharP (R ⧸ P) p := ⟨fun n => by
      constructor
      · intro hn
        by_contra hndiv
        have hcop : Nat.Coprime n p := (hp.out.coprime_iff_not_dvd.mpr hndiv).symm
        have hab := Int.gcd_eq_gcd_ab (n : ℤ) (p : ℤ)
        have hgcd : Int.gcd (n : ℤ) (p : ℤ) = 1 := hcop
        rw [hgcd, Nat.cast_one] at hab
        have h0 : (1 : R ⧸ P) = 0 := by
          have hp0 : (p : R ⧸ P) = 0 := by
            rw [← map_natCast (Ideal.Quotient.mk P), CharP.cast_eq_zero R p, map_zero]
          have h1 := congrArg (Int.cast : ℤ → R ⧸ P) hab
          push_cast at h1
          rw [hn, hp0, zero_mul, zero_mul, add_zero] at h1
          exact h1
        exact one_ne_zero h0
      · rintro ⟨k, rfl⟩
        push_cast
        rw [← map_natCast (Ideal.Quotient.mk P), CharP.cast_eq_zero R p, map_zero, zero_mul]⟩
    infer_instance
  · intro p _
    refine Infinite.of_injective
      (fun n : ℕ => (⟨fun k => if k = n then (1 : ZMod p) else 0⟩ : WittVector p (ZMod p))) ?_
    intro m n h
    have hm := congrArg (fun x : WittVector p (ZMod p) => x.coeff m) h
    change (if m = m then (1 : ZMod p) else 0) = (if m = n then (1 : ZMod p) else 0) at hm
    rw [if_pos rfl] at hm
    by_contra hne
    rw [if_neg hne] at hm
    exact one_ne_zero hm

end OMA.P_mo_17211

theorem OMA.solution : type_of% @OMA.S_mo_17211.main := OMA.P_mo_17211.main_proof
