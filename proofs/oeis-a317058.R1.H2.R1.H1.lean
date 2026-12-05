import OMAReductions.R_oeis_a317058_R1_H2_R1
import Mathlib

/-!
Write m = p q. Modulo p the terms i^k repeat with period p, so the sum is q times the sum
of x^k over ZMod p. For k > 0 the zero term vanishes and the sum over the units is -1 when
p - 1 divides k and 0 otherwise (FiniteField.sum_pow_units). Since -1 = p - 1 in ZMod p,
this is the stated value.
-/

namespace OMA.P_oeis_a317058_R1_H2_R1_H1
open Finset

lemma full (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 0 < k) :
    ∑ x : ZMod p, x ^ k = if p - 1 ∣ k then -1 else 0 := by
  classical
  let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun x ↦ x, Units.val_injective⟩
  have hmap : univ.map φ = univ \ {0} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, φ] using! isUnit_iff_ne_zero
  calc ∑ x : ZMod p, x ^ k = ∑ x ∈ univ \ {(0 : ZMod p)}, x ^ k := by
        rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ, sum_singleton, zero_pow hk.ne',
          add_zero]
    _ = ∑ x : (ZMod p)ˣ, (x ^ k : ZMod p) := by simp [φ, ← hmap, univ.sum_map φ]
    _ = _ := by rw [FiniteField.sum_pow_units (ZMod p) k, ZMod.card]

lemma range_eq (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∑ x ∈ range p, ((x : ℕ) : ZMod p) ^ k = ∑ x : ZMod p, x ^ k := by
  refine Finset.sum_bij' (fun a _ => (a : ZMod p)) (fun x _ => x.val) ?_ ?_ ?_ ?_ ?_
  · intro a _; exact mem_univ _
  · intro x _; exact mem_range.mpr (ZMod.val_lt x)
  · intro a ha; exact ZMod.val_cast_of_lt (mem_range.mp ha)
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro a _; rfl

theorem sol (m k p : ℕ) (hk : 0 < k) (hp : p.Prime) (hpm : p ∣ m) :
    (∑ i ∈ Finset.range m, i ^ k) ≡ (if (p - 1) ∣ k then (m / p) * (p - 1) else 0) [MOD p] := by
  have := Fact.mk hp
  obtain ⟨q, rfl⟩ := hpm
  rw [← ZMod.natCast_eq_natCast_iff]
  have hblock : ∀ q : ℕ, ((∑ i ∈ Finset.range (p * q), i ^ k : ℕ) : ZMod p) =
      q * ∑ x : ZMod p, x ^ k := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, Nat.cast_add, ih]
      have : ((∑ x ∈ Finset.range p, (p * q + x) ^ k : ℕ) : ZMod p) = ∑ x : ZMod p, x ^ k := by
        push_cast
        simp only [ZMod.natCast_self, zero_mul, zero_add]
        exact range_eq p k
      rw [this]
      push_cast
      ring
  rw [hblock, full p k hk, Nat.mul_div_cancel_left q hp.pos]
  split_ifs
  · push_cast
    rw [Nat.cast_sub hp.one_le, ZMod.natCast_self]
    ring
  · simp
end OMA.P_oeis_a317058_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a317058_R1_H2_R1.H1 :=
  fun m k p hk hp hpm => OMA.P_oeis_a317058_R1_H2_R1_H1.sol m k p hk hp hpm
