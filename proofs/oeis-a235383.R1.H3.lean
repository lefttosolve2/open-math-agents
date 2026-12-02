import OMAReductions.R_oeis_a235383_R1
import Mathlib

namespace OMA.WallW

open Polynomial

lemma binet {E : Type} [CommRing E] (a b : E) (ha : a ^ 2 = a + 1) (hb : b ^ 2 = b + 1) (n : ℕ) :
    a ^ n - b ^ n = (a - b) * (Nat.fib n : E) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n hn hs =>
    rw [Nat.fib_add_two, Nat.cast_add, mul_add, ← hn, ← hs]
    rw [pow_add, pow_add, ha, hb, pow_succ, pow_succ]
    ring

lemma core (p : ℕ) (hp : p.Prime) (h5 : p ≠ 5) :
    (Nat.fib (p - 1) ≡ 0 [MOD p] ∧ Nat.fib (p - 1 + 1) ≡ 1 [MOD p]) ∨
    (Nat.fib (2 * (p + 1)) ≡ 0 [MOD p] ∧ Nat.fib (2 * (p + 1) + 1) ≡ 1 [MOD p]) := by
  have : Fact p.Prime := ⟨hp⟩
  let E := AlgebraicClosure (ZMod p)
  have : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  obtain ⟨a, ha0⟩ := IsAlgClosed.exists_root (X ^ 2 - X - 1 : E[X]) (by
    have hn2 : (X ^ 2 - X - 1 : E[X]).degree = 2 := by compute_degree!
    rw [hn2]; exact two_ne_zero)
  have ha : a ^ 2 = a + 1 := by
    simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_one] at ha0
    linear_combination ha0
  set b : E := 1 - a with hbdef
  have hb : b ^ 2 = b + 1 := by rw [hbdef]; linear_combination ha
  have hab : a * b = -1 := by rw [hbdef]; linear_combination -ha
  have h5E : (5 : E) ≠ 0 := by
    intro h
    have : ((5 : ℕ) : E) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff E p] at this
    have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp this
    exact h5 this
  have hd : a - b ≠ 0 := by
    intro h
    apply h5E
    have : (a - b) ^ 2 = 5 := by rw [hbdef]; linear_combination 4 * ha
    rw [← this, h]; ring
  have hfrob : ∀ x y : E, (x + y) ^ p = x ^ p + y ^ p := fun x y => add_pow_char x y p
  set g := a ^ p with hg
  have hg2 : g ^ 2 = g + 1 := by
    rw [hg, ← pow_mul, mul_comm, pow_mul, ha, hfrob, one_pow]
  have hbp : b ^ p = 1 - g := by
    have h := hfrob b a
    rw [hbdef, sub_add_cancel, one_pow] at h
    rw [hg]
    linear_combination -h
  have hroots : (g - a) * (g - b) = 0 := by rw [hbdef]; linear_combination hg2 - ha
  have cast0 : ∀ n : ℕ, (Nat.fib n : E) = 0 → Nat.fib n ≡ 0 [MOD p] := by
    intro n h
    have : ((Nat.fib n : ℕ) : E) = ((0 : ℕ) : E) := by simpa using h
    exact (CharP.natCast_eq_natCast E p).mp this
  have cast1 : ∀ n : ℕ, (Nat.fib n : E) = 1 → Nat.fib n ≡ 1 [MOD p] := by
    intro n h
    have : ((Nat.fib n : ℕ) : E) = ((1 : ℕ) : E) := by simpa using h
    exact (CharP.natCast_eq_natCast E p).mp this
  have ha_ne : a ≠ 0 := by intro h; rw [h, zero_mul] at hab; exact one_ne_zero (neg_eq_zero.mp hab.symm)
  have hb_ne : b ≠ 0 := by intro h; rw [h, mul_zero] at hab; exact one_ne_zero (neg_eq_zero.mp hab.symm)
  have hp1 : 1 ≤ p := hp.one_lt.le
  rcases mul_eq_zero.mp hroots with h | h
  · left
    have hga : g = a := sub_eq_zero.mp h
    have hap : a ^ (p - 1) = 1 := by
      have : a ^ (p - 1) * a = a := by rw [← pow_succ, Nat.sub_add_cancel hp1, ← hg, hga]
      exact (mul_eq_right₀ ha_ne).mp this
    have hbp' : b ^ (p - 1) = 1 := by
      have : b ^ (p - 1) * b = b := by
        rw [← pow_succ, Nat.sub_add_cancel hp1, hbp, hga, hbdef]
      exact (mul_eq_right₀ hb_ne).mp this
    refine ⟨cast0 _ ?_, cast1 _ ?_⟩
    · have := binet a b ha hb (p - 1)
      rw [hap, hbp', sub_self] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hd
    · have := binet a b ha hb (p - 1 + 1)
      rw [Nat.sub_add_cancel hp1, ← hg, hga, hbp, hga, ← hbdef] at this
      have h2 : (a - b) * ((Nat.fib p : E) - 1) = 0 := by linear_combination -this
      rw [Nat.sub_add_cancel hp1]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hd)
  · right
    have hgb : g = b := sub_eq_zero.mp h
    have hba : b ^ p = a := by rw [hbp, hgb, hbdef]; ring
    have ha1 : a ^ (p + 1) = -1 := by rw [pow_succ, ← hg, hgb, mul_comm, hab]
    have hb1 : b ^ (p + 1) = -1 := by rw [pow_succ, hba, hab]
    have ha2 : a ^ (2 * (p + 1)) = 1 := by rw [pow_mul', ha1]; norm_num
    have hb2 : b ^ (2 * (p + 1)) = 1 := by rw [pow_mul', hb1]; norm_num
    refine ⟨cast0 _ ?_, cast1 _ ?_⟩
    · have := binet a b ha hb (2 * (p + 1))
      rw [ha2, hb2, sub_self] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hd
    · have := binet a b ha hb (2 * (p + 1) + 1)
      rw [pow_succ, pow_succ, ha2, hb2, one_mul, one_mul] at this
      have h2 : (a - b) * ((Nat.fib (2 * (p + 1) + 1) : E) - 1) = 0 := by linear_combination -this
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hd)

end OMA.WallW

theorem OMA.solution : OMA.R_oeis_a235383_R1.H3 := by
  intro p hp _ h5
  rcases OMA.WallW.core p hp h5 with h | h
  · exact Or.inl ((OMA.R_oeis_a235383_R1.pisano_dvd_iff hp.one_lt.le (p - 1)).mpr h)
  · exact Or.inr ((OMA.R_oeis_a235383_R1.pisano_dvd_iff hp.one_lt.le (2 * (p + 1))).mpr h)
