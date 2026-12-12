import OMAStatements.S_mo_242701
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

open OMA.S_mo_242701
open Polynomial

namespace OMA.P_mo_242701

variable {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

abbrev evalInt (x : R) := eval₂RingHom (Int.castRingHom R) x

lemma eval_split (x : R) (P : Polynomial ℤ) :
    evalInt x P = x * evalInt x P.divX + (P.coeff 0 : R) := by
  have h := congrArg (evalInt x) (X_mul_divX_add P)
  rw [map_add, map_mul] at h
  simp only [evalInt, coe_eval₂RingHom, eval₂_X, eval₂_C] at h
  exact h.symm

lemma cast_abs_lt (x : R) (hx : ∀ n : ℕ, (n : R) < x) (c : ℤ) :
    |(c : R)| < x := by
  simpa only [← Int.cast_abs, ← Nat.cast_natAbs] using hx c.natAbs

lemma eval_abs_ge_one (x : R) (hx : ∀ n : ℕ, (n : R) < x)
    (P : Polynomial ℤ) (hP : P ≠ 0) : 1 ≤ |evalInt x P| := by
  revert hP
  refine (measure (fun Q : Polynomial ℤ => Q.natDegree)).wf.induction
    (C := fun Q => Q ≠ 0 → 1 ≤ |evalInt x Q|) P ?_
  intro Q ih hQ
  by_cases hz : Q.divX = 0
  · have hc : Q.coeff 0 ≠ 0 := by
      intro hc
      apply hQ
      rw [divX_eq_zero_iff.mp hz, hc, map_zero]
    rw [eval_split, hz, map_zero, mul_zero, zero_add, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hc
  · have hd : Q.natDegree ≠ 0 := by
      intro hd
      exact hz (divX_eq_zero_iff.mpr (eq_C_of_natDegree_eq_zero hd))
    have hdeg : Q.divX.natDegree < Q.natDegree := by
      rw [natDegree_divX_eq_natDegree_tsub_one]
      omega
    have hsmall := ih Q.divX hdeg hz
    have hx0 : 0 ≤ x := le_of_lt (by simpa using hx 0)
    have hm : x ≤ |x * evalInt x Q.divX| := by
      rw [abs_mul, abs_of_nonneg hx0]
      simpa using mul_le_mul_of_nonneg_left hsmall hx0
    have ht : |x * evalInt x Q.divX| ≤ |evalInt x Q| + |(Q.coeff 0 : R)| := by
      have he : x * evalInt x Q.divX = evalInt x Q + -(Q.coeff 0 : R) := by
        rw [eval_split x Q, add_neg_cancel_right]
      rw [he]
      simpa only [abs_neg] using abs_add_le (evalInt x Q) (-(Q.coeff 0 : R))
    have hb : |(Q.coeff 0 : R)| + 1 < x := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_natAbs, Int.cast_abs] using
        hx ((Q.coeff 0).natAbs + 1)
    linarith

lemma not_eval_pow (a : R) (ha : ∀ n : ℕ, (n : R) < a)
    (d : ℕ) (hd : 2 ≤ d) (P : Polynomial ℤ) : evalInt (a ^ d) P ≠ a := by
  intro he
  have ha0 : 0 ≤ a := le_of_lt (by simpa using ha 0)
  have ha1 : 1 ≤ a := le_of_lt (by simpa using ha 1)
  have ha2 : (2 : R) ≤ a := le_of_lt (by simpa using ha 2)
  have hpow : a + a ≤ a ^ d := calc
    a + a = 2 * a := (two_mul a).symm
    _ ≤ a * a := mul_le_mul_of_nonneg_right ha2 ha0
    _ = a ^ 2 := (pow_two a).symm
    _ ≤ a ^ d := pow_le_pow_right₀ ha1 hd
  have haa : a ≤ a ^ d := (le_add_of_nonneg_right ha0).trans hpow
  have hc := cast_abs_lt a ha (P.coeff 0)
  by_cases hz : P.divX = 0
  · rw [eval_split, hz, map_zero, mul_zero, zero_add] at he
    rw [he, abs_of_nonneg ha0] at hc
    exact (lt_irrefl a) hc
  · have hq := eval_abs_ge_one (a ^ d) (fun n => (ha n).trans_le haa) P.divX hz
    have hp0 : 0 ≤ a ^ d := ha0.trans haa
    have hm : a ^ d ≤ |a ^ d * evalInt (a ^ d) P.divX| := by
      rw [abs_mul, abs_of_nonneg hp0]
      simpa using mul_le_mul_of_nonneg_left hq hp0
    have hs : a ^ d * evalInt (a ^ d) P.divX = a + -(P.coeff 0 : R) := by
      have h := eval_split (a ^ d) P
      rw [he] at h
      have hh := congrArg (fun y : R => y + -(P.coeff 0 : R)) h.symm
      simpa only [add_neg_cancel_right] using hh
    have ht : |a + -(P.coeff 0 : R)| ≤ a + |(P.coeff 0 : R)| := by
      simpa only [abs_of_nonneg ha0, abs_neg] using abs_add_le a (-(P.coeff 0 : R))
    rw [hs] at hm
    linarith

end OMA.P_mo_242701

open OMA.P_mo_242701

theorem OMA.solution : type_of% @OMA.S_mo_242701.main := by
  constructor
  · intro R _ _ _ a ha P he
    by_contra hn
    have hh := eval_abs_ge_one a ha P hn
    change evalInt a P = 0 at he
    rw [he, abs_zero] at hh
    exact (not_le_of_gt zero_lt_one) hh
  · intro R _ _ _ hdisc a ha d hd
    let S := (evalInt (a ^ d)).range
    use {x | 0 ≤ x ∧ x ∈ S}
    refine ⟨fun x hx => hx.1, ⟨le_rfl, S.zero_mem⟩, ⟨zero_le_one, S.one_mem⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy
      exact ⟨⟨add_nonneg hx.1 hy.1, S.add_mem hx.2 hy.2⟩,
        ⟨mul_nonneg hx.1 hy.1, S.mul_mem hx.2 hy.2⟩⟩
    · intro x hx y hy hxy
      exact ⟨y - x, ⟨sub_nonneg.mpr hxy, S.sub_mem hy.2 hx.2⟩, by rw [add_comm x, sub_add_cancel]⟩
    · intro x hx
      by_cases hz : x = 0
      · exact Or.inl hz
      · have hp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hz)
        exact Or.inr ⟨x - 1, ⟨sub_nonneg.mpr (hdisc x hp), S.sub_mem hx.2 S.one_mem⟩,
          sub_add_cancel x 1⟩
    · intro n
      exact ⟨Nat.cast_nonneg n, natCast_mem (s := S) n⟩
    · intro hm
      obtain ⟨P, he⟩ := RingHom.mem_range.mp hm.2
      exact not_eval_pow a ha d hd P he
    · have ha0 : 0 < a := by simpa using ha 0
      have ha2 : (2 : R) ≤ a := le_of_lt (by simpa using ha 2)
      have ha1 : (1 : R) < a := by simpa using ha 1
      have hlt : a < a ^ d := calc
        a = 1 * a := (one_mul a).symm
        _ < a * a := mul_lt_mul_of_pos_right ha1 ha0
        _ = a ^ 2 := (pow_two a).symm
        _ ≤ a ^ d := pow_le_pow_right₀ ha1.le hd
      refine ⟨a ^ d, ⟨ha0.le.trans hlt.le, ?_⟩, hlt⟩
      exact RingHom.mem_range.mpr ⟨X, by simp [evalInt]⟩
