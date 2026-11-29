import OMAReductions.R_oeis_a234429_R1_H2_R1
import Mathlib

namespace OMA.A234429Certificate

private def powMod (a m : ℕ) : ℕ → ℕ :=
  Nat.binaryRec (1 % m) fun b _ r =>
    let square := r * r % m
    if b then square * a % m else square

private theorem powMod_eq (a m e : ℕ) : powMod a m e = a ^ e % m := by
  induction e using Nat.binaryRec' with
  | zero => simp [powMod]
  | bit b n hb ih =>
    unfold powMod at ih ⊢
    rw [Nat.binaryRec_eq b n (Or.inr hb), ih]
    cases b
    · simp only [Nat.bit_false, Bool.false_eq_true, if_false]
      rw [Nat.mul_comm 2 n, pow_mul, pow_two]
      exact (Nat.mul_mod _ _ _).symm
    · simp only [Nat.bit_true, if_true]
      rw [Nat.mul_comm 2 n, pow_succ, pow_mul, pow_two]
      rw [← Nat.mul_mod (a ^ n) (a ^ n) m, Nat.mod_mul_mod]

private theorem powMod_eq_one_iff {a m e : ℕ} (hm : 1 < m) :
    powMod a m e = 1 ↔ (a : ZMod m) ^ e = 1 := by
  rw [powMod_eq, ← Nat.cast_pow]
  simpa only [Nat.cast_one, Nat.mod_eq_of_lt hm] using
    (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 m).symm

private structure Certificate where
  prime : ℕ
  generator : ℕ
  factors : List ℕ

private def check (c : Certificate) (verified : List ℕ) : Bool :=
  decide (1 < c.prime) && decide (c.factors.prod = c.prime - 1) &&
    (c.factors.all (fun q => verified.contains q)) &&
    decide (powMod c.generator c.prime (c.prime - 1) = 1) &&
    c.factors.all (fun q => decide (powMod c.generator c.prime ((c.prime - 1) / q) ≠ 1))

private theorem check_sound {verified : List ℕ} (hv : ∀ p ∈ verified, Nat.Prime p)
    {c : Certificate} (h : check c verified = true) : c.prime.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨hp, hprod⟩, hknown⟩, hg⟩, horder⟩ := h
  apply lucas_primality c.prime (c.generator : ZMod c.prime) ((powMod_eq_one_iff hp).mp hg)
  intro q hq hd
  rw [← hprod] at hd
  have hqmem := mem_list_primes_of_dvd_prod hq.prime
    (fun r hr => (hv r (hknown r hr)).prime) hd
  exact fun heq => horder q hqmem ((powMod_eq_one_iff hp).mpr heq)

open OMA.S_oeis_a234429

private def Claim (m : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ digitSum (p ^ 2) = m

private theorem witness13 : Claim 13 := by
  refine ⟨7, ?_, by decide +kernel⟩
  norm_num

private theorem witness22 : Claim 22 := by
  refine ⟨43, ?_, by decide +kernel⟩
  norm_num

private theorem witness31 : Claim 31 := by
  refine ⟨83, ?_, by decide +kernel⟩
  norm_num

private theorem witness40 : Claim 40 := by
  refine ⟨313, ?_, by decide +kernel⟩
  norm_num

private theorem witness49 : Claim 49 := by
  refine ⟨1667, ?_, by decide +kernel⟩
  norm_num

private theorem witness58 : Claim 58 := by
  refine ⟨61441, ?_, by decide +kernel⟩
  apply check_sound (c := ⟨61441, 17, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5]⟩) (verified := [2, 3, 5])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · decide +kernel

private theorem witness67 : Claim 67 := by
  refine ⟨44417, ?_, by decide +kernel⟩
  apply check_sound (c := ⟨44417, 3, [2, 2, 2, 2, 2, 2, 2, 347]⟩) (verified := [2, 347])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> norm_num
  · decide +kernel

private theorem witness76 : Claim 76 := by
  refine ⟨316033, ?_, by decide +kernel⟩
  apply check_sound (c := ⟨316033, 5, [2, 2, 2, 2, 2, 2, 2, 3, 823]⟩) (verified := [2, 3, 823])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · decide +kernel

private theorem witness85 : Claim 85 := by
  refine ⟨2936833, ?_, by decide +kernel⟩
  apply check_sound (c := ⟨2936833, 5, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 239]⟩) (verified := [2, 3, 239])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · decide +kernel

private theorem witness94 : Claim 94 := by
  refine ⟨29147137, ?_, by decide +kernel⟩
  apply check_sound (c := ⟨29147137, 10, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 593]⟩) (verified := [2, 3, 593])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · decide +kernel

private theorem witness103 : Claim 103 := by
  refine ⟨222035969, ?_, by decide +kernel⟩
  apply check_sound (c := ⟨222035969, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 11, 11]⟩) (verified := [2, 7, 11])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · decide +kernel

private theorem witness112 : Claim 112 := by
  refine ⟨194445313, ?_, by decide +kernel⟩
  apply check_sound (c := ⟨194445313, 5, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 23, 43]⟩) (verified := [2, 3, 23, 43])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

theorem solve : OMA.R_oeis_a234429_R1_H2_R1.H1 := by
  intro m hlo hmod hhi
  have hm : m = 13 ∨ m = 22 ∨ m = 31 ∨ m = 40 ∨ m = 49 ∨ m = 58 ∨ m = 67 ∨ m = 76 ∨ m = 85 ∨ m = 94 ∨ m = 103 ∨ m = 112 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact witness13
  · exact witness22
  · exact witness31
  · exact witness40
  · exact witness49
  · exact witness58
  · exact witness67
  · exact witness76
  · exact witness85
  · exact witness94
  · exact witness103
  · exact witness112

end OMA.A234429Certificate

theorem OMA.solution : OMA.R_oeis_a234429_R1_H2_R1.H1 :=
  OMA.A234429Certificate.solve
