import OMAReductions.R_oeis_a234429_R1_H1_R1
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

private theorem witness10 : Claim 10 := by
  refine ⟨19, ?_, by decide +kernel⟩
  norm_num

private theorem witness19 : Claim 19 := by
  refine ⟨17, ?_, by decide +kernel⟩
  norm_num

private theorem witness28 : Claim 28 := by
  refine ⟨163, ?_, by decide +kernel⟩
  norm_num

private theorem witness37 : Claim 37 := by
  refine ⟨433, ?_, by decide +kernel⟩
  norm_num

private theorem witness46 : Claim 46 := by
  refine ⟨883, ?_, by decide +kernel⟩
  norm_num

private theorem witness55 : Claim 55 := by
  refine ⟨7937, ?_, by decide +kernel⟩
  norm_num

private theorem witness64 : Claim 64 := by
  refine ⟨168193, ?_, by decide +kernel⟩
  apply check_sound (c := ⟨168193, 5, [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 73]⟩) (verified := [2, 3, 73])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · decide +kernel

private theorem witness73 : Claim 73 := by
  refine ⟨133633, ?_, by decide +kernel⟩
  apply check_sound (c := ⟨133633, 7, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 29]⟩) (verified := [2, 3, 29])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · decide +kernel

private theorem witness82 : Claim 82 := by
  refine ⟨262657, ?_, by decide +kernel⟩
  apply check_sound (c := ⟨262657, 5, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 19]⟩) (verified := [2, 3, 19])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · decide +kernel

private theorem witness91 : Claim 91 := by
  refine ⟨7806977, ?_, by decide +kernel⟩
  apply check_sound (c := ⟨7806977, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 953]⟩) (verified := [2, 953])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> norm_num
  · decide +kernel

private theorem witness100 : Claim 100 := by
  refine ⟨59277313, ?_, by decide +kernel⟩
  apply check_sound (c := ⟨59277313, 10, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 67]⟩) (verified := [2, 3, 67])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · decide +kernel

private theorem witness109 : Claim 109 := by
  refine ⟨70483969, ?_, by decide +kernel⟩
  apply check_sound (c := ⟨70483969, 7, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 239]⟩) (verified := [2, 3, 239])
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> norm_num
  · decide +kernel

theorem solve : OMA.R_oeis_a234429_R1_H1_R1.H1 := by
  intro m hlo hmod hhi
  have hm : m = 10 ∨ m = 19 ∨ m = 28 ∨ m = 37 ∨ m = 46 ∨ m = 55 ∨ m = 64 ∨ m = 73 ∨ m = 82 ∨ m = 91 ∨ m = 100 ∨ m = 109 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact witness10
  · exact witness19
  · exact witness28
  · exact witness37
  · exact witness46
  · exact witness55
  · exact witness64
  · exact witness73
  · exact witness82
  · exact witness91
  · exact witness100
  · exact witness109

end OMA.A234429Certificate

theorem OMA.solution : OMA.R_oeis_a234429_R1_H1_R1.H1 :=
  OMA.A234429Certificate.solve
