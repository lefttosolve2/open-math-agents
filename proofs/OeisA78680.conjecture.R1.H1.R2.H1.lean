import OMAReductions.R_OeisA78680_conjecture_R1_H1_R2

-- Step OeisA78680.conjecture.R1.H1.R2.H1: hypothesis H1 of reduction OeisA78680.conjecture.R1.H1.R2
-- Credit: @markgoho
-- Known small factors of the Fermat numbers, each checked by repeated squaring modulo the factor.

namespace OMA.A78680

def it (d : ℕ) : ℕ → ℕ
  | 0 => 2 % d
  | i + 1 => it d i * it d i % d

theorem it_eq (d : ℕ) : ∀ i, 2 ^ 2 ^ i % d = it d i := by
  intro i
  induction i with
  | zero => simp [it]
  | succ i ih =>
    rw [it, ← ih, ← Nat.mul_mod, ← pow_add, ← two_mul, ← pow_succ']

theorem helper (k d B : ℕ) (h2 : 2 ≤ d) (hB : d < 2 ^ B) (hk : B ≤ 2 ^ k)
    (hit : it d k = d - 1) :
    ∃ d : ℕ, 2 ≤ d ∧ d < Nat.fermatNumber k ∧ d ∣ Nat.fermatNumber k := by
  refine ⟨d, h2, ?_, ?_⟩
  · have : 2 ^ B ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    rw [Nat.fermatNumber]
    omega
  · rw [Nat.fermatNumber]
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, it_eq, hit, Nat.mod_eq_of_lt (show 1 < d by omega),
      show d - 1 + 1 = d by omega, Nat.mod_self]

end OMA.A78680

def OMA.fsq (d : ℕ) : ℕ → ℕ
  | 0 => 2 % d
  | (k + 1) => (OMA.fsq d k * OMA.fsq d k) % d

theorem OMA.fsq_eq (d k : ℕ) : OMA.fsq d k = 2 ^ (2 ^ k) % d := by
  induction k with
  | zero => simp [OMA.fsq]
  | succ k ih =>
    rw [OMA.fsq, ih, pow_succ, pow_mul, pow_two, ← Nat.mul_mod]

theorem OMA.fkey (d k m : ℕ) (hd : 2 ≤ d) (h : OMA.fsq d k + 1 = d) (hlt : d < 2 ^ (2 ^ m))
    (hm : m ≤ k) : ∃ d : ℕ, 2 ≤ d ∧ d < Nat.fermatNumber k ∧ d ∣ Nat.fermatNumber k := by
  refine ⟨d, hd, ?_, ?_⟩
  · have h1 : 2 ^ (2 ^ m) ≤ 2 ^ (2 ^ k) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm)
    unfold Nat.fermatNumber
    omega
  · unfold Nat.fermatNumber
    apply Nat.dvd_of_mod_eq_zero
    rw [OMA.fsq_eq] at h
    rw [Nat.add_mod]
    have h2 : 1 % d = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h2, h]
    exact Nat.mod_self d

theorem OMA.solution : OMA.R_OeisA78680_conjecture_R1_H1_R2.H1 := by
  intro k h5 h33 h20 h24
  interval_cases k
  · exact OMA.fkey 641 5 5 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · exact OMA.fkey 274177 6 6 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · exact OMA.fkey 59649589127497217 7 6 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · exact OMA.fkey 1238926361552897 8 6 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · exact OMA.fkey 2424833 9 6 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · exact OMA.fkey 45592577 10 6 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · exact OMA.fkey 319489 11 6 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · exact OMA.fkey 114689 12 6 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · exact OMA.fkey 2710954639361 13 6 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · exact OMA.fkey 116928085873074369829035993834596371340386703423373313 14 8 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · exact OMA.fkey 1214251009 15 6 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · exact OMA.fkey 825753601 16 6 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · exact OMA.fkey 31065037602817 17 6 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · exact OMA.fkey 13631489 18 6 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · exact OMA.fkey 70525124609 19 6 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · exact absurd rfl h20
  · exact OMA.fkey 4485296422913 21 6 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · exact OMA.fkey 64658705994591851009055774868504577 22 8 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · exact OMA.fkey 167772161 23 6 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · exact absurd rfl h24
  · exact OMA.fkey 25991531462657 25 6 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · exact OMA.fkey 76861124116481 26 6 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · exact OMA.fkey 151413703311361 27 6 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · exact OMA.fkey 1766730974551267606529 28 8 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · exact OMA.fkey 2405286912458753 29 6 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · exact OMA.fkey 640126220763137 30 6 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · exact OMA.fkey 46931635677864055013377 31 8 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
  · exact OMA.fkey 25409026523137 32 6 (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
