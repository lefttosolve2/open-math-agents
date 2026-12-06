import OMAReductions.R_oeis_a005479_R1_H2_R2

/-!
# Step `oeis-a005479.R1.H2.R2.H1`

Using `lucas (2 ^ (a + 1)) = lucas (2 ^ a) ^ 2 - 2` for `a ≥ 1`, we evaluate `lucas (2 ^ a)` in
`ZMod m` via repeated squaring to certify the proper divisors `1087, 127, 119809, 34303, 21503`
for `a = 5, 6, 7, 8, 9`.
-/

namespace A005479R1H2R2H1Proof

open OMA.S_oeis_a005479
open OMA.R_oeis_a005479_R1_H2_R2

private lemma lucas_two_pow_succ {a : ℕ} (ha : 1 ≤ a) :
    lucas (2 ^ (a + 1)) = lucas (2 ^ a) ^ 2 - 2 := by
  have heven : Even (2 ^ a) :=
    ⟨2 ^ (a - 1), by cases a with | zero => omega | succ b => simp [pow_succ']; ring⟩
  have hid := lucas_add_two_mul 0 (2 ^ a)
  rw [zero_add, zero_add, ← pow_succ', heven.neg_one_pow, one_mul] at hid
  have hge : 2 ≤ lucas (2 ^ a) ^ 2 := by
    have h1 : 2 ≤ lucas (2 ^ a) :=
      two_le_lucas (Nat.pow_le_pow_right (by decide : 0 < 2) ha)
    nlinarith
  have hcast : (lucas (2 ^ (a + 1)) : ℤ) = ((lucas (2 ^ a) ^ 2 - 2 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hge]
    push_cast
    linarith [show lucas 0 = 2 from rfl, hid]
  exact_mod_cast hcast

private def iterSq (m : ℕ) : ℕ → ZMod m
  | 0 => 3
  | k + 1 => (iterSq m k) ^ 2 - 2

private lemma cast_lucas_two_pow (m k : ℕ) :
    (lucas (2 ^ (k + 1)) : ZMod m) = iterSq m k := by
  induction k with
  | zero =>
    change ((3 : ℕ) : ZMod m) = 3
    simp
  | succ k ih =>
    have ha : 1 ≤ k + 1 := Nat.succ_pos k
    have hge : 2 ≤ lucas (2 ^ (k + 1)) ^ 2 := by
      have h1 : 2 ≤ lucas (2 ^ (k + 1)) :=
        two_le_lucas (Nat.pow_le_pow_right (by decide : 0 < 2) ha)
      nlinarith
    rw [lucas_two_pow_succ ha, Nat.cast_sub hge, Nat.cast_pow, ih]
    simp [iterSq]

private lemma lucas_32_eq : lucas (2 ^ 5) = 4870847 := by
  have h2 : lucas (2 ^ 1) = 3 := rfl
  have h4 : lucas (2 ^ 2) = 7 := by rw [lucas_two_pow_succ (by decide), h2]; decide
  have h8 : lucas (2 ^ 3) = 47 := by rw [lucas_two_pow_succ (by decide), h4]; decide
  have h16 : lucas (2 ^ 4) = 2207 := by rw [lucas_two_pow_succ (by decide), h8]; decide
  rw [lucas_two_pow_succ (by decide), h16]
  decide

private lemma not_prime_of_iterSq (k m : ℕ) (hmod : iterSq m k = 0)
    (hm2 : 2 ≤ m) (hmlt : m < 4870847) (hk : 4 ≤ k) :
    ¬ (lucas (2 ^ (k + 1))).Prime := by
  have hcast : (lucas (2 ^ (k + 1)) : ZMod m) = 0 :=
    (cast_lucas_two_pow m k).trans hmod
  have hdvd : m ∣ lucas (2 ^ (k + 1)) :=
    (ZMod.natCast_eq_zero_iff (lucas (2 ^ (k + 1))) m).mp hcast
  have hge32 : 4870847 ≤ lucas (2 ^ (k + 1)) := by
    rw [← lucas_32_eq]
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact le_rfl
    · exact (lucas_strictMono (by decide)
        (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))).le
  exact Nat.not_prime_of_dvd_of_lt hdvd hm2 (lt_of_lt_of_le hmlt hge32)

end A005479R1H2R2H1Proof

theorem OMA.solution : OMA.R_oeis_a005479_R1_H2_R2.H1 := by
  intro a hlo hhi
  interval_cases a
  · exact A005479R1H2R2H1Proof.not_prime_of_iterSq 4 1087 (by decide) (by decide) (by decide) (by decide)
  · exact A005479R1H2R2H1Proof.not_prime_of_iterSq 5 127 (by decide) (by decide) (by decide) (by decide)
  · exact A005479R1H2R2H1Proof.not_prime_of_iterSq 6 119809 (by decide) (by decide) (by decide) (by decide)
  · exact A005479R1H2R2H1Proof.not_prime_of_iterSq 7 34303 (by decide) (by decide) (by decide) (by decide)
  · exact A005479R1H2R2H1Proof.not_prime_of_iterSq 8 21503 (by decide) (by decide) (by decide) (by decide)
