import OMAStatements.S_mo_455844

open Nat OMA.S_mo_455844

private lemma blueBit (b : Bool) (n : ℕ) : blue (bit b n) = blue n ^^^ bit b (blue n) := by
  unfold blue; rw [binaryRec_eq b n (Or.inl rfl)]; simp [bit_val, Nat.add_comm]

private lemma blueXor (m n : ℕ) : blue (m ^^^ n) = blue m ^^^ blue n := by
  induction m using Nat.binaryRec generalizing n with
  | zero => simp [blue]
  | bit mb m ih =>
    cases n using Nat.bitCasesOn with
    | bit nb n =>
      simp only [Nat.xor_bit, blueBit, ih]
      rw [show ∀ a b c d : ℕ, (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) by intros; ac_rfl,
        Nat.xor_bit]

private lemma blueBlue (n : ℕ) : blue (blue n) = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih => rw [blueBit, blueXor, blueBit, ih, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private lemma blueLtPow (k n : ℕ) (hn : n < 2 ^ k) : blue n < 2 ^ k := by
  induction k generalizing n with
  | zero => simp [show n = 0 by simpa using hn, blue]
  | succ k ih =>
    cases n using Nat.bitCasesOn with
    | bit b n =>
      have hs := ih n (by rw [pow_succ, Nat.bit_val] at hn; omega)
      rw [blueBit]
      exact Nat.xor_lt_two_pow (by rw [pow_succ]; omega) (by rw [pow_succ, Nat.bit_val]; cases b <;> simp <;> omega)

private lemma bluePow (k : ℕ) : blue (2 ^ k) = bit true (blue (2 ^ k - 1)) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : 2 ^ (k + 1) = bit false (2 ^ k) := by simp [pow_succ, Nat.bit_val, Nat.mul_comm]
    have h2 : 2 ^ (k + 1) - 1 = bit true (2 ^ k - 1) := by
      have := Nat.two_pow_pos k; rw [pow_succ, Nat.bit_val]; simp; omega
    conv_lhs => rw [h1, blueBit]
    rw [h2, blueBit, ih, Nat.xor_bit]; rfl

private lemma toggle (k x : ℕ) (hlo : 2 ^ k ≤ x) (hhi : x < 2 ^ (k + 1)) : 2 ^ k ^^^ x = x - 2 ^ k := by
  have q : x / 2 ^ k = 1 := Nat.div_eq_of_lt_le (by simpa using hlo) (by simpa [pow_succ, Nat.mul_comm] using hhi)
  have h1 := Nat.mod_add_div (2 ^ k ^^^ x) (2 ^ k)
  have h2 := Nat.mod_add_div x (2 ^ k)
  rw [Nat.xor_div_two_pow, q, Nat.div_self (Nat.two_pow_pos k), Nat.xor_self,
    Nat.xor_mod_two_pow, Nat.mod_self, Nat.zero_xor] at h1
  rw [q] at h2; omega

theorem OMA.solution : type_of% @OMA.S_mo_455844.main := by
  intro n hn
  set k := n.log2; set f := leadingPower n
  have nLo : f ≤ n := Nat.log2_self_le (by omega)
  have nHi : n < 2 ^ (k + 1) := Nat.lt_log2_self
  have bLo : f ≤ blue n := by
    by_contra! h; exact (Nat.not_lt_of_ge nLo) (blueBlue n ▸ blueLtPow k (blue n) h)
  have bHi : blue n < 2 ^ (k + 1) := blueLtPow (k + 1) n nHi
  have tB : f ^^^ blue n = blue n - f := toggle k (blue n) bLo bHi
  have tN : f ^^^ n = n - f := toggle k n nLo nHi
  have gF (x : ℕ) (hx : leadingPower x = f) : g x = f + (blue f ^^^ x) := by
    have gx (a : ℕ) : bit true a ^^^ x = 2 * (a ^^^ (x / 2)) + 1 - x % 2 := by
      cases x using Nat.bitCasesOn with
      | bit b x => rw [Nat.xor_bit, Nat.bit_div_two, Nat.bit_val, Nat.mod_two_of_bodd, Nat.bodd_bit]; cases b <;> simp
    simp only [g, hx]; rw [show blue f = bit true (blue (f - 1)) from bluePow k, gx]; exact Nat.add_comm _ _
  refine ⟨by rw [gF n rfl, Nat.add_sub_cancel_left, blueXor, blueBlue, tB]; omega, ?_⟩
  set y := blue (n - f) + f
  have hsm : blue (n - f) < f := blueLtPow k (n - f) (by rw [pow_succ] at nHi; change n < f * 2 at nHi; change n - f < f; omega)
  have yLo : f ≤ y := by omega
  have yHi : y < 2 ^ (k + 1) := by rw [pow_succ]; change y < f * 2; omega
  have yF : leadingPower y = f := by
    have := Nat.two_pow_pos k
    simp [leadingPower, (Nat.log2_eq_iff (by change 0 < f at this; omega)).mpr ⟨yLo, yHi⟩, f]
  have hy : f ^^^ y = blue (n - f) := (toggle k y yLo yHi).trans (Nat.add_sub_cancel _ _)
  have hb : blue f ^^^ y = f ^^^ blue n := by
    rw [← show f ^^^ (blue f ^^^ y) = blue n by
      calc f ^^^ (blue f ^^^ y) = blue f ^^^ (f ^^^ y) := by ac_rfl
        _ = blue n := by rw [hy, ← blueXor, ← tN, Nat.xor_xor_cancel_left], Nat.xor_xor_cancel_left]
  rw [gF y yF, hb, tB]; omega
