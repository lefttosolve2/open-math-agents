import OMAReductions.R_oeis_a138220_R1
import Mathlib

-- Binary modular powering follows the Lucas certificates in
-- `Arxiv.2607.05739.tan_arctan_sum_not_integer.R2.H1`.
private def powMod (p a e : ℕ) : ℕ :=
  e.bits.foldr (fun bit x => (if bit then x * x * a else x * x) % p) 1

private theorem powMod_zmod (p a e : ℕ) :
    (powMod p a e : ZMod p) = (a : ZMod p) ^ e := by
  unfold powMod
  induction e using Nat.binaryRec' with
  | zero => simp
  | bit bit e he ih =>
    rw [Nat.bits_append_bit e bit he, List.foldr_cons, ZMod.natCast_mod]
    cases bit <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

/-- For `p = b^r + 1`, the Lucas exponents share the factor `b^(r-1)`. -/
private def checkLucas (b r a : ℕ) : Bool :=
  let p := b ^ r + 1
  let x := powMod p a (b ^ (r - 1))
  (powMod p x b == 1) &&
    b.primeFactorsList.all (fun q => decide ((powMod p x (b / q) : ZMod p) ≠ 1))

private theorem prime_of_checkLucas {b r : ℕ} (a : ℕ) (hb : b ≠ 0) (hr : 0 < r)
    (h : checkLucas b r a = true) : (b ^ r + 1).Prime := by
  let p := b ^ r + 1
  let x := powMod p a (b ^ (r - 1))
  change ((powMod p x b == 1) &&
    b.primeFactorsList.all (fun q => decide ((powMod p x (b / q) : ZMod p) ≠ 1))) = true at h
  rcases Bool.and_eq_true_iff.mp h with ⟨hfull, hproper⟩
  have hp : p - 1 = b ^ (r - 1) * b := by simp only [p, Nat.add_sub_cancel, Nat.pow_pred_mul hr]
  have hx : (x : ZMod p) = (a : ZMod p) ^ (b ^ (r - 1)) := powMod_zmod p a _
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [hp, pow_mul, ← hx, ← powMod_zmod, eq_of_beq hfull, Nat.cast_one]
  · intro q hq hd
    have hqb : q ∣ b := hq.dvd_of_dvd_pow (by simpa only [p, Nat.add_sub_cancel] using hd)
    have hmem := (Nat.mem_primeFactorsList_iff_dvd hb hq).2 hqb
    rw [hp, Nat.mul_div_assoc _ hqb, pow_mul, ← hx, ← powMod_zmod]
    exact of_decide_eq_true (List.all_eq_true.mp hproper q hmem)

theorem OMA.solution : OMA.R_oeis_a138220_R1.H1 := by
  intro m hm₁ hm₂
  interval_cases m
  · exact ⟨8, by decide, prime_of_checkLucas 14 (by decide) (by decide) (by decide +kernel)⟩
  · exact ⟨11, by decide, prime_of_checkLucas 13 (by decide) (by decide) (by decide +kernel)⟩
  · exact ⟨1, by decide, prime_of_checkLucas 11 (by decide) (by decide) (by decide +kernel)⟩
  · exact ⟨10, by decide, prime_of_checkLucas 13 (by decide) (by decide) (by decide +kernel)⟩
  · exact ⟨4, by decide, prime_of_checkLucas 19 (by decide) (by decide) (by decide +kernel)⟩
  · exact ⟨231, by decide, prime_of_checkLucas 13 (by decide) (by decide) (by decide +kernel)⟩
  · exact ⟨704, by decide, prime_of_checkLucas 13 (by decide) (by decide) (by decide +kernel)⟩
  · exact ⟨84, by decide, prime_of_checkLucas 11 (by decide) (by decide) (by decide +kernel)⟩
