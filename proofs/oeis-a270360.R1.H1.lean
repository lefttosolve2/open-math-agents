import OMAReductions.R_oeis_a270360_R1

-- Step oeis-a270360.R1.H1: hypothesis H1 of reduction oeis-a270360.R1
-- Credit: @manolosake
-- H1 := ∀ n q : ℕ, n.Prime → Odd n → q.Prime →   q ∣ 2^n-1 → q ∣ 5^n-1 → q ≤ 10^n.sqrt ∧ q%(2*n)=1 ∧     (q%40=1 ∨ q%40=9 ∨ q%40=31 ∨ q%40=39)

/-!
# A270360: congruences for arbitrary common divisors

The reduction by @i-qedaudit already proves the prime case in
`obstruction`. We use its three constituent lemmas to bound every prime
power factor and to place the full divisor in a multiplicatively closed
set of residue classes. This applies in particular to the gcd itself.
-/

private def allowed (d : ℕ) : Prop :=
  d % 40 = 1 ∨ d % 40 = 9 ∨ d % 40 = 31 ∨ d % 40 = 39

private lemma allowed_mul {a b : ℕ} (ha : allowed a) (hb : allowed b) :
    allowed (a*b) := by
  unfold allowed at *
  rw [Nat.mul_mod]
  rcases ha with h|h|h|h <;> rcases hb with k|k|k|k <;> rw [h,k] <;> decide

private lemma common_divisor {n d : ℕ} (hn : n.Prime) (ho : Odd n)
    (hd : 0 < d) (h₂ : d ∣ 2^n - 1) (h₅ : d ∣ 5^n - 1) :
    (∀ p e : ℕ, p.Prime → p^e ∣ d → p^e ≤ 10^n.sqrt) ∧
      d % (2*n) = 1 ∧ allowed d := by
  refine ⟨fun p e hp he => CoprimePowers.small_common_power hn.pos hp
    (he.trans h₂) (he.trans h₅), ?_⟩
  induction d using Nat.recOnMul with
  | zero => omega
  | one =>
    exact ⟨Nat.mod_eq_of_lt (by have := hn.two_le; omega), Or.inl (by decide)⟩
  | prime p hp =>
    exact ⟨CoprimePowers.prime_modulus hn ho hp h₂, CoprimePowers.classes ho hp h₂ h₅⟩
  | mul a b ia ib =>
    have ha := dvd_mul_right a b
    have hb := dvd_mul_left b a
    obtain ⟨ma,ca⟩ := ia (Nat.pos_of_ne_zero (left_ne_zero_of_mul hd.ne'))
      (ha.trans h₂) (ha.trans h₅)
    obtain ⟨mb,cb⟩ := ib (Nat.pos_of_ne_zero (right_ne_zero_of_mul hd.ne'))
      (hb.trans h₂) (hb.trans h₅)
    refine ⟨?_, allowed_mul ca cb⟩
    rw [Nat.mul_mod, ma, mb, one_mul, Nat.mod_eq_of_lt (by have := hn.two_le; omega)]

theorem OMA.solution : OMA.R_oeis_a270360_R1.H1 := by
  intro n q hn ho hq h₂ h₅
  obtain ⟨bound, hm, hc⟩ := common_divisor hn ho hq.pos h₂ h₅
  exact ⟨by simpa only [pow_one] using bound q 1 hq (by simp), hm, hc⟩
