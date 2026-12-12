import OMAStatements.S_oeis_a289258

-- Reduction oeis-a289258.R1 of A289258: Prime factors of numbers in A289257.
-- Credit: @survexman
-- Explicit family: for c ≥ 1 with q = 2*9^c + 1 prime, k = 3^(2c+1) * q is in A289257
-- (Novák: 3^(a+1) | 2^(3^a)+1 and 2^(9^c) = -1 mod q since q = 3 mod 8; Carmichael: CRT over
-- 2, 3^a, q with φ(3^a) = φ(q) = 2*9^c dividing 2k). So the conjecture follows from
-- H1 (infinitely many primes 2*9^c + 1, a Pierpont-type statement) and
-- H2 (the supplementary law: 2 is a quadratic non-residue mod p for p = 3 mod 8, via Euler).

namespace OMA.R_oeis_a289258_R1

open OMA.S_oeis_a289258

private lemma three_pow_dvd (j : ℕ) : 3 ^ (j + 1) ∣ 2 ^ (3 ^ j) + 1 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have h : ((3 : ℤ) ^ (j + 1)) ∣ (2 : ℤ) ^ (3 ^ j) + 1 := by exact_mod_cast ih
    obtain ⟨t, ht⟩ := h
    have key : (2 : ℤ) ^ (3 ^ (j + 1)) + 1 = ((2 : ℤ) ^ (3 ^ j) + 1) *
        (((2 : ℤ) ^ (3 ^ j) + 1) ^ 2 - 3 * ((2 : ℤ) ^ (3 ^ j) + 1) + 3) := by
      rw [pow_succ, pow_mul]; ring
    have h3 : (3 : ℤ) ∣ ((2 : ℤ) ^ (3 ^ j) + 1) ^ 2 - 3 * ((2 : ℤ) ^ (3 ^ j) + 1) + 3 := by
      rw [ht]
      exact ⟨3 ^ (2 * j + 1) * t ^ 2 - 3 ^ (j + 1) * t + 1, by ring⟩
    have : ((3 : ℤ) ^ (j + 1 + 1)) ∣ (2 : ℤ) ^ (3 ^ (j + 1)) + 1 := by
      rw [key, pow_succ]
      exact mul_dvd_mul ⟨t, ht⟩ h3
    exact_mod_cast this

/-- If `n` is divisible by pairwise coprime `d1 d2 d3` with product `n`,
and `w` maps to `0` in each `ZMod di`, then `w = 0`. -/
private lemma zmod_eq_zero_of_casts {n d1 d2 d3 : ℕ} [NeZero n] (hn : n = d1 * d2 * d3)
    (h12 : Nat.Coprime d1 d2) (h13 : Nat.Coprime d1 d3) (h23 : Nat.Coprime d2 d3)
    (w : ZMod n)
    (e1 : ((w.val : ℕ) : ZMod d1) = 0) (e2 : ((w.val : ℕ) : ZMod d2) = 0)
    (e3 : ((w.val : ℕ) : ZMod d3) = 0) : w = 0 := by
  rw [ZMod.natCast_eq_zero_iff] at e1 e2 e3
  have : d1 * d2 * d3 ∣ w.val :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.mul_left h13 h23)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd h12 e1 e2) e3
  rw [← hn] at this
  rw [← ZMod.natCast_zmod_val w, ZMod.natCast_eq_zero_iff]
  exact this

private lemma unit_pow_eq_one {n d : ℕ} [NeZero n] (hd : d ∣ n) (u : (ZMod n)ˣ) (e : ℕ)
    (he : Nat.totient d ∣ e) :
    ((((u : ZMod n) ^ e - 1).val : ℕ) : ZMod d) = 0 := by
  have hc : ((((u : ZMod n) ^ e - 1).val : ℕ) : ZMod d) =
      ZMod.castHom hd (ZMod d) ((u : ZMod n) ^ e - 1) := by
    rw [← map_natCast (ZMod.castHom hd (ZMod d)), ZMod.natCast_zmod_val]
  rw [hc, map_sub, map_pow, map_one]
  let v : (ZMod d)ˣ := Units.map (ZMod.castHom hd (ZMod d)).toMonoidHom u
  have hv : (v : ZMod d) = ZMod.castHom hd (ZMod d) (u : ZMod n) := rfl
  obtain ⟨r, hr⟩ := he
  rw [← hv, hr, pow_mul, ← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one, one_pow,
    sub_self]

private theorem family (H2 : ∀ p : ℕ, p.Prime → p % 8 = 3 → (2 : ZMod p) ^ (p / 2) = -1)
    (c : ℕ) (hc : 1 ≤ c) (hq : (2 * 9 ^ c + 1).Prime) :
    InA289257 (3 ^ (2 * c + 1) * (2 * 9 ^ c + 1)) := by
  set q := 2 * 9 ^ c + 1 with hqdef
  set a := 2 * c + 1 with hadef
  have h9 : 9 ^ c = 3 ^ (2 * c) := by rw [pow_mul]; norm_num
  have hq8 : q % 8 = 3 := by
    have : 9 ^ c % 8 = 1 := by rw [Nat.pow_mod]; norm_num
    omega
  have hq2 : q / 2 = 9 ^ c := by omega
  have hqodd : Odd q := ⟨9 ^ c, by omega⟩
  have hq3 : Nat.Coprime 3 q := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h
    have : 3 ∣ 9 ^ c := Dvd.dvd.pow (by norm_num) (by omega)
    omega
  have hcop : Nat.Coprime (3 ^ a) q := Nat.Coprime.pow_left _ hq3
  -- 2^(3^a) = -1 mod q
  have hE : (2 : ZMod q) ^ (3 ^ a) = -1 := by
    have := H2 q hq hq8
    rw [hq2] at this
    rw [hadef, pow_succ, ← h9, pow_mul, this]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · -- Novak
    unfold IsNovak
    have hdvd : 3 ^ a * q ∣ 2 ^ (3 ^ a * q) + 1 := by
      apply Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop
      · have h1 : 3 ^ a ∣ 2 ^ (3 ^ a) + 1 :=
          dvd_trans (pow_dvd_pow 3 (Nat.le_succ a)) (three_pow_dvd a)
        refine dvd_trans h1 ?_
        have := Odd.nat_add_dvd_pow_add_pow (2 ^ (3 ^ a)) 1 hqodd
        rw [one_pow, ← pow_mul] at this
        exact this
      · rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        rw [pow_mul, hE, hqodd.neg_one_pow]; ring
    rw [← ZMod.natCast_eq_zero_iff] at hdvd
    push_cast at hdvd
    exact eq_neg_of_add_eq_zero_left hdvd
  · -- Carmichael
    unfold IsNovakCarmichael
    apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro u
    have hne : NeZero (2 * (3 ^ a * q)) := ⟨by positivity⟩
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    rw [← sub_eq_zero]
    have h2c : Nat.Coprime 2 (3 ^ a) := Nat.Coprime.pow_right _ (by norm_num)
    have h2q : Nat.Coprime 2 q := (Nat.coprime_two_left).mpr hqodd
    apply zmod_eq_zero_of_casts (d1 := 2) (d2 := 3 ^ a) (d3 := q) (by ring) h2c h2q hcop
    · apply unit_pow_eq_one (Dvd.intro (3 ^ a * q) rfl) u
      rw [Nat.totient_two]; exact one_dvd _
    · apply unit_pow_eq_one (Dvd.intro (2 * q) (by ring)) u
      rw [Nat.totient_prime_pow Nat.prime_three (by omega), hadef]
      exact ⟨3 * q, by rw [Nat.add_sub_cancel]; ring⟩
    · apply unit_pow_eq_one (Dvd.intro_left (2 * 3 ^ a) (by ring)) u
      rw [Nat.totient_prime hq, hqdef, Nat.add_sub_cancel, h9, hadef]
      exact ⟨3 * (2 * 3 ^ (2 * c) + 1), by ring⟩

/-- Infinitely many primes of the form `2 * 9^c + 1`. -/
def H1 : Prop := ∀ N : ℕ, ∃ c, N < c ∧ (2 * 9 ^ c + 1).Prime

/-- Euler's criterion for `2` at primes `p ≡ 3 (mod 8)`. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p % 8 = 3 → (2 : ZMod p) ^ (p / 2) = -1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a289258.main := by
  intro H1 H2
  show Set.Infinite {p : ℕ | p.Prime ∧ ∃ k, InA289257 k ∧ p ∣ k}
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨c, hNc, hp⟩ := H1 N
  refine ⟨2 * 9 ^ c + 1, ⟨hp, _, family H2 c (by omega) hp, Dvd.intro_left _ rfl⟩, ?_⟩
  have : c < 9 ^ c := Nat.lt_pow_self (by norm_num)
  omega

end OMA.R_oeis_a289258_R1
