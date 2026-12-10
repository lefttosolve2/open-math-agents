import OMAReductions.R_oeis_a249903_R2_H3_R1

/-!
# A 92-class product sieve for the exponent family 30t+12

Write `x = 3^(30*t+12)`.  If all three of `2x-1`, `2x+1` and `(3x-1)/2` were
prime, then the base-three repunit `(3^(30*t+13)-1)/2` would have the prime
length `30*t+13` (`repunit_length_prime` below), so `30*t+13` must be prime.

For a prime `q` with `q ∣ 4 * 3^(60*r+24) - 1` and `3^(60*m) ≡ 1 [MOD q]`,
every `t ≡ r [MOD m]` makes `q` a proper divisor of the product
`(2x-1)(2x+1)` (`reject_pair`), so one of the two neighbors is composite.
A computer search found the 92 classes `(q, m, r)` listed in
`surviving_residues` below, all with `q < 3^12 = 531441 ≤ x`; together they
cover 84.58% of the residue classes of `t` modulo 240240, and they include
the eleven classes of the sieve sketched on the branch
`oma/oeis-a249903.R2.H3.R1.H2.R1` of @TheLightFramework's fork.

After these exclusions, `t % 7 = 4` forces `7 ∣ 30*t+13`, contradicting the
prime length (see `main`), and `t % 7 = 5` is excluded by the class
`(43, 7, 5)`.  What remains — the hypotheses `H1` and `H2` below — is the
genuinely smaller task of excluding the admissible indices whose length
`30*t+13` is prime (the base-three repunits of prime index `≡ 13 [MOD 30]`,
see https://oeis.org/A028491).  The two `survivor_with_proper_divisor`
theorems witness that admissible prime-length indices exist and that such an
index can still have a composite neighbor, so the hypotheses are neither
vacuous nor automatic.

The source conjecture is discussed at https://oeis.org/A249902.
-/

namespace OMA.R_oeis_a249903_R2_H3_R1_H2_R1

/-- The admissible indices with `t % 7 < 3` whose length is prime. -/
def H1 : Prop :=
  ∀ t : ℕ, t % 7 < 3 → (t%4 ≠ 1 ∧ t%11 ≠ 10 ∧ t%7 ≠ 5 ∧ t%23 ≠ 9 ∧ t%29 ≠ 28 ∧ t%41 ≠ 35 ∧ t%22 ≠ 2 ∧ t%53 ≠ 50 ∧ t%28 ≠ 16 ∧ t%21 ≠ 14 ∧ t%13 ≠ 3 ∧ t%34 ≠ 31 ∧ t%83 ≠ 3 ∧ t%89 ≠ 6 ∧ t%37 ≠ 1 ∧ t%113 ≠ 57 ∧ t%58 ≠ 32 ∧ t%119 ≠ 61 ∧ t%64 ≠ 62 ∧ t%131 ≠ 51 ∧ t%47 ≠ 46 ∧ t%31 ≠ 11 ∧ t%173 ≠ 18 ∧ t%88 ≠ 0 ∧ t%179 ≠ 68 ∧ t%191 ≠ 66 ∧ t%209 ≠ 173 ∧ t%43 ≠ 5 ∧ t%73 ≠ 49 ∧ t%221 ≠ 82 ∧ t%112 ≠ 21 ∧ t%233 ≠ 3 ∧ t%239 ≠ 114 ∧ t%83 ≠ 2 ∧ t%251 ≠ 232 ∧ t%26 ≠ 15 ∧ t%281 ≠ 100 ∧ t%142 ≠ 11 ∧ t%293 ≠ 10 ∧ t%148 ≠ 84 ∧ t%299 ≠ 290 ∧ t%5 ≠ 1 ∧ t%154 ≠ 88 ∧ t%107 ≠ 82 ∧ t%121 ≠ 72 ∧ t%123 ≠ 121 ∧ t%202 ≠ 197 ∧ t%214 ≠ 183 ∧ t%232 ≠ 19 ∧ t%238 ≠ 43 ∧ t%244 ≠ 63 ∧ t%262 ≠ 102 ∧ t%274 ≠ 50 ∧ t%298 ≠ 278 ∧ t%221 ≠ 63 ∧ t%233 ≠ 207 ∧ t%237 ≠ 187 ∧ t%145 ≠ 101 ∧ t%243 ≠ 97 ∧ t%74 ≠ 56 ∧ t%263 ≠ 8 ∧ t%271 ≠ 1 ∧ t%283 ≠ 3 ∧ t%287 ≠ 251 ∧ t%73 ≠ 39 ∧ t%74 ≠ 20 ∧ t%61 ≠ 15 ∧ t%104 ≠ 93 ∧ t%87 ≠ 20 ∧ t%88 ≠ 42 ∧ t%253 ≠ 68 ∧ t%89 ≠ 18 ∧ t%112 ≠ 3 ∧ t%140 ≠ 91 ∧ t%59 ≠ 20 ∧ t%194 ≠ 179 ∧ t%169 ≠ 130 ∧ t%173 ≠ 101 ∧ t%212 ≠ 163 ∧ t%94 ≠ 48 ∧ t%155 ≠ 62 ∧ t%194 ≠ 193 ∧ t%217 ≠ 66 ∧ t%232 ≠ 59 ∧ t%239 ≠ 8 ∧ t%209 ≠ 176 ∧ t%193 ≠ 128 ∧ t%159 ≠ 126 ∧ t%81 ≠ 57 ∧ t%236 ≠ 99 ∧ t%157 ≠ 49 ∧ t%137 ≠ 5) → (30*t+13).Prime →
    let x := 3^(30*t+12)
    ¬ ((2*x-1).Prime ∧ (2*x+1).Prime ∧ ((3*x-1)/2).Prime)

/-- The admissible indices with `t % 7 = 3` or `t % 7 = 6` whose length is prime. -/
def H2 : Prop :=
  ∀ t : ℕ, (t % 7 = 3 ∨ t % 7 = 6) → (t%4 ≠ 1 ∧ t%11 ≠ 10 ∧ t%7 ≠ 5 ∧ t%23 ≠ 9 ∧ t%29 ≠ 28 ∧ t%41 ≠ 35 ∧ t%22 ≠ 2 ∧ t%53 ≠ 50 ∧ t%28 ≠ 16 ∧ t%21 ≠ 14 ∧ t%13 ≠ 3 ∧ t%34 ≠ 31 ∧ t%83 ≠ 3 ∧ t%89 ≠ 6 ∧ t%37 ≠ 1 ∧ t%113 ≠ 57 ∧ t%58 ≠ 32 ∧ t%119 ≠ 61 ∧ t%64 ≠ 62 ∧ t%131 ≠ 51 ∧ t%47 ≠ 46 ∧ t%31 ≠ 11 ∧ t%173 ≠ 18 ∧ t%88 ≠ 0 ∧ t%179 ≠ 68 ∧ t%191 ≠ 66 ∧ t%209 ≠ 173 ∧ t%43 ≠ 5 ∧ t%73 ≠ 49 ∧ t%221 ≠ 82 ∧ t%112 ≠ 21 ∧ t%233 ≠ 3 ∧ t%239 ≠ 114 ∧ t%83 ≠ 2 ∧ t%251 ≠ 232 ∧ t%26 ≠ 15 ∧ t%281 ≠ 100 ∧ t%142 ≠ 11 ∧ t%293 ≠ 10 ∧ t%148 ≠ 84 ∧ t%299 ≠ 290 ∧ t%5 ≠ 1 ∧ t%154 ≠ 88 ∧ t%107 ≠ 82 ∧ t%121 ≠ 72 ∧ t%123 ≠ 121 ∧ t%202 ≠ 197 ∧ t%214 ≠ 183 ∧ t%232 ≠ 19 ∧ t%238 ≠ 43 ∧ t%244 ≠ 63 ∧ t%262 ≠ 102 ∧ t%274 ≠ 50 ∧ t%298 ≠ 278 ∧ t%221 ≠ 63 ∧ t%233 ≠ 207 ∧ t%237 ≠ 187 ∧ t%145 ≠ 101 ∧ t%243 ≠ 97 ∧ t%74 ≠ 56 ∧ t%263 ≠ 8 ∧ t%271 ≠ 1 ∧ t%283 ≠ 3 ∧ t%287 ≠ 251 ∧ t%73 ≠ 39 ∧ t%74 ≠ 20 ∧ t%61 ≠ 15 ∧ t%104 ≠ 93 ∧ t%87 ≠ 20 ∧ t%88 ≠ 42 ∧ t%253 ≠ 68 ∧ t%89 ≠ 18 ∧ t%112 ≠ 3 ∧ t%140 ≠ 91 ∧ t%59 ≠ 20 ∧ t%194 ≠ 179 ∧ t%169 ≠ 130 ∧ t%173 ≠ 101 ∧ t%212 ≠ 163 ∧ t%94 ≠ 48 ∧ t%155 ≠ 62 ∧ t%194 ≠ 193 ∧ t%217 ≠ 66 ∧ t%232 ≠ 59 ∧ t%239 ≠ 8 ∧ t%209 ≠ 176 ∧ t%193 ≠ 128 ∧ t%159 ≠ 126 ∧ t%81 ≠ 57 ∧ t%236 ≠ 99 ∧ t%157 ≠ 49 ∧ t%137 ≠ 5) → (30*t+13).Prime →
    let x := 3^(30*t+12)
    ¬ ((2*x-1).Prime ∧ (2*x+1).Prime ∧ ((3*x-1)/2).Prime)

/-- A proper nontrivial divisor of the length yields a proper nontrivial
divisor of an integral repunit in any base greater than one. -/
theorem repunit_length_prime {b n : ℕ} (hb : 1 < b) (hn : 2 ≤ n)
    (hp : ((b^n-1)/(b-1)).Prime) : n.Prime := by
  refine (Nat.prime_def_lt').mpr ⟨hn, ?_⟩
  intro d hd2 hdn hd
  let R (k : ℕ) := (b^k-1)/(b-1)
  have factor (k : ℕ) : (b-1)*R k = b^k-1 := by
    have hs := geom_sum_mul_of_one_le (R := ℕ) (show 1 ≤ b by omega) k
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel ⟨_, by simpa [Nat.mul_comm] using hs.symm⟩
  have dvdR : R d ∣ R n := by
    apply Nat.dvd_of_mul_dvd_mul_left (show 0 < b-1 by omega)
    rw [factor, factor]
    obtain ⟨m, hm⟩ := hd
    rw [hm, pow_mul]
    refine ⟨∑ i ∈ Finset.range m, (b^d)^i, ?_⟩
    rw [Nat.mul_comm]
    have hpos : 0 < b^d := by positivity
    exact (geom_sum_mul_of_one_le (show 1 ≤ b^d by omega) m).symm
  have Rbig : 1 < R d := by
    have hlo := Nat.pow_le_pow_right (show 0 < b by omega) hd2
    have hh := factor d
    have hpos : 0 < b^d := by positivity
    by_contra! hc
    have hz := Nat.mul_le_mul_left (b-1) hc
    rw [mul_one, hh] at hz
    have hle : b^d ≤ b := by omega
    nlinarith
  have Rlt : R d < R n := by
    have hlt : b^d < b^n := Nat.pow_lt_pow_right hb hdn
    have hpos : 0 < b^d := by positivity
    by_contra! hc
    have hz := Nat.mul_le_mul_left (b-1) hc
    rw [factor, factor] at hz
    omega
  have hr : (R n).Prime := hp
  exact (hr.eq_one_or_self_of_dvd _ dvdR).elim (by omega) (by omega)

private theorem product_eq {t : ℕ} :
    (2 * 3^(30*t+12) - 1) * (2 * 3^(30*t+12) + 1) =
      4 * 3^(60*t+24) - 1 := by
  have hpow : 3^(60*t+24) = (3^(30*t+12))^2 := by
    rw [← pow_mul, show (30*t+12)*2 = 60*t+24 by omega]
  rw [hpow]
  let x := 3^(30*t+12)
  change (2*x-1)*(2*x+1)=4*x^2-1
  have hx : 0 < x := by dsimp [x]; positivity
  have identity := congrArg (fun y : ℕ => y * (2*x+1))
    (show (2*x-1)+1=2*x by omega)
  have : (2*x-1)*(2*x+1)+1=4*x^2 := by nlinarith only [identity]
  omega

theorem reject_pair {p m t r : ℕ} (pPrime : p.Prime) (small : p < 531441)
    (period : 3^(60*m) ≡ 1 [MOD p]) (residue : t % m = r)
    (factor : p ∣ 4 * 3^(60*r+24) - 1) :
    ¬ ((2*3^(30*t+12)-1).Prime ∧ (2*3^(30*t+12)+1).Prime) := by
  intro ⟨lower, upper⟩
  have h := OMA.R_oeis_a249903_R2_H3_R1.power_period
    (b := 3^60) (L := m) (M := p) (by rwa [← pow_mul]) t
  rw [residue, ← pow_mul, ← pow_mul] at h
  have hm : 4*3^(60*t+24) ≡ 4*3^(60*r+24) [MOD p] := by
    simpa only [pow_add] using (h.mul_right (3^24)).mul_left 4
  have ht : 1 ≤ 4*3^(60*t+24) := Nat.succ_le_of_lt (by positivity)
  have hr : 1 ≤ 4*3^(60*r+24) := Nat.succ_le_of_lt (by positivity)
  have ht' := Nat.sub_add_cancel ht
  have hr' := Nat.sub_add_cancel hr
  have hsub : 4*3^(60*t+24)-1 ≡ 4*3^(60*r+24)-1 [MOD p] :=
    Nat.ModEq.add_right_cancel' 1 (by simpa only [ht', hr'] using hm)
  have hdvd := Nat.modEq_zero_iff_dvd.mp (hsub.trans (Nat.modEq_zero_iff_dvd.mpr factor))
  rw [← product_eq] at hdvd
  have big : 531441 ≤ 3^(30*t+12) :=
    Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 12 ≤ 30*t+12)
  rcases pPrime.dvd_mul.mp hdvd with hdvd | hdvd
  · exact (lower.eq_one_or_self_of_dvd p hdvd).elim pPrime.ne_one (by omega)
  · exact (upper.eq_one_or_self_of_dvd p hdvd).elim pPrime.ne_one (by omega)

private theorem period_of (q a e k c1 c2 c3 m : ℕ) (hexp : a + e*k = 60*m)
    (h1 : 3^a ≡ c1 [MOD q]) (h2 : 3^e ≡ c2 [MOD q])
    (h3 : c2^k ≡ c3 [MOD q]) (h4 : c1*c3 ≡ 1 [MOD q]) :
    3^(60*m) ≡ 1 [MOD q] := by
  rw [← hexp, pow_add, pow_mul]
  exact (h1.mul ((h2.pow k).trans h3)).trans h4

private theorem factor_of (q a e k c1 c2 c3 r' s m r : ℕ)
    (period : 3^(60*m) ≡ 1 [MOD q]) (hexp : a + e*k = 60*r'+24)
    (hs : r' = r + m*s) (h1 : 3^a ≡ c1 [MOD q]) (h2 : 3^e ≡ c2 [MOD q])
    (h3 : c2^k ≡ c3 [MOD q]) (h4 : 4*(c1*c3) ≡ 1 [MOD q]) :
    q ∣ 4*3^(60*r+24)-1 := by
  have hp : 3^(60*r'+24) ≡ c1*c3 [MOD q] := by
    rw [← hexp, pow_add, pow_mul]
    exact (h1.mul ((h2.pow k).trans h3))
  have halign : 3^(60*r'+24) ≡ 3^(60*r+24) [MOD q] := by
    rw [hs, show 60*(r+m*s)+24 = (60*r+24) + 60*m*s by ring, pow_add]
    have hper : 3^(60*m*s) ≡ 1 [MOD q] := by
      rw [pow_mul]
      exact (period.pow s).trans (by rw [one_pow])
    simpa [mul_one] using hper.mul_left (3^(60*r+24))
  have hfull : 3^(60*r+24) ≡ c1*c3 [MOD q] := halign.symm.trans hp
  have hfour : 4*3^(60*r+24) ≡ 1 [MOD q] := (hfull.mul_left 4).trans h4
  refine Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 ?_)
  simpa [Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity : 0 < 4*3^(60*r+24)))]
    using hfour

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem surviving_residues (t : ℕ)
    (lo : (2*3^(30*t+12)-1).Prime) (hi : (2*3^(30*t+12)+1).Prime) :
    t%4 ≠ 1 ∧ t%11 ≠ 10 ∧ t%7 ≠ 5 ∧ t%23 ≠ 9 ∧ t%29 ≠ 28 ∧ t%41 ≠ 35 ∧ t%22 ≠ 2 ∧ t%53 ≠ 50 ∧ t%28 ≠ 16 ∧ t%21 ≠ 14 ∧ t%13 ≠ 3 ∧ t%34 ≠ 31 ∧ t%83 ≠ 3 ∧ t%89 ≠ 6 ∧ t%37 ≠ 1 ∧ t%113 ≠ 57 ∧ t%58 ≠ 32 ∧ t%119 ≠ 61 ∧ t%64 ≠ 62 ∧ t%131 ≠ 51 ∧ t%47 ≠ 46 ∧ t%31 ≠ 11 ∧ t%173 ≠ 18 ∧ t%88 ≠ 0 ∧ t%179 ≠ 68 ∧ t%191 ≠ 66 ∧ t%209 ≠ 173 ∧ t%43 ≠ 5 ∧ t%73 ≠ 49 ∧ t%221 ≠ 82 ∧ t%112 ≠ 21 ∧ t%233 ≠ 3 ∧ t%239 ≠ 114 ∧ t%83 ≠ 2 ∧ t%251 ≠ 232 ∧ t%26 ≠ 15 ∧ t%281 ≠ 100 ∧ t%142 ≠ 11 ∧ t%293 ≠ 10 ∧ t%148 ≠ 84 ∧ t%299 ≠ 290 ∧ t%5 ≠ 1 ∧ t%154 ≠ 88 ∧ t%107 ≠ 82 ∧ t%121 ≠ 72 ∧ t%123 ≠ 121 ∧ t%202 ≠ 197 ∧ t%214 ≠ 183 ∧ t%232 ≠ 19 ∧ t%238 ≠ 43 ∧ t%244 ≠ 63 ∧ t%262 ≠ 102 ∧ t%274 ≠ 50 ∧ t%298 ≠ 278 ∧ t%221 ≠ 63 ∧ t%233 ≠ 207 ∧ t%237 ≠ 187 ∧ t%145 ≠ 101 ∧ t%243 ≠ 97 ∧ t%74 ≠ 56 ∧ t%263 ≠ 8 ∧ t%271 ≠ 1 ∧ t%283 ≠ 3 ∧ t%287 ≠ 251 ∧ t%73 ≠ 39 ∧ t%74 ≠ 20 ∧ t%61 ≠ 15 ∧ t%104 ≠ 93 ∧ t%87 ≠ 20 ∧ t%88 ≠ 42 ∧ t%253 ≠ 68 ∧ t%89 ≠ 18 ∧ t%112 ≠ 3 ∧ t%140 ≠ 91 ∧ t%59 ≠ 20 ∧ t%194 ≠ 179 ∧ t%169 ≠ 130 ∧ t%173 ≠ 101 ∧ t%212 ≠ 163 ∧ t%94 ≠ 48 ∧ t%155 ≠ 62 ∧ t%194 ≠ 193 ∧ t%217 ≠ 66 ∧ t%232 ≠ 59 ∧ t%239 ≠ 8 ∧ t%209 ≠ 176 ∧ t%193 ≠ 128 ∧ t%159 ≠ 126 ∧ t%81 ≠ 57 ∧ t%236 ≠ 99 ∧ t%157 ≠ 49 ∧ t%137 ≠ 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have per : 3^(60*4) ≡ 1 [MOD 17] :=
      period_of (q := 17) (a := 240) (e := 1) (k := 0) (c1 := 1) (c2 := 3) (c3 := 1) (m := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 17) (by norm_num) (by decide) per h
      (factor_of (q := 17) (a := 84) (e := 1) (k := 0) (c1 := 13) (c2 := 3) (c3 := 1) (r' := 1) (s := 0) (m := 4) (r := 1) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*11) ≡ 1 [MOD 23] :=
      period_of (q := 23) (a := 255) (e := 135) (k := 3) (c1 := 9) (c2 := 4) (c3 := 18) (m := 11) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 23) (by norm_num) (by decide) per h
      (factor_of (q := 23) (a := 255) (e := 123) (k := 3) (c1 := 9) (c2 := 9) (c3 := 16) (r' := 10) (s := 0) (m := 11) (r := 10) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*7) ≡ 1 [MOD 43] :=
      period_of (q := 43) (a := 255) (e := 165) (k := 1) (c1 := 27) (c2 := 8) (c3 := 8) (m := 7) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 43) (by norm_num) (by decide) per h
      (factor_of (q := 43) (a := 255) (e := 69) (k := 1) (c1 := 27) (c2 := 2) (c3 := 2) (r' := 5) (s := 0) (m := 7) (r := 5) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*23) ≡ 1 [MOD 47] :=
      period_of (q := 47) (a := 255) (e := 225) (k := 5) (c1 := 9) (c2 := 6) (c3 := 21) (m := 23) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 47) (by norm_num) (by decide) per h
      (factor_of (q := 47) (a := 255) (e := 103) (k := 3) (c1 := 9) (c2 := 4) (c3 := 17) (r' := 9) (s := 0) (m := 23) (r := 9) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*29) ≡ 1 [MOD 59] :=
      period_of (q := 59) (a := 255) (e := 165) (k := 9) (c1 := 45) (c2 := 41) (c3 := 21) (m := 29) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 59) (by norm_num) (by decide) per h
      (factor_of (q := 59) (a := 255) (e := 207) (k := 7) (c1 := 45) (c2 := 22) (c3 := 20) (r' := 28) (s := 0) (m := 29) (r := 28) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*41) ≡ 1 [MOD 83] :=
      period_of (q := 83) (a := 255) (e := 245) (k := 9) (c1 := 12) (c2 := 28) (c3 := 7) (m := 41) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 83) (by norm_num) (by decide) per h
      (factor_of (q := 83) (a := 255) (e := 89) (k := 21) (c1 := 12) (c2 := 29) (c3 := 64) (r' := 35) (s := 0) (m := 41) (r := 35) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*22) ≡ 1 [MOD 89] :=
      period_of (q := 89) (a := 255) (e := 213) (k := 5) (c1 := 70) (c2 := 82) (c3 := 14) (m := 22) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 89) (by norm_num) (by decide) per h
      (factor_of (q := 89) (a := 144) (e := 1) (k := 0) (c1 := 67) (c2 := 3) (c3 := 1) (r' := 2) (s := 0) (m := 22) (r := 2) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*53) ≡ 1 [MOD 107] :=
      period_of (q := 107) (a := 255) (e := 225) (k := 13) (c1 := 57) (c2 := 23) (c3 := 92) (m := 53) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 107) (by norm_num) (by decide) per h
      (factor_of (q := 107) (a := 255) (e := 213) (k := 13) (c1 := 57) (c2 := 3) (c3 := 23) (r' := 50) (s := 0) (m := 53) (r := 50) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*28) ≡ 1 [MOD 113] :=
      period_of (q := 113) (a := 255) (e := 95) (k := 15) (c1 := 47) (c2 := 10) (c3 := 101) (m := 28) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 113) (by norm_num) (by decide) per h
      (factor_of (q := 113) (a := 255) (e := 243) (k := 3) (c1 := 47) (c2 := 80) (c3 := 110) (r' := 16) (s := 0) (m := 28) (r := 16) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*21) ≡ 1 [MOD 127] :=
      period_of (q := 127) (a := 255) (e := 201) (k := 5) (c1 := 27) (c2 := 54) (c3 := 80) (m := 21) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 127) (by norm_num) (by decide) per h
      (factor_of (q := 127) (a := 255) (e := 203) (k := 3) (c1 := 27) (c2 := 105) (c3 := 20) (r' := 14) (s := 0) (m := 21) (r := 14) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*13) ≡ 1 [MOD 131] :=
      period_of (q := 131) (a := 255) (e := 175) (k := 3) (c1 := 62) (c2 := 60) (c3 := 112) (m := 13) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 131) (by norm_num) (by decide) per h
      (factor_of (q := 131) (a := 204) (e := 1) (k := 0) (c1 := 33) (c2 := 3) (c3 := 1) (r' := 3) (s := 0) (m := 13) (r := 3) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*34) ≡ 1 [MOD 137] :=
      period_of (q := 137) (a := 255) (e := 255) (k := 7) (c1 := 41) (c2 := 41) (c3 := 127) (m := 34) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 137) (by norm_num) (by decide) per h
      (factor_of (q := 137) (a := 255) (e := 181) (k := 9) (c1 := 41) (c2 := 52) (c3 := 66) (r' := 31) (s := 0) (m := 34) (r := 31) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*83) ≡ 1 [MOD 167] :=
      period_of (q := 167) (a := 255) (e := 225) (k := 21) (c1 := 61) (c2 := 22) (c3 := 115) (m := 83) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 167) (by norm_num) (by decide) per h
      (factor_of (q := 167) (a := 204) (e := 1) (k := 0) (c1 := 42) (c2 := 3) (c3 := 1) (r' := 3) (s := 0) (m := 83) (r := 3) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*89) ≡ 1 [MOD 179] :=
      period_of (q := 179) (a := 255) (e := 113) (k := 45) (c1 := 161) (c2 := 100) (c3 := 169) (m := 89) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 179) (by norm_num) (by decide) per h
      (factor_of (q := 179) (a := 255) (e := 129) (k := 1) (c1 := 161) (c2 := 87) (c3 := 87) (r' := 6) (s := 0) (m := 89) (r := 6) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*37) ≡ 1 [MOD 223] :=
      period_of (q := 223) (a := 255) (e := 131) (k := 15) (c1 := 206) (c2 := 114) (c3 := 118) (m := 37) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 223) (by norm_num) (by decide) per h
      (factor_of (q := 223) (a := 84) (e := 1) (k := 0) (c1 := 56) (c2 := 3) (c3 := 1) (r' := 1) (s := 0) (m := 37) (r := 1) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*113) ≡ 1 [MOD 227] :=
      period_of (q := 227) (a := 255) (e := 225) (k := 29) (c1 := 109) (c2 := 76) (c3 := 25) (m := 113) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 227) (by norm_num) (by decide) per h
      (factor_of (q := 227) (a := 254) (e := 145) (k := 22) (c1 := 112) (c2 := 219) (c3 := 189) (r' := 57) (s := 0) (m := 113) (r := 57) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*58) ≡ 1 [MOD 233] :=
      period_of (q := 233) (a := 255) (e := 215) (k := 15) (c1 := 186) (c2 := 158) (c3 := 114) (m := 58) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 233) (by norm_num) (by decide) per h
      (factor_of (q := 233) (a := 254) (e := 169) (k := 10) (c1 := 62) (c2 := 172) (c3 := 202) (r' := 32) (s := 0) (m := 58) (r := 32) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*119) ≡ 1 [MOD 239] :=
      period_of (q := 239) (a := 255) (e := 255) (k := 27) (c1 := 98) (c2 := 98) (c3 := 100) (m := 119) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 239) (by norm_num) (by decide) per h
      (factor_of (q := 239) (a := 255) (e := 127) (k := 27) (c1 := 98) (c2 := 108) (c3 := 25) (r' := 61) (s := 0) (m := 119) (r := 61) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*64) ≡ 1 [MOD 257] :=
      period_of (q := 257) (a := 255) (e := 239) (k := 15) (c1 := 86) (c2 := 182) (c3 := 3) (m := 64) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 257) (by norm_num) (by decide) per h
      (factor_of (q := 257) (a := 252) (e := 194) (k := 18) (c1 := 165) (c2 := 144) (c3 := 213) (r' := 62) (s := 0) (m := 64) (r := 62) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*131) ≡ 1 [MOD 263] :=
      period_of (q := 263) (a := 255) (e := 195) (k := 39) (c1 := 244) (c2 := 61) (c3 := 83) (m := 131) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 263) (by norm_num) (by decide) per h
      (factor_of (q := 263) (a := 255) (e := 123) (k := 23) (c1 := 244) (c2 := 169) (c3 := 218) (r' := 51) (s := 0) (m := 131) (r := 51) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*47) ≡ 1 [MOD 283] :=
      period_of (q := 283) (a := 255) (e := 171) (k := 15) (c1 := 39) (c2 := 217) (c3 := 254) (m := 47) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 283) (by norm_num) (by decide) per h
      (factor_of (q := 283) (a := 254) (e := 253) (k := 10) (c1 := 13) (c2 := 193) (c3 := 49) (r' := 46) (s := 0) (m := 47) (r := 46) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*31) ≡ 1 [MOD 311] :=
      period_of (q := 311) (a := 255) (e := 107) (k := 15) (c1 := 49) (c2 := 179) (c3 := 146) (m := 31) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 311) (by norm_num) (by decide) per h
      (factor_of (q := 311) (a := 255) (e := 143) (k := 3) (c1 := 49) (c2 := 252) (c3 := 192) (r' := 11) (s := 0) (m := 31) (r := 11) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*173) ≡ 1 [MOD 347] :=
      period_of (q := 347) (a := 255) (e := 225) (k := 45) (c1 := 256) (c2 := 56) (c3 := 61) (m := 173) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 347) (by norm_num) (by decide) per h
      (factor_of (q := 347) (a := 254) (e := 170) (k := 5) (c1 := 201) (c2 := 90) (c3 := 306) (r' := 18) (s := 0) (m := 173) (r := 18) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*88) ≡ 1 [MOD 353] :=
      period_of (q := 353) (a := 255) (e := 201) (k := 25) (c1 := 203) (c2 := 264) (c3 := 40) (m := 88) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 353) (by norm_num) (by decide) per h
      (factor_of (q := 353) (a := 24) (e := 1) (k := 0) (c1 := 265) (c2 := 3) (c3 := 1) (r' := 0) (s := 0) (m := 88) (r := 0) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*179) ≡ 1 [MOD 359] :=
      period_of (q := 359) (a := 255) (e := 233) (k := 45) (c1 := 136) (c2 := 150) (c3 := 66) (m := 179) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 359) (by norm_num) (by decide) per h
      (factor_of (q := 359) (a := 254) (e := 175) (k := 22) (c1 := 165) (c2 := 164) (c3 := 229) (r' := 68) (s := 0) (m := 179) (r := 68) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*191) ≡ 1 [MOD 383] :=
      period_of (q := 383) (a := 255) (e := 249) (k := 45) (c1 := 306) (c2 := 147) (c3 := 189) (m := 191) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 383) (by norm_num) (by decide) per h
      (factor_of (q := 383) (a := 255) (e := 113) (k := 33) (c1 := 306) (c2 := 162) (c3 := 143) (r' := 66) (s := 0) (m := 191) (r := 66) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*209) ≡ 1 [MOD 419] :=
      period_of (q := 419) (a := 255) (e := 195) (k := 63) (c1 := 4) (c2 := 5) (c3 := 105) (m := 209) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 419) (by norm_num) (by decide) per h
      (factor_of (q := 419) (a := 255) (e := 199) (k := 51) (c1 := 4) (c2 := 405) (c3 := 131) (r' := 173) (s := 0) (m := 209) (r := 173) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*43) ≡ 1 [MOD 431] :=
      period_of (q := 431) (a := 255) (e := 155) (k := 15) (c1 := 16) (c2 := 330) (c3 := 27) (m := 43) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 431) (by norm_num) (by decide) per h
      (factor_of (q := 431) (a := 255) (e := 69) (k := 1) (c1 := 16) (c2 := 330) (c3 := 330) (r' := 5) (s := 0) (m := 43) (r := 5) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*73) ≡ 1 [MOD 439] :=
      period_of (q := 439) (a := 255) (e := 165) (k := 25) (c1 := 407) (c2 := 187) (c3 := 96) (m := 73) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 439) (by norm_num) (by decide) per h
      (factor_of (q := 439) (a := 255) (e := 129) (k := 21) (c1 := 407) (c2 := 47) (c3 := 24) (r' := 49) (s := 0) (m := 73) (r := 49) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*221) ≡ 1 [MOD 443] :=
      period_of (q := 443) (a := 255) (e := 255) (k := 51) (c1 := 356) (c2 := 356) (c3 := 56) (m := 221) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 443) (by norm_num) (by decide) per h
      (factor_of (q := 443) (a := 254) (e := 134) (k := 35) (c1 := 414) (c2 := 62) (c3 := 42) (r' := 82) (s := 0) (m := 221) (r := 82) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*112) ≡ 1 [MOD 449] :=
      period_of (q := 449) (a := 254) (e := 122) (k := 53) (c1 := 2) (c2 := 144) (c3 := 225) (m := 112) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 449) (by norm_num) (by decide) per h
      (factor_of (q := 449) (a := 255) (e := 147) (k := 7) (c1 := 6) (c2 := 215) (c3 := 131) (r' := 21) (s := 0) (m := 112) (r := 21) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*233) ≡ 1 [MOD 467] :=
      period_of (q := 467) (a := 255) (e := 225) (k := 61) (c1 := 366) (c2 := 264) (c3 := 430) (m := 233) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 467) (by norm_num) (by decide) per h
      (factor_of (q := 467) (a := 204) (e := 1) (k := 0) (c1 := 117) (c2 := 3) (c3 := 1) (r' := 3) (s := 0) (m := 233) (r := 3) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*239) ≡ 1 [MOD 479] :=
      period_of (q := 479) (a := 251) (e := 193) (k := 73) (c1 := 230) (c2 := 135) (c3 := 252) (m := 239) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 479) (by norm_num) (by decide) per h
      (factor_of (q := 479) (a := 252) (e := 228) (k := 29) (c1 := 211) (c2 := 277) (c3 := 21) (r' := 114) (s := 0) (m := 239) (r := 114) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*83) ≡ 1 [MOD 499] :=
      period_of (q := 499) (a := 255) (e := 225) (k := 21) (c1 := 269) (c2 := 97) (c3 := 128) (m := 83) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 499) (by norm_num) (by decide) per h
      (factor_of (q := 499) (a := 144) (e := 1) (k := 0) (c1 := 125) (c2 := 3) (c3 := 1) (r' := 2) (s := 0) (m := 83) (r := 2) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*251) ≡ 1 [MOD 503] :=
      period_of (q := 503) (a := 255) (e := 235) (k := 63) (c1 := 81) (c2 := 450) (c3 := 118) (m := 251) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 503) (by norm_num) (by decide) per h
      (factor_of (q := 503) (a := 255) (e := 169) (k := 81) (c1 := 81) (c2 := 24) (c3 := 281) (r' := 232) (s := 0) (m := 251) (r := 232) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*26) ≡ 1 [MOD 521] :=
      period_of (q := 521) (a := 255) (e := 145) (k := 9) (c1 := 268) (c2 := 390) (c3 := 278) (m := 26) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 521) (by norm_num) (by decide) per h
      (factor_of (q := 521) (a := 255) (e := 223) (k := 3) (c1 := 268) (c2 := 95) (c3 := 330) (r' := 15) (s := 0) (m := 26) (r := 15) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*281) ≡ 1 [MOD 563] :=
      period_of (q := 563) (a := 255) (e := 205) (k := 81) (c1 := 69) (c2 := 268) (c3 := 204) (m := 281) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 563) (by norm_num) (by decide) per h
      (factor_of (q := 563) (a := 253) (e := 199) (k := 29) (c1 := 383) (c2 := 490) (c3 := 459) (r' := 100) (s := 0) (m := 281) (r := 100) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*142) ≡ 1 [MOD 569] :=
      period_of (q := 569) (a := 255) (e := 145) (k := 57) (c1 := 368) (c2 := 523) (c3 := 184) (m := 142) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 569) (by norm_num) (by decide) per h
      (factor_of (q := 569) (a := 255) (e := 143) (k := 3) (c1 := 368) (c2 := 311) (c3 := 46) (r' := 11) (s := 0) (m := 142) (r := 11) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*293) ≡ 1 [MOD 587] :=
      period_of (q := 587) (a := 255) (e := 231) (k := 75) (c1 := 4) (c2 := 314) (c3 := 147) (m := 293) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 587) (by norm_num) (by decide) per h
      (factor_of (q := 587) (a := 255) (e := 123) (k := 3) (c1 := 4) (c2 := 225) (c3 := 477) (r' := 10) (s := 0) (m := 293) (r := 10) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*148) ≡ 1 [MOD 593] :=
      period_of (q := 593) (a := 255) (e := 125) (k := 69) (c1 := 489) (c2 := 468) (c3 := 325) (m := 148) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 593) (by norm_num) (by decide) per h
      (factor_of (q := 593) (a := 255) (e := 229) (k := 21) (c1 := 489) (c2 := 241) (c3 := 526) (r' := 84) (s := 0) (m := 148) (r := 84) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*299) ≡ 1 [MOD 599] :=
      period_of (q := 599) (a := 255) (e := 135) (k := 131) (c1 := 111) (c2 := 16) (c3 := 313) (m := 299) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 599) (by norm_num) (by decide) per h
      (factor_of (q := 599) (a := 255) (e := 177) (k := 97) (c1 := 111) (c2 := 24) (c3 := 228) (r' := 290) (s := 0) (m := 299) (r := 290) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*5) ≡ 1 [MOD 601] :=
      period_of (q := 601) (a := 255) (e := 45) (k := 1) (c1 := 423) (c2 := 314) (c3 := 314) (m := 5) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 601) (by norm_num) (by decide) per h
      (factor_of (q := 601) (a := 84) (e := 1) (k := 0) (c1 := 451) (c2 := 3) (c3 := 1) (r' := 1) (s := 0) (m := 5) (r := 1) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*154) ≡ 1 [MOD 617] :=
      period_of (q := 617) (a := 253) (e := 209) (k := 43) (c1 := 597) (c2 := 565) (c3 := 401) (m := 154) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 617) (by norm_num) (by decide) per h
      (factor_of (q := 617) (a := 255) (e := 187) (k := 27) (c1 := 437) (c2 := 103) (c3 := 611) (r' := 88) (s := 0) (m := 154) (r := 88) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*107) ≡ 1 [MOD 643] :=
      period_of (q := 643) (a := 255) (e := 137) (k := 45) (c1 := 579) (c2 := 128) (c3 := 432) (m := 107) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 643) (by norm_num) (by decide) per h
      (factor_of (q := 643) (a := 254) (e := 134) (k := 35) (c1 := 193) (c2 := 100) (c3 := 324) (r' := 82) (s := 0) (m := 107) (r := 82) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*121) ≡ 1 [MOD 727] :=
      period_of (q := 727) (a := 254) (e := 226) (k := 31) (c1 := 4) (c2 := 92) (c3 := 182) (m := 121) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 727) (by norm_num) (by decide) per h
      (factor_of (q := 727) (a := 255) (e := 141) (k := 29) (c1 := 12) (c2 := 655) (c3 := 621) (r' := 72) (s := 0) (m := 121) (r := 72) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*123) ≡ 1 [MOD 739] :=
      period_of (q := 739) (a := 255) (e := 125) (k := 57) (c1 := 63) (c2 := 672) (c3 := 305) (m := 123) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 739) (by norm_num) (by decide) per h
      (factor_of (q := 739) (a := 255) (e := 213) (k := 33) (c1 := 63) (c2 := 315) (c3 := 261) (r' := 121) (s := 0) (m := 123) (r := 121) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*202) ≡ 1 [MOD 809] :=
      period_of (q := 809) (a := 255) (e := 113) (k := 105) (c1 := 118) (c2 := 590) (c3 := 48) (m := 202) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 809) (by norm_num) (by decide) per h
      (factor_of (q := 809) (a := 254) (e := 190) (k := 61) (c1 := 309) (c2 := 746) (c3 := 36) (r' := 197) (s := 0) (m := 202) (r := 197) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*214) ≡ 1 [MOD 857] :=
      period_of (q := 857) (a := 254) (e := 217) (k := 58) (c1 := 523) (c2 := 447) (c3 := 526) (m := 214) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 857) (by norm_num) (by decide) per h
      (factor_of (q := 857) (a := 254) (e := 250) (k := 43) (c1 := 523) (c2 := 144) (c3 := 560) (r' := 183) (s := 0) (m := 214) (r := 183) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*232) ≡ 1 [MOD 929] :=
      period_of (q := 929) (a := 253) (e := 173) (k := 79) (c1 := 665) (c2 := 653) (c3 := 651) (m := 232) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 929) (by norm_num) (by decide) per h
      (factor_of (q := 929) (a := 255) (e := 101) (k := 9) (c1 := 411) (c2 := 662) (c3 := 560) (r' := 19) (s := 0) (m := 232) (r := 19) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*238) ≡ 1 [MOD 953] :=
      period_of (q := 953) (a := 255) (e := 255) (k := 55) (c1 := 108) (c2 := 108) (c3 := 803) (m := 238) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 953) (by norm_num) (by decide) per h
      (factor_of (q := 953) (a := 255) (e := 87) (k := 27) (c1 := 108) (c2 := 909) (c3 := 439) (r' := 43) (s := 0) (m := 238) (r := 43) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*244) ≡ 1 [MOD 977] :=
      period_of (q := 977) (a := 255) (e := 137) (k := 105) (c1 := 937) (c2 := 776) (c3 := 806) (m := 244) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 977) (by norm_num) (by decide) per h
      (factor_of (q := 977) (a := 255) (e := 169) (k := 21) (c1 := 937) (c2 := 322) (c3 := 690) (r' := 63) (s := 0) (m := 244) (r := 63) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*262) ≡ 1 [MOD 1049] :=
      period_of (q := 1049) (a := 254) (e := 209) (k := 74) (c1 := 352) (c2 := 271) (c3 := 450) (m := 262) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 1049) (by norm_num) (by decide) per h
      (factor_of (q := 1049) (a := 255) (e := 151) (k := 39) (c1 := 7) (c2 := 356) (c3 := 562) (r' := 102) (s := 0) (m := 262) (r := 102) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*274) ≡ 1 [MOD 1097] :=
      period_of (q := 1097) (a := 255) (e := 249) (k := 65) (c1 := 87) (c2 := 903) (c3 := 807) (m := 274) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 1097) (by norm_num) (by decide) per h
      (factor_of (q := 1097) (a := 255) (e := 213) (k := 13) (c1 := 87) (c2 := 1012) (c3 := 476) (r' := 50) (s := 0) (m := 274) (r := 50) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*298) ≡ 1 [MOD 1193] :=
      period_of (q := 1193) (a := 255) (e := 235) (k := 75) (c1 := 840) (c2 := 881) (c3 := 828) (m := 298) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 1193) (by norm_num) (by decide) per h
      (factor_of (q := 1193) (a := 254) (e := 235) (k := 70) (c1 := 280) (c2 := 881) (c3 := 621) (r' := 278) (s := 0) (m := 298) (r := 278) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*221) ≡ 1 [MOD 1327] :=
      period_of (q := 1327) (a := 255) (e := 255) (k := 51) (c1 := 790) (c2 := 790) (c3 := 1070) (m := 221) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 1327) (by norm_num) (by decide) per h
      (factor_of (q := 1327) (a := 255) (e := 169) (k := 21) (c1 := 790) (c2 := 142) (c3 := 931) (r' := 63) (s := 0) (m := 221) (r := 63) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*233) ≡ 1 [MOD 1399] :=
      period_of (q := 1399) (a := 255) (e := 225) (k := 61) (c1 := 326) (c2 := 274) (c3 := 751) (m := 233) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 1399) (by norm_num) (by decide) per h
      (factor_of (q := 1399) (a := 255) (e := 239) (k := 51) (c1 := 326) (c2 := 670) (c3 := 1237) (r' := 207) (s := 0) (m := 233) (r := 207) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*237) ≡ 1 [MOD 1423] :=
      period_of (q := 1423) (a := 255) (e := 245) (k := 57) (c1 := 250) (c2 := 472) (c3 := 74) (m := 237) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 1423) (by norm_num) (by decide) per h
      (factor_of (q := 1423) (a := 255) (e := 111) (k := 99) (c1 := 250) (c2 := 1278) (c3 := 730) (r' := 187) (s := 0) (m := 237) (r := 187) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*145) ≡ 1 [MOD 1451] :=
      period_of (q := 1451) (a := 254) (e := 206) (k := 41) (c1 := 271) (c2 := 540) (c3 := 1194) (m := 145) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 1451) (by norm_num) (by decide) per h
      (factor_of (q := 1451) (a := 255) (e := 201) (k := 29) (c1 := 813) (c2 := 1292) (c3 := 825) (r' := 101) (s := 0) (m := 145) (r := 101) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*243) ≡ 1 [MOD 1459] :=
      period_of (q := 1459) (a := 255) (e := 191) (k := 75) (c1 := 85) (c2 := 246) (c3 := 103) (m := 243) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 1459) (by norm_num) (by decide) per h
      (factor_of (q := 1459) (a := 255) (e := 243) (k := 23) (c1 := 85) (c2 := 340) (c3 := 1120) (r' := 97) (s := 0) (m := 243) (r := 97) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*74) ≡ 1 [MOD 1481] :=
      period_of (q := 1481) (a := 255) (e := 155) (k := 27) (c1 := 879) (c2 := 1282) (c3 := 401) (m := 74) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 1481) (by norm_num) (by decide) per h
      (factor_of (q := 1481) (a := 255) (e := 149) (k := 21) (c1 := 879) (c2 := 790) (c3 := 1211) (r' := 56) (s := 0) (m := 74) (r := 56) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*263) ≡ 1 [MOD 1579] :=
      period_of (q := 1579) (a := 255) (e := 225) (k := 69) (c1 := 776) (c2 := 1040) (c3 := 1345) (m := 263) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 1579) (by norm_num) (by decide) per h
      (factor_of (q := 1579) (a := 255) (e := 249) (k := 1) (c1 := 776) (c2 := 731) (c3 := 731) (r' := 8) (s := 0) (m := 263) (r := 8) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*271) ≡ 1 [MOD 1627] :=
      period_of (q := 1627) (a := 255) (e := 165) (k := 97) (c1 := 1602) (c2 := 290) (c3 := 846) (m := 271) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 1627) (by norm_num) (by decide) per h
      (factor_of (q := 1627) (a := 84) (e := 1) (k := 0) (c1 := 407) (c2 := 3) (c3 := 1) (r' := 1) (s := 0) (m := 271) (r := 1) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*283) ≡ 1 [MOD 1699] :=
      period_of (q := 1699) (a := 255) (e := 223) (k := 75) (c1 := 777) (c2 := 263) (c3 := 621) (m := 283) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 1699) (by norm_num) (by decide) per h
      (factor_of (q := 1699) (a := 204) (e := 1) (k := 0) (c1 := 425) (c2 := 3) (c3 := 1) (r' := 3) (s := 0) (m := 283) (r := 3) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*287) ≡ 1 [MOD 1723] :=
      period_of (q := 1723) (a := 255) (e := 195) (k := 87) (c1 := 245) (c2 := 1352) (c3 := 1076) (m := 287) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 1723) (by norm_num) (by decide) per h
      (factor_of (q := 1723) (a := 252) (e := 206) (k := 72) (c1 := 1413) (c2 := 575) (c3 := 371) (r' := 251) (s := 0) (m := 287) (r := 251) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*73) ≡ 1 [MOD 1753] :=
      period_of (q := 1753) (a := 255) (e := 165) (k := 25) (c1 := 1455) (c2 := 676) (c3 := 100) (m := 73) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 1753) (by norm_num) (by decide) per h
      (factor_of (q := 1753) (a := 255) (e := 111) (k := 19) (c1 := 1455) (c2 := 790) (c3 := 25) (r' := 39) (s := 0) (m := 73) (r := 39) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*74) ≡ 1 [MOD 1777] :=
      period_of (q := 1777) (a := 255) (e := 155) (k := 27) (c1 := 937) (c2 := 635) (c3 := 916) (m := 74) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 1777) (by norm_num) (by decide) per h
      (factor_of (q := 1777) (a := 255) (e := 57) (k := 17) (c1 := 937) (c2 := 979) (c3 := 229) (r' := 20) (s := 0) (m := 74) (r := 20) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*61) ≡ 1 [MOD 1831] :=
      period_of (q := 1831) (a := 255) (e := 227) (k := 15) (c1 := 74) (c2 := 1473) (c3 := 965) (m := 61) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 1831) (by norm_num) (by decide) per h
      (factor_of (q := 1831) (a := 255) (e := 223) (k := 3) (c1 := 74) (c2 := 86) (c3 := 699) (r' := 15) (s := 0) (m := 61) (r := 15) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*104) ≡ 1 [MOD 2081] :=
      period_of (q := 2081) (a := 255) (e := 171) (k := 35) (c1 := 1392) (c2 := 336) (c3 := 1338) (m := 104) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 2081) (by norm_num) (by decide) per h
      (factor_of (q := 2081) (a := 254) (e := 214) (k := 25) (c1 := 464) (c2 := 547) (c3 := 2044) (r' := 93) (s := 0) (m := 104) (r := 93) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*87) ≡ 1 [MOD 2089] :=
      period_of (q := 2089) (a := 254) (e := 191) (k := 26) (c1 := 72) (c2 := 940) (c3 := 2060) (m := 87) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 2089) (by norm_num) (by decide) per h
      (factor_of (q := 2089) (a := 255) (e := 57) (k := 17) (c1 := 216) (c2 := 1107) (c3 := 868) (r' := 20) (s := 0) (m := 87) (r := 20) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*88) ≡ 1 [MOD 2113] :=
      period_of (q := 2113) (a := 255) (e := 201) (k := 25) (c1 := 917) (c2 := 91) (c3 := 1083) (m := 88) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 2113) (by norm_num) (by decide) per h
      (factor_of (q := 2113) (a := 255) (e := 109) (k := 21) (c1 := 917) (c2 := 1855) (c3 := 799) (r' := 42) (s := 0) (m := 88) (r := 42) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*253) ≡ 1 [MOD 2531] :=
      period_of (q := 2531) (a := 255) (e := 199) (k := 75) (c1 := 2088) (c2 := 1449) (c3 := 1674) (m := 253) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 2531) (by norm_num) (by decide) per h
      (factor_of (q := 2531) (a := 254) (e := 175) (k := 22) (c1 := 696) (c2 := 1761) (c3 := 2521) (r' := 68) (s := 0) (m := 253) (r := 68) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*89) ≡ 1 [MOD 2671] :=
      period_of (q := 2671) (a := 255) (e := 113) (k := 45) (c1 := 1076) (c2 := 971) (c3 := 211) (m := 89) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 2671) (by norm_num) (by decide) per h
      (factor_of (q := 2671) (a := 254) (e := 170) (k := 5) (c1 := 1249) (c2 := 1404) (c3 := 826) (r' := 18) (s := 0) (m := 89) (r := 18) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*112) ≡ 1 [MOD 2689] :=
      period_of (q := 2689) (a := 254) (e := 122) (k := 53) (c1 := 1505) (c2 := 1907) (c3 := 511) (m := 112) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 2689) (by norm_num) (by decide) per h
      (factor_of (q := 2689) (a := 204) (e := 1) (k := 0) (c1 := 2017) (c2 := 3) (c3 := 1) (r' := 3) (s := 0) (m := 112) (r := 3) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*140) ≡ 1 [MOD 2801] :=
      period_of (q := 2801) (a := 255) (e := 181) (k := 45) (c1 := 1471) (c2 := 690) (c3 := 2066) (m := 140) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 2801) (by norm_num) (by decide) per h
      (factor_of (q := 2801) (a := 255) (e := 249) (k := 21) (c1 := 1471) (c2 := 928) (c3 := 1917) (r' := 91) (s := 0) (m := 140) (r := 91) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*59) ≡ 1 [MOD 2833] :=
      period_of (q := 2833) (a := 255) (e := 219) (k := 15) (c1 := 2151) (c2 := 2306) (c3 := 54) (m := 59) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 2833) (by norm_num) (by decide) per h
      (factor_of (q := 2833) (a := 255) (e := 57) (k := 17) (c1 := 2151) (c2 := 2108) (c3 := 1430) (r' := 20) (s := 0) (m := 59) (r := 20) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*194) ≡ 1 [MOD 3881] :=
      period_of (q := 3881) (a := 255) (e := 253) (k := 45) (c1 := 3867) (c2 := 3017) (c3 := 1386) (m := 194) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 3881) (by norm_num) (by decide) per h
      (factor_of (q := 3881) (a := 255) (e := 113) (k := 93) (c1 := 3867) (c2 := 809) (c3 := 2287) (r' := 179) (s := 0) (m := 194) (r := 179) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*169) ≡ 1 [MOD 4057] :=
      period_of (q := 4057) (a := 252) (e := 206) (k := 48) (c1 := 313) (c2 := 4044) (c3 := 3720) (m := 169) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 4057) (by norm_num) (by decide) per h
      (factor_of (q := 4057) (a := 255) (e := 87) (k := 87) (c1 := 337) (c2 := 3046) (c3 := 936) (r' := 130) (s := 0) (m := 169) (r := 130) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*173) ≡ 1 [MOD 4153] :=
      period_of (q := 4153) (a := 255) (e := 225) (k := 45) (c1 := 3095) (c2 := 350) (c3 := 2681) (m := 173) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 4153) (by norm_num) (by decide) per h
      (factor_of (q := 4153) (a := 255) (e := 201) (k := 29) (c1 := 3095) (c2 := 1024) (c3 := 3785) (r' := 101) (s := 0) (m := 173) (r := 101) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*212) ≡ 1 [MOD 4241] :=
      period_of (q := 4241) (a := 253) (e := 137) (k := 91) (c1 := 2845) (c2 := 216) (c3 := 4001) (m := 212) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 4241) (by norm_num) (by decide) per h
      (factor_of (q := 4241) (a := 254) (e := 191) (k := 50) (c1 := 53) (c2 := 590) (c3 := 4221) (r' := 163) (s := 0) (m := 212) (r := 163) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*94) ≡ 1 [MOD 4513] :=
      period_of (q := 4513) (a := 250) (e := 245) (k := 22) (c1 := 760) (c2 := 486) (c3 := 3937) (m := 94) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 4513) (by norm_num) (by decide) per h
      (factor_of (q := 4513) (a := 254) (e := 106) (k := 25) (c1 := 2891) (c2 := 36) (c3 := 2004) (r' := 48) (s := 0) (m := 94) (r := 48) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*155) ≡ 1 [MOD 4651] :=
      period_of (q := 4651) (a := 255) (e := 201) (k := 45) (c1 := 2411) (c2 := 735) (c3 := 272) (m := 155) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 4651) (by norm_num) (by decide) per h
      (factor_of (q := 4651) (a := 252) (e := 194) (k := 18) (c1 := 3879) (c2 := 3739) (c3 := 1836) (r' := 62) (s := 0) (m := 155) (r := 62) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*194) ≡ 1 [MOD 4657] :=
      period_of (q := 4657) (a := 255) (e := 253) (k := 45) (c1 := 4610) (c2 := 2582) (c3 := 1189) (m := 194) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 4657) (by norm_num) (by decide) per h
      (factor_of (q := 4657) (a := 255) (e := 117) (k := 97) (c1 := 4610) (c2 := 2322) (c3 := 3790) (r' := 193) (s := 0) (m := 194) (r := 193) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*217) ≡ 1 [MOD 5209] :=
      period_of (q := 5209) (a := 255) (e := 185) (k := 69) (c1 := 1935) (c2 := 4808) (c3 := 3260) (m := 217) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 5209) (by norm_num) (by decide) per h
      (factor_of (q := 5209) (a := 255) (e := 113) (k := 33) (c1 := 1935) (c2 := 2709) (c3 := 815) (r' := 66) (s := 0) (m := 217) (r := 66) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*232) ≡ 1 [MOD 5569] :=
      period_of (q := 5569) (a := 253) (e := 173) (k := 79) (c1 := 2221) (c2 := 1029) (c3 := 3375) (m := 232) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 5569) (by norm_num) (by decide) per h
      (factor_of (q := 5569) (a := 253) (e := 77) (k := 43) (c1 := 2221) (c2 := 54) (c3 := 2236) (r' := 59) (s := 0) (m := 232) (r := 59) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*239) ≡ 1 [MOD 5737] :=
      period_of (q := 5737) (a := 251) (e := 193) (k := 73) (c1 := 4781) (c2 := 1671) (c3 := 6) (m := 239) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 5737) (by norm_num) (by decide) per h
      (factor_of (q := 5737) (a := 255) (e := 249) (k := 1) (c1 := 2882) (c2 := 3081) (c3 := 3081) (r' := 8) (s := 0) (m := 239) (r := 8) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*209) ≡ 1 [MOD 6271] :=
      period_of (q := 6271) (a := 255) (e := 195) (k := 63) (c1 := 1946) (c2 := 4214) (c3 := 5011) (m := 209) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 6271) (by norm_num) (by decide) per h
      (factor_of (q := 6271) (a := 252) (e := 252) (k := 41) (c1 := 4485) (c2 := 4485) (c3 := 4037) (r' := 176) (s := 0) (m := 209) (r := 176) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*193) ≡ 1 [MOD 6563] :=
      period_of (q := 6563) (a := 255) (e := 151) (k := 75) (c1 := 5133) (c2 := 4626) (c3 := 4025) (m := 193) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 6563) (by norm_num) (by decide) per h
      (factor_of (q := 6563) (a := 255) (e := 191) (k := 39) (c1 := 5133) (c2 := 2917) (c3 := 2647) (r' := 128) (s := 0) (m := 193) (r := 128) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*159) ≡ 1 [MOD 6679] :=
      period_of (q := 6679) (a := 253) (e := 251) (k := 37) (c1 := 5387) (c2 := 3567) (c3 := 305) (m := 159) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 6679) (by norm_num) (by decide) per h
      (factor_of (q := 6679) (a := 252) (e := 188) (k := 39) (c1 := 4022) (c2 := 4126) (c3 := 5238) (r' := 126) (s := 0) (m := 159) (r := 126) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*81) ≡ 1 [MOD 9721] :=
      period_of (q := 9721) (a := 254) (e := 98) (k := 47) (c1 := 9420) (c2 := 8569) (c3 := 3714) (m := 81) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 9721) (by norm_num) (by decide) per h
      (factor_of (q := 9721) (a := 254) (e := 145) (k := 22) (c1 := 9420) (c2 := 6440) (c3 := 5789) (r' := 57) (s := 0) (m := 81) (r := 57) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*236) ≡ 1 [MOD 11329] :=
      period_of (q := 11329) (a := 255) (e := 135) (k := 103) (c1 := 6784) (c2 := 8592) (c3 := 2029) (m := 236) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 11329) (by norm_num) (by decide) per h
      (factor_of (q := 11329) (a := 255) (e := 173) (k := 33) (c1 := 6784) (c2 := 3407) (c3 := 9004) (r' := 99) (s := 0) (m := 236) (r := 99) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*157) ≡ 1 [MOD 15073] :=
      period_of (q := 15073) (a := 255) (e := 235) (k := 39) (c1 := 12575) (c2 := 4609) (c3 := 3192) (m := 157) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 15073) (by norm_num) (by decide) per h
      (factor_of (q := 15073) (a := 255) (e := 129) (k := 21) (c1 := 12575) (c2 := 14209) (c3 := 798) (r' := 49) (s := 0) (m := 157) (r := 49) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩
  · intro h
    have per : 3^(60*137) ≡ 1 [MOD 119191] :=
      period_of (q := 119191) (a := 255) (e := 177) (k := 45) (c1 := 29216) (c2 := 82589) (c3 := 51016) (m := 137) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact reject_pair (p := 119191) (by norm_num) (by decide) per h
      (factor_of (q := 119191) (a := 255) (e := 69) (k := 1) (c1 := 29216) (c2 := 12754) (c3 := 12754) (r' := 5) (s := 0) (m := 137) (r := 5) per (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) ⟨lo, hi⟩

set_option maxRecDepth 8192 in
theorem survivor_with_proper_divisor_h1 :
    Nat.Prime 673 ∧ 22%4 ≠ 1 ∧ 22%11 ≠ 10 ∧ 22%7 ≠ 5 ∧ 22%23 ≠ 9 ∧ 22%29 ≠ 28 ∧ 22%41 ≠ 35 ∧ 22%22 ≠ 2 ∧ 22%53 ≠ 50 ∧ 22%28 ≠ 16 ∧ 22%21 ≠ 14 ∧ 22%13 ≠ 3 ∧ 22%34 ≠ 31 ∧ 22%83 ≠ 3 ∧ 22%89 ≠ 6 ∧ 22%37 ≠ 1 ∧ 22%113 ≠ 57 ∧ 22%58 ≠ 32 ∧ 22%119 ≠ 61 ∧ 22%64 ≠ 62 ∧ 22%131 ≠ 51 ∧ 22%47 ≠ 46 ∧ 22%31 ≠ 11 ∧ 22%173 ≠ 18 ∧ 22%88 ≠ 0 ∧ 22%179 ≠ 68 ∧ 22%191 ≠ 66 ∧ 22%209 ≠ 173 ∧ 22%43 ≠ 5 ∧ 22%73 ≠ 49 ∧ 22%221 ≠ 82 ∧ 22%112 ≠ 21 ∧ 22%233 ≠ 3 ∧ 22%239 ≠ 114 ∧ 22%83 ≠ 2 ∧ 22%251 ≠ 232 ∧ 22%26 ≠ 15 ∧ 22%281 ≠ 100 ∧ 22%142 ≠ 11 ∧ 22%293 ≠ 10 ∧ 22%148 ≠ 84 ∧ 22%299 ≠ 290 ∧ 22%5 ≠ 1 ∧ 22%154 ≠ 88 ∧ 22%107 ≠ 82 ∧ 22%121 ≠ 72 ∧ 22%123 ≠ 121 ∧ 22%202 ≠ 197 ∧ 22%214 ≠ 183 ∧ 22%232 ≠ 19 ∧ 22%238 ≠ 43 ∧ 22%244 ≠ 63 ∧ 22%262 ≠ 102 ∧ 22%274 ≠ 50 ∧ 22%298 ≠ 278 ∧ 22%221 ≠ 63 ∧ 22%233 ≠ 207 ∧ 22%237 ≠ 187 ∧ 22%145 ≠ 101 ∧ 22%243 ≠ 97 ∧ 22%74 ≠ 56 ∧ 22%263 ≠ 8 ∧ 22%271 ≠ 1 ∧ 22%283 ≠ 3 ∧ 22%287 ≠ 251 ∧ 22%73 ≠ 39 ∧ 22%74 ≠ 20 ∧ 22%61 ≠ 15 ∧ 22%104 ≠ 93 ∧ 22%87 ≠ 20 ∧ 22%88 ≠ 42 ∧ 22%253 ≠ 68 ∧ 22%89 ≠ 18 ∧ 22%112 ≠ 3 ∧ 22%140 ≠ 91 ∧ 22%59 ≠ 20 ∧ 22%194 ≠ 179 ∧ 22%169 ≠ 130 ∧ 22%173 ≠ 101 ∧ 22%212 ≠ 163 ∧ 22%94 ≠ 48 ∧ 22%155 ≠ 62 ∧ 22%194 ≠ 193 ∧ 22%217 ≠ 66 ∧ 22%232 ≠ 59 ∧ 22%239 ≠ 8 ∧ 22%209 ≠ 176 ∧ 22%193 ≠ 128 ∧ 22%159 ≠ 126 ∧ 22%81 ≠ 57 ∧ 22%236 ≠ 99 ∧ 22%157 ≠ 49 ∧ 22%137 ≠ 5 ∧ 22%7 = 1 ∧ 2657 ∣ 2*3^672+1 ∧ 2657 < 2*3^672+1 := by
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  exact by decide +kernel

set_option maxRecDepth 8192 in
theorem survivor_with_proper_divisor_h2 :
    Nat.Prime 823 ∧ 27%4 ≠ 1 ∧ 27%11 ≠ 10 ∧ 27%7 ≠ 5 ∧ 27%23 ≠ 9 ∧ 27%29 ≠ 28 ∧ 27%41 ≠ 35 ∧ 27%22 ≠ 2 ∧ 27%53 ≠ 50 ∧ 27%28 ≠ 16 ∧ 27%21 ≠ 14 ∧ 27%13 ≠ 3 ∧ 27%34 ≠ 31 ∧ 27%83 ≠ 3 ∧ 27%89 ≠ 6 ∧ 27%37 ≠ 1 ∧ 27%113 ≠ 57 ∧ 27%58 ≠ 32 ∧ 27%119 ≠ 61 ∧ 27%64 ≠ 62 ∧ 27%131 ≠ 51 ∧ 27%47 ≠ 46 ∧ 27%31 ≠ 11 ∧ 27%173 ≠ 18 ∧ 27%88 ≠ 0 ∧ 27%179 ≠ 68 ∧ 27%191 ≠ 66 ∧ 27%209 ≠ 173 ∧ 27%43 ≠ 5 ∧ 27%73 ≠ 49 ∧ 27%221 ≠ 82 ∧ 27%112 ≠ 21 ∧ 27%233 ≠ 3 ∧ 27%239 ≠ 114 ∧ 27%83 ≠ 2 ∧ 27%251 ≠ 232 ∧ 27%26 ≠ 15 ∧ 27%281 ≠ 100 ∧ 27%142 ≠ 11 ∧ 27%293 ≠ 10 ∧ 27%148 ≠ 84 ∧ 27%299 ≠ 290 ∧ 27%5 ≠ 1 ∧ 27%154 ≠ 88 ∧ 27%107 ≠ 82 ∧ 27%121 ≠ 72 ∧ 27%123 ≠ 121 ∧ 27%202 ≠ 197 ∧ 27%214 ≠ 183 ∧ 27%232 ≠ 19 ∧ 27%238 ≠ 43 ∧ 27%244 ≠ 63 ∧ 27%262 ≠ 102 ∧ 27%274 ≠ 50 ∧ 27%298 ≠ 278 ∧ 27%221 ≠ 63 ∧ 27%233 ≠ 207 ∧ 27%237 ≠ 187 ∧ 27%145 ≠ 101 ∧ 27%243 ≠ 97 ∧ 27%74 ≠ 56 ∧ 27%263 ≠ 8 ∧ 27%271 ≠ 1 ∧ 27%283 ≠ 3 ∧ 27%287 ≠ 251 ∧ 27%73 ≠ 39 ∧ 27%74 ≠ 20 ∧ 27%61 ≠ 15 ∧ 27%104 ≠ 93 ∧ 27%87 ≠ 20 ∧ 27%88 ≠ 42 ∧ 27%253 ≠ 68 ∧ 27%89 ≠ 18 ∧ 27%112 ≠ 3 ∧ 27%140 ≠ 91 ∧ 27%59 ≠ 20 ∧ 27%194 ≠ 179 ∧ 27%169 ≠ 130 ∧ 27%173 ≠ 101 ∧ 27%212 ≠ 163 ∧ 27%94 ≠ 48 ∧ 27%155 ≠ 62 ∧ 27%194 ≠ 193 ∧ 27%217 ≠ 66 ∧ 27%232 ≠ 59 ∧ 27%239 ≠ 8 ∧ 27%209 ≠ 176 ∧ 27%193 ≠ 128 ∧ 27%159 ≠ 126 ∧ 27%81 ≠ 57 ∧ 27%236 ≠ 99 ∧ 27%157 ≠ 49 ∧ 27%137 ≠ 5 ∧ 27%7 = 6 ∧ 7079 ∣ 2*3^822-1 ∧ 7079 < 2*3^822-1 := by
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  refine ⟨by decide +kernel, ?_⟩
  exact by decide +kernel

private theorem remaining_family {r : ℕ} (lo : ¬ r < 3) (hi : r < 7)
    (h4 : r ≠ 4) (h5 : r ≠ 5) : r = 3 ∨ r = 6 := by omega

theorem main : H1 → H2 → OMA.R_oeis_a249903_R2_H3_R1.H2 := by
  intro first last t
  change ¬ ((2*3^(30*t+12)-1).Prime ∧ (2*3^(30*t+12)+1).Prime ∧
    ((3*3^(30*t+12)-1)/2).Prime)
  rintro ⟨lo, hi, rep⟩
  have len : (30*t+13).Prime := by
    have hpow : 3^(30*t+13) = 3*3^(30*t+12) := by
      rw [show 30*t+13=30*t+12+1 by omega, pow_succ']
    exact repunit_length_prime (b := 3) (by decide) (by omega) (by rw [hpow]; exact rep)
  obtain ⟨h4_1, h11_10, h7_5, h23_9, h29_28, h41_35, h22_2, h53_50, h28_16, h21_14, h13_3, h34_31, h83_3, h89_6, h37_1, h113_57, h58_32, h119_61, h64_62, h131_51, h47_46, h31_11, h173_18, h88_0, h179_68, h191_66, h209_173, h43_5, h73_49, h221_82, h112_21, h233_3, h239_114, h83_2, h251_232, h26_15, h281_100, h142_11, h293_10, h148_84, h299_290, h5_1, h154_88, h107_82, h121_72, h123_121, h202_197, h214_183, h232_19, h238_43, h244_63, h262_102, h274_50, h298_278, h221_63, h233_207, h237_187, h145_101, h243_97, h74_56, h263_8, h271_1, h283_3, h287_251, h73_39, h74_20, h61_15, h104_93, h87_20, h88_42, h253_68, h89_18, h112_3, h140_91, h59_20, h194_179, h169_130, h173_101, h212_163, h94_48, h155_62, h194_193, h217_66, h232_59, h239_8, h209_176, h193_128, h159_126, h81_57, h236_99, h157_49, h137_5⟩ :=
    surviving_residues t lo hi
  have admissible : t%4 ≠ 1 ∧ t%11 ≠ 10 ∧ t%7 ≠ 5 ∧ t%23 ≠ 9 ∧ t%29 ≠ 28 ∧ t%41 ≠ 35 ∧ t%22 ≠ 2 ∧ t%53 ≠ 50 ∧ t%28 ≠ 16 ∧ t%21 ≠ 14 ∧ t%13 ≠ 3 ∧ t%34 ≠ 31 ∧ t%83 ≠ 3 ∧ t%89 ≠ 6 ∧ t%37 ≠ 1 ∧ t%113 ≠ 57 ∧ t%58 ≠ 32 ∧ t%119 ≠ 61 ∧ t%64 ≠ 62 ∧ t%131 ≠ 51 ∧ t%47 ≠ 46 ∧ t%31 ≠ 11 ∧ t%173 ≠ 18 ∧ t%88 ≠ 0 ∧ t%179 ≠ 68 ∧ t%191 ≠ 66 ∧ t%209 ≠ 173 ∧ t%43 ≠ 5 ∧ t%73 ≠ 49 ∧ t%221 ≠ 82 ∧ t%112 ≠ 21 ∧ t%233 ≠ 3 ∧ t%239 ≠ 114 ∧ t%83 ≠ 2 ∧ t%251 ≠ 232 ∧ t%26 ≠ 15 ∧ t%281 ≠ 100 ∧ t%142 ≠ 11 ∧ t%293 ≠ 10 ∧ t%148 ≠ 84 ∧ t%299 ≠ 290 ∧ t%5 ≠ 1 ∧ t%154 ≠ 88 ∧ t%107 ≠ 82 ∧ t%121 ≠ 72 ∧ t%123 ≠ 121 ∧ t%202 ≠ 197 ∧ t%214 ≠ 183 ∧ t%232 ≠ 19 ∧ t%238 ≠ 43 ∧ t%244 ≠ 63 ∧ t%262 ≠ 102 ∧ t%274 ≠ 50 ∧ t%298 ≠ 278 ∧ t%221 ≠ 63 ∧ t%233 ≠ 207 ∧ t%237 ≠ 187 ∧ t%145 ≠ 101 ∧ t%243 ≠ 97 ∧ t%74 ≠ 56 ∧ t%263 ≠ 8 ∧ t%271 ≠ 1 ∧ t%283 ≠ 3 ∧ t%287 ≠ 251 ∧ t%73 ≠ 39 ∧ t%74 ≠ 20 ∧ t%61 ≠ 15 ∧ t%104 ≠ 93 ∧ t%87 ≠ 20 ∧ t%88 ≠ 42 ∧ t%253 ≠ 68 ∧ t%89 ≠ 18 ∧ t%112 ≠ 3 ∧ t%140 ≠ 91 ∧ t%59 ≠ 20 ∧ t%194 ≠ 179 ∧ t%169 ≠ 130 ∧ t%173 ≠ 101 ∧ t%212 ≠ 163 ∧ t%94 ≠ 48 ∧ t%155 ≠ 62 ∧ t%194 ≠ 193 ∧ t%217 ≠ 66 ∧ t%232 ≠ 59 ∧ t%239 ≠ 8 ∧ t%209 ≠ 176 ∧ t%193 ≠ 128 ∧ t%159 ≠ 126 ∧ t%81 ≠ 57 ∧ t%236 ≠ 99 ∧ t%157 ≠ 49 ∧ t%137 ≠ 5 :=
    ⟨h4_1, h11_10, h7_5, h23_9, h29_28, h41_35, h22_2, h53_50, h28_16, h21_14, h13_3, h34_31, h83_3, h89_6, h37_1, h113_57, h58_32, h119_61, h64_62, h131_51, h47_46, h31_11, h173_18, h88_0, h179_68, h191_66, h209_173, h43_5, h73_49, h221_82, h112_21, h233_3, h239_114, h83_2, h251_232, h26_15, h281_100, h142_11, h293_10, h148_84, h299_290, h5_1, h154_88, h107_82, h121_72, h123_121, h202_197, h214_183, h232_19, h238_43, h244_63, h262_102, h274_50, h298_278, h221_63, h233_207, h237_187, h145_101, h243_97, h74_56, h263_8, h271_1, h283_3, h287_251, h73_39, h74_20, h61_15, h104_93, h87_20, h88_42, h253_68, h89_18, h112_3, h140_91, h59_20, h194_179, h169_130, h173_101, h212_163, h94_48, h155_62, h194_193, h217_66, h232_59, h239_8, h209_176, h193_128, h159_126, h81_57, h236_99, h157_49, h137_5⟩
  have h74 : t%7 ≠ 4 := by
    intro hr
    have hd : 7 ∣ 30*t+13 := by omega
    exact (len.eq_one_or_self_of_dvd 7 hd).elim (by decide) (by omega)
  by_cases h : t%7 < 3
  · exact first t h admissible len ⟨lo,hi,rep⟩
  · have hb := Nat.mod_lt t (by decide : 0 < 7)
    exact last t (remaining_family h hb h74 h7_5) admissible len ⟨lo,hi,rep⟩

end OMA.R_oeis_a249903_R2_H3_R1_H2_R1
