import OMAReductions.R_oeis_a238878_R1

/-!
# Proof of `oeis-a238878.R1.H1`

Proves for all `1 ≤ n ≤ 50` that `0 < a n` and `a n = 1 → n ∈ ({1, 4, 5, 19, 77} : Finset ℕ)`,
where `a n = Set.ncard {t : ℕ | P n t}` and
`P n k ↔ 0 < k ∧ k ≤ n ∧ (pr (pr k) - pr k + 1).Prime ∧ (pr (pr (k * n)) - pr (k * n) + 1).Prime`,
with `pr k = Nat.nth Nat.Prime (k - 1)`.

- Finiteness of `{t : ℕ | P n t}` follows from `k ≤ n` (`Set.finite_Iic n`).
- An exact single-pass Wheel-6 prime-rank sweep across `[6, 168870]` certifies all `119` distinct
  `(k, pr k)` pairs needed (up to `pr 15401 = 168869`) via `Nat.nth_count` and exact 4-tier trial
  division on the `80` primes `≤ 409` (`411² = 168921 > 168870`).
- For exceptional indices `n ∈ {1, 4, 5, 19}`, one certified witness `k` proves `0 < a n` and the
  singleton implication holds directly (e.g. `n = 1, k = 1` gives differences `2, 2`).
- For all other `n ∈ [1, 50]`, two distinct certified witnesses `k₁ ≠ k₂` embed `{k₁, k₂} ⊆ {t | P n t}`,
  giving `2 ≤ a n` (hence `0 < a n` and `a n ≠ 1`), including `n = 50` with `k = 2, 36` giving
  pairs `(3, 3371)` and `(727, 153469)`.

## Attribution
- OEIS A238878 (`https://oeis.org/A238878`), conjecture by Zhi-Wei Sun (2014).
- Formal statement `oeis-a238878` (PR `#36163`): `@JeremyDevs`.
- Registered parent reduction `oeis-a238878.R1` (PR `#139875`, noting exact numerical verification
  through `n ≤ 120`): `@goldjoshua81-dev`.
- Step formalization, Wheel-6 prime-rank sweep, and finite-cardinality certificate
  `oeis-a238878.R1.H1`: `@bdolan02`.
-/

namespace OEIS_A238878_H1

open OMA.S_oeis_a238878

/-! ### Part 1: 4-tier exact primality on `[0, 168870]` and Wheel-6 block counter -/

private def smallPrimes409 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409]

private def primes409Gt3 : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409]

private def primes97Gt3 : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def primes199Tail : List ℕ :=
  [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]

private def primes313Tail : List ℕ :=
  [211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313]

private def primes409Tail : List ℕ :=
  [317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409]

private def noDiv97 (p : ℕ) : Bool :=
  p % 5 != 0 && p % 7 != 0 && p % 11 != 0 && p % 13 != 0 && p % 17 != 0 && p % 19 != 0 &&
  p % 23 != 0 && p % 29 != 0 && p % 31 != 0 && p % 37 != 0 && p % 41 != 0 && p % 43 != 0 &&
  p % 47 != 0 && p % 53 != 0 && p % 59 != 0 && p % 61 != 0 && p % 67 != 0 && p % 71 != 0 &&
  p % 73 != 0 && p % 79 != 0 && p % 83 != 0 && p % 89 != 0 && p % 97 != 0

private def noDiv199Tail (p : ℕ) : Bool :=
  p % 101 != 0 && p % 103 != 0 && p % 107 != 0 && p % 109 != 0 && p % 113 != 0 && p % 127 != 0 &&
  p % 131 != 0 && p % 137 != 0 && p % 139 != 0 && p % 149 != 0 && p % 151 != 0 && p % 157 != 0 &&
  p % 163 != 0 && p % 167 != 0 && p % 173 != 0 && p % 179 != 0 && p % 181 != 0 && p % 191 != 0 &&
  p % 193 != 0 && p % 197 != 0 && p % 199 != 0

private def noDiv313Tail (p : ℕ) : Bool :=
  p % 211 != 0 && p % 223 != 0 && p % 227 != 0 && p % 229 != 0 && p % 233 != 0 && p % 239 != 0 &&
  p % 241 != 0 && p % 251 != 0 && p % 257 != 0 && p % 263 != 0 && p % 269 != 0 && p % 271 != 0 &&
  p % 277 != 0 && p % 281 != 0 && p % 283 != 0 && p % 293 != 0 && p % 307 != 0 && p % 311 != 0 &&
  p % 313 != 0

private def noDiv409Tail (p : ℕ) : Bool :=
  p % 317 != 0 && p % 331 != 0 && p % 337 != 0 && p % 347 != 0 && p % 349 != 0 && p % 353 != 0 &&
  p % 359 != 0 && p % 367 != 0 && p % 373 != 0 && p % 379 != 0 && p % 383 != 0 && p % 389 != 0 &&
  p % 397 != 0 && p % 401 != 0 && p % 409 != 0

private def isPrimeFast6 (p : ℕ) : Bool :=
  if !Nat.blt 410 p then
    primes409Gt3.contains p
  else if !noDiv97 p then
    false
  else if !Nat.blt 10200 p then
    true
  else if !noDiv199Tail p then
    false
  else if !Nat.blt 44520 p then
    true
  else if !noDiv313Tail p then
    false
  else if !Nat.blt 100488 p then
    true
  else
    !Nat.blt 168870 p && noDiv409Tail p

private def isPrimeAny (p : ℕ) : Bool :=
  p == 2 || p == 3 ||
    (!Nat.blt p 5 && !Nat.blt 168870 p && p % 2 != 0 && p % 3 != 0 && isPrimeFast6 p)

private def countBlock6 (q : ℕ) : ℕ :=
  (if isPrimeFast6 (6 * q + 1) then 1 else 0) +
  (if isPrimeFast6 (6 * q + 5) then 1 else 0)

private def countBlocks6Aux : ℕ → ℕ → ℕ → ℕ
  | 0, q, len => if len == 1 then countBlock6 q else 0
  | fuel + 1, q, len =>
    if len == 0 then 0
    else if len == 1 then countBlock6 q
    else
      let half := len / 2
      countBlocks6Aux fuel q half + countBlocks6Aux fuel (q + half) (len - half)

private def countBlocks6 (q len : ℕ) : ℕ :=
  countBlocks6Aux 9 q len

private lemma noDiv97_eq (p : ℕ) : noDiv97 p = primes97Gt3.all (fun q => p % q != 0) := by
  simp [noDiv97, primes97Gt3, Bool.and_assoc]

private lemma noDiv199Tail_eq (p : ℕ) : noDiv199Tail p = primes199Tail.all (fun q => p % q != 0) := by
  simp [noDiv199Tail, primes199Tail, Bool.and_assoc]

private lemma noDiv313Tail_eq (p : ℕ) : noDiv313Tail p = primes313Tail.all (fun q => p % q != 0) := by
  simp [noDiv313Tail, primes313Tail, Bool.and_assoc]

private lemma noDiv409Tail_eq (p : ℕ) : noDiv409Tail p = primes409Tail.all (fun q => p % q != 0) := by
  simp [noDiv409Tail, primes409Tail, Bool.and_assoc]

private lemma smallPrimes409_prime : ∀ p ∈ smallPrimes409, p.Prime := by
  intro p hp
  simp only [smallPrimes409, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private def isSmallPrime410 (p : ℕ) : Bool :=
  p == 2 || p == 3 || p == 5 || p == 7 || p == 11 || p == 13 || p == 17 || p == 19 ||
    (Nat.blt 1 p && p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0 &&
     p % 11 != 0 && p % 13 != 0 && p % 17 != 0 && p % 19 != 0)

private theorem smallPrime410_chk0 :
    (List.range 46).all (fun k => !isSmallPrime410 (k + 0) || smallPrimes409.contains (k + 0)) = true := by decide
private theorem smallPrime410_chk1 :
    (List.range 46).all (fun k => !isSmallPrime410 (k + 46) || smallPrimes409.contains (k + 46)) = true := by decide
private theorem smallPrime410_chk2 :
    (List.range 46).all (fun k => !isSmallPrime410 (k + 92) || smallPrimes409.contains (k + 92)) = true := by decide
private theorem smallPrime410_chk3 :
    (List.range 46).all (fun k => !isSmallPrime410 (k + 138) || smallPrimes409.contains (k + 138)) = true := by decide
private theorem smallPrime410_chk4 :
    (List.range 46).all (fun k => !isSmallPrime410 (k + 184) || smallPrimes409.contains (k + 184)) = true := by decide
private theorem smallPrime410_chk5 :
    (List.range 46).all (fun k => !isSmallPrime410 (k + 230) || smallPrimes409.contains (k + 230)) = true := by decide
private theorem smallPrime410_chk6 :
    (List.range 46).all (fun k => !isSmallPrime410 (k + 276) || smallPrimes409.contains (k + 276)) = true := by decide
private theorem smallPrime410_chk7 :
    (List.range 46).all (fun k => !isSmallPrime410 (k + 322) || smallPrimes409.contains (k + 322)) = true := by decide
private theorem smallPrime410_chk8 :
    (List.range 46).all (fun k => !isSmallPrime410 (k + 368) || smallPrimes409.contains (k + 368)) = true := by decide

private lemma prime_le_410_mem {p : ℕ} (hp : p.Prime) (hle : p ≤ 410) : p ∈ smallPrimes409 := by
  have hsp : isSmallPrime410 p = true := by
    unfold isSmallPrime410
    by_cases h2 : p = 2
    · subst h2; decide
    · by_cases h3 : p = 3
      · subst h3; decide
      · by_cases h5 : p = 5
        · subst h5; decide
        · by_cases h7 : p = 7
          · subst h7; decide
          · by_cases h11 : p = 11
            · subst h11; decide
            · by_cases h13 : p = 13
              · subst h13; decide
              · by_cases h17 : p = 17
                · subst h17; decide
                · by_cases h19 : p = 19
                  · subst h19; decide
                  · have hnd : ∀ q : ℕ, q.Prime → q ≠ p → p % q ≠ 0 := fun q hq hqp hmod =>
                      hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero hmod))
                    have hm2 : p % 2 ≠ 0 := hnd 2 (by norm_num) (Ne.symm h2)
                    have hm3 : p % 3 ≠ 0 := hnd 3 (by norm_num) (Ne.symm h3)
                    have hm5 : p % 5 ≠ 0 := hnd 5 (by norm_num) (Ne.symm h5)
                    have hm7 : p % 7 ≠ 0 := hnd 7 (by norm_num) (Ne.symm h7)
                    have hm11 : p % 11 ≠ 0 := hnd 11 (by norm_num) (Ne.symm h11)
                    have hm13 : p % 13 ≠ 0 := hnd 13 (by norm_num) (Ne.symm h13)
                    have hm17 : p % 17 ≠ 0 := hnd 17 (by norm_num) (Ne.symm h17)
                    have hm19 : p % 19 ≠ 0 := hnd 19 (by norm_num) (Ne.symm h19)
                    simp [Nat.blt_eq.mpr hp.one_lt, hm3, hm5, hm7, hm11, hm13, hm17, hm19]
                    omega
  have hmem : smallPrimes409.contains p = true := by
    by_cases c0 : p < 46
    · have h := List.all_eq_true.mp smallPrime410_chk0 p (List.mem_range.mpr c0)
      simpa [hsp] using h
    · by_cases c1 : p < 92
      · have h := List.all_eq_true.mp smallPrime410_chk1 (p - 46) (List.mem_range.mpr (by omega))
        have heq : p - 46 + 46 = p := by omega
        rw [heq] at h
        simpa [hsp] using h
      · by_cases c2 : p < 138
        · have h := List.all_eq_true.mp smallPrime410_chk2 (p - 92) (List.mem_range.mpr (by omega))
          have heq : p - 92 + 92 = p := by omega
          rw [heq] at h
          simpa [hsp] using h
        · by_cases c3 : p < 184
          · have h := List.all_eq_true.mp smallPrime410_chk3 (p - 138) (List.mem_range.mpr (by omega))
            have heq : p - 138 + 138 = p := by omega
            rw [heq] at h
            simpa [hsp] using h
          · by_cases c4 : p < 230
            · have h := List.all_eq_true.mp smallPrime410_chk4 (p - 184) (List.mem_range.mpr (by omega))
              have heq : p - 184 + 184 = p := by omega
              rw [heq] at h
              simpa [hsp] using h
            · by_cases c5 : p < 276
              · have h := List.all_eq_true.mp smallPrime410_chk5 (p - 230) (List.mem_range.mpr (by omega))
                have heq : p - 230 + 230 = p := by omega
                rw [heq] at h
                simpa [hsp] using h
              · by_cases c6 : p < 322
                · have h := List.all_eq_true.mp smallPrime410_chk6 (p - 276) (List.mem_range.mpr (by omega))
                  have heq : p - 276 + 276 = p := by omega
                  rw [heq] at h
                  simpa [hsp] using h
                · by_cases c7 : p < 368
                  · have h := List.all_eq_true.mp smallPrime410_chk7 (p - 322) (List.mem_range.mpr (by omega))
                    have heq : p - 322 + 322 = p := by omega
                    rw [heq] at h
                    simpa [hsp] using h
                  · have h := List.all_eq_true.mp smallPrime410_chk8 (p - 368) (List.mem_range.mpr (by omega))
                    have heq : p - 368 + 368 = p := by omega
                    rw [heq] at h
                    simpa [hsp] using h
  simpa using hmem

private theorem primes409Gt3_sub : primes409Gt3.all (fun q => smallPrimes409.contains q && !Nat.blt 409 q) = true := by decide
private theorem smallPrimes409_to_gt3 : smallPrimes409.all (fun q => q == 2 || q == 3 || primes409Gt3.contains q) = true := by decide
private theorem primes409Gt3_split :
    primes409Gt3 = primes97Gt3 ++ primes199Tail ++ primes313Tail ++ primes409Tail := by decide
private theorem primes409Gt3_tiers :
    primes409Gt3.all (fun q =>
      (Nat.blt 100 q || primes97Gt3.contains q) &&
      (Nat.blt 210 q || (primes97Gt3 ++ primes199Tail).contains q) &&
      (Nat.blt 316 q || (primes97Gt3 ++ primes199Tail ++ primes313Tail).contains q)) = true := by decide

private lemma primes409Gt3_prime {q : ℕ} (hq : q ∈ primes409Gt3) : q.Prime ∧ q ≤ 409 := by
  have h := List.all_eq_true.mp primes409Gt3_sub q hq
  rcases Bool.and_eq_true_iff.mp h with ⟨hmem, hle⟩
  refine ⟨smallPrimes409_prime q (by simpa using hmem), ?_⟩
  by_contra hgt
  have hb : Nat.blt 409 q = true := Nat.blt_eq.mpr (by omega)
  rw [hb] at hle
  exact Bool.false_ne_true hle

private lemma prime_mem_gt3 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hle : q ≤ 410) :
    q ∈ primes409Gt3 := by
  have hmem := prime_le_410_mem hq hle
  have h := List.all_eq_true.mp smallPrimes409_to_gt3 q hmem
  rcases Bool.or_eq_true_iff.mp h with h23 | hgt
  · rcases Bool.or_eq_true_iff.mp h23 with h2 | h3
    · exact absurd (beq_iff_eq.mp h2) hq2
    · exact absurd (beq_iff_eq.mp h3) hq3
  · simpa using hgt

private lemma prime_noDiv_list {p : ℕ} (hp : p.Prime) (hgt : 410 < p) {L : List ℕ}
    (hsub : ∀ q ∈ L, q ∈ primes409Gt3) : L.all (fun q => p % q != 0) = true := by
  refine List.all_eq_true.mpr fun q hq => ?_
  obtain ⟨hqp, hqle⟩ := primes409Gt3_prime (hsub q hq)
  have hne : q ≠ p := by omega
  have hndvd : ¬ (q ∣ p) := fun hdvd => hne ((Nat.prime_dvd_prime_iff_eq hqp hp).mp hdvd)
  have hmod : p % q ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
  simpa using hmod

private lemma prime_of_noDiv_tier {p B D : ℕ} (hp1 : 1 < p) (hp2 : p % 2 ≠ 0) (hp3 : p % 3 ≠ 0)
    (hleB : p ≤ B) (hDsq : (D + 1) ^ 2 > B) (hD410 : D ≤ 410)
    {L : List ℕ} (hcover : ∀ q ∈ primes409Gt3, q ≤ D → q ∈ L)
    (hall : L.all (fun q => p % q != 0) = true) : p.Prime := by
  by_contra hnotp
  have hq_p : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hq_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnotp
  have hq_leD : p.minFac ≤ D := by nlinarith
  have hq2 : p.minFac ≠ 2 := fun heq => hp2 (Nat.mod_eq_zero_of_dvd (heq ▸ hq_dvd))
  have hq3 : p.minFac ≠ 3 := fun heq => hp3 (Nat.mod_eq_zero_of_dvd (heq ▸ hq_dvd))
  have hq_gt3 : p.minFac ∈ primes409Gt3 := prime_mem_gt3 hq_p hq2 hq3 (by omega)
  have hq_L : p.minFac ∈ L := hcover p.minFac hq_gt3 hq_leD
  have hmod := List.all_eq_true.mp hall p.minFac hq_L
  have hz : p % p.minFac = 0 := Nat.mod_eq_zero_of_dvd hq_dvd
  rw [hz] at hmod
  exact Bool.false_ne_true hmod

private lemma isPrimeFast6_iff {p : ℕ} (hp5 : 5 ≤ p) (hp2 : p % 2 ≠ 0) (hp3 : p % 3 ≠ 0)
    (hle : p ≤ 168870) : isPrimeFast6 p = true ↔ p.Prime := by
  have hsub97 : ∀ q ∈ primes97Gt3, q ∈ primes409Gt3 := by
    intro q hq; rw [primes409Gt3_split]; simp [hq]
  have hsub199 : ∀ q ∈ primes199Tail, q ∈ primes409Gt3 := by
    intro q hq; rw [primes409Gt3_split]; simp [hq]
  have hsub313 : ∀ q ∈ primes313Tail, q ∈ primes409Gt3 := by
    intro q hq; rw [primes409Gt3_split]; simp [hq]
  have hsub409 : ∀ q ∈ primes409Tail, q ∈ primes409Gt3 := by
    intro q hq; rw [primes409Gt3_split]; simp [hq]
  unfold isPrimeFast6
  by_cases h410 : p ≤ 410
  · have hb : Nat.blt 410 p = false := by
      cases h : Nat.blt 410 p with
      | false => rfl
      | true => have := Nat.blt_eq.mp h; omega
    rw [hb, Bool.not_false, if_pos rfl]
    constructor
    · intro h; exact (primes409Gt3_prime (by simpa using h)).1
    · intro hp
      have hne2 : p ≠ 2 := by omega
      have hne3 : p ≠ 3 := by omega
      simpa using prime_mem_gt3 hp hne2 hne3 h410
  · have hb410 : Nat.blt 410 p = true := Nat.blt_eq.mpr (by omega)
    rw [hb410, Bool.not_true, if_neg Bool.false_ne_true]
    have hgt410 : 410 < p := by omega
    by_cases h97 : noDiv97 p = true
    · rw [h97, Bool.not_true, if_neg Bool.false_ne_true]
      have hall97 : primes97Gt3.all (fun q => p % q != 0) = true := by rwa [← noDiv97_eq]
      by_cases h10200 : p ≤ 10200
      · have hb : Nat.blt 10200 p = false := by
          cases h : Nat.blt 10200 p with
          | false => rfl
          | true => have := Nat.blt_eq.mp h; omega
        rw [hb, Bool.not_false, if_pos rfl]
        refine ⟨fun _ => prime_of_noDiv_tier (B := 10200) (D := 100) (by omega) hp2 hp3 h10200
          (by norm_num) (by omega) (fun q hq hq100 => ?_) hall97, fun _ => rfl⟩
        have ht := List.all_eq_true.mp primes409Gt3_tiers q hq
        simp only [Bool.and_eq_true] at ht
        have hqblt : Nat.blt 100 q = false := by
          cases h : Nat.blt 100 q with
          | false => rfl
          | true => have := Nat.blt_eq.mp h; omega
        have hmem := ht.1.1
        rw [hqblt] at hmem
        simpa using hmem
      · have hb10200 : Nat.blt 10200 p = true := Nat.blt_eq.mpr (by omega)
        rw [hb10200, Bool.not_true, if_neg Bool.false_ne_true]
        by_cases h199 : noDiv199Tail p = true
        · rw [h199, Bool.not_true, if_neg Bool.false_ne_true]
          have hall199 : (primes97Gt3 ++ primes199Tail).all (fun q => p % q != 0) = true := by
            rw [List.all_append, Bool.and_eq_true]
            exact ⟨hall97, by rwa [← noDiv199Tail_eq]⟩
          by_cases h44520 : p ≤ 44520
          · have hb : Nat.blt 44520 p = false := by
              cases h : Nat.blt 44520 p with
              | false => rfl
              | true => have := Nat.blt_eq.mp h; omega
            rw [hb, Bool.not_false, if_pos rfl]
            refine ⟨fun _ => prime_of_noDiv_tier (B := 44520) (D := 210) (by omega) hp2 hp3 h44520
              (by norm_num) (by omega) (fun q hq hq210 => ?_) hall199, fun _ => rfl⟩
            have ht := List.all_eq_true.mp primes409Gt3_tiers q hq
            simp only [Bool.and_eq_true] at ht
            have hqblt : Nat.blt 210 q = false := by
              cases h : Nat.blt 210 q with
              | false => rfl
              | true => have := Nat.blt_eq.mp h; omega
            have hmem := ht.1.2
            rw [hqblt] at hmem
            simpa using hmem
          · have hb44520 : Nat.blt 44520 p = true := Nat.blt_eq.mpr (by omega)
            rw [hb44520, Bool.not_true, if_neg Bool.false_ne_true]
            by_cases h313 : noDiv313Tail p = true
            · rw [h313, Bool.not_true, if_neg Bool.false_ne_true]
              have hall313 : (primes97Gt3 ++ primes199Tail ++ primes313Tail).all (fun q => p % q != 0) = true := by
                rw [List.all_append, Bool.and_eq_true]
                exact ⟨hall199, by rwa [← noDiv313Tail_eq]⟩
              by_cases h100488 : p ≤ 100488
              · have hb : Nat.blt 100488 p = false := by
                  cases h : Nat.blt 100488 p with
                  | false => rfl
                  | true => have := Nat.blt_eq.mp h; omega
                rw [hb, Bool.not_false, if_pos rfl]
                refine ⟨fun _ => prime_of_noDiv_tier (B := 100488) (D := 316) (by omega) hp2 hp3 h100488
                  (by norm_num) (by omega) (fun q hq hq316 => ?_) hall313, fun _ => rfl⟩
                have ht := List.all_eq_true.mp primes409Gt3_tiers q hq
                simp only [Bool.and_eq_true] at ht
                have hqblt : Nat.blt 316 q = false := by
                  cases h : Nat.blt 316 q with
                  | false => rfl
                  | true => have := Nat.blt_eq.mp h; omega
                have hmem := ht.2
                rw [hqblt] at hmem
                simpa using hmem
              · have hb100488 : Nat.blt 100488 p = true := Nat.blt_eq.mpr (by omega)
                rw [hb100488, Bool.not_true, if_neg Bool.false_ne_true]
                have hb168 : Nat.blt 168870 p = false := by
                  cases h : Nat.blt 168870 p with
                  | false => rfl
                  | true => have := Nat.blt_eq.mp h; omega
                rw [hb168, Bool.not_false, Bool.true_and]
                constructor
                · intro h409
                  have hall409 : primes409Gt3.all (fun q => p % q != 0) = true := by
                    rw [primes409Gt3_split, List.all_append, Bool.and_eq_true]
                    exact ⟨hall313, by rwa [← noDiv409Tail_eq]⟩
                  exact prime_of_noDiv_tier (B := 168870) (D := 410) (by omega) hp2 hp3 hle
                    (by norm_num) (by omega) (fun q hq _ => hq) hall409
                · intro hp
                  rw [noDiv409Tail_eq]
                  exact prime_noDiv_list hp hgt410 hsub409
            · have hf313 : noDiv313Tail p = false := Bool.eq_false_iff.mpr h313
              rw [hf313, Bool.not_false, if_pos rfl]
              refine ⟨fun h => absurd h Bool.false_ne_true, fun hp => ?_⟩
              have ht := prime_noDiv_list hp hgt410 hsub313
              rw [← noDiv313Tail_eq] at ht
              exact absurd ht h313
        · have hf199 : noDiv199Tail p = false := Bool.eq_false_iff.mpr h199
          rw [hf199, Bool.not_false, if_pos rfl]
          refine ⟨fun h => absurd h Bool.false_ne_true, fun hp => ?_⟩
          have ht := prime_noDiv_list hp hgt410 hsub199
          rw [← noDiv199Tail_eq] at ht
          exact absurd ht h199
    · have hf97 : noDiv97 p = false := Bool.eq_false_iff.mpr h97
      rw [hf97, Bool.not_false, if_pos rfl]
      refine ⟨fun h => absurd h Bool.false_ne_true, fun hp => ?_⟩
      have ht := prime_noDiv_list hp hgt410 hsub97
      rw [← noDiv97_eq] at ht
      exact absurd ht h97

private lemma isPrimeAny_sound {p : ℕ} (h : isPrimeAny p = true) : p.Prime := by
  unfold isPrimeAny at h
  rcases Bool.or_eq_true_iff.mp h with h23 | hrest
  · rcases Bool.or_eq_true_iff.mp h23 with h2 | h3
    · rw [beq_iff_eq.mp h2]; norm_num
    · rw [beq_iff_eq.mp h3]; norm_num
  · simp only [Bool.and_eq_true] at hrest
    rcases hrest with ⟨⟨⟨⟨hge5, hle⟩, hp2⟩, hp3⟩, hfast⟩
    have hp5 : 5 ≤ p := by
      by_contra hlt
      have hb : Nat.blt p 5 = true := Nat.blt_eq.mpr (by omega)
      rw [hb] at hge5; exact Bool.false_ne_true hge5
    have hpub : p ≤ 168870 := by
      by_contra hgt
      have hb : Nat.blt 168870 p = true := Nat.blt_eq.mpr (by omega)
      rw [hb] at hle; exact Bool.false_ne_true hle
    exact (isPrimeFast6_iff hp5 (by simpa using hp2) (by simpa using hp3) hpub).mp hfast

private lemma not_prime_mul_of_gt {d k : ℕ} (hd : 1 < d) (hk : 1 < k) : ¬ (d * k).Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d ⟨k, rfl⟩ with h1 | h2
  · omega
  · nlinarith

private lemma countBlock6_eq {q : ℕ} (hq1 : 1 ≤ q) (hq_ub : 6 * q + 5 ≤ 168870) :
    countBlock6 q = ((Finset.Ico (6 * q) (6 * (q + 1))).filter Nat.Prime).card := by
  have hnp0 : ¬ (6 * q).Prime := by
    have : 6 * q = 2 * (3 * q) := by omega
    rw [this]; exact not_prime_mul_of_gt (by omega) (by omega)
  have hnp2 : ¬ (6 * q + 2).Prime := by
    have : 6 * q + 2 = 2 * (3 * q + 1) := by omega
    rw [this]; exact not_prime_mul_of_gt (by omega) (by omega)
  have hnp3 : ¬ (6 * q + 3).Prime := by
    have : 6 * q + 3 = 3 * (2 * q + 1) := by omega
    rw [this]; exact not_prime_mul_of_gt (by omega) (by omega)
  have hnp4 : ¬ (6 * q + 4).Prime := by
    have : 6 * q + 4 = 2 * (3 * q + 2) := by omega
    rw [this]; exact not_prime_mul_of_gt (by omega) (by omega)
  have hset : (Finset.Ico (6 * q) (6 * (q + 1))).filter Nat.Prime =
      ({6 * q + 1, 6 * q + 5} : Finset ℕ).filter Nat.Prime := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hxp⟩
      have hcases : x = 6 * q ∨ x = 6 * q + 1 ∨ x = 6 * q + 2 ∨
          x = 6 * q + 3 ∨ x = 6 * q + 4 ∨ x = 6 * q + 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hxp hnp0
      · exact ⟨Or.inl rfl, hxp⟩
      · exact absurd hxp hnp2
      · exact absurd hxp hnp3
      · exact absurd hxp hnp4
      · exact ⟨Or.inr rfl, hxp⟩
    · rintro ⟨rfl | rfl, hxp⟩ <;> exact ⟨by omega, hxp⟩
  rw [hset]
  have hiff1 : isPrimeFast6 (6 * q + 1) = true ↔ (6 * q + 1).Prime :=
    isPrimeFast6_iff (by omega) (by omega) (by omega) (by omega)
  have hiff5 : isPrimeFast6 (6 * q + 5) = true ↔ (6 * q + 5).Prime :=
    isPrimeFast6_iff (by omega) (by omega) (by omega) (by omega)
  have hne : (6 * q + 1) ≠ (6 * q + 5) := by omega
  unfold countBlock6
  by_cases hp1 : (6 * q + 1).Prime <;> by_cases hp5 : (6 * q + 5).Prime
  · have hf1 := hiff1.mpr hp1; have hf5 := hiff5.mpr hp5
    rw [if_pos hf1, if_pos hf5, Finset.filter_insert, if_pos hp1, Finset.filter_singleton, if_pos hp5,
        Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
  · have hf1 := hiff1.mpr hp1
    have hf5 : isPrimeFast6 (6 * q + 5) = false := Bool.eq_false_iff.mpr (fun h => hp5 (hiff5.mp h))
    rw [if_pos hf1, if_neg (by rw [hf5]; exact Bool.false_ne_true), Finset.filter_insert, if_pos hp1,
        Finset.filter_singleton, if_neg hp5]
    simp
  · have hf1 : isPrimeFast6 (6 * q + 1) = false := Bool.eq_false_iff.mpr (fun h => hp1 (hiff1.mp h))
    have hf5 := hiff5.mpr hp5
    rw [if_neg (by rw [hf1]; exact Bool.false_ne_true), if_pos hf5, Finset.filter_insert, if_neg hp1,
        Finset.filter_singleton, if_pos hp5]
    simp
  · have hf1 : isPrimeFast6 (6 * q + 1) = false := Bool.eq_false_iff.mpr (fun h => hp1 (hiff1.mp h))
    have hf5 : isPrimeFast6 (6 * q + 5) = false := Bool.eq_false_iff.mpr (fun h => hp5 (hiff5.mp h))
    rw [if_neg (by rw [hf1]; exact Bool.false_ne_true), if_neg (by rw [hf5]; exact Bool.false_ne_true),
        Finset.filter_insert, if_neg hp1, Finset.filter_singleton, if_neg hp5]
    simp

private lemma countBlocks6Aux_eq :
    ∀ (fuel q len : ℕ), 1 ≤ q → len ≤ 2 ^ fuel → 6 * (q + len) ≤ 168870 →
      countBlocks6Aux fuel q len = ((Finset.Ico (6 * q) (6 * (q + len))).filter Nat.Prime).card := by
  intro fuel
  induction fuel with
  | zero =>
    intro q len hq1 hlen hub
    unfold countBlocks6Aux
    have hle1 : len ≤ 1 := by simpa using hlen
    by_cases h1 : len = 1
    · subst h1
      simp only [beq_self_eq_true, ↓reduceIte]
      exact countBlock6_eq hq1 (by omega)
    · have h0 : len = 0 := by omega
      subst h0; simp
  | succ fuel ih =>
    intro q len hq1 hlen hub
    unfold countBlocks6Aux
    by_cases h0 : len = 0
    · subst h0; simp
    · have h0b : (len == 0) = false := beq_false_of_ne h0
      rw [h0b, if_neg Bool.false_ne_true]
      by_cases h1 : len = 1
      · subst h1
        simp only [beq_self_eq_true, ↓reduceIte]
        exact countBlock6_eq hq1 (by omega)
      · have h1b : (len == 1) = false := beq_false_of_ne h1
        rw [h1b, if_neg Bool.false_ne_true]
        dsimp only
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        have hhalf_le : len / 2 ≤ 2 ^ fuel := by omega
        have hrem_le : len - len / 2 ≤ 2 ^ fuel := by omega
        rw [ih q (len / 2) hq1 hhalf_le (by omega),
            ih (q + len / 2) (len - len / 2) (by omega) hrem_le (by omega)]
        have heq_end : q + len / 2 + (len - len / 2) = q + len := by omega
        rw [heq_end]
        have hunion : Finset.Ico (6 * q) (6 * (q + len / 2)) ∪
            Finset.Ico (6 * (q + len / 2)) (6 * (q + len)) =
            Finset.Ico (6 * q) (6 * (q + len)) :=
          Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)
        have hdisj : Disjoint (Finset.Ico (6 * q) (6 * (q + len / 2)))
            (Finset.Ico (6 * (q + len / 2)) (6 * (q + len))) :=
          Finset.Ico_disjoint_Ico_consecutive _ _ _
        rw [← hunion, Finset.filter_union,
            Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

private lemma count_eq_card_Ico (p : ℕ) :
    Nat.count Nat.Prime p = ((Finset.Ico 0 p).filter Nat.Prime).card := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hico : Finset.Ico 0 (p + 1) = insert p (Finset.Ico 0 p) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [Nat.count_succ, ih, hico, Finset.filter_insert]
    split_ifs with hp
    · rw [Finset.card_insert_of_notMem (by simp)]
    · omega

private lemma count_add_countBlocks6 {q1 q2 : ℕ} (hq1 : 1 ≤ q1) (hle : q1 ≤ q2)
    (hgap : q2 - q1 ≤ 512) (hub : 6 * q2 ≤ 168870) :
    Nat.count Nat.Prime (6 * q1) + countBlocks6 q1 (q2 - q1) = Nat.count Nat.Prime (6 * q2) := by
  have h9 : (2 ^ 9 : ℕ) = 512 := by decide
  rw [count_eq_card_Ico (6 * q1), count_eq_card_Ico (6 * q2), countBlocks6,
      countBlocks6Aux_eq 9 q1 (q2 - q1) hq1 (h9.symm ▸ hgap) (by omega)]
  have heq : q1 + (q2 - q1) = q2 := by omega
  rw [heq]
  have hunion : Finset.Ico 0 (6 * q1) ∪ Finset.Ico (6 * q1) (6 * q2) = Finset.Ico 0 (6 * q2) :=
    Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega)
  have hdisj : Disjoint (Finset.Ico 0 (6 * q1)) (Finset.Ico (6 * q1) (6 * q2)) :=
    Finset.Ico_disjoint_Ico_consecutive _ _ _
  rw [← hunion, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

private lemma count_6q_add_one {q : ℕ} (hq1 : 1 ≤ q) :
    Nat.count Nat.Prime (6 * q + 1) = Nat.count Nat.Prime (6 * q) := by
  have hnp0 : ¬ (6 * q).Prime := by
    have : 6 * q = 2 * (3 * q) := by omega
    rw [this]; exact not_prime_mul_of_gt (by omega) (by omega)
  rw [Nat.count_succ, if_neg hnp0, add_zero]

private lemma count_6q_add_five {q : ℕ} (hq1 : 1 ≤ q) (hub : 6 * q + 1 ≤ 168870) :
    Nat.count Nat.Prime (6 * q + 5) =
      Nat.count Nat.Prime (6 * q) + (if isPrimeFast6 (6 * q + 1) then 1 else 0) := by
  have hnp2 : ¬ (6 * q + 2).Prime := by
    have : 6 * q + 2 = 2 * (3 * q + 1) := by omega
    rw [this]; exact not_prime_mul_of_gt (by omega) (by omega)
  have hnp3 : ¬ (6 * q + 3).Prime := by
    have : 6 * q + 3 = 3 * (2 * q + 1) := by omega
    rw [this]; exact not_prime_mul_of_gt (by omega) (by omega)
  have hnp4 : ¬ (6 * q + 4).Prime := by
    have : 6 * q + 4 = 2 * (3 * q + 2) := by omega
    rw [this]; exact not_prime_mul_of_gt (by omega) (by omega)
  have hiff1 : isPrimeFast6 (6 * q + 1) = true ↔ (6 * q + 1).Prime :=
    isPrimeFast6_iff (by omega) (by omega) (by omega) hub
  rw [show 6 * q + 5 = (6 * q + 4) + 1 by omega, Nat.count_succ, if_neg hnp4, add_zero,
      show 6 * q + 4 = (6 * q + 3) + 1 by omega, Nat.count_succ, if_neg hnp3, add_zero,
      show 6 * q + 3 = (6 * q + 2) + 1 by omega, Nat.count_succ, if_neg hnp2, add_zero,
      show 6 * q + 2 = (6 * q + 1) + 1 by omega, Nat.count_succ, count_6q_add_one hq1]
  by_cases hp1 : (6 * q + 1).Prime
  · rw [if_pos hp1, if_pos (hiff1.mpr hp1)]
  · have hf1 : isPrimeFast6 (6 * q + 1) = false := Bool.eq_false_iff.mpr (fun h => hp1 (hiff1.mp h))
    rw [if_neg hp1, if_neg (by rw [hf1]; exact Bool.false_ne_true)]

private lemma pr_eq_of_count {k p : ℕ} (hp : p.Prime)
    (hcnt : Nat.count Nat.Prime p = k - 1) : pr k = p := by
  unfold pr
  rw [← hcnt]
  exact Nat.nth_count hp

/-! ### Part 2: Exact Wheel-6 prime-rank sweep (`119` pairs up to `pr 15401 = 168869`) -/

private inductive Sweep6
  | pt (k p : ℕ)
  | hop
  | split (midQ midC midK : ℕ) (l r : Sweep6)

private def checkSweep6 (startQ startC endQ endC : ℕ) : Sweep6 → Bool
  | .pt k p =>
    let q := p / 6
    let r := p % 6
    let cq := startC + countBlocks6 startQ (q - startQ)
    let cp := if r == 1 then cq else cq + (if isPrimeFast6 (6 * q + 1) then 1 else 0)
    Nat.blt 0 k && !Nat.blt q startQ && !Nat.blt 512 (q - startQ) &&
    !Nat.blt 168870 p && !Nat.blt 168870 (6 * q) &&
    (r == 1 || r == 5) && isPrimeFast6 p &&
    (cp == k - 1) && (q == endQ) && (cq == endC)
  | .hop =>
    !Nat.blt endQ startQ && !Nat.blt 512 (endQ - startQ) &&
    !Nat.blt 168870 (6 * endQ) &&
    (startC + countBlocks6 startQ (endQ - startQ) == endC)
  | .split midQ midC _ l r =>
    Nat.blt 0 midQ &&
    checkSweep6 startQ startC midQ midC l &&
    checkSweep6 midQ midC endQ endC r

private def lookupSweep6 (k : ℕ) : Sweep6 → Option ℕ
  | .pt k' p => if k == k' then some p else none
  | .hop => none
  | .split _ _ midK l r =>
    if Nat.blt midK k then lookupSweep6 k r else lookupSweep6 k l

private lemma checkSweep6_sound :
    ∀ (t : Sweep6) (startQ startC endQ endC : ℕ),
      checkSweep6 startQ startC endQ endC t = true →
      1 ≤ startQ →
      Nat.count Nat.Prime (6 * startQ) = startC →
      Nat.count Nat.Prime (6 * endQ) = endC ∧
      (∀ k p, lookupSweep6 k t = some p → pr k = p) := by
  intro t
  induction t with
  | pt k0 p0 =>
    intro startQ startC endQ endC hchk hsq1 hsc
    unfold checkSweep6 at hchk
    dsimp only at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hk0, hge⟩, hgap⟩, hpub⟩, hqub⟩, hrem⟩, hpf⟩, hcp⟩, hqend⟩, hcqend⟩
    have hq_ge : startQ ≤ p0 / 6 := by
      by_contra hlt
      have hb : Nat.blt (p0 / 6) startQ = true := Nat.blt_eq.mpr (by omega)
      rw [hb] at hge; exact Bool.false_ne_true hge
    have hgap_le : p0 / 6 - startQ ≤ 512 := by
      by_contra hlt
      have hb : Nat.blt 512 (p0 / 6 - startQ) = true := Nat.blt_eq.mpr (by omega)
      rw [hb] at hgap; exact Bool.false_ne_true hgap
    have hp0_le : p0 ≤ 168870 := by
      by_contra hlt
      have hb : Nat.blt 168870 p0 = true := Nat.blt_eq.mpr (by omega)
      rw [hb] at hpub; exact Bool.false_ne_true hpub
    have h6q_le : 6 * (p0 / 6) ≤ 168870 := by
      by_contra hlt
      have hb : Nat.blt 168870 (6 * (p0 / 6)) = true := Nat.blt_eq.mpr (by omega)
      rw [hb] at hqub; exact Bool.false_ne_true hqub
    have hcq_eq : Nat.count Nat.Prime (6 * (p0 / 6)) =
        startC + countBlocks6 startQ (p0 / 6 - startQ) := by
      have := count_add_countBlocks6 hsq1 hq_ge hgap_le h6q_le
      omega
    have hrem' : p0 % 6 = 1 ∨ p0 % 6 = 5 := by
      rcases Bool.or_eq_true_iff.mp hrem with h1 | h5
      · exact Or.inl (beq_iff_eq.mp h1)
      · exact Or.inr (beq_iff_eq.mp h5)
    have hp0_prime : p0.Prime :=
      (isPrimeFast6_iff (by omega) (by omega) (by omega) hp0_le).mp hpf
    have hp0_cnt : Nat.count Nat.Prime p0 = k0 - 1 := by
      rcases hrem' with hr1 | hr5
      · have hp0_eq : p0 = 6 * (p0 / 6) + 1 := by omega
        rw [if_pos hr1] at hcp
        rw [hp0_eq, count_6q_add_one (by omega), hcq_eq, hcp]
      · have hp0_eq : p0 = 6 * (p0 / 6) + 5 := by omega
        rw [if_neg (by omega : ¬ p0 % 6 = 1)] at hcp
        rw [hp0_eq, count_6q_add_five (by omega) (by omega), hcq_eq, hcp]
    refine ⟨by rw [← hqend, hcq_eq, hcqend], ?_⟩
    intro k p hlook
    unfold lookupSweep6 at hlook
    split_ifs at hlook with hkeq
    · have hk' : k = k0 := beq_iff_eq.mp hkeq
      have hp' : p0 = p := Option.some.inj hlook
      subst hk' hp'
      exact pr_eq_of_count hp0_prime hp0_cnt
  | hop =>
    intro startQ startC endQ endC hchk hsq1 hsc
    unfold checkSweep6 at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨hge, hgap⟩, hqub⟩, hcnt⟩
    have hq_ge : startQ ≤ endQ := by
      by_contra hlt
      have hb : Nat.blt endQ startQ = true := Nat.blt_eq.mpr (by omega)
      rw [hb] at hge; exact Bool.false_ne_true hge
    have hgap_le : endQ - startQ ≤ 512 := by
      by_contra hlt
      have hb : Nat.blt 512 (endQ - startQ) = true := Nat.blt_eq.mpr (by omega)
      rw [hb] at hgap; exact Bool.false_ne_true hgap
    have h6q_le : 6 * endQ ≤ 168870 := by
      by_contra hlt
      have hb : Nat.blt 168870 (6 * endQ) = true := Nat.blt_eq.mpr (by omega)
      rw [hb] at hqub; exact Bool.false_ne_true hqub
    have := count_add_countBlocks6 hsq1 hq_ge hgap_le h6q_le
    exact ⟨by omega, fun _ _ h => absurd h (by simp [lookupSweep6])⟩
  | split midQ midC midK l r ihl ihr =>
    intro startQ startC endQ endC hchk hsq1 hsc
    unfold checkSweep6 at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hmid_pos, hl⟩, hr⟩
    have hmid1 : 1 ≤ midQ := Nat.blt_eq.mp hmid_pos
    obtain ⟨hmid_cnt, hll⟩ := ihl startQ startC midQ midC hl hsq1 hsc
    obtain ⟨hend_cnt, hlr⟩ := ihr midQ midC endQ endC hr hmid1 hmid_cnt
    refine ⟨hend_cnt, fun k p hlook => ?_⟩
    unfold lookupSweep6 at hlook
    split_ifs at hlook
    · exact hlr k p hlook
    · exact hll k p hlook

private lemma count_prime_6 : Nat.count Nat.Prime (6 * 1) = 3 := by
  have h : (6 * 1 : ℕ) = 6 := rfl
  rw [h, count_eq_card_Ico 6]
  decide

private def sweep6_0 : Sweep6 :=
  Sweep6.split 76 87 89 (Sweep6.split 25 35 36 (Sweep6.split 9 16 17 (Sweep6.split 2 5 7 (Sweep6.split 1 3 5 (Sweep6.split 1 3 4 (Sweep6.pt 4 7) (Sweep6.pt 5 11)) (Sweep6.split 2 5 6 (Sweep6.pt 6 13) (Sweep6.pt 7 17))) (Sweep6.split 5 10 11 (Sweep6.split 3 7 9 (Sweep6.pt 9 23) (Sweep6.pt 11 31)) (Sweep6.split 6 11 13 (Sweep6.pt 13 41) (Sweep6.split 7 13 14 (Sweep6.pt 14 43) (Sweep6.pt 17 59))))) (Sweep6.split 14 23 24 (Sweep6.split 11 18 20 (Sweep6.split 10 17 18 (Sweep6.pt 18 61) (Sweep6.pt 20 71)) (Sweep6.split 13 21 23 (Sweep6.pt 23 83) (Sweep6.pt 24 89))) (Sweep6.split 18 28 29 (Sweep6.split 17 26 27 (Sweep6.pt 27 103) (Sweep6.pt 29 109)) (Sweep6.split 21 30 31 (Sweep6.pt 31 127) (Sweep6.split 23 33 34 (Sweep6.pt 34 139) (Sweep6.pt 36 151)))))) (Sweep6.split 46 58 60 (Sweep6.split 31 42 43 (Sweep6.split 29 40 41 (Sweep6.split 28 39 40 (Sweep6.pt 40 173) (Sweep6.pt 41 179)) (Sweep6.split 30 41 42 (Sweep6.pt 42 181) (Sweep6.pt 43 191))) (Sweep6.split 35 46 47 (Sweep6.split 33 45 46 (Sweep6.pt 46 199) (Sweep6.pt 47 211)) (Sweep6.split 37 47 48 (Sweep6.pt 48 223) (Sweep6.split 45 57 58 (Sweep6.pt 58 271) (Sweep6.pt 60 281))))) (Sweep6.split 52 64 66 (Sweep6.split 48 61 62 (Sweep6.split 47 60 61 (Sweep6.pt 61 283) (Sweep6.pt 62 293)) (Sweep6.split 51 62 63 (Sweep6.pt 63 307) (Sweep6.split 51 62 64 (Sweep6.pt 64 311) (Sweep6.pt 66 317)))) (Sweep6.split 58 69 70 (Sweep6.split 56 67 68 (Sweep6.pt 68 337) (Sweep6.pt 70 349)) (Sweep6.split 58 69 71 (Sweep6.pt 71 353) (Sweep6.split 71 82 83 (Sweep6.pt 83 431) (Sweep6.pt 89 461))))))) (Sweep6.split 181 180 181 (Sweep6.split 132 138 139 (Sweep6.split 95 104 105 (Sweep6.split 90 99 100 (Sweep6.split 77 89 90 (Sweep6.pt 90 463) (Sweep6.pt 100 541)) (Sweep6.split 93 102 103 (Sweep6.pt 103 563) (Sweep6.pt 105 571))) (Sweep6.split 119 127 128 (Sweep6.split 99 108 109 (Sweep6.pt 109 599) (Sweep6.pt 128 719)) (Sweep6.split 123 130 132 (Sweep6.pt 132 743) (Sweep6.split 125 132 133 (Sweep6.pt 133 751) (Sweep6.pt 139 797))))) (Sweep6.split 146 150 151 (Sweep6.split 137 142 143 (Sweep6.split 135 140 141 (Sweep6.pt 141 811) (Sweep6.pt 143 823)) (Sweep6.split 137 142 144 (Sweep6.pt 144 827) (Sweep6.pt 151 877))) (Sweep6.split 158 161 162 (Sweep6.split 151 154 156 (Sweep6.pt 156 911) (Sweep6.pt 162 953)) (Sweep6.split 161 162 164 (Sweep6.pt 164 971) (Sweep6.split 171 172 173 (Sweep6.pt 173 1031) (Sweep6.pt 181 1087)))))) (Sweep6.split 318 292 293 (Sweep6.split 290 270 271 (Sweep6.split 216 210 211 (Sweep6.split 202 197 199 (Sweep6.pt 199 1217) (Sweep6.pt 211 1297)) (Sweep6.split 234 222 223 (Sweep6.pt 223 1409) (Sweep6.pt 271 1741))) (Sweep6.split 296 274 275 (Sweep6.split 292 272 273 (Sweep6.pt 273 1753) (Sweep6.pt 275 1777)) (Sweep6.split 300 278 279 (Sweep6.pt 279 1801) (Sweep6.split 303 280 281 (Sweep6.pt 281 1823) (Sweep6.pt 293 1913))))) (Sweep6.split 378 336 337 (Sweep6.split 343 310 311 (Sweep6.split 337 306 307 (Sweep6.pt 307 2027) (Sweep6.pt 311 2063)) (Sweep6.split 349 316 317 (Sweep6.pt 317 2099) (Sweep6.split 373 332 333 (Sweep6.pt 333 2239) (Sweep6.pt 337 2269)))) (Sweep6.split 391 347 349 (Sweep6.split 384 342 343 (Sweep6.pt 343 2309) (Sweep6.pt 349 2351)) (Sweep6.split 420 368 369 (Sweep6.pt 369 2521) (Sweep6.split 452 395 396 (Sweep6.pt 396 2713) (Sweep6.hop)))))))

private def sweep6_1 : Sweep6 :=
  Sweep6.split 675 558 559 (Sweep6.split 588 492 494 (Sweep6.split 559 472 473 (Sweep6.split 549 462 463 (Sweep6.pt 463 3299) (Sweep6.pt 473 3359)) (Sweep6.split 572 480 481 (Sweep6.pt 481 3433) (Sweep6.pt 494 3533))) (Sweep6.split 638 531 532 (Sweep6.split 621 519 520 (Sweep6.pt 520 3727) (Sweep6.pt 532 3833)) (Sweep6.split 651 539 541 (Sweep6.pt 541 3911) (Sweep6.pt 559 4051)))) (Sweep6.split 798 643 644 (Sweep6.split 692 570 571 (Sweep6.split 676 559 560 (Sweep6.pt 560 4057) (Sweep6.pt 571 4153)) (Sweep6.split 710 584 585 (Sweep6.pt 585 4261) (Sweep6.pt 644 4789))) (Sweep6.split 941 741 743 (Sweep6.split 906 717 719 (Sweep6.pt 719 5441) (Sweep6.pt 743 5651)) (Sweep6.split 950 750 751 (Sweep6.pt 751 5701) (Sweep6.split 957 755 756 (Sweep6.pt 756 5743) (Sweep6.hop)))))

private def sweep6_2 : Sweep6 :=
  Sweep6.split 1184 910 911 (Sweep6.split 1053 822 823 (Sweep6.split 1038 810 811 (Sweep6.pt 811 6229) (Sweep6.pt 823 6323)) (Sweep6.split 1058 826 827 (Sweep6.pt 827 6353) (Sweep6.pt 911 7109))) (Sweep6.split 1274 970 971 (Sweep6.split 1253 952 953 (Sweep6.pt 953 7523) (Sweep6.pt 971 7649)) (Sweep6.split 1287 979 980 (Sweep6.pt 980 7723) (Sweep6.hop)))

private def sweep6_5 : Sweep6 :=
  Sweep6.split 2537 1776 1777 (Sweep6.split 2494 1752 1753 (Sweep6.pt 1753 14969) (Sweep6.pt 1777 15227)) (Sweep6.split 2566 1799 1800 (Sweep6.pt 1800 15401) (Sweep6.split 2568 1800 1801 (Sweep6.pt 1801 15413) (Sweep6.hop)))

private def sweep6_6 : Sweep6 :=
  Sweep6.split 3296 2238 2239 (Sweep6.pt 2239 19777) (Sweep6.hop)

private def sweep6_7 : Sweep6 :=
  Sweep6.split 3406 2308 2309 (Sweep6.pt 2309 20441) (Sweep6.split 3758 2520 2521 (Sweep6.pt 2521 22549) (Sweep6.hop))

private def sweep6_8 : Sweep6 :=
  Sweep6.split 4073 2712 2713 (Sweep6.pt 2713 24439) (Sweep6.hop)

private def sweep6_10 : Sweep6 :=
  Sweep6.split 5196 3357 3359 (Sweep6.pt 3359 31181) (Sweep6.hop)

private def sweep6_11 : Sweep6 :=
  Sweep6.split 5333 3432 3433 (Sweep6.pt 3433 32003) (Sweep6.split 5494 3532 3533 (Sweep6.pt 3533 32969) (Sweep6.hop))

private def sweep6_12 : Sweep6 :=
  Sweep6.split 5819 3726 3727 (Sweep6.pt 3727 34919) (Sweep6.split 6013 3832 3833 (Sweep6.pt 3833 36083) (Sweep6.hop))

private def sweep6_13 : Sweep6 :=
  Sweep6.split 6396 4050 4051 (Sweep6.pt 4051 38377) (Sweep6.split 6409 4056 4057 (Sweep6.pt 4057 38459) (Sweep6.hop))

private def sweep6_14 : Sweep6 :=
  Sweep6.split 6782 4260 4261 (Sweep6.pt 4261 40693) (Sweep6.hop)

private def sweep6_16 : Sweep6 :=
  Sweep6.split 7717 4788 4789 (Sweep6.pt 4789 46307) (Sweep6.hop)

private def sweep6_19 : Sweep6 :=
  Sweep6.split 9438 5741 5743 (Sweep6.pt 5743 56633) (Sweep6.hop)

private def sweep6_27 : Sweep6 :=
  Sweep6.split 13120 7722 7723 (Sweep6.pt 7723 78721) (Sweep6.hop)

private def sweep6_58 : Sweep6 :=
  Sweep6.split 28144 15400 15401 (Sweep6.pt 15401 168869) (Sweep6.hop)

private theorem sweep6_ok_0 : checkSweep6 1 3 481 417 sweep6_0 = true := by decide
private theorem sweep6_ok_1 : checkSweep6 481 417 961 757 sweep6_1 = true := by decide
private theorem sweep6_ok_2 : checkSweep6 961 757 1441 1076 sweep6_2 = true := by decide
private theorem bridge_ok_3 : countBlocks6 1441 480 = 313 := by decide
private theorem bridge_ok_4 : countBlocks6 1921 480 = 298 := by decide
private theorem sweep6_ok_5 : checkSweep6 2401 1687 2881 1986 sweep6_5 = true := by decide
private theorem sweep6_ok_6 : checkSweep6 2881 1986 3361 2281 sweep6_6 = true := by decide
private theorem sweep6_ok_7 : checkSweep6 3361 2281 3841 2572 sweep6_7 = true := by decide
private theorem sweep6_ok_8 : checkSweep6 3841 2572 4321 2851 sweep6_8 = true := by decide
private theorem bridge_ok_9 : countBlocks6 4321 480 = 285 := by decide
private theorem sweep6_ok_10 : checkSweep6 4801 3136 5281 3407 sweep6_10 = true := by decide
private theorem sweep6_ok_11 : checkSweep6 5281 3407 5761 3692 sweep6_11 = true := by decide
private theorem sweep6_ok_12 : checkSweep6 5761 3692 6241 3963 sweep6_12 = true := by decide
private theorem sweep6_ok_13 : checkSweep6 6241 3963 6721 4231 sweep6_13 = true := by decide
private theorem sweep6_ok_14 : checkSweep6 6721 4231 7201 4511 sweep6_14 = true := by decide
private theorem bridge_ok_15 : countBlocks6 7201 480 = 256 := by decide
private theorem sweep6_ok_16 : checkSweep6 7681 4767 8161 5032 sweep6_16 = true := by decide
private theorem bridge_ok_17 : countBlocks6 8161 480 = 272 := by decide
private theorem bridge_ok_18 : countBlocks6 8641 480 = 264 := by decide
private theorem sweep6_ok_19 : checkSweep6 9121 5568 9601 5836 sweep6_19 = true := by decide
private theorem bridge_ok_20 : countBlocks6 9601 480 = 262 := by decide
private theorem bridge_ok_21 : countBlocks6 10081 480 = 251 := by decide
private theorem bridge_ok_22 : countBlocks6 10561 480 = 261 := by decide
private theorem bridge_ok_23 : countBlocks6 11041 480 = 254 := by decide
private theorem bridge_ok_24 : countBlocks6 11521 480 = 264 := by decide
private theorem bridge_ok_25 : countBlocks6 12001 480 = 256 := by decide
private theorem bridge_ok_26 : countBlocks6 12481 480 = 260 := by decide
private theorem sweep6_ok_27 : checkSweep6 12961 7644 13441 7890 sweep6_27 = true := by decide
private theorem bridge_ok_28 : countBlocks6 13441 480 = 262 := by decide
private theorem bridge_ok_29 : countBlocks6 13921 480 = 251 := by decide
private theorem bridge_ok_30 : countBlocks6 14401 480 = 244 := by decide
private theorem bridge_ok_31 : countBlocks6 14881 480 = 252 := by decide
private theorem bridge_ok_32 : countBlocks6 15361 480 = 262 := by decide
private theorem bridge_ok_33 : countBlocks6 15841 480 = 250 := by decide
private theorem bridge_ok_34 : countBlocks6 16321 480 = 247 := by decide
private theorem bridge_ok_35 : countBlocks6 16801 480 = 249 := by decide
private theorem bridge_ok_36 : countBlocks6 17281 480 = 249 := by decide
private theorem bridge_ok_37 : countBlocks6 17761 480 = 248 := by decide
private theorem bridge_ok_38 : countBlocks6 18241 480 = 246 := by decide
private theorem bridge_ok_39 : countBlocks6 18721 480 = 239 := by decide
private theorem bridge_ok_40 : countBlocks6 19201 480 = 253 := by decide
private theorem bridge_ok_41 : countBlocks6 19681 480 = 245 := by decide
private theorem bridge_ok_42 : countBlocks6 20161 480 = 251 := by decide
private theorem bridge_ok_43 : countBlocks6 20641 480 = 243 := by decide
private theorem bridge_ok_44 : countBlocks6 21121 480 = 250 := by decide
private theorem bridge_ok_45 : countBlocks6 21601 480 = 234 := by decide
private theorem bridge_ok_46 : countBlocks6 22081 480 = 243 := by decide
private theorem bridge_ok_47 : countBlocks6 22561 480 = 254 := by decide
private theorem bridge_ok_48 : countBlocks6 23041 480 = 244 := by decide
private theorem bridge_ok_49 : countBlocks6 23521 480 = 237 := by decide
private theorem bridge_ok_50 : countBlocks6 24001 480 = 237 := by decide
private theorem bridge_ok_51 : countBlocks6 24481 480 = 248 := by decide
private theorem bridge_ok_52 : countBlocks6 24961 480 = 251 := by decide
private theorem bridge_ok_53 : countBlocks6 25441 480 = 237 := by decide
private theorem bridge_ok_54 : countBlocks6 25921 480 = 236 := by decide
private theorem bridge_ok_55 : countBlocks6 26401 480 = 239 := by decide
private theorem bridge_ok_56 : countBlocks6 26881 480 = 237 := by decide
private theorem bridge_ok_57 : countBlocks6 27361 480 = 232 := by decide
private theorem sweep6_ok_58 : checkSweep6 27841 15260 28145 15401 sweep6_58 = true := by decide

private lemma sweep6_res_0 :
    Nat.count Nat.Prime (6 * 481) = 417 ∧
    (∀ k p, lookupSweep6 k sweep6_0 = some p → pr k = p) :=
  checkSweep6_sound sweep6_0 1 3 481 417 sweep6_ok_0 (by decide) count_prime_6
private lemma count_at_0 : Nat.count Nat.Prime (6 * 481) = 417 := sweep6_res_0.1
private lemma sweep6_res_1 :
    Nat.count Nat.Prime (6 * 961) = 757 ∧
    (∀ k p, lookupSweep6 k sweep6_1 = some p → pr k = p) :=
  checkSweep6_sound sweep6_1 481 417 961 757 sweep6_ok_1 (by decide) count_at_0
private lemma count_at_1 : Nat.count Nat.Prime (6 * 961) = 757 := sweep6_res_1.1
private lemma sweep6_res_2 :
    Nat.count Nat.Prime (6 * 1441) = 1076 ∧
    (∀ k p, lookupSweep6 k sweep6_2 = some p → pr k = p) :=
  checkSweep6_sound sweep6_2 961 757 1441 1076 sweep6_ok_2 (by decide) count_at_1
private lemma count_at_2 : Nat.count Nat.Prime (6 * 1441) = 1076 := sweep6_res_2.1
private lemma count_at_3 : Nat.count Nat.Prime (6 * 1921) = 1389 := by
  have h := count_add_countBlocks6 (q1 := 1441) (q2 := 1921) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_2, bridge_ok_3] at h
  exact h.symm
private lemma count_at_4 : Nat.count Nat.Prime (6 * 2401) = 1687 := by
  have h := count_add_countBlocks6 (q1 := 1921) (q2 := 2401) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_3, bridge_ok_4] at h
  exact h.symm
private lemma sweep6_res_5 :
    Nat.count Nat.Prime (6 * 2881) = 1986 ∧
    (∀ k p, lookupSweep6 k sweep6_5 = some p → pr k = p) :=
  checkSweep6_sound sweep6_5 2401 1687 2881 1986 sweep6_ok_5 (by decide) count_at_4
private lemma count_at_5 : Nat.count Nat.Prime (6 * 2881) = 1986 := sweep6_res_5.1
private lemma sweep6_res_6 :
    Nat.count Nat.Prime (6 * 3361) = 2281 ∧
    (∀ k p, lookupSweep6 k sweep6_6 = some p → pr k = p) :=
  checkSweep6_sound sweep6_6 2881 1986 3361 2281 sweep6_ok_6 (by decide) count_at_5
private lemma count_at_6 : Nat.count Nat.Prime (6 * 3361) = 2281 := sweep6_res_6.1
private lemma sweep6_res_7 :
    Nat.count Nat.Prime (6 * 3841) = 2572 ∧
    (∀ k p, lookupSweep6 k sweep6_7 = some p → pr k = p) :=
  checkSweep6_sound sweep6_7 3361 2281 3841 2572 sweep6_ok_7 (by decide) count_at_6
private lemma count_at_7 : Nat.count Nat.Prime (6 * 3841) = 2572 := sweep6_res_7.1
private lemma sweep6_res_8 :
    Nat.count Nat.Prime (6 * 4321) = 2851 ∧
    (∀ k p, lookupSweep6 k sweep6_8 = some p → pr k = p) :=
  checkSweep6_sound sweep6_8 3841 2572 4321 2851 sweep6_ok_8 (by decide) count_at_7
private lemma count_at_8 : Nat.count Nat.Prime (6 * 4321) = 2851 := sweep6_res_8.1
private lemma count_at_9 : Nat.count Nat.Prime (6 * 4801) = 3136 := by
  have h := count_add_countBlocks6 (q1 := 4321) (q2 := 4801) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_8, bridge_ok_9] at h
  exact h.symm
private lemma sweep6_res_10 :
    Nat.count Nat.Prime (6 * 5281) = 3407 ∧
    (∀ k p, lookupSweep6 k sweep6_10 = some p → pr k = p) :=
  checkSweep6_sound sweep6_10 4801 3136 5281 3407 sweep6_ok_10 (by decide) count_at_9
private lemma count_at_10 : Nat.count Nat.Prime (6 * 5281) = 3407 := sweep6_res_10.1
private lemma sweep6_res_11 :
    Nat.count Nat.Prime (6 * 5761) = 3692 ∧
    (∀ k p, lookupSweep6 k sweep6_11 = some p → pr k = p) :=
  checkSweep6_sound sweep6_11 5281 3407 5761 3692 sweep6_ok_11 (by decide) count_at_10
private lemma count_at_11 : Nat.count Nat.Prime (6 * 5761) = 3692 := sweep6_res_11.1
private lemma sweep6_res_12 :
    Nat.count Nat.Prime (6 * 6241) = 3963 ∧
    (∀ k p, lookupSweep6 k sweep6_12 = some p → pr k = p) :=
  checkSweep6_sound sweep6_12 5761 3692 6241 3963 sweep6_ok_12 (by decide) count_at_11
private lemma count_at_12 : Nat.count Nat.Prime (6 * 6241) = 3963 := sweep6_res_12.1
private lemma sweep6_res_13 :
    Nat.count Nat.Prime (6 * 6721) = 4231 ∧
    (∀ k p, lookupSweep6 k sweep6_13 = some p → pr k = p) :=
  checkSweep6_sound sweep6_13 6241 3963 6721 4231 sweep6_ok_13 (by decide) count_at_12
private lemma count_at_13 : Nat.count Nat.Prime (6 * 6721) = 4231 := sweep6_res_13.1
private lemma sweep6_res_14 :
    Nat.count Nat.Prime (6 * 7201) = 4511 ∧
    (∀ k p, lookupSweep6 k sweep6_14 = some p → pr k = p) :=
  checkSweep6_sound sweep6_14 6721 4231 7201 4511 sweep6_ok_14 (by decide) count_at_13
private lemma count_at_14 : Nat.count Nat.Prime (6 * 7201) = 4511 := sweep6_res_14.1
private lemma count_at_15 : Nat.count Nat.Prime (6 * 7681) = 4767 := by
  have h := count_add_countBlocks6 (q1 := 7201) (q2 := 7681) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_14, bridge_ok_15] at h
  exact h.symm
private lemma sweep6_res_16 :
    Nat.count Nat.Prime (6 * 8161) = 5032 ∧
    (∀ k p, lookupSweep6 k sweep6_16 = some p → pr k = p) :=
  checkSweep6_sound sweep6_16 7681 4767 8161 5032 sweep6_ok_16 (by decide) count_at_15
private lemma count_at_16 : Nat.count Nat.Prime (6 * 8161) = 5032 := sweep6_res_16.1
private lemma count_at_17 : Nat.count Nat.Prime (6 * 8641) = 5304 := by
  have h := count_add_countBlocks6 (q1 := 8161) (q2 := 8641) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_16, bridge_ok_17] at h
  exact h.symm
private lemma count_at_18 : Nat.count Nat.Prime (6 * 9121) = 5568 := by
  have h := count_add_countBlocks6 (q1 := 8641) (q2 := 9121) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_17, bridge_ok_18] at h
  exact h.symm
private lemma sweep6_res_19 :
    Nat.count Nat.Prime (6 * 9601) = 5836 ∧
    (∀ k p, lookupSweep6 k sweep6_19 = some p → pr k = p) :=
  checkSweep6_sound sweep6_19 9121 5568 9601 5836 sweep6_ok_19 (by decide) count_at_18
private lemma count_at_19 : Nat.count Nat.Prime (6 * 9601) = 5836 := sweep6_res_19.1
private lemma count_at_20 : Nat.count Nat.Prime (6 * 10081) = 6098 := by
  have h := count_add_countBlocks6 (q1 := 9601) (q2 := 10081) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_19, bridge_ok_20] at h
  exact h.symm
private lemma count_at_21 : Nat.count Nat.Prime (6 * 10561) = 6349 := by
  have h := count_add_countBlocks6 (q1 := 10081) (q2 := 10561) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_20, bridge_ok_21] at h
  exact h.symm
private lemma count_at_22 : Nat.count Nat.Prime (6 * 11041) = 6610 := by
  have h := count_add_countBlocks6 (q1 := 10561) (q2 := 11041) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_21, bridge_ok_22] at h
  exact h.symm
private lemma count_at_23 : Nat.count Nat.Prime (6 * 11521) = 6864 := by
  have h := count_add_countBlocks6 (q1 := 11041) (q2 := 11521) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_22, bridge_ok_23] at h
  exact h.symm
private lemma count_at_24 : Nat.count Nat.Prime (6 * 12001) = 7128 := by
  have h := count_add_countBlocks6 (q1 := 11521) (q2 := 12001) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_23, bridge_ok_24] at h
  exact h.symm
private lemma count_at_25 : Nat.count Nat.Prime (6 * 12481) = 7384 := by
  have h := count_add_countBlocks6 (q1 := 12001) (q2 := 12481) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_24, bridge_ok_25] at h
  exact h.symm
private lemma count_at_26 : Nat.count Nat.Prime (6 * 12961) = 7644 := by
  have h := count_add_countBlocks6 (q1 := 12481) (q2 := 12961) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_25, bridge_ok_26] at h
  exact h.symm
private lemma sweep6_res_27 :
    Nat.count Nat.Prime (6 * 13441) = 7890 ∧
    (∀ k p, lookupSweep6 k sweep6_27 = some p → pr k = p) :=
  checkSweep6_sound sweep6_27 12961 7644 13441 7890 sweep6_ok_27 (by decide) count_at_26
private lemma count_at_27 : Nat.count Nat.Prime (6 * 13441) = 7890 := sweep6_res_27.1
private lemma count_at_28 : Nat.count Nat.Prime (6 * 13921) = 8152 := by
  have h := count_add_countBlocks6 (q1 := 13441) (q2 := 13921) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_27, bridge_ok_28] at h
  exact h.symm
private lemma count_at_29 : Nat.count Nat.Prime (6 * 14401) = 8403 := by
  have h := count_add_countBlocks6 (q1 := 13921) (q2 := 14401) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_28, bridge_ok_29] at h
  exact h.symm
private lemma count_at_30 : Nat.count Nat.Prime (6 * 14881) = 8647 := by
  have h := count_add_countBlocks6 (q1 := 14401) (q2 := 14881) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_29, bridge_ok_30] at h
  exact h.symm
private lemma count_at_31 : Nat.count Nat.Prime (6 * 15361) = 8899 := by
  have h := count_add_countBlocks6 (q1 := 14881) (q2 := 15361) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_30, bridge_ok_31] at h
  exact h.symm
private lemma count_at_32 : Nat.count Nat.Prime (6 * 15841) = 9161 := by
  have h := count_add_countBlocks6 (q1 := 15361) (q2 := 15841) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_31, bridge_ok_32] at h
  exact h.symm
private lemma count_at_33 : Nat.count Nat.Prime (6 * 16321) = 9411 := by
  have h := count_add_countBlocks6 (q1 := 15841) (q2 := 16321) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_32, bridge_ok_33] at h
  exact h.symm
private lemma count_at_34 : Nat.count Nat.Prime (6 * 16801) = 9658 := by
  have h := count_add_countBlocks6 (q1 := 16321) (q2 := 16801) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_33, bridge_ok_34] at h
  exact h.symm
private lemma count_at_35 : Nat.count Nat.Prime (6 * 17281) = 9907 := by
  have h := count_add_countBlocks6 (q1 := 16801) (q2 := 17281) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_34, bridge_ok_35] at h
  exact h.symm
private lemma count_at_36 : Nat.count Nat.Prime (6 * 17761) = 10156 := by
  have h := count_add_countBlocks6 (q1 := 17281) (q2 := 17761) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_35, bridge_ok_36] at h
  exact h.symm
private lemma count_at_37 : Nat.count Nat.Prime (6 * 18241) = 10404 := by
  have h := count_add_countBlocks6 (q1 := 17761) (q2 := 18241) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_36, bridge_ok_37] at h
  exact h.symm
private lemma count_at_38 : Nat.count Nat.Prime (6 * 18721) = 10650 := by
  have h := count_add_countBlocks6 (q1 := 18241) (q2 := 18721) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_37, bridge_ok_38] at h
  exact h.symm
private lemma count_at_39 : Nat.count Nat.Prime (6 * 19201) = 10889 := by
  have h := count_add_countBlocks6 (q1 := 18721) (q2 := 19201) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_38, bridge_ok_39] at h
  exact h.symm
private lemma count_at_40 : Nat.count Nat.Prime (6 * 19681) = 11142 := by
  have h := count_add_countBlocks6 (q1 := 19201) (q2 := 19681) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_39, bridge_ok_40] at h
  exact h.symm
private lemma count_at_41 : Nat.count Nat.Prime (6 * 20161) = 11387 := by
  have h := count_add_countBlocks6 (q1 := 19681) (q2 := 20161) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_40, bridge_ok_41] at h
  exact h.symm
private lemma count_at_42 : Nat.count Nat.Prime (6 * 20641) = 11638 := by
  have h := count_add_countBlocks6 (q1 := 20161) (q2 := 20641) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_41, bridge_ok_42] at h
  exact h.symm
private lemma count_at_43 : Nat.count Nat.Prime (6 * 21121) = 11881 := by
  have h := count_add_countBlocks6 (q1 := 20641) (q2 := 21121) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_42, bridge_ok_43] at h
  exact h.symm
private lemma count_at_44 : Nat.count Nat.Prime (6 * 21601) = 12131 := by
  have h := count_add_countBlocks6 (q1 := 21121) (q2 := 21601) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_43, bridge_ok_44] at h
  exact h.symm
private lemma count_at_45 : Nat.count Nat.Prime (6 * 22081) = 12365 := by
  have h := count_add_countBlocks6 (q1 := 21601) (q2 := 22081) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_44, bridge_ok_45] at h
  exact h.symm
private lemma count_at_46 : Nat.count Nat.Prime (6 * 22561) = 12608 := by
  have h := count_add_countBlocks6 (q1 := 22081) (q2 := 22561) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_45, bridge_ok_46] at h
  exact h.symm
private lemma count_at_47 : Nat.count Nat.Prime (6 * 23041) = 12862 := by
  have h := count_add_countBlocks6 (q1 := 22561) (q2 := 23041) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_46, bridge_ok_47] at h
  exact h.symm
private lemma count_at_48 : Nat.count Nat.Prime (6 * 23521) = 13106 := by
  have h := count_add_countBlocks6 (q1 := 23041) (q2 := 23521) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_47, bridge_ok_48] at h
  exact h.symm
private lemma count_at_49 : Nat.count Nat.Prime (6 * 24001) = 13343 := by
  have h := count_add_countBlocks6 (q1 := 23521) (q2 := 24001) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_48, bridge_ok_49] at h
  exact h.symm
private lemma count_at_50 : Nat.count Nat.Prime (6 * 24481) = 13580 := by
  have h := count_add_countBlocks6 (q1 := 24001) (q2 := 24481) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_49, bridge_ok_50] at h
  exact h.symm
private lemma count_at_51 : Nat.count Nat.Prime (6 * 24961) = 13828 := by
  have h := count_add_countBlocks6 (q1 := 24481) (q2 := 24961) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_50, bridge_ok_51] at h
  exact h.symm
private lemma count_at_52 : Nat.count Nat.Prime (6 * 25441) = 14079 := by
  have h := count_add_countBlocks6 (q1 := 24961) (q2 := 25441) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_51, bridge_ok_52] at h
  exact h.symm
private lemma count_at_53 : Nat.count Nat.Prime (6 * 25921) = 14316 := by
  have h := count_add_countBlocks6 (q1 := 25441) (q2 := 25921) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_52, bridge_ok_53] at h
  exact h.symm
private lemma count_at_54 : Nat.count Nat.Prime (6 * 26401) = 14552 := by
  have h := count_add_countBlocks6 (q1 := 25921) (q2 := 26401) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_53, bridge_ok_54] at h
  exact h.symm
private lemma count_at_55 : Nat.count Nat.Prime (6 * 26881) = 14791 := by
  have h := count_add_countBlocks6 (q1 := 26401) (q2 := 26881) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_54, bridge_ok_55] at h
  exact h.symm
private lemma count_at_56 : Nat.count Nat.Prime (6 * 27361) = 15028 := by
  have h := count_add_countBlocks6 (q1 := 26881) (q2 := 27361) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_55, bridge_ok_56] at h
  exact h.symm
private lemma count_at_57 : Nat.count Nat.Prime (6 * 27841) = 15260 := by
  have h := count_add_countBlocks6 (q1 := 27361) (q2 := 27841) (by decide) (by decide) (by decide) (by decide)
  rw [count_at_56, bridge_ok_57] at h
  exact h.symm
private lemma sweep6_res_58 :
    Nat.count Nat.Prime (6 * 28145) = 15401 ∧
    (∀ k p, lookupSweep6 k sweep6_58 = some p → pr k = p) :=
  checkSweep6_sound sweep6_58 27841 15260 28145 15401 sweep6_ok_58 (by decide) count_at_57
private lemma count_at_58 : Nat.count Nat.Prime (6 * 28145) = 15401 := sweep6_res_58.1

private def lookupPrimeAll (k : ℕ) : Option ℕ :=
  if k == 1 then some 2
  else if k == 2 then some 3
  else if k == 3 then some 5
  else
    if Nat.blt 3359 k then
      if Nat.blt 4261 k then
        if Nat.blt 5743 k then
          if Nat.blt 7723 k then
            lookupSweep6 k sweep6_58
          else
            lookupSweep6 k sweep6_27
        else
          if Nat.blt 4789 k then
            lookupSweep6 k sweep6_19
          else
            lookupSweep6 k sweep6_16
      else
        if Nat.blt 3833 k then
          if Nat.blt 4057 k then
            lookupSweep6 k sweep6_14
          else
            lookupSweep6 k sweep6_13
        else
          if Nat.blt 3533 k then
            lookupSweep6 k sweep6_12
          else
            lookupSweep6 k sweep6_11
    else
      if Nat.blt 1801 k then
        if Nat.blt 2521 k then
          if Nat.blt 2713 k then
            lookupSweep6 k sweep6_10
          else
            lookupSweep6 k sweep6_8
        else
          if Nat.blt 2239 k then
            lookupSweep6 k sweep6_7
          else
            lookupSweep6 k sweep6_6
      else
        if Nat.blt 756 k then
          if Nat.blt 980 k then
            lookupSweep6 k sweep6_5
          else
            lookupSweep6 k sweep6_2
        else
          if Nat.blt 396 k then
            lookupSweep6 k sweep6_1
          else
            lookupSweep6 k sweep6_0

private lemma lookupPrimeAll_sound {k p : ℕ} (h : lookupPrimeAll k = some p) : pr k = p := by
  unfold lookupPrimeAll at h
  by_cases hk1 : k = 1
  · subst hk1
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact pr_eq_of_count (by norm_num) (by rw [count_eq_card_Ico 2]; decide)
  · have hk1b : (k == 1) = false := beq_false_of_ne hk1
    rw [hk1b, if_neg Bool.false_ne_true] at h
    by_cases hk2 : k = 2
    · subst hk2
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact pr_eq_of_count (by norm_num) (by rw [count_eq_card_Ico 3]; decide)
    · have hk2b : (k == 2) = false := beq_false_of_ne hk2
      rw [hk2b, if_neg Bool.false_ne_true] at h
      by_cases hk3 : k = 3
      · subst hk3
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact pr_eq_of_count (by norm_num) (by rw [count_eq_card_Ico 5]; decide)
      · have hk3b : (k == 3) = false := beq_false_of_ne hk3
        rw [hk3b, if_neg Bool.false_ne_true] at h
        by_cases hb_0_15 : Nat.blt 3359 k = true
        · rw [if_pos hb_0_15] at h
          by_cases hb_8_15 : Nat.blt 4261 k = true
          · rw [if_pos hb_8_15] at h
            by_cases hb_12_15 : Nat.blt 5743 k = true
            · rw [if_pos hb_12_15] at h
              by_cases hb_14_15 : Nat.blt 7723 k = true
              · rw [if_pos hb_14_15] at h
                exact sweep6_res_58.2 k p h
              · rw [if_neg hb_14_15] at h
                exact sweep6_res_27.2 k p h
            · rw [if_neg hb_12_15] at h
              by_cases hb_12_13 : Nat.blt 4789 k = true
              · rw [if_pos hb_12_13] at h
                exact sweep6_res_19.2 k p h
              · rw [if_neg hb_12_13] at h
                exact sweep6_res_16.2 k p h
          · rw [if_neg hb_8_15] at h
            by_cases hb_8_11 : Nat.blt 3833 k = true
            · rw [if_pos hb_8_11] at h
              by_cases hb_10_11 : Nat.blt 4057 k = true
              · rw [if_pos hb_10_11] at h
                exact sweep6_res_14.2 k p h
              · rw [if_neg hb_10_11] at h
                exact sweep6_res_13.2 k p h
            · rw [if_neg hb_8_11] at h
              by_cases hb_8_9 : Nat.blt 3533 k = true
              · rw [if_pos hb_8_9] at h
                exact sweep6_res_12.2 k p h
              · rw [if_neg hb_8_9] at h
                exact sweep6_res_11.2 k p h
        · rw [if_neg hb_0_15] at h
          by_cases hb_0_7 : Nat.blt 1801 k = true
          · rw [if_pos hb_0_7] at h
            by_cases hb_4_7 : Nat.blt 2521 k = true
            · rw [if_pos hb_4_7] at h
              by_cases hb_6_7 : Nat.blt 2713 k = true
              · rw [if_pos hb_6_7] at h
                exact sweep6_res_10.2 k p h
              · rw [if_neg hb_6_7] at h
                exact sweep6_res_8.2 k p h
            · rw [if_neg hb_4_7] at h
              by_cases hb_4_5 : Nat.blt 2239 k = true
              · rw [if_pos hb_4_5] at h
                exact sweep6_res_7.2 k p h
              · rw [if_neg hb_4_5] at h
                exact sweep6_res_6.2 k p h
          · rw [if_neg hb_0_7] at h
            by_cases hb_0_3 : Nat.blt 756 k = true
            · rw [if_pos hb_0_3] at h
              by_cases hb_2_3 : Nat.blt 980 k = true
              · rw [if_pos hb_2_3] at h
                exact sweep6_res_5.2 k p h
              · rw [if_neg hb_2_3] at h
                exact sweep6_res_2.2 k p h
            · rw [if_neg hb_0_3] at h
              by_cases hb_0_1 : Nat.blt 396 k = true
              · rw [if_pos hb_0_1] at h
                exact sweep6_res_1.2 k p h
              · rw [if_neg hb_0_1] at h
                exact sweep6_res_0.2 k p h

/-! ### Part 3: Witness verification, finiteness, and 50-case finite table -/

private def checkWitness (n k : ℕ) : Bool :=
  Nat.blt 0 k && !Nat.blt n k &&
  match lookupPrimeAll k with
  | none => false
  | some pk =>
    match lookupPrimeAll pk with
    | none => false
    | some ppk =>
      match lookupPrimeAll (k * n) with
      | none => false
      | some pkn =>
        match lookupPrimeAll pkn with
        | none => false
        | some ppkn =>
          isPrimeAny (ppk - pk + 1) && isPrimeAny (ppkn - pkn + 1)

private lemma checkWitness_sound {n k : ℕ} (h : checkWitness n k = true) : P n k := by
  unfold checkWitness at h
  rcases Bool.and_eq_true_iff.mp h with ⟨hkb, hrest⟩
  rcases Bool.and_eq_true_iff.mp hkb with ⟨hk0b, hknb⟩
  have hk0 : 0 < k := Nat.blt_eq.mp hk0b
  have hkn : k ≤ n := by
    by_contra hgt
    have hb : Nat.blt n k = true := Nat.blt_eq.mpr (by omega)
    rw [hb] at hknb; exact Bool.false_ne_true hknb
  cases h1 : lookupPrimeAll k with
  | none => rw [h1] at hrest; exact absurd hrest Bool.false_ne_true
  | some pk =>
    rw [h1] at hrest; dsimp only at hrest
    cases h2 : lookupPrimeAll pk with
    | none => rw [h2] at hrest; exact absurd hrest Bool.false_ne_true
    | some ppk =>
      rw [h2] at hrest; dsimp only at hrest
      cases h3 : lookupPrimeAll (k * n) with
      | none => rw [h3] at hrest; exact absurd hrest Bool.false_ne_true
      | some pkn =>
        rw [h3] at hrest; dsimp only at hrest
        cases h4 : lookupPrimeAll pkn with
        | none => rw [h4] at hrest; exact absurd hrest Bool.false_ne_true
        | some ppkn =>
          rw [h4] at hrest; dsimp only at hrest
          rcases Bool.and_eq_true_iff.mp hrest with ⟨hd1, hd2⟩
          refine ⟨hk0, hkn, ?_, ?_⟩
          · rw [lookupPrimeAll_sound h1, lookupPrimeAll_sound h2]
            exact isPrimeAny_sound hd1
          · rw [lookupPrimeAll_sound h3, lookupPrimeAll_sound h4]
            exact isPrimeAny_sound hd2

private lemma set_P_finite (n : ℕ) : ({t : ℕ | P n t}).Finite :=
  (Set.finite_Iic n).subset fun _ ht => ht.2.1

private lemma pos_of_witness {n k : ℕ} (hk : P n k) : 0 < a n := by
  unfold a
  exact (Set.ncard_pos (set_P_finite n)).mpr ⟨k, hk⟩

private lemma two_le_of_witnesses {n k1 k2 : ℕ} (hne : k1 ≠ k2) (h1 : P n k1) (h2 : P n k2) :
    2 ≤ a n := by
  unfold a
  have hsub : ({k1, k2} : Set ℕ) ⊆ {t : ℕ | P n t} := by
    intro t ht
    rcases ht with rfl | rfl
    · exact h1
    · exact h2
  have hle := Set.ncard_le_ncard hsub (set_P_finite n)
  rwa [Set.ncard_pair hne] at hle

private def checkRowSpec (row : ℕ × Bool × ℕ × ℕ) : Bool :=
  let (n, isExc, k1, k2) := row
  if isExc then
    (n == 1 || n == 4 || n == 5 || n == 19) && checkWitness n k1
  else
    (k1 != k2) && checkWitness n k1 && checkWitness n k2

private lemma checkRowSpec_sound {n : ℕ} {isExc : Bool} {k1 k2 : ℕ}
    (h : checkRowSpec (n, isExc, k1, k2) = true) :
    (0 < n → 0 < a n) ∧ (a n = 1 → n ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  unfold checkRowSpec at h
  dsimp only at h
  cases isExc with
  | true =>
    rw [if_pos rfl] at h
    rcases Bool.and_eq_true_iff.mp h with ⟨hn_exc, hw1⟩
    have hpos : 0 < a n := pos_of_witness (checkWitness_sound hw1)
    refine ⟨fun _ => hpos, fun _ => ?_⟩
    rcases Bool.or_eq_true_iff.mp hn_exc with h145 | h19
    · rcases Bool.or_eq_true_iff.mp h145 with h14 | h5
      · rcases Bool.or_eq_true_iff.mp h14 with h1 | h4
        · rw [beq_iff_eq.mp h1]; decide
        · rw [beq_iff_eq.mp h4]; decide
      · rw [beq_iff_eq.mp h5]; decide
    · rw [beq_iff_eq.mp h19]; decide
  | false =>
    rw [if_neg Bool.false_ne_true] at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨hne, hw1⟩, hw2⟩
    have hge2 : 2 ≤ a n := two_le_of_witnesses (by simpa using hne)
      (checkWitness_sound hw1) (checkWitness_sound hw2)
    exact ⟨fun _ => by omega, fun h1 => by omega⟩

private def witnessTable : List (ℕ × Bool × ℕ × ℕ) := [
  (1, true, 1, 0), (2, false, 1, 2), (3, false, 1, 2), (4, true, 1, 0), (5, true, 4, 0),
  (6, false, 1, 3), (7, false, 1, 2), (8, false, 3, 6), (9, false, 1, 2), (10, false, 2, 4),
  (11, false, 1, 6), (12, false, 2, 3), (13, false, 1, 11), (14, false, 1, 3), (15, false, 4, 6),
  (16, false, 3, 4), (17, false, 2, 4), (18, false, 1, 2), (19, true, 7, 0), (20, false, 1, 2),
  (21, false, 2, 3), (22, false, 3, 6), (23, false, 1, 2), (24, false, 1, 2), (25, false, 4, 11),
  (26, false, 6, 20), (27, false, 1, 6), (28, false, 20, 23), (29, false, 1, 2), (30, false, 2, 3),
  (31, false, 2, 9), (32, false, 2, 4), (33, false, 2, 4), (34, false, 1, 2), (35, false, 2, 3),
  (36, false, 1, 4), (37, false, 9, 13), (38, false, 13, 14), (39, false, 4, 7), (40, false, 1, 13),
  (41, false, 4, 9), (42, false, 1, 18), (43, false, 11, 13), (44, false, 3, 9), (45, false, 2, 13),
  (46, false, 1, 14), (47, false, 1, 3), (48, false, 1, 3), (49, false, 7, 20), (50, false, 2, 36)
]

private def checkTable : ℕ → List (ℕ × Bool × ℕ × ℕ) → Bool
  | _, [] => true
  | cur, row :: rest => (row.1 == cur) && checkRowSpec row && checkTable (cur + 1) rest

private lemma checkTable_sound :
    ∀ (rows : List (ℕ × Bool × ℕ × ℕ)) (cur n : ℕ),
      checkTable cur rows = true → cur ≤ n → n < cur + rows.length →
      (0 < n → 0 < a n) ∧ (a n = 1 → n ∈ ({1, 4, 5, 19, 77} : Finset ℕ)) := by
  intro rows
  induction rows with
  | nil => intro cur n _ h1 h2; simp at h2; omega
  | cons row rest ih =>
    rcases row with ⟨rn, isExc, k1, k2⟩
    intro cur n hchk h1 h2
    unfold checkTable at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hreq, hspec⟩, hrest⟩
    have hrn : rn = cur := beq_iff_eq.mp hreq
    rw [hrn] at hspec
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact checkRowSpec_sound hspec
    · simp only [List.length_cons] at h2
      exact ih (cur + 1) n hrest (by omega) (by omega)

private theorem table_ok : checkTable 1 witnessTable = true ∧ witnessTable.length = 50 := by
  decide

private theorem solve_H1 : OMA.R_oeis_a238878_R1.H1 := by
  intro n hn0 hn50
  exact checkTable_sound witnessTable 1 n table_ok.1 (by omega) (by rw [table_ok.2]; omega)

end OEIS_A238878_H1

theorem OMA.solution : OMA.R_oeis_a238878_R1.H1 := OEIS_A238878_H1.solve_H1
