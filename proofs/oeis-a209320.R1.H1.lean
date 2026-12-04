import OMAReductions.R_oeis_a209320_R1

/-!
The divisor span and factor chain lemmas are adapted from the merged
proofs/oeis-a373617.R1.H1.lean in open-math-agents, Apache-2.0.
Each entry below is the first prime in a certified ordered pair.
-/

open Finset OMA.S_oeis_a209320

private def HasSpan (m : ℕ) : Prop :=
  0 < m ∧ ∀ n < 2 * m, ∃ ds ⊆ m.divisors, ∑ d ∈ ds, d = n

private theorem span_one : HasSpan 1 := by
  refine ⟨by decide, fun n hn => ?_⟩
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl
  · exact ⟨∅, empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

/-- Split each target into a remainder and a quotient. The remainder uses
unscaled divisors below `b`, while the quotient uses divisors scaled by `b`. -/
private theorem span_mul {m b : ℕ} (hm : HasSpan m) (hb : 0 < b)
    (hb' : b ≤ 2 * m) : HasSpan (m * b) := by
  have hp : 0 < m * b := Nat.mul_pos hm.1 hb
  refine ⟨hp, fun n hn => ?_⟩
  have hr := Nat.mod_lt n hb
  have hq : n / b < 2 * m := (Nat.div_lt_iff_lt_mul hb).mpr (by
    rw [mul_assoc]
    exact hn)
  obtain ⟨rs, hrs, hsumr⟩ := hm.2 (n % b) (hr.trans_le hb')
  obtain ⟨qs, hqs, hsumq⟩ := hm.2 (n / b) hq
  refine ⟨rs ∪ qs.image (b * ·), ?_, ?_⟩
  · intro d hd
    rw [Finset.mem_union, Finset.mem_image] at hd
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hp.ne'⟩
    rcases hd with hd | ⟨p, hpd, rfl⟩
    · exact (Nat.dvd_of_mem_divisors (hrs hd)).mul_right _
    · rw [Nat.mul_comm m b]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors (hqs hpd))
  · have hd : Disjoint rs (qs.image (b * ·)) := by
      apply Finset.disjoint_left.mpr
      intro d hrd hqd
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hqd
      have hpos := Nat.pos_of_mem_divisors (hqs hq)
      have hle := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hrd
      have hge := Nat.le_mul_of_pos_right b hpos
      change b * q ≤ ∑ t ∈ rs, t at hle
      omega
    rw [Finset.sum_union hd, Finset.sum_image (fun a _ c _ he =>
      Nat.eq_of_mul_eq_mul_left hb he), ← Finset.mul_sum, hsumq, hsumr]
    exact Nat.mod_add_div n b

private theorem span_two_pow (a : ℕ) : HasSpan (2 ^ a) := by
  induction a with
  | zero => exact span_one
  | succ a ih =>
    rw [pow_succ]
    exact span_mul ih (by decide) (by have := ih.1; omega)

private def chain : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, b, q => decide (0 < q ∧ q ≤ 2 * b)
  | fuel + 1, ds, b, q =>
    if q ≤ 2*b then q != 0 else
    match ds with
    | [] => false
    | p :: tail =>
      if 1 < p ∧ p ≤ 2*b then
        if q % p == 0 then chain fuel ds (b*p) (q/p) else chain fuel tail b q
      else false

private theorem chain_sound (fuel : ℕ) (ds : List ℕ) (m q : ℕ)
    (hm : HasSpan m) (hc : chain fuel ds m q = true) : HasSpan (m*q) := by
  induction fuel generalizing ds m q with
  | zero =>
    have h := of_decide_eq_true hc
    exact span_mul hm h.1 h.2
  | succ fuel ih =>
    unfold chain at hc
    split at hc
    · rename_i hq
      have : q ≠ 0 := by simpa using hc
      exact span_mul hm (Nat.pos_of_ne_zero this) hq
    · cases ds with
      | nil => simp at hc
      | cons p tail =>
        dsimp only at hc
        split at hc
        · rename_i hp
          split at hc
          · rename_i hd
            have e : m * p * (q / p) = m*q := by
              rw [mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd))]
            exact e ▸ ih _ _ _ (span_mul hm (by omega) hp.2) hc
          · exact ih _ _ _ hm hc
        · simp at hc

private def spanCheck (n : ℕ) : Bool :=
  let b : ℕ := 2 ^ (n ^^^ (n - 1)).log2
  n % b == 0 && chain 44 [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] b (n / b)

private theorem spanCheck_sound {n : ℕ} (h : spanCheck n = true) : HasSpan n := by
  let a := (n ^^^ (n - 1)).log2
  change (n % 2^a == 0 && chain 44 _ (2^a) (n / 2^a)) = true at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  have eq : 2^a * (n / 2^a) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.1)
  exact eq ▸ chain_sound _ _ _ _ (span_two_pow a) h.2

private theorem practical_of_check {n : ℕ} (h : spanCheck n = true) : IsPractical n := by
  obtain ⟨hpos, hspan⟩ := spanCheck_sound h
  exact ⟨hpos, fun m hm => hspan m (by omega)⟩

/-- A common divisor with the factorial detects every factor up to the square root. -/
private def primeCheck (n : ℕ) : Bool :=
  decide (2 ≤ n) && (n.gcd (Nat.sqrt n).factorial == 1)

private theorem prime_of_check {n : ℕ} (h : primeCheck n = true) : Nat.Prime n := by
  simp only [primeCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, fun d hd hbound hdvd => ?_⟩
  have hcommon := Nat.dvd_gcd hdvd (Nat.dvd_factorial (by omega : 0 < d) hbound)
  rw [h.2] at hcommon
  have := Nat.le_of_dvd (by decide : 0 < 1) hcommon
  omega

private def HasPrimePair (n : ℕ) : Prop :=
  ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ IsPractical (p + 1) ∧
    IsPractical (q - 1)

private def pairCheck (n p : ℕ) : Bool :=
  let q := 2 * n - p
  p + q == 2 * n && primeCheck p && primeCheck q && spanCheck (p + 1) && spanCheck (q - 1)

private theorem pair_sound {n p : ℕ} (h : pairCheck n p = true) : HasPrimePair n := by
  simp only [pairCheck, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨heq, hp⟩, hq⟩, hleft⟩, hright⟩ := h
  exact ⟨p, 2 * n - p, heq, prime_of_check hp, prime_of_check hq,
    practical_of_check hleft, practical_of_check hright⟩

private def checkBlock (a : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => pairCheck a p && checkBlock (a + 1) ps

private def Covered (a b : ℕ) : Prop := ∀ n, a ≤ n → n < b → HasPrimePair n

private theorem certify (a : ℕ) (ps : List ℕ) (h : checkBlock a ps = true) :
    Covered a (a + ps.length) := by
  induction ps generalizing a with
  | nil => intro n hlo hhi; simp at hhi; omega
  | cons p ps ih =>
    obtain ⟨hpair, htail⟩ := Bool.and_eq_true_iff.mp h
    intro n hlo hhi
    by_cases heq : n = a
    · exact heq ▸ pair_sound hpair
    · simp only [List.length_cons] at hhi
      exact ih (a + 1) htail n (by omega) (by omega)

private theorem joinBlocks {a b c : ℕ} (left : Covered a b) (right : Covered b c) :
    Covered a c := by
  intro n hlo hhi
  by_cases h : n < b
  · exact left n hlo h
  · exact right n (by omega) hhi

private theorem block3 : Covered 3 51 :=
  certify 3 [
    3, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 19, 17, 17,
    19, 3, 5, 7, 3, 5, 7, 3, 5, 7, 41, 11, 19, 47, 17, 3, 5, 7, 31, 3] (by decide +kernel)

private theorem block51 : Covered 51 99 :=
  certify 51 [
    5, 3, 5, 7, 79, 3, 5, 3, 5, 7, 79, 11, 17, 19, 3, 5, 7, 23, 11, 31, 29, 17, 19, 47, 23, 79,
    3, 5, 7, 3, 5, 7, 3, 5, 7, 59, 11, 19, 89, 17, 19, 3, 5, 7, 89, 11, 31, 3] (by decide +kernel)

private theorem block99 : Covered 99 147 :=
  certify 99 [
    5, 3, 3, 5, 7, 11, 11, 19, 3, 5, 7, 23, 11, 31, 29, 17, 19, 3, 5, 7, 41, 11, 31, 3, 5, 7,
    53, 11, 103, 59, 17, 3, 5, 7, 103, 11, 29, 31, 3, 5, 7, 3, 5, 3, 5, 7, 19, 11] (by decide +kernel)

private theorem block147 : Covered 147 195 :=
  certify 147 [
    17, 19, 17, 19, 31, 23, 29, 31, 3, 5, 7, 3, 5, 7, 41, 11, 19, 47, 17, 19, 3, 5, 7, 3, 5, 7,
    89, 11, 19, 71, 17, 3, 5, 7, 31, 11, 29, 31, 17, 19, 103, 23, 41, 103, 3, 5, 7, 107] (by decide +kernel)

private theorem block195 : Covered 195 243 :=
  certify 195 [
    11, 79, 41, 17, 19, 3, 5, 3, 5, 7, 31, 3, 5, 7, 17, 11, 223, 3, 5, 7, 29, 11, 103, 3, 5, 7,
    41, 11, 139, 47, 17, 3, 5, 7, 79, 3, 5, 3, 3, 5, 7, 11, 11, 19, 17, 17, 19, 23] (by decide +kernel)

private theorem block243 : Covered 243 291 :=
  certify 243 [
    23, 31, 3, 5, 7, 47, 11, 79, 41, 17, 19, 47, 23, 79, 53, 29, 31, 59, 59, 3, 3, 5, 7, 11, 11,
    79, 17, 17, 19, 3, 5, 7, 3, 5, 7, 107, 11, 19, 41, 17, 19, 47, 23, 31, 3, 5, 7, 3] (by decide +kernel)

private theorem block291 : Covered 291 339 :=
  certify 291 [
    5, 7, 233, 11, 19, 71, 17, 19, 149, 23, 31, 3, 5, 7, 89, 11, 127, 3, 5, 3, 5, 7, 79, 11, 17,
    19, 3, 5, 7, 23, 11, 3, 5, 7, 19, 11, 23, 79, 17, 19, 31, 3, 5, 7, 29, 11, 103, 3] (by decide +kernel)

private theorem block339 : Covered 339 387 :=
  certify 339 [
    5, 7, 41, 11, 139, 47, 17, 19, 3, 5, 7, 59, 11, 3, 5, 7, 19, 11, 23, 103, 17, 19, 31, 23,
    53, 127, 3, 5, 7, 383, 11, 79, 41, 17, 19, 47, 23, 79, 3, 5, 7, 3, 5, 3, 5, 7, 19, 3] (by decide +kernel)

private theorem block387 : Covered 387 435 :=
  certify 387 [
    5, 7, 17, 11, 31, 23, 17, 19, 29, 23, 103, 179, 29, 31, 41, 47, 79, 47, 41, 139, 3, 5, 7,
    59, 11, 223, 569, 17, 19, 3, 5, 7, 197, 11, 31, 83, 17, 19, 89, 23, 103, 239, 29, 31, 3, 5,
    7, 107] (by decide +kernel)

private theorem block435 : Covered 435 483 :=
  certify 435 [
    11, 103, 233, 17, 19, 179, 23, 3, 3, 5, 7, 11, 11, 127, 17, 17, 19, 23, 23, 79, 29, 29, 31,
    467, 59, 307, 3, 5, 7, 47, 11, 3, 5, 7, 19, 3, 5, 7, 17, 11, 31, 23, 17, 3, 5, 7, 79, 11] (by decide +kernel)

private theorem block483 : Covered 483 531 :=
  certify 483 [
    29, 31, 3, 5, 7, 23, 11, 223, 29, 17, 19, 59, 23, 223, 3, 5, 7, 47, 11, 463, 53, 17, 19, 3,
    5, 7, 89, 11, 31, 3, 5, 7, 149, 11, 223, 3, 5, 7, 89, 11, 79, 167, 17, 19, 3, 5, 7, 107] (by decide +kernel)

private theorem block531 : Covered 531 579 :=
  certify 531 [
    11, 31, 449, 17, 19, 191, 23, 139, 149, 29, 31, 131, 53, 79, 389, 41, 103, 3, 5, 7, 149, 11,
    139, 179, 17, 19, 233, 23, 127, 3, 5, 7, 3, 5, 7, 3, 5, 7, 521, 11, 19, 191, 17, 19, 197,
    23, 31, 3] (by decide +kernel)

private theorem block579 : Covered 579 627 :=
  certify 579 [
    5, 7, 233, 11, 199, 239, 17, 19, 3, 5, 7, 227, 11, 31, 233, 17, 19, 239, 23, 79, 269, 29,
    31, 3, 5, 7, 449, 11, 223, 263, 17, 3, 5, 7, 103, 11, 29, 31, 3, 5, 7, 23, 11, 127, 29, 17,
    19, 3] (by decide +kernel)

private theorem block627 : Covered 627 675 :=
  certify 627 [
    5, 7, 41, 11, 31, 47, 17, 19, 53, 23, 103, 59, 29, 31, 521, 53, 367, 71, 41, 3, 3, 5, 7, 3,
    5, 3, 3, 5, 7, 11, 11, 19, 17, 17, 19, 3, 5, 7, 29, 11, 31, 47, 17, 19, 41, 23, 223, 47] (by decide +kernel)

private theorem block675 : Covered 675 723 :=
  certify 675 [
    29, 31, 53, 53, 127, 59, 41, 3, 5, 7, 79, 11, 53, 3, 5, 7, 79, 3, 5, 7, 17, 11, 103, 23, 17,
    19, 29, 23, 103, 47, 29, 3, 5, 7, 127, 11, 41, 103, 17, 19, 127, 3, 5, 7, 29, 11, 139, 71] (by decide +kernel)

private theorem block723 : Covered 723 771 :=
  certify 723 [
    17, 19, 41, 23, 223, 3, 5, 7, 3, 5, 7, 59, 11, 19, 3, 5, 7, 71, 11, 3, 5, 7, 19, 3, 5, 7,
    17, 11, 31, 23, 17, 19, 29, 23, 223, 107, 29, 31, 41, 53, 223, 47, 41, 79, 3, 5, 7, 59] (by decide +kernel)

private theorem block771 : Covered 771 819 :=
  certify 771 [
    11, 223, 593, 17, 19, 3, 5, 7, 149, 11, 31, 83, 17, 19, 3, 5, 7, 167, 11, 31, 293, 17, 19,
    107, 23, 103, 233, 29, 31, 3, 5, 3, 5, 7, 79, 11, 17, 19, 17, 19, 499, 3, 5, 7, 29, 11, 103,
    227] (by decide +kernel)

private theorem block819 : Covered 819 867 :=
  certify 819 [
    17, 19, 41, 23, 79, 47, 29, 31, 53, 59, 127, 3, 5, 7, 293, 11, 103, 71, 17, 19, 197, 23,
    223, 83, 29, 31, 89, 71, 127, 3, 5, 3, 5, 7, 139, 11, 17, 19, 17, 19, 727, 23, 29, 3, 3, 5,
    7, 11] (by decide +kernel)

private theorem block867 : Covered 867 915 :=
  certify 867 [
    11, 79, 17, 17, 19, 3, 5, 7, 29, 11, 31, 59, 17, 19, 41, 23, 199, 47, 29, 31, 53, 53, 307,
    3, 5, 7, 3, 5, 7, 71, 11, 19, 197, 17, 19, 3, 5, 7, 89, 11, 31, 599, 17, 19, 449, 23, 103,
    107] (by decide +kernel)

private theorem block915 : Covered 915 963 :=
  certify 915 [
    29, 31, 233, 53, 271, 239, 41, 103, 149, 47, 127, 131, 53, 79, 449, 59, 79, 3, 5, 7, 149,
    11, 307, 3, 5, 7, 509, 11, 103, 167, 17, 3, 5, 7, 367, 11, 29, 3, 5, 7, 127, 11, 41, 139,
    17, 19, 139, 23] (by decide +kernel)

private theorem block963 : Covered 963 1011 :=
  certify 963 [
    53, 127, 29, 31, 367, 3, 5, 7, 41, 11, 223, 47, 17, 19, 3, 5, 7, 59, 11, 31, 269, 17, 19,
    71, 23, 103, 89, 29, 31, 83, 53, 127, 89, 41, 271, 107, 47, 127, 3, 5, 7, 107, 11, 79, 293,
    17, 19, 3] (by decide +kernel)

private theorem block1011 : Covered 1011 1059 :=
  certify 1011 [
    5, 7, 809, 11, 31, 3, 5, 7, 149, 11, 739, 683, 17, 19, 149, 23, 103, 3, 5, 7, 461, 11, 499,
    167, 17, 19, 593, 23, 79, 179, 29, 3, 5, 7, 139, 3, 5, 7, 17, 11, 103, 23, 17, 19, 29, 23,
    643, 3] (by decide +kernel)

private theorem block1059 : Covered 1059 1107 :=
  certify 1059 [
    5, 7, 41, 11, 127, 47, 17, 3, 5, 7, 139, 11, 29, 31, 3, 5, 7, 23, 11, 103, 29, 17, 19, 3, 5,
    7, 41, 11, 31, 47, 17, 19, 3, 5, 7, 59, 11, 31, 293, 17, 19, 71, 23, 271, 509, 29, 31, 83] (by decide +kernel)

private theorem block1107 : Covered 1107 1155 :=
  certify 1107 [
    53, 103, 89, 41, 79, 3, 5, 7, 149, 11, 1063, 107, 17, 19, 521, 23, 103, 167, 29, 31, 3, 5,
    7, 131, 11, 103, 569, 17, 19, 3, 5, 7, 149, 11, 31, 3, 5, 7, 389, 11, 727, 167, 17, 3, 5, 7,
    127, 11] (by decide +kernel)

private theorem block1155 : Covered 1155 1203 :=
  certify 1155 [
    29, 31, 3, 5, 7, 23, 11, 103, 29, 17, 19, 251, 23, 223, 41, 29, 31, 3, 5, 7, 53, 11, 103,
    59, 17, 19, 233, 23, 223, 71, 29, 31, 293, 79, 127, 3, 5, 3, 5, 7, 79, 11, 17, 3, 5, 7, 223,
    11] (by decide +kernel)

private theorem block1203 : Covered 1203 1251 :=
  certify 1203 [
    29, 31, 17, 19, 103, 23, 41, 79, 29, 31, 643, 47, 53, 271, 41, 59, 127, 3, 5, 3, 5, 7, 139,
    11, 17, 19, 17, 19, 463, 23, 29, 31, 29, 31, 223, 83, 41, 103, 41, 47, 307, 47, 53, 223, 53,
    59, 499, 59] (by decide +kernel)

private theorem block1251 : Covered 1251 1299 :=
  certify 1251 [
    191, 127, 809, 71, 199, 71, 233, 79, 389, 79, 271, 3, 5, 7, 89, 11, 223, 239, 17, 19, 3, 5,
    7, 107, 11, 3, 3, 5, 7, 3, 5, 7, 17, 11, 19, 23, 17, 19, 29, 23, 31, 191, 29, 31, 41, 41,
    643, 3] (by decide +kernel)

private theorem block1299 : Covered 1299 1347 :=
  certify 1299 [
    5, 7, 53, 11, 463, 59, 17, 19, 233, 23, 79, 71, 29, 31, 233, 71, 79, 83, 41, 3, 5, 7, 103,
    11, 53, 127, 3, 5, 7, 23, 11, 103, 29, 17, 19, 227, 23, 79, 41, 29, 31, 47, 89, 127, 53, 41,
    139, 3] (by decide +kernel)

private theorem block1347 : Covered 1347 1395 :=
  certify 1347 [
    5, 7, 149, 11, 919, 71, 17, 19, 3, 5, 7, 83, 11, 31, 89, 17, 19, 179, 23, 3, 3, 5, 7, 11,
    11, 223, 17, 17, 19, 23, 23, 3, 5, 7, 31, 11, 59, 79, 17, 19, 127, 23, 47, 223, 29, 31, 79,
    59] (by decide +kernel)

private theorem block1395 : Covered 1395 1443 :=
  certify 1395 [
    59, 103, 3, 5, 7, 47, 11, 3, 5, 7, 19, 11, 23, 127, 17, 19, 31, 23, 179, 139, 29, 31, 103,
    3, 5, 7, 41, 11, 139, 47, 17, 19, 3, 5, 7, 3, 5, 3, 5, 7, 19, 11, 17, 19, 17, 19, 31, 23] (by decide +kernel)

private theorem block1443 : Covered 1443 1491 :=
  certify 1443 [
    29, 31, 29, 31, 103, 167, 41, 307, 41, 47, 199, 47, 53, 79, 53, 59, 127, 3, 5, 7, 197, 11,
    79, 71, 17, 19, 389, 23, 991, 83, 29, 31, 89, 199, 103, 3, 5, 7, 233, 11, 967, 107, 17, 3,
    3, 5, 7, 11] (by decide +kernel)

private theorem block1491 : Covered 1491 1539 :=
  certify 1491 [
    11, 31, 17, 17, 19, 23, 23, 79, 29, 29, 31, 3, 5, 7, 41, 11, 223, 47, 17, 19, 53, 23, 379,
    59, 29, 31, 233, 83, 307, 3, 5, 3, 5, 7, 79, 11, 17, 19, 17, 19, 271, 3, 5, 7, 3, 5, 7, 107] (by decide +kernel)

private theorem block1539 : Covered 1539 1587 :=
  certify 1539 [
    11, 19, 3, 5, 7, 47, 11, 31, 53, 17, 19, 59, 23, 103, 557, 29, 31, 3, 5, 7, 149, 11, 271, 3,
    5, 7, 89, 11, 991, 167, 17, 3, 5, 7, 79, 11, 29, 31, 17, 19, 79, 23, 41, 103, 29, 31, 103, 3] (by decide +kernel)

private theorem block1587 : Covered 1587 1635 :=
  certify 1587 [
    5, 7, 41, 11, 103, 3, 5, 7, 3, 5, 7, 59, 11, 19, 233, 17, 19, 71, 23, 31, 461, 29, 31, 3, 5,
    3, 5, 7, 379, 11, 17, 19, 17, 19, 271, 23, 29, 31, 29, 31, 463, 503, 41, 3, 5, 7, 79, 11] (by decide +kernel)

private theorem block1635 : Covered 1635 1683 :=
  certify 1635 [
    53, 103, 17, 19, 199, 23, 311, 103, 29, 31, 103, 71, 107, 79, 41, 79, 223, 3, 5, 7, 53, 11,
    127, 3, 5, 7, 3, 5, 7, 71, 11, 3, 3, 5, 7, 11, 11, 31, 17, 17, 19, 23, 23, 139, 29, 29, 31,
    3] (by decide +kernel)

private theorem block1683 : Covered 1683 1731 :=
  certify 1683 [
    5, 7, 41, 11, 307, 47, 17, 19, 53, 23, 199, 59, 29, 3, 5, 7, 79, 11, 41, 103, 17, 19, 79,
    23, 53, 103, 29, 31, 103, 167, 107, 127, 41, 71, 103, 3, 5, 7, 53, 11, 127, 59, 17, 19, 197,
    23, 127, 3] (by decide +kernel)

private theorem block1731 : Covered 1731 1779 :=
  certify 1731 [
    5, 7, 3449, 11, 139, 3, 5, 7, 89, 11, 1231, 227, 17, 19, 233, 23, 307, 107, 29, 31, 3, 5, 7,
    179, 11, 79, 3, 5, 7, 131, 11, 223, 197, 17, 19, 3, 5, 7, 149, 11, 31, 3, 5, 7, 293, 11,
    223, 167] (by decide +kernel)

private theorem block1779 : Covered 1779 1827 :=
  certify 1779 [
    17, 19, 233, 23, 379, 179, 29, 31, 3, 5, 7, 191, 11, 127, 197, 17, 19, 263, 23, 127, 269,
    29, 31, 383, 107, 79, 389, 41, 103, 3, 5, 7, 233, 11, 127, 239, 17, 19, 3, 5, 7, 251, 11,
    31, 389, 17, 19, 263] (by decide +kernel)

private theorem block1827 : Covered 1827 1875 :=
  certify 1827 [
    23, 127, 269, 29, 31, 863, 53, 127, 449, 41, 103, 3, 5, 7, 293, 11, 367, 359, 17, 19, 3, 5,
    7, 3, 5, 3, 5, 7, 19, 11, 17, 19, 17, 19, 31, 23, 29, 31, 3, 5, 7, 479, 11, 127, 41, 17, 19,
    47] (by decide +kernel)

private theorem block1875 : Covered 1875 1923 :=
  certify 1875 [
    23, 79, 53, 29, 31, 59, 71, 3, 5, 7, 79, 11, 47, 79, 17, 19, 271, 23, 59, 607, 29, 31, 103,
    3, 5, 7, 41, 11, 79, 47, 17, 19, 53, 23, 127, 59, 29, 31, 3, 5, 7, 71, 11, 139, 449, 17, 19,
    83] (by decide +kernel)

private theorem block1923 : Covered 1923 1971 :=
  certify 1923 [
    23, 307, 89, 29, 31, 467, 131, 499, 1109, 41, 139, 107, 47, 79, 1973, 53, 307, 3, 5, 7, 557,
    11, 199, 3, 5, 7, 197, 11, 79, 647, 17, 19, 3, 5, 7, 587, 11, 31, 593, 17, 19, 167, 23, 139,
    233, 29, 31, 179] (by decide +kernel)

private theorem block1971 : Covered 1971 2019 :=
  certify 1971 [
    53, 271, 3, 5, 7, 191, 11, 79, 197, 17, 19, 263, 23, 79, 269, 29, 31, 587, 71, 103, 593, 41,
    79, 227, 47, 103, 233, 53, 271, 239, 59, 3, 5, 7, 103, 11, 71, 127, 17, 19, 79, 3, 5, 7, 3,
    5, 7, 647] (by decide +kernel)

private theorem block2019 : Covered 2019 2067 :=
  certify 2019 [
    11, 19, 41, 17, 19, 47, 23, 3, 3, 5, 7, 3, 5, 7, 17, 11, 19, 23, 17, 19, 29, 23, 31, 83, 29,
    31, 41, 41, 271, 3, 5, 7, 53, 11, 79, 59, 17, 19, 857, 23, 607, 71, 29, 31, 797, 71, 79, 3] (by decide +kernel)

private theorem block2067 : Covered 2067 2115 :=
  certify 2067 [
    5, 7, 89, 11, 199, 383, 17, 19, 149, 23, 103, 107, 29, 31, 3, 5, 7, 167, 11, 79, 2477, 17,
    19, 3, 5, 7, 797, 11, 31, 191, 17, 19, 149, 23, 379, 3, 5, 7, 449, 11, 271, 167, 17, 19,
    461, 23, 199, 179] (by decide +kernel)

private theorem block2115 : Covered 2115 2163 :=
  certify 2115 [
    29, 31, 3, 5, 7, 191, 11, 3, 5, 7, 19, 11, 23, 79, 17, 19, 31, 3, 5, 7, 29, 11, 223, 3, 5,
    7, 41, 11, 127, 47, 17, 3, 5, 7, 139, 11, 29, 31, 17, 19, 79, 23, 41, 139, 29, 31, 271, 83] (by decide +kernel)

private theorem block2163 : Covered 2163 2211 :=
  certify 2163 [
    53, 127, 41, 59, 103, 47, 107, 79, 53, 71, 439, 59, 89, 79, 593, 83, 127, 3, 5, 7, 1109, 11,
    139, 83, 17, 19, 89, 23, 223, 383, 29, 31, 149, 103, 367, 107, 41, 127, 701, 47, 379, 167,
    53, 139, 1553, 59, 367, 131] (by decide +kernel)

private theorem block2211 : Covered 2211 2259 :=
  certify 2211 [
    149, 3, 3, 5, 7, 11, 11, 79, 17, 17, 19, 3, 5, 7, 3, 5, 7, 167, 11, 19, 41, 17, 19, 47, 23,
    31, 53, 29, 31, 59, 41, 3, 3, 5, 7, 11, 11, 139, 17, 17, 19, 23, 23, 307, 29, 29, 31, 3] (by decide +kernel)

private theorem block2259 : Covered 2259 2307 :=
  certify 2259 [
    5, 7, 41, 11, 79, 47, 17, 19, 53, 23, 307, 59, 29, 31, 1217, 107, 103, 71, 41, 199, 269, 47,
    79, 3, 5, 7, 89, 11, 127, 1187, 17, 19, 293, 23, 103, 107, 29, 31, 3, 5, 7, 179, 11, 727,
    557, 17, 19, 131] (by decide +kernel)

private theorem block2307 : Covered 2307 2355 :=
  certify 2307 [
    23, 103, 197, 29, 31, 3, 5, 7, 149, 11, 607, 587, 17, 19, 593, 23, 199, 167, 29, 3, 3, 5, 7,
    11, 11, 103, 3, 5, 7, 23, 11, 3, 5, 7, 19, 11, 23, 127, 17, 19, 31, 23, 47, 79, 29, 31, 223,
    59] (by decide +kernel)

private theorem block2355 : Covered 2355 2403 :=
  certify 2355 [
    47, 199, 41, 53, 127, 47, 59, 3, 5, 7, 79, 11, 71, 3, 5, 7, 79, 11, 83, 127, 17, 19, 103,
    23, 107, 139, 29, 31, 103, 47, 107, 499, 41, 103, 127, 47, 131, 223, 53, 139, 127, 3, 5, 7,
    149, 11, 139, 3] (by decide +kernel)

private theorem block2403 : Covered 2403 2451 :=
  certify 2403 [
    5, 7, 89, 11, 223, 83, 17, 3, 5, 7, 379, 11, 29, 31, 3, 5, 7, 23, 11, 223, 29, 17, 19, 131,
    23, 499, 41, 29, 31, 3, 5, 7, 53, 11, 223, 59, 17, 19, 149, 23, 223, 71, 29, 3, 5, 7, 307,
    11] (by decide +kernel)

private theorem block2451 : Covered 2451 2499 :=
  certify 2451 [
    41, 103, 17, 19, 79, 23, 53, 127, 29, 31, 271, 107, 263, 127, 41, 71, 103, 47, 107, 79, 53,
    83, 463, 59, 89, 439, 3, 5, 7, 3, 5, 7, 149, 11, 19, 3, 5, 7, 89, 11, 31, 167, 17, 19, 269,
    23, 967, 3] (by decide +kernel)

private theorem block2499 : Covered 2499 2547 :=
  certify 2499 [
    5, 7, 3, 5, 7, 191, 11, 19, 197, 17, 19, 131, 23, 31, 3, 5, 7, 311, 11, 79, 149, 17, 19,
    227, 23, 79, 233, 29, 31, 167, 59, 103, 389, 41, 619, 179, 47, 79, 593, 53, 79, 3, 5, 7,
    197, 11, 139, 359] (by decide +kernel)

private theorem block2547 : Covered 2547 2595 :=
  certify 2547 [
    17, 19, 449, 23, 79, 3, 5, 7, 293, 11, 463, 3, 5, 7, 233, 11, 103, 239, 17, 19, 461, 23,
    139, 251, 29, 31, 857, 47, 127, 263, 41, 3, 5, 7, 139, 11, 53, 199, 3, 5, 7, 23, 11, 79, 29,
    17, 19, 467] (by decide +kernel)

private theorem block2595 : Covered 2595 2643 :=
  certify 2595 [
    23, 79, 41, 29, 31, 47, 89, 103, 53, 41, 379, 3, 5, 7, 569, 11, 199, 71, 17, 19, 509, 23,
    643, 83, 29, 3, 5, 7, 79, 11, 41, 139, 17, 19, 307, 23, 53, 271, 29, 31, 103, 383, 107, 199,
    41, 71, 619, 3] (by decide +kernel)

private theorem block2643 : Covered 2643 2691 :=
  certify 2643 [
    5, 7, 53, 11, 127, 59, 17, 19, 149, 23, 139, 71, 29, 31, 593, 79, 367, 83, 41, 223, 89, 47,
    307, 179, 53, 127, 449, 59, 919, 107, 179, 139, 3, 5, 7, 467, 11, 79, 881, 17, 19, 131, 23,
    271, 557, 29, 31, 227] (by decide +kernel)

private theorem block2691 : Covered 2691 2739 :=
  certify 2691 [
    269, 103, 149, 41, 223, 239, 47, 439, 509, 53, 379, 167, 59, 127, 521, 131, 463, 3, 5, 7, 3,
    5, 7, 191, 11, 19, 197, 17, 19, 719, 23, 3, 5, 7, 31, 11, 41, 379, 17, 19, 439, 23, 47, 367,
    29, 31, 127, 239] (by decide +kernel)

private theorem block2739 : Covered 2739 2787 :=
  certify 2739 [
    59, 199, 3, 5, 7, 47, 11, 79, 53, 17, 19, 59, 23, 3, 5, 7, 31, 11, 167, 103, 17, 19, 103, 3,
    5, 7, 29, 11, 367, 383, 17, 19, 41, 23, 127, 47, 29, 31, 53, 389, 79, 59, 41, 463, 3, 5, 7,
    3] (by decide +kernel)

private theorem block2787 : Covered 2787 2835 :=
  certify 2787 [
    5, 7, 857, 11, 19, 3, 5, 7, 89, 11, 31, 359, 17, 19, 449, 23, 127, 107, 29, 31, 461, 47,
    139, 179, 41, 103, 389, 47, 463, 131, 53, 223, 197, 59, 79, 3, 5, 7, 149, 11, 307, 419, 17,
    3, 5, 7, 103, 11] (by decide +kernel)

private theorem block2835 : Covered 2835 2883 :=
  certify 2835 [
    29, 31, 17, 19, 199, 23, 41, 103, 29, 31, 127, 3, 5, 7, 41, 11, 139, 3, 5, 7, 53, 11, 367,
    59, 17, 19, 569, 23, 307, 71, 29, 31, 233, 47, 739, 83, 41, 3, 3, 5, 7, 11, 11, 643, 17, 17,
    19, 23] (by decide +kernel)

private theorem block2883 : Covered 2883 2931 :=
  certify 2883 [
    23, 79, 29, 29, 31, 887, 89, 79, 3, 5, 7, 47, 11, 103, 53, 17, 19, 59, 23, 3, 5, 7, 31, 11,
    71, 127, 17, 19, 79, 3, 5, 7, 29, 11, 271, 179, 17, 19, 41, 23, 103, 47, 29, 31, 3, 5, 7, 3] (by decide +kernel)

private theorem block2931 : Covered 2931 2979 :=
  certify 2931 [
    5, 7, 1049, 11, 19, 71, 17, 19, 1229, 23, 31, 3, 5, 7, 89, 11, 727, 239, 17, 3, 5, 7, 127,
    11, 29, 31, 17, 19, 139, 23, 41, 103, 3, 5, 7, 131, 11, 79, 41, 17, 19, 47, 23, 127, 53, 29,
    31, 3] (by decide +kernel)

private theorem block2979 : Covered 2979 3001 :=
  certify 2979 [
    5, 7, 461, 11, 223, 71, 17, 19, 233, 23, 127, 83, 29, 3, 5, 7, 139, 11, 41, 139, 17, 19] (by decide +kernel)

private theorem covered_all : Covered 3 3001 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks block3
    (joinBlocks block51
    block99))
    (joinBlocks (joinBlocks block147
    block195)
    (joinBlocks block243
    block291)))
    (joinBlocks (joinBlocks (joinBlocks block339
    block387)
    (joinBlocks block435
    block483))
    (joinBlocks (joinBlocks block531
    block579)
    (joinBlocks block627
    block675))))
    (joinBlocks (joinBlocks (joinBlocks (joinBlocks block723
    block771)
    (joinBlocks block819
    block867))
    (joinBlocks (joinBlocks block915
    block963)
    (joinBlocks block1011
    block1059)))
    (joinBlocks (joinBlocks (joinBlocks block1107
    block1155)
    (joinBlocks block1203
    block1251))
    (joinBlocks (joinBlocks block1299
    block1347)
    (joinBlocks block1395
    block1443)))))
    (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks block1491
    block1539)
    (joinBlocks block1587
    block1635))
    (joinBlocks (joinBlocks block1683
    block1731)
    (joinBlocks block1779
    block1827)))
    (joinBlocks (joinBlocks (joinBlocks block1875
    block1923)
    (joinBlocks block1971
    block2019))
    (joinBlocks (joinBlocks block2067
    block2115)
    (joinBlocks block2163
    block2211))))
    (joinBlocks (joinBlocks (joinBlocks (joinBlocks block2259
    block2307)
    (joinBlocks block2355
    block2403))
    (joinBlocks (joinBlocks block2451
    block2499)
    (joinBlocks block2547
    block2595)))
    (joinBlocks (joinBlocks (joinBlocks block2643
    block2691)
    (joinBlocks block2739
    block2787))
    (joinBlocks (joinBlocks block2835
    block2883)
    (joinBlocks block2931
    block2979))))))

theorem OMA.solution : OMA.R_oeis_a209320_R1.H1 := by
  intro n hlo hhi
  exact covered_all n (by omega) (by omega)
